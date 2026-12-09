import LinearQuerySynthesis.RandomSubcubic.ComplexWire
import LinearQuerySynthesis.RandomSubcubic.WiredProduct


/-! Actual pin linking between complex matrix multiplications. Both array
operands can be the very same previously produced register file. Padding
aliases the zero wire; no numerical input or independently evaluated
intermediate matrix enters the generator. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexWireChain
open Exec SLC Bilinear BilinearEmit ComplexWire WiredProduct
open scoped Matrix
set_option maxHeartbeats 1500000

abbrev Port (a b : ℕ) := Fin a → Fin b → ℕ → ℕ
def digit (W : ℕ) (x : ℤ) (l : ℕ) : ZMod 2 := (((x%2^W).toNat/2^l%2 : ℕ):ZMod 2)
def Bounded {a b : ℕ} (W base : ℕ) (P : Port a b) :=
  ∀ i j t, t<W → P i j t < base
def Reads {a b : ℕ} (W : ℕ) (x : Mem) (P : Port a b) (A : IMat a b) :=
  ∀ i j t, t<W → x (P i j t) = digit W (A i j) t

private theorem numW_testBit (w : ℕ → ZMod 2) : ∀ (ws : List ℕ) (j : ℕ), j < ws.length →
    (w (ws.getD j 0)).val = numW w ws / 2 ^ j % 2
  | [], j, h => by simp at h
  | a :: ws, 0, _ => by
    have h := ZMod.val_lt (w a)
    simp only [List.getD_cons_zero, numW, pow_zero, Nat.div_one]
    omega
  | a :: ws, j + 1, h => by
    have h0 := ZMod.val_lt (w a)
    simp only [List.length_cons] at h
    rw [List.getD_cons_succ, numW_testBit w ws j (by omega), numW, pow_succ, mul_comm (2 ^ j),
      ← Nat.div_div_eq_div_mul]
    congr 2
    omega

theorem word_digit {W : ℕ} {x : Mem} {ws : List ℕ} {v : ℤ} (H : Holds x ws W v)
    (i : ℕ) (hi : i<W) : x (ws.getD i 0) = digit W v i := by
  have h := numW_testBit x ws i (H.1.symm ▸ hi)
  have hs := congrArg Int.toNat H.2
  simp only [Int.toNat_natCast] at hs
  rw [hs] at h
  simpa only [digit, ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n:ZMod 2)) h

def ppad {a b : ℕ} (P : Port a b) (z i j t : ℕ) :=
  if hi : i<a then if hj : j<b then P ⟨i,hi⟩ ⟨j,hj⟩ t else z else z

/-- Flatten both padded matrices in the exact order of ProductSetup.compiler's physical inputs. -/
def pins {a b c k h : ℕ} (W z : ℕ) (A : Port a b) (B : Port b c) : List ℕ :=
  List.ofFn fun j : Fin (2*cells k h*W) =>
    let u := j.val/W
    let t := j.val%W
    let d := k^h
    let L := cells k h
    if u<L then ppad A z (u/d) (u%d) t else ppad B z ((u-L)/d) ((u-L)%d) t

private theorem pad_val {a b W : ℕ} {P : Port a b} {A : IMat a b} {x : Mem} {z : ℕ}
    (h0 : x z=0) (H : Reads W x P A) (i j t : ℕ) (ht : t<W) :
    x (ppad P z i j t) = digit W (padded A i j) t := by
  by_cases hi : i<a <;> by_cases hj : j<b <;> simp only [ppad,padded,hi,hj,dite_true,dite_false]
  · exact H _ _ _ ht
  all_goals simp [h0,digit]

private theorem pad_top {a b W base z : ℕ} {P : Port a b} (h0 : z<base)
    (H : Bounded W base P) (i j t : ℕ) (ht : t<W) : ppad P z i j t < base := by
  by_cases hi : i<a <;> by_cases hj : j<b <;> simp only [ppad,hi,hj,dite_true,dite_false] <;> first | exact H _ _ _ ht | exact h0

theorem pin_data {a b c k h W : ℕ} (x : Mem) (z : ℕ) (h0 : x z=0)
    {A : Port a b} {B : Port b c} {X : IMat a b} {Y : IMat b c}
    (hA : Reads W x A X) (hB : Reads W x B Y) (hW : 0<W) :
    input x (pins (k:=k) (h:=h) W z A B) =
      inBits W (2*cells k h) (scalarInput (k:=k) (h:=h) X Y) := by
  funext j
  by_cases hj : j<2*cells k h*W
  · simp only [pins,input,List.length_ofFn, dite_eq_left hj,List.getElem_ofFn,inBits,ite_eq_left hj]
    unfold scalarInput
    dsimp only
    split <;> first | exact pad_val h0 hA _ _ _ (Nat.mod_lt _ hW) | exact pad_val h0 hB _ _ _ (Nat.mod_lt _ hW)
  · simp [pins,input,inBits,hj]

theorem pin_top {a b c k h W base z : ℕ} {A : Port a b} {B : Port b c}
    (h0 : z<base) (hA : Bounded W base A) (hB : Bounded W base B) (hW : 0<W) :
    Below base (pins (k:=k) (h:=h) W z A B) := by
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  dsimp only
  split <;> first | exact pad_top h0 hA _ _ _ (Nat.mod_lt _ hW) | exact pad_top h0 hB _ _ _ (Nat.mod_lt _ hW)

structure Kernel where
  k : ℕ
  r : ℕ
  q : Scheme k r
  hk : 0<k
  hr : 0<r
  h : ℕ
  C : ℕ
  w : ℕ
  s : ℕ

def Kernel.W (K : Kernel) := width K.q K.C K.h K.w K.s
def Kernel.gs (K : Kernel) := (ProductSetup.compiler K.q K.hk K.hr K.C K.h K.w K.s).val
def Kernel.p (K : Kernel) := 2*cells K.k K.h*K.W
def Kernel.cost (K : Kernel) := K.p+K.gs.length+1
theorem Kernel.pos (K : Kernel) : 0<K.W := by unfold Kernel.W width SignedDivision.width; omega

structure Certified (K : Kernel) : Prop where
  cert : TensorCertificate K.q
  coeffs : ∃ m, CoeffBound K.q K.C m ∧ 1≤m ∧ m≤2^K.s

def gate {a b c : ℕ} (K : Kernel) (base z : ℕ) (A : Port a b) (B : Port b c) :=
  link base (pins (k:=K.k) (h:=K.h) K.W z A B) K.gs

theorem gate_length {a b c : ℕ} (K : Kernel) (base z : ℕ) (A : Port a b) (B : Port b c) :
    (gate K base z A B).length = K.cost := by simp [gate,WiredProduct.length,pins, Kernel.cost,Kernel.p]

def portOf {a c : ℕ} (K : Kernel) (base : ℕ) (ha : a≤K.k^K.h) (hc : c≤K.k^K.h) : Port a c :=
  fun i j t => port base (K.p+K.gs.length)
    ((output K.q K.C K.h K.w K.s (i.castLE ha) (j.castLE hc)).getD t 0)

theorem out_bound {a c : ℕ} (K : Kernel) (base : ℕ) (ha : a≤K.k^K.h) (hc : c≤K.k^K.h) :
    Bounded K.W (base+K.cost) (portOf K base ha hc) := by
  intro i j t ht
  exact (port_lt _ _ _).trans_le (by dsimp [Kernel.cost]; omega)

theorem kernel_wf (K : Kernel) (hc : Certified K) : WF K.p K.gs := by
  obtain ⟨m,H,hm,hs⟩ := hc.coeffs
  let L := cells K.k K.h
  have aa : Smaller (IndexCost.contiguous K.k K.h 0) (2*L) := fun i j => by
    have hh := xy_lt K.k K.h i j; unfold IndexCost.contiguous; dsimp [L]; omega
  have bb : Smaller (IndexCost.contiguous K.k K.h L) (2*L) := fun i j => by
    have hh := xy_lt K.k K.h i j; unfold IndexCost.contiguous; dsimp [L] at *; omega
  unfold Kernel.gs
  rw [ProductSetup.compiler_value]
  exact (ExactProduct.circuit K.q hc.cert K.h (2*L) K.w K.C m K.s H hm hs _ _ aa bb (fun _ => 0) (by simp)).1

theorem gate_wf {a b c : ℕ} (K : Kernel) (cert : Certified K) (base z : ℕ)
    (A : Port a b) (B : Port b c) (hz : z<base) (hA : Bounded K.W base A) (hB : Bounded K.W base B) :
    WF base (gate K base z A B) := by
  apply link_wf _ _ _ (pin_top hz hA hB K.pos)
  simpa only [pins,List.length_ofFn,Kernel.p] using kernel_wf K cert

/-- Wire one product to actual previous intermediate outputs, not fresh primary inputs. -/
theorem mul_step {a b c ea eb va vb : ℕ} (K : Kernel) (cert : Certified K)
    {base z : ℕ} {x : Mem} (hz : z<base) (h0 : x z=0)
    (A : Port (a+a) (b+b)) (B : Port (b+b) (c+c))
    (ha : a+a≤K.k^K.h) (hb : b+b≤K.k^K.h) (hc : c+c≤K.k^K.h)
    {X : Matrix (Fin a) (Fin b) QC} {Y : Matrix (Fin b) (Fin c) QC}
    (hX : StageWidths.Fits ea va X) (hY : StageWidths.Fits eb vb Y)
    (hga : ea+va≤K.w) (hgb : eb+vb≤K.w)
    (ba : Bounded K.W base A) (bb : Bounded K.W base B)
    (ra : Reads K.W x A (block (encode ea X))) (rb : Reads K.W x B (block (encode eb Y))) :
    Reads K.W (run x base (gate K base z A B)) (portOf K base ha hc)
      (block (encode (ea+eb) (X*Y))) := by
  obtain ⟨m,H,hm,hs⟩ := cert.coeffs
  intro i j t ht
  have val := gaussian K.q cert.cert K.hk K.hr K.h K.C m K.w K.s H hm hs ha hb hc
    (encode ea X) (encode eb Y) (bounded_mono (encode_bound hX) hga) (bounded_mono (encode_bound hY) hgb) i j
  rw [← encode_times hX hY] at val
  have bit := word_digit val t ht
  let ps := pins (k:=K.k) (h:=K.h) K.W z A B
  have plen : ps.length=K.p := List.length_ofFn ..
  have rel := link_spec base ps K.gs x (pin_top hz ba bb K.pos)
    (plen ▸ kernel_wf K cert) ((output K.q K.C K.h K.w K.s (i.castLE ha) (j.castLE hc)).getD t 0)
  rw [plen,pin_data x z h0 ra rb K.pos] at rel
  exact rel.trans bit

end LinearQuerySynthesis.RandomSubcubic.ComplexWireChain
