import LinearQuerySynthesis.RandomSubcubic.ComplexWireChain

/-! Physical circuit for the entire matrix portion of the pass test. The
adjoint is represented by a transpose of the signed wire array. A fixed
public width suffices along the entire computation, including for a losing
candidate. An ordinary (rather than binary) exponent loop uses u products;
in the screen u = 4 ceil(log₂(s+1)), so this is still polynomial in n.
The intermediate arrays are actual output wires, never new primary inputs. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexGram
open ComplexWire ComplexWireChain WiredProduct SLC Exec Matrix
open scoped Matrix
set_option maxHeartbeats 1500000

def adj {a b : ℕ} (A : Gaussian a b) : Gaussian b a := ⟨A.re.transpose, -A.im.transpose⟩

theorem decode_adj {a b : ℕ} (e : ℕ) (A : Gaussian a b) : ComplexWire.decode e (adj A) = (ComplexWire.decode e A)ᴴ := by
  funext i j
  apply QC.ext <;> simp [ComplexWire.decode,adj,Matrix.conjTranspose_apply,neg_div]

theorem block_adj {a b} (X : Gaussian a b) : block (adj X) = (block X).transpose := by
  funext i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=b) (n:=b)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=a) (n:=a)).surjective j
  simp only [block,Matrix.submatrix_apply,Matrix.transpose_apply,Equiv.symm_apply_apply]
  cases i <;> cases j <;> simp [adj]

theorem encoded_adj {a b e v : ℕ} {A : Matrix (Fin a) (Fin b) QC} (h : StageWidths.Fits e v A) :
    block (encode e Aᴴ) = (block (encode e A)).transpose := by
  rw [← block_adj, ← encode_decode e (adj (encode e A)), decode_adj, decode_encode h]

private theorem bmono {a b W base after : ℕ} {A : Port a b} (H : Bounded W base A) (le : base≤after) :
    Bounded W after A := fun i j t ht => (H i j t ht).trans_le le

private theorem lasting {a b W base : ℕ} (gs : List Gt) {x : Mem} {A : Port a b} {X : IMat a b}
    (bound : Bounded W base A) (read : Reads W x A X) : Reads W (run x base gs) A X :=
  fun i j t ht => (run_lt _ _ _ (bound i j t ht)).trans (read i j t ht)

def constP {a b : ℕ} (W z o : ℕ) (V : IMat a b) : Port a b :=
  fun i j t => if digit W (V i j) t = 0 then z else o

private theorem const_read {a b W z o : ℕ} (V : IMat a b) (x : Mem) (hz : x z=0) (ho : x o=1) :
    Reads W x (constP W z o V) V := by
  intro i j t ht
  have hb : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  rcases hb (digit W (V i j) t) with h|h <;> simp [constP,h,hz,ho]

private theorem const_bound {a b W base z o : ℕ} (V : IMat a b) (hz : z<base) (ho : o<base) :
    Bounded W base (constP W z o V) := by
  intro i j t _
  unfold constP
  split <;> assumption

structure Plan (d : ℕ) where
   gs : List Gt
   out : Port (d+d) (d+d)

def powers {d : ℕ} (K : Kernel) (base z o : ℕ) (H : d+d ≤ K.k^K.h)
    (A : Port (d+d) (d+d)) : ℕ → Plan d
  | 0 => ⟨[],constP K.W z o (block (encode 0 (1 : Matrix (Fin d) (Fin d) QC)))⟩
  | u+1 =>
    let prev := powers K base z o H A u
    let top := base+prev.gs.length
    ⟨prev.gs ++ gate K top z prev.out A, portOf K top H H⟩

theorem power_spec {d e v c base z o : ℕ} (K : Kernel) (ct : Certified K)
    (H : d+d≤K.k^K.h) (A : Port (d+d) (d+d)) {X : Matrix (Fin d) (Fin d) QC}
    (x : Mem) (hz : z<base) (ho : o<base) (v0 : x z=0) (v1 : x o=1)
    (bd : Bounded K.W base A) (rx : Reads K.W x A (block (encode e X)))
    (hn : d≤2^c) (hX : StageWidths.Fits e v X) (u : ℕ)
    (hw : u*(e+(v+c))≤K.w) (hwA : e+v≤K.w) :
    let P := powers K base z o H A u
    WF base P.gs ∧ P.gs.length = u*K.cost ∧ Bounded K.W (base+P.gs.length) P.out ∧
      Reads K.W (run x base P.gs) P.out (block (encode (u*e) (X^u))) := by
  induction u with
  | zero =>
    simp only [powers, List.length_nil,Nat.zero_mul,Nat.add_zero,pow_zero,run_nil]
    exact ⟨(fun j hj => by simp at hj),True.intro,const_bound _ hz ho,const_read _ x v0 v1⟩
  | succ u ih =>
    let P := powers K base z o H A u
    let top := base+P.gs.length
    have huu : u*(e+(v+c)) ≤ (u+1)*(e+(v+c)) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨wf,len,bprev,rprev⟩ := ih (huu.trans hw)
    have z' : z<top := hz.trans_le (Nat.le_add_right ..)
    have x' : (run x base P.gs) z=0 := (run_lt _ _ _ hz).trans v0
    have in' : Bounded K.W top A := bmono bd (Nat.le_add_right ..)
    have val := mul_step K ct z' x' P.out A H H H (StageWidths.fits_pow hX hn u) hX
      (by rw [←Nat.mul_add]; exact huu.trans hw) hwA bprev in' rprev (lasting P.gs bd rx)
    let tail := gate K top z P.out A
    have lt : tail.length=K.cost := gate_length ..
    have wf' := gate_wf K ct top z P.out A z' bprev in'
    have out := out_bound K top H H
    have eq : base + (P.gs++tail).length = top+K.cost := by rw [List.length_append,lt]; dsimp [top]; omega
    change WF base (P.gs++tail) ∧ (P.gs++tail).length = (u+1)*K.cost ∧
      Bounded K.W (base+(P.gs++tail).length) (portOf K top H H) ∧ _
    refine ⟨WF_append wf wf',?_,eq ▸ out,?_⟩
    · rw [List.length_append,lt]; change P.gs.length=u*K.cost at len; rw [len,Nat.succ_mul]
    · change Reads K.W (run x base (P.gs++tail)) (portOf K top H H) _
      rw [run_append, Nat.succ_mul, pow_succ]
      exact val

def plan {d : ℕ} (K : Kernel) (base z o : ℕ) (H : d+d ≤ K.k^K.h) (A : Port (d+d) (d+d))
    (u : ℕ) : Plan d :=
  let g := gate K base z (fun i j t => A j i t) A
  let P := powers K (base+g.length) z o H (portOf K base H H) u
  ⟨g++P.gs,P.out⟩

/-- Screen at exponent u; uses one Gram product and u ordinary power updates. -/
theorem gram_spec {d e v c base z o : ℕ} (K : Kernel) (ct : Certified K)
    (H : d+d≤K.k^K.h) (A : Port (d+d) (d+d)) (D : QArr d d)
    (x : Mem) (hz : z<base) (ho : o<base) (v0 : x z=0) (v1 : x o=1)
    (bd : Bounded K.W base A) (rx : Reads K.W x A (block (encode e D.get)))
    (hn : d≤2^c) (hD : StageWidths.Fits e v D.get) (u : ℕ)
    (hw : (u+1)*((e+e)+((v+v+c)+c)) ≤ K.w) :
    let P := plan K base z o H A u
    WF base P.gs ∧ P.gs.length = (u+1)*K.cost ∧ Bounded K.W (base+P.gs.length) P.out ∧
      Reads K.W (run x base P.gs) P.out (block (encode (u*(e+e)) ((TraceQC.gram D).get^u))) := by
  let Ad : Port (d+d) (d+d) := fun i j t => A j i t
  let g := gate K base z Ad A
  let top := base+g.length
  have bound : Bounded K.W base Ad := fun i j t ht => bd j i t ht
  have wf := gate_wf K ct base z Ad A hz bound bd
  have len : g.length=K.cost := gate_length ..
  have hx : StageWidths.Fits e v D.getᴴ := fun i j => (hD j i).star
  have hv : Reads K.W x Ad (block (encode e D.getᴴ)) := by
    rw [encoded_adj hD]
    exact fun i j t ht => rx j i t ht
  have hsize : (e+e)+((v+v+c)+c) ≤ K.w :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos u)).trans hw
  have hval := mul_step K ct hz v0 Ad A H H H hx hD (by omega) (by omega) bound bd hv rx
  have gramVal : Reads K.W (run x base g) (portOf K base H H) (block (encode (e+e) (TraceQC.gram D).get)) := by
    simpa only [TraceQC.gram,QArr.get_ofMat] using hval
  have bb : Bounded K.W top (portOf K base H H) := by dsimp only [top]; rw [len]; exact out_bound K base H H
  let P := powers K top z o H (portOf K base H H) u
  obtain ⟨wfP,lenP,bP,vP⟩ := power_spec K ct H (portOf K base H H) (run x base g)
    (hz.trans_le (Nat.le_add_right ..)) (ho.trans_le (Nat.le_add_right ..))
    ((run_lt _ _ _ hz).trans v0) ((run_lt _ _ _ ho).trans v1) bb gramVal hn
    (StageWidths.fits_gram hD hn) u ((Nat.mul_le_mul_right _ (Nat.le_succ u)).trans hw) (by omega)
  change WF base (g++P.gs) ∧ (g++P.gs).length = _ ∧ Bounded K.W (base+(g++P.gs).length) P.out ∧ _
  refine ⟨WF_append wf wfP,?_,?_,?_⟩
  · rw [List.length_append,len,show P.gs.length=u*K.cost from lenP,Nat.succ_mul,Nat.add_comm]
  · rw [List.length_append,←Nat.add_assoc]
    exact bP
  · change Reads K.W (run x base (g++P.gs)) _ _
    rw [run_append]
    exact vP

end LinearQuerySynthesis.RandomSubcubic.ComplexGram
