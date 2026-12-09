import LinearQuerySynthesis.RandomSubcubic.AddressKernel
import LinearQuerySynthesis.RandomSubcubic.WiredProduct

/-! Physical input port: raw query bits, not an externally supplied packed
integer. The mask precedes the address; the zero padding is a generated
constant. The decoded fields can be connected to any later block. -/
namespace LinearQuerySynthesis.RandomSubcubic.RawFields
open SLC AddressKernel WiredProduct

def value {K A : ℕ} (a : Fin (K+A) → ZMod 2) : ℕ :=
  bitsNat (fun i : Fin A => a (Fin.natAdd K i))

def memory {K A : ℕ} (a : Fin (K+A) → ZMod 2) (j : ℕ) : ZMod 2 :=
  if hj : j<K+A then a ⟨j,hj⟩ else 0

def pins (K A W : ℕ) : List ℕ :=
  List.ofFn fun j : Fin W => if j.val < A then K+j.val else K+A

def front (K A d span R tags : ℕ) : List Gt :=
  Gt.const 0 :: link (K+A+1) (pins K A (SignedDivision.width d)) (gates d span R tags)

def out (K A d span R tags t : ℕ) : List ℕ :=
  (output d span R tags t).map
    (port (K+A+1) (SignedDivision.width d+(gates d span R tags).length))

private theorem pins_lt (K A W : ℕ) : Below (K+A+1) (pins K A W) := by
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  split <;> omega

private theorem packed {K A W : ℕ} (a : Fin (K+A) → ZMod 2) (hA : A≤W) :
    input (Function.update (memory a) (K+A) 0) (pins K A W) =
    inBits W 1 (fun _ => (value a:ℤ)) := by
  have hv := bitsNat_lt (fun i : Fin A => a (Fin.natAdd K i))
  change value a < 2^A at hv
  have hw := hv.trans_le (Nat.pow_le_pow_right (by decide) hA)
  funext j
  by_cases hj : j<W
  · have hj' : j<(pins K A W).length := by simpa [pins] using hj
    have pin : (pins K A W)[j] = (if j<A then K+j else K+A) := List.getElem_ofFn hj'
    rw [input,dite_eq_left hj',pin]
    simp only [inBits,Nat.one_mul,
      ite_eq_left hj,Nat.mod_eq_of_lt hj]
    have hh : (value a:ℤ) % 2^W = value a :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hw)
    rw [hh,Int.toNat_natCast]
    change Function.update (memory a) (K+A) 0 (if j<A then K+j else K+A) = ((value a / 2^j % 2 : ℕ) : ZMod 2)
    by_cases h : j<A
    · simp only [ite_eq_left h,Function.update_of_ne (by omega : K+j ≠ K+A)]
      have idx := congrFun (natBits_bitsNat (fun i : Fin A => a (Fin.natAdd K i))) ⟨j,h⟩
      change natBits A (value a) ⟨j,h⟩ = _ at idx
      have he := natBits_apply A (value a) ⟨j,h⟩
      rw [idx,Nat.mod_eq_of_lt hv] at he
      apply ZMod.val_injective
      rw [memory,dite_eq_left (show K+j < K+A by omega),ZMod.val_natCast,Nat.mod_mod]
      exact he
    · simp only [ite_eq_right h,Function.update_self]
      have hx : value a < 2^j := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hx]
      simp
  · simp [input,pins,inBits,hj]

theorem decode {K A d span R tags : ℕ} (hd : 0<d) (hA : A≤d)
    (hs : 0<span) (hr : 0<R) (ht : 0<tags)
    (hsb : span≤2^d) (hrb : R≤2^d) (htb : tags≤2^d) (a : Fin (K+A) → ZMod 2) :
    let W := SignedDivision.width d
    let gs := front K A d span R tags
    let w := run (memory a) (K+A) gs
    WF (K+A) gs ∧ gs.length ≤ 4+W+132*W^2 ∧
    Holds w (out K A d span R tags 1) W (value a/span : ℕ) ∧
    Holds w (out K A d span R tags 3) W (value a%R : ℕ) ∧
    Holds w (out K A d span R tags 4) W (if value a/span < tags then 1 else 0) := by
  let W := SignedDivision.width d
  let xs := pins K A W
  let body := gates d span R tags
  have hl : xs.length=W := List.length_ofFn
  have ha : value a ≤ 2^d := (bitsNat_lt _).le.trans (Nat.pow_le_pow_right (by decide) hA)
  obtain ⟨hw,hn,h1,h3,h4⟩ := spec hd hs hr ht hsb hrb htb ha
  have hW : A≤W := by dsimp [W,SignedDivision.width]; omega
  have hw' : WF xs.length body := hl ▸ hw
  have get (t : ℕ) (z : ℤ) (hz : Holds (run (inBits W 1 (fun _ => (value a:ℤ))) W body)
      (output d span R tags t) W z) :
      Holds (run (memory a) (K+A) (front K A d span R tags)) (out K A d span R tags t) W z := by
    refine ⟨by simpa [out] using hz.1,?_⟩
    rw [front,run_cons]
    change (numW (run (Function.update (memory a) (K+A) 0) (K+A+1) (link _ xs body))
      ((output d span R tags t).map (port (K+A+1) (W+body.length))) : ℤ) = _
    rw [←hl,port_word _ _ _ _ (pins_lt K A W) hw',hl, packed a hW]
    exact hz.2
  have wf : WF (K+A) ([Gt.const 0] ++ link (K+A+1) xs body) :=
    WF_append (fun j h => by
        obtain rfl : j=0 := by simpa using h
        exact True.intro)
      (link_wf _ _ _ (pins_lt K A W) hw')
  refine ⟨wf,?_,get _ _ h1,get _ _ h3,get _ _ h4⟩
  change (link _ xs body).length + 1 ≤ 4+W+132*W^2
  rw [WiredProduct.length,hl]
  change body.length ≤ 2+132*W^2 at hn
  omega

end LinearQuerySynthesis.RandomSubcubic.RawFields
