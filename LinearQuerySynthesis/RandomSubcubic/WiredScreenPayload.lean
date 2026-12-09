import LinearQuerySynthesis.RandomSubcubic.WiredScreenBank
import LinearQuerySynthesis.RandomSubcubic.ComplexWireChain

/-! Zero-gate assembly of the *full-precision* winning candidate payload in
the exact layout of the Boolean selector, including negative word entries. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenBank
open SLC Exec WiredChoice ComplexWireChain

abbrev Parts (d : ℕ) := Fin d → Fin d → Fin 2 → List ℕ

def coords (d W : ℕ) (t : Fin (matrixWidth d W)) : Fin d × Fin d × Fin 2 × Fin W :=
  let j := t.val/W
  have h : t.val<(2*d*d)*W := t.isLt
  have wp : 0<W := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h
  have dp : 0<d := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h
  have h1 : j < 2*d*d := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm W] using h)
  have h2 : j/2<d*d := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_assoc] using h1)
  (⟨j/2/d,Nat.div_lt_of_lt_mul h2⟩, ⟨j/2%d,Nat.mod_lt _ dp⟩,
    ⟨j%2,Nat.mod_lt _ (by decide)⟩,⟨t.val%W,Nat.mod_lt _ wp⟩)

def payload (d W : ℕ) (ptr : Parts d) : List ℕ :=
  List.ofFn fun t : Fin (matrixWidth d W) =>
    let (i,j,p,l) := coords d W t
    (ptr i j p).getD l 0

@[simp] theorem payload_length (d W : ℕ) (ptr : Parts d) :
    (payload d W ptr).length=matrixWidth d W := List.length_ofFn

theorem payload_spec {d W e base : ℕ} (A : QArr d d) (ptr : Parts d) (mem : Mem)
    (v : Fin d → Fin d → Fin 2 → ℤ)
    (hq : ∀ i j, A.get i j=⟨(v i j 0:ℚ)/2^e,(v i j 1:ℚ)/2^e⟩)
    (hp : ∀ i j p, Holds mem (ptr i j p) W (v i j p) ∧ Below base (ptr i j p)) :
    Below base (payload d W ptr) ∧ (payload d W ptr).map mem=matrixBits e W A := by
  have bit (t : Fin (matrixWidth d W)) :
      let P := coords d W t
      let i := P.1
      let j := P.2.1
      let p := P.2.2.1
      let l := P.2.2.2
      scaled e A (t.val/W)=v i j p := by
    dsimp only
    let P := coords d W t
    have hr := P.1.isLt
    have hc := P.2.1.isLt
    change t.val/W/2/d<d at hr
    change t.val/W/2%d<d at hc
    simp only [scaled,dite_eq_left hr,dite_eq_left hc]
    change ⌊(if t.val / W % 2=0 then (A.get P.1 P.2.1).re else (A.get P.1 P.2.1).im)*2^e⌋=_
    rw [hq]
    by_cases zero : t.val/W%2=0
    · have h : P.2.2.1=0 := Fin.ext zero
      simp [zero,h,P]
    · have eq : t.val/W%2=1 := by omega
      have h : P.2.2.1=1 := Fin.ext eq
      simp [zero,h,P]
  constructor
  · intro a ha
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp ha
    let P := coords d W t
    change (ptr P.1 P.2.1 P.2.2.1).getD P.2.2.2 0<base
    have H := hp P.1 P.2.1 P.2.2.1
    rw [List.getD_eq_getElem _ _ (by rw [H.1.1]; exact P.2.2.2.isLt)]
    exact H.2 _ (List.getElem_mem ..)
  · rw [payload,List.map_ofFn]
    unfold matrixBits
    congr 1
    funext t
    let P := coords d W t
    change mem ((ptr P.1 P.2.1 P.2.2.1).getD P.2.2.2 0) = _
    rw [word_digit (hp ..).1 _ P.2.2.2.isLt,inBits,ite_eq_left (show t.val<2*d*d*W from t.isLt), bit t]
    rfl

end LinearQuerySynthesis.RandomSubcubic.WiredScreenBank
