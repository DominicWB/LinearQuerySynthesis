import LinearQuerySynthesis.Exec.QC
import LinearQuerySynthesis.RandomSubcubic.Bilinear

/-!
# Exact rectangular dyadic multiplication for the Gaussian-dyadic array representation

All rectangular inputs are zero-padded to one square radix-power dimension.
Four integer products suffice for a Gaussian-dyadic product, and each factor
is rounded only when converting the input to its requested dyadic grid.
-/

open scoped BigOperators Matrix
namespace LinearQuerySynthesis.RandomSubcubic.DyadicM10b
open Exec Bilinear

/-- Radix tuples index the padded square in row-major order. -/
def radix (k : ℕ) : (h : ℕ) → Digits k h ≃ Fin (k^h)
  | 0 => Equiv.ofUnique Unit (Fin 1)
  | h+1 => ((Equiv.refl (Fin k)).prodCongr (radix k h)).trans
    (finProdFinEquiv.trans (finCongr (by rw [Nat.pow_succ, Nat.mul_comm])))

@[instance_reducible] private def digitsFin (k : ℕ) : (h : ℕ) → Fintype (Digits k h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h+1 => letI := digitsFin k h; inferInstanceAs (Fintype (Fin k × Digits k h))

private theorem list_sum {α : Type} (l : List α) (f : α → ℤ) : isum l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [isum, ih]

private theorem fin_sum (k : ℕ) (f : Fin k → ℤ) : fsum k f = ∑ i, f i := by
  rw [Fin.sum_univ_def]; exact list_sum _ _

private theorem digit_sum (k h : ℕ) (f : Digits k h → ℤ) :
    dsum k h f = @Finset.sum _ _ _ (@Finset.univ _ (digitsFin k h)) f := by
  induction h with
  | zero =>
    change f () = ∑ i : Unit, f i
    exact (Fintype.sum_subsingleton (ι := Unit) f ()).symm
  | succ h ih =>
    let _ := digitsFin k h
    change fsum k (fun i => dsum k h (fun u => f (i,u))) =
      ∑ p : Fin k × Digits k h, f p
    rw [fin_sum]
    calc
      _ = ∑ i : Fin k, ∑ u : Digits k h, f (i,u) :=
        Finset.sum_congr rfl fun i _ => ih (fun u => f (i,u))
      _ = _ := (Fintype.sum_prod_type (fun p : Fin k × Digits k h => f p)).symm

private theorem pad_sum {s m : ℕ} (hs : s ≤ m) (f : Fin s → ℤ) :
    (∑ x : Fin m, if h : x.val < s then f ⟨x.val,h⟩ else 0) = ∑ j, f j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Fin.sum_univ_add]
  simp

private def pad {a b : ℕ} (M : Fin a → Fin b → ℤ) {n : ℕ} (i j : Fin n) : ℤ :=
  if hi : i.val < a then if hj : j.val < b then M ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0

/-- Read a rectangular product from the padded integer recursion; the three
dimension hypotheses are explicit and no powers-of-radix restriction is
placed on the original dimensions. -/
def rectProduct {k r a b c : ℕ} (q : Scheme k r) (h : ℕ)
    (ha : a ≤ k^h) (hc : c ≤ k^h)
    (A : Fin a → Fin b → ℤ) (B : Fin b → Fin c → ℤ) (i : Fin a) (j : Fin c) : ℤ :=
  let e := radix k h
  fast q h (fun u v => pad A (e u) (e v)) (fun u v => pad B (e u) (e v))
    (e.symm (Fin.castLE ha i)) (e.symm (Fin.castLE hc j)) / q.factor^h

theorem rectProduct_eq {k r a b c : ℕ} (q : Scheme k r) (hq : BaseIdentity q)
    (h : ℕ) (ha : a ≤ k^h) (hb : b ≤ k^h) (hc : c ≤ k^h)
    (A : Fin a → Fin b → ℤ) (B : Fin b → Fin c → ℤ) (i : Fin a) (j : Fin c) :
    rectProduct q h ha hc A B i j = ∑ l, A i l * B l j := by
  unfold rectProduct
  dsimp only
  rw [unscale_eq_mul _ hq]
  unfold Bilinear.mul
  rw [digit_sum]
  let _ := digitsFin k h
  simp only [Equiv.apply_symm_apply]
  rw [(radix k h).sum_comp (fun x => pad A (Fin.castLE ha i) x * pad B x (Fin.castLE hc j))]
  calc
    _ = ∑ x : Fin (k^h), if ht : x.val < b then A i ⟨x.val,ht⟩ * B ⟨x.val,ht⟩ j else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases ht : x.val < b <;> simp [pad, ht, i.isLt, j.isLt]
    _ = _ := pad_sum hb (fun l => A i l * B l j)

private def reH : QC →+ ℚ where
  toFun := QC.re
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private def imH : QC →+ ℚ where
  toFun := QC.im
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- Signed dyadic input word (matching the floor convention of the Gaussian-dyadic array representation). -/
def word (p : ℕ) (x : ℚ) : ℤ := ⌊x * 2^p⌋

/-- Four rectangular integer products, then exact dyadic rescaling. -/
def arrayProduct {k r a b c : ℕ} (q : Scheme k r) (h : ℕ)
    (ha : a ≤ k^h) (hc : c ≤ k^h) (pa pb : ℕ) (A : QArr a b) (B : QArr b c) : QArr a c :=
  let ar := fun i j => word pa (A.get i j).re
  let ai := fun i j => word pa (A.get i j).im
  let br := fun i j => word pb (B.get i j).re
  let bi := fun i j => word pb (B.get i j).im
  let prod := rectProduct q h ha hc (b := b)
  let d := (2:ℚ)^pa * 2^pb
  QArr.ofMat (Matrix.of fun i j => ⟨((prod ar br i j - prod ai bi i j : ℤ) : ℚ) / d,
    ((prod ar bi i j + prod ai br i j : ℤ) : ℚ) / d⟩)

/-- Entry equality for the Gaussian-dyadic array representation API; the simpler
fixed-grid corollary below has the exact product of the input arrays. -/
theorem arrayProduct_get {k r a b c : ℕ} (q : Scheme k r) (hq : BaseIdentity q)
    (h : ℕ) (ha : a ≤ k^h) (hb : b ≤ k^h) (hc : c ≤ k^h)
    (pa pb : ℕ) (A : QArr a b) (B : QArr b c) :
    (arrayProduct q h ha hc pa pb A B).get = rndM pa A.get * rndM pb B.get := by
  unfold arrayProduct
  dsimp only
  rw [QArr.get_ofMat]
  funext i j
  simp only [rectProduct_eq q hq h ha hb hc, Matrix.of_apply, Matrix.mul_apply]
  apply QC.ext
  · change _ = reH (∑ l, rndC pa (A.get i l) * rndC pb (B.get l j))
    rw [map_sum]
    simp only [reH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, QC.mul_re, rndC, rndQ, word,
      Int.cast_sub, Int.cast_sum, Int.cast_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · change _ = imH (∑ l, rndC pa (A.get i l) * rndC pb (B.get l j))
    rw [map_sum]
    simp only [imH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, QC.mul_im, rndC, rndQ, word,
      Int.cast_add, Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem arrayProduct_get_exact {k r a b c : ℕ} (q : Scheme k r) (hq : BaseIdentity q)
    (h : ℕ) (ha : a ≤ k^h) (hb : b ≤ k^h) (hc : c ≤ k^h)
    (pa pb : ℕ) (A : QArr a b) (B : QArr b c)
    (hA : rndM pa A.get = A.get) (hB : rndM pb B.get = B.get) :
    (arrayProduct q h ha hc pa pb A B).get = A.get * B.get := by
  rw [arrayProduct_get q hq h ha hb hc, hA, hB]

end LinearQuerySynthesis.RandomSubcubic.DyadicM10b
