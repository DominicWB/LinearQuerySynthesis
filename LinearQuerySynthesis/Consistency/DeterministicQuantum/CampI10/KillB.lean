import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

/-! # Standalone check, (proved): the bit gadgets and one field-product lemma -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC

/-- On bits, `andB` is the product. -/
theorem andB_eval {x y : WExp} {G : ℕ → ℤ} (hx : x.eval G = 0 ∨ x.eval G = 1)
    (hy : y.eval G = 0 ∨ y.eval G = 1) : (andB x y).eval G = x.eval G * y.eval G := by
  simp only [andB, WExp.eval, pow_one]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> norm_num

/-- `andB` of bits is a bit. -/
theorem andB_bit {x y : WExp} {G : ℕ → ℤ} (hx : x.eval G = 0 ∨ x.eval G = 1)
    (hy : y.eval G = 0 ∨ y.eval G = 1) : (andB x y).eval G = 0 ∨ (andB x y).eval G = 1 := by
  rw [andB_eval hx hy]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> norm_num

/-- `parB x` is `bitE x 0` for every value of `x`. -/
theorem parB_eval (x : WExp) (G : ℕ → ℤ) : (parB x).eval G = (bitE x 0).eval G := by
  rw [bitE_val]
  simp only [parB, WExp.eval, pow_one, pow_zero, Int.ediv_one]
  omega

/-- On bits, `selB` is `selX`. -/
theorem selB_eval {f a b : WExp} {G : ℕ → ℤ} (hf : f.eval G = 0 ∨ f.eval G = 1)
    (ha : a.eval G = 0 ∨ a.eval G = 1) (hb : b.eval G = 0 ∨ b.eval G = 1) :
    (selB f a b).eval G = (DPar.selX f a b).eval G := by
  have hf' : (sub (cst 1) f).eval G = 0 ∨ (sub (cst 1) f).eval G = 1 := by
    simp only [WExp.eval]; rcases hf with h | h <;> rw [h] <;> norm_num
  simp only [selB, WExp.eval]
  rw [andB_eval hf ha, andB_eval hf' hb]
  simp only [DPar.selX, WExp.eval]


namespace DPar

variable (D : DPar)

/-- The term `[e_u e_v]_h b_u c_v` of a field product at bit level. -/
theorem term_eval {r : ℤ} {pa pb : ℕ} {G : ℕ → ℤ} (hr : r = 0 ∨ r = 1) (ha : G pa = 0 ∨ G pa = 1)
    (hb : G pb = 0 ∨ G pb = 1) :
    (andB (andB (cst r) (var pa)) (var pb)).eval G = r * G pa * G pb := by
  have h1 : (andB (cst r) (var pa)).eval G = r * G pa :=
    andB_eval (x := cst r) (y := var pa) (by simpa [WExp.eval] using hr) (by simpa [WExp.eval] using ha)
  have h1b : (andB (cst r) (var pa)).eval G = 0 ∨ (andB (cst r) (var pa)).eval G = 1 :=
    andB_bit (x := cst r) (y := var pa) (by simpa [WExp.eval] using hr) (by simpa [WExp.eval] using ha)
  rw [andB_eval h1b (by simpa [WExp.eval] using hb), h1]
  simp only [WExp.eval]

/-- **The bit-level word of `a + b c` has the value of `addMulE`** when the table and the operands are
bits. -/
theorem addMulEB_eval {pa : ℕ} {pb pc : ℕ → ℕ} {h : ℕ} {G : ℕ → ℤ}
    (hrt : ∀ u v, D.rt u v h = 0 ∨ D.rt u v h = 1) (hb : ∀ u < D.m, G (pb u) = 0 ∨ G (pb u) = 1)
    (hc : ∀ v < D.m, G (pc v) = 0 ∨ G (pc v) = 1) :
    (D.addMulEB pa pb pc h).eval G = (D.addMulE pa pb pc h).eval G := by
  unfold addMulEB addMulE
  rw [parB_eval, bitE_val, bitE_val]
  congr 2
  simp only [WExp.eval, sumF_eval]
  congr 1
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  rw [term_eval (hrt u v) (hb u (Finset.mem_range.1 hu)) (hc v (Finset.mem_range.1 hv))]

/-- **The bit-level word of `a b` has the value of `mulE`** when the table and the operands are bits. -/
theorem mulEB_eval {pa pb : ℕ → ℕ} {h : ℕ} {G : ℕ → ℤ}
    (hrt : ∀ u v, D.rt u v h = 0 ∨ D.rt u v h = 1) (ha : ∀ u < D.m, G (pa u) = 0 ∨ G (pa u) = 1)
    (hb : ∀ v < D.m, G (pb v) = 0 ∨ G (pb v) = 1) :
    (D.mulEB pa pb h).eval G = (D.mulE pa pb h).eval G := by
  unfold mulEB mulE
  rw [parB_eval, bitE_val, bitE_val]
  congr 2
  simp only [sumF_eval]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  rw [term_eval (hrt u v) (ha u (Finset.mem_range.1 hu)) (hb v (Finset.mem_range.1 hv))]
  simp only [WExp.eval]

variable {D} {n : ℕ}


variable (D)


end DPar

end DecC

end Refined

end LinearQuerySynthesis
