import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.K
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.Assemble

set_option autoImplicit false

/-! # `F1bV` with F1a discharged -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

namespace TwoW

/--  the copy of the natural-number template size matches the base definition. -/
theorem neSz_eqD : ∀ t : NE, F1bW1l.neSz t = F1aD.neSz t
  | .lit _ => rfl
  | .prm _ => rfl
  | .lv _ => rfl
  | .tab _ i => by simp only [F1bW1l.neSz, F1aD.neSz, neSz_eqD i]
  | .add x y => by simp only [F1bW1l.neSz, F1aD.neSz, neSz_eqD x, neSz_eqD y]
  | .sub x y => by simp only [F1bW1l.neSz, F1aD.neSz, neSz_eqD x, neSz_eqD y]
  | .mul x y => by simp only [F1bW1l.neSz, F1aD.neSz, neSz_eqD x, neSz_eqD y]
  | .div x y => by simp only [F1bW1l.neSz, F1aD.neSz, neSz_eqD x, neSz_eqD y]
  | .mod x y => by simp only [F1bW1l.neSz, F1aD.neSz, neSz_eqD x, neSz_eqD y]
  | .min x y => by simp only [F1bW1l.neSz, F1aD.neSz, neSz_eqD x, neSz_eqD y]
  | .ite _ x y a b => by
    simp only [F1bW1l.neSz, F1aD.neSz, neSz_eqD x, neSz_eqD y, neSz_eqD a, neSz_eqD b]

/--  the copy of the integer template size matches the base definition. -/
theorem zeSz_eqD : ∀ t : ZE, F1bW1l.zeSz t = F1aD.zeSz t
  | .ofN a => by simp only [F1bW1l.zeSz, F1aD.zeSz, neSz_eqD a]
  | .prm _ => rfl
  | .tab _ i => by simp only [F1bW1l.zeSz, F1aD.zeSz, neSz_eqD i]
  | .add x y => by simp only [F1bW1l.zeSz, F1aD.zeSz, zeSz_eqD x, zeSz_eqD y]
  | .sub x y => by simp only [F1bW1l.zeSz, F1aD.zeSz, zeSz_eqD x, zeSz_eqD y]
  | .mul x y => by simp only [F1bW1l.zeSz, F1aD.zeSz, zeSz_eqD x, zeSz_eqD y]
  | .ite _ x y a b => by
    simp only [F1bW1l.zeSz, F1aD.zeSz, neSz_eqD x, neSz_eqD y, zeSz_eqD a, zeSz_eqD b]

/--  **`F1aNE`** with the program and `K = 12` (`F1a_NE_szK_at`). -/
theorem f1aNE_D : F1aNE (fun g T L t c b _ => F1aD.TmplM.neP g T L c t b) 12 := by
  intro g T L t c b a h1 h2 _ Z E ctx h4 h5 h6
  rw [neSz_eqD t]
  exact F1aD.F1a_NE_szK_at g T L t c b a h1 h2 Z E ctx h4 h5 h6

/--  **`F1aZE`** with the program and `K = 12` (`F1a_ZE_szK_at`). -/
theorem f1aZE_D : F1aZE (fun g T L t c b _ => F1aD.TmplM.zeP g T L c t b) 12 := by
  intro g T L t c b a h1 h2 _ Z E ctx h4 h5 h6
  rw [zeSz_eqD t]
  exact F1aD.F1a_ZE_szK_at g T L t c b a h1 h2 Z E ctx h4 h5 h6

/--  **`F1bV` from `B2V` alone**. -/
theorem f1bV_of_B2V {PB : XK → ℕ → ℕ → Prog} {KB : ℕ} (hB : D12.B2V PB KB) : D12.F1bV :=
  f1bV_of f1aNE_D f1aZE_D hB


end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

