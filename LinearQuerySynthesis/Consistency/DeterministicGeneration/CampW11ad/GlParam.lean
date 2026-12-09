import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ad.ParamD
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Code

set_option autoImplicit false

/-!
# Template sizes bound the counted evaluation

The package's operation count of a number or integer template is below the size (`NE.ob_lt_szNE`,
`ZE.ob_lt_szZE`), and the size `neSz`/`zeSz` (the F1a programs' measure) is at most the base size (`neSz_le_szNE`,
`zeSz_le_szZE`). So an F1a call costs at most `25 · size · cB Z` (counted evaluation folded,
`CampW11ad.ParamD`), yielding the `cN`/`cT` parameter-call bounds used by the GL interpreter (`CampW11w.GLRun`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace F1aD

open Exec Gen IBC.F1bW1i

/-! ## Sizes -/

theorem neSz_le_szNE : ∀ t : NE, neSz t ≤ szNE t
  | .lit _ => by simp [neSz, szNE]
  | .prm _ => by simp [neSz, szNE]
  | .lv _ => by simp [neSz, szNE]
  | .tab _ i => by have := neSz_le_szNE i; simp only [neSz, szNE]; omega
  | .add x y => by have := neSz_le_szNE x; have := neSz_le_szNE y; simp only [neSz, szNE]; omega
  | .sub x y => by have := neSz_le_szNE x; have := neSz_le_szNE y; simp only [neSz, szNE]; omega
  | .mul x y => by have := neSz_le_szNE x; have := neSz_le_szNE y; simp only [neSz, szNE]; omega
  | .div x y => by have := neSz_le_szNE x; have := neSz_le_szNE y; simp only [neSz, szNE]; omega
  | .mod x y => by have := neSz_le_szNE x; have := neSz_le_szNE y; simp only [neSz, szNE]; omega
  | .min x y => by have := neSz_le_szNE x; have := neSz_le_szNE y; simp only [neSz, szNE]; omega
  | .ite _ x y a b => by
    have := neSz_le_szNE x; have := neSz_le_szNE y; have := neSz_le_szNE a; have := neSz_le_szNE b
    simp only [neSz, szNE]; omega

theorem zeSz_le_szZE : ∀ t : ZE, zeSz t ≤ szZE t
  | .ofN a => by have := neSz_le_szNE a; simp only [zeSz, szZE]; omega
  | .prm _ => by simp [zeSz, szZE]
  | .tab _ i => by have := neSz_le_szNE i; simp only [zeSz, szZE]; omega
  | .add x y => by have := zeSz_le_szZE x; have := zeSz_le_szZE y; simp only [zeSz, szZE]; omega
  | .sub x y => by have := zeSz_le_szZE x; have := zeSz_le_szZE y; simp only [zeSz, szZE]; omega
  | .mul x y => by have := zeSz_le_szZE x; have := zeSz_le_szZE y; simp only [zeSz, szZE]; omega
  | .ite _ x y a b => by
    have := neSz_le_szNE x; have := neSz_le_szNE y; have := zeSz_le_szZE a; have := zeSz_le_szZE b
    simp only [zeSz, szZE]; omega

/-- The package's operation count of a number template is below its size. -/
theorem NE.ob_lt_szNE : ∀ t : NE, t.ob < szNE t
  | .lit _ => by simp [NE.ob, szNE]
  | .prm _ => by simp [NE.ob, szNE]
  | .lv _ => by simp [NE.ob, szNE]
  | .tab _ i => by have := NE.ob_lt_szNE i; simp only [NE.ob, szNE]; omega
  | .add x y => by have := NE.ob_lt_szNE x; have := NE.ob_lt_szNE y; simp only [NE.ob, szNE]; omega
  | .sub x y => by have := NE.ob_lt_szNE x; have := NE.ob_lt_szNE y; simp only [NE.ob, szNE]; omega
  | .mul x y => by have := NE.ob_lt_szNE x; have := NE.ob_lt_szNE y; simp only [NE.ob, szNE]; omega
  | .div x y => by have := NE.ob_lt_szNE x; have := NE.ob_lt_szNE y; simp only [NE.ob, szNE]; omega
  | .mod x y => by have := NE.ob_lt_szNE x; have := NE.ob_lt_szNE y; simp only [NE.ob, szNE]; omega
  | .min x y => by have := NE.ob_lt_szNE x; have := NE.ob_lt_szNE y; simp only [NE.ob, szNE]; omega
  | .ite _ x y a b => by
    have := NE.ob_lt_szNE x; have := NE.ob_lt_szNE y; have := NE.ob_lt_szNE a; have := NE.ob_lt_szNE b
    simp only [NE.ob, szNE]; omega

/-- The package's operation count of an integer template is below its size. -/
theorem ZE.ob_lt_szZE : ∀ t : ZE, t.ob < szZE t
  | .ofN a => by have := NE.ob_lt_szNE a; simp only [ZE.ob, szZE]; omega
  | .prm _ => by simp [ZE.ob, szZE]
  | .tab _ i => by have := NE.ob_lt_szNE i; simp only [ZE.ob, szZE]; omega
  | .add x y => by have := ZE.ob_lt_szZE x; have := ZE.ob_lt_szZE y; simp only [ZE.ob, szZE]; omega
  | .sub x y => by have := ZE.ob_lt_szZE x; have := ZE.ob_lt_szZE y; simp only [ZE.ob, szZE]; omega
  | .mul x y => by have := ZE.ob_lt_szZE x; have := ZE.ob_lt_szZE y; simp only [ZE.ob, szZE]; omega
  | .ite _ x y a b => by
    have := NE.ob_lt_szNE x; have := NE.ob_lt_szNE y; have := ZE.ob_lt_szZE a; have := ZE.ob_lt_szZE b
    simp only [ZE.ob, szZE]; omega

end F1aD

end IBC

end LinearQuerySynthesis
