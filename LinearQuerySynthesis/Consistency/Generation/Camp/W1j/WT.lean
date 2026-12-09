import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.TermX

set_option autoImplicit false

/-!
`WTermT.envWT n p r` has no natural tables (`tn = 0 = tnB`, so `TabOK` holds), but its integer tables are
`AsmT.termTabs`, whose default branch returns the power table at **every** index `t ≥ 5`: the clause "tables from
`T` on are zero" of `EnvOK` fails for every `T`. `envWTb` keeps tables `0, …, 5` and is zero from `6` on:

* **`tOK_envWTb`**: `envWTb n p r` satisfies `TOK`, so `progTX.eval (envWTb n p r) [] = WireT.progT n p r`
 (**`progTX_eval_envWTb`**);
* **`envWTb_tabOK`**, **`envWTb_zero`**: `TabOK` and zero tables from `6` on.

Not proved here: `EnvB (envWTb n p r) (2^{c(n+p+1)})` (bounds of the 70 numbers, of `wrR`, `wiR` and of the
root tables `rreL`, `rimL` at linear exponents).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WTermT

open Exec SLC SLC.WExp Gen RT XC Bin

/-- The tables `0, …, 4` decide `TermT.Tabs`. -/
theorem tabs_congr {T : TmC.TPar} {tabs tabs' : ℕ → ℕ → ℤ} (h : ∀ t < 5, ∀ i, tabs' t i = tabs t i)
    (hT : TermT.Tabs T tabs) : TermT.Tabs T tabs' where
  ang pr p1 p2 o jz dd2 mb :=
    ⟨fun s hs => (h 1 (by norm_num) s).trans ((hT.ang pr p1 p2 o jz dd2 mb).re s hs),
      fun s hs => (h 2 (by norm_num) s).trans ((hT.ang pr p1 p2 o jz dd2 mb).im s hs),
      fun i hi => (h 0 (by norm_num) i).trans ((hT.ang pr p1 p2 o jz dd2 mb).pw i hi)⟩
  gate pr p1 p2 o jz dd2 mb :=
    ⟨fun i hi => (h 0 (by norm_num) i).trans ((hT.gate pr p1 p2 o jz dd2 mb).pw i hi),
      ⟨fun s hs => (h 3 (by norm_num) s).trans ((hT.gate pr p1 p2 o jz dd2 mb).ang.re s hs),
        fun s hs => (h 4 (by norm_num) s).trans ((hT.gate pr p1 p2 o jz dd2 mb).ang.im s hs),
        fun i hi => (h 0 (by norm_num) i).trans ((hT.gate pr p1 p2 o jz dd2 mb).ang.pw i hi)⟩⟩

section EnvWTb

variable (n p r : ℕ)

/-- **The terminal environment cut to its six integer tables.** -/
def envWTb : Env :=
  { en := (envWT n p r).en, ez := (envWT n p r).ez,
    tz := fun t i => if t < 6 then (envWT n p r).tz t i else 0 }

theorem tOK_envWTb : TOK n p r (envWTb n p r) :=
  { hT := (tOK_envWT n p r).hT, hw := (tOK_envWT n p r).hw, hKM := (tOK_envWT n p r).hKM,
    hnT := (tOK_envWT n p r).hnT, hDL := (tOK_envWT n p r).hDL, hr := (tOK_envWT n p r).hr,
    hb := (tOK_envWT n p r).hb, hnTm := (tOK_envWT n p r).hnTm, hKR := (tOK_envWT n p r).hKR,
    hnB := (tOK_envWT n p r).hnB, hwr := (tOK_envWT n p r).hwr, hwi := (tOK_envWT n p r).hwi
    htabs := tabs_congr (fun t ht i => by simp only [envWTb]; split <;> first | rfl | omega)
      (tOK_envWT n p r).htabs
    hpw := fun i hi => by
      simp only [envWTb, show (5 : ℕ) < 6 by norm_num, ↓reduceIte]; exact (tOK_envWT n p r).hpw i hi }

/-- **The template of the terminal stage in the cut environment.** -/
theorem progTX_eval_envWTb : progTX.eval (envWTb n p r) [] = WireT.progT n p r :=
  progTX_eval (tOK_envWTb n p r)

theorem envWTb_tabOK : (envWTb n p r).TabOK := fun _ _ => le_rfl

theorem envWTb_zero : ∀ t, 6 ≤ t → ∀ i, (envWTb n p r).tz t i = 0 ∧ (envWTb n p r).tn t i = 0 :=
  fun t ht _ => ⟨by simp only [envWTb]; split <;> first | rfl | omega, rfl⟩

/-- The uncut environment violates the zero clause at every `t ≥ 5` (the power table repeats). -/
theorem envWT_tz_ge (t : ℕ) (ht : 5 ≤ t) : (envWT n p r).tz t 0 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 5 := ⟨t - 5, by omega⟩
  show (AsmT.powL (bdT n p r + 1)).getD 0 0 = 1
  rw [AsmT.powL_get (by omega)]; norm_num

end EnvWTb

end WTermT

end Refined

end LinearQuerySynthesis

