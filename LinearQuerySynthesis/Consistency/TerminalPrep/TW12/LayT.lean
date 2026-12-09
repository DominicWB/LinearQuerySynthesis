import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Lay
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
* `νT_inl`, `νT_inr`: TrmIface's `νT` is `num` on the terminal wires `TWrX`, then the pool `TPoolX`.
* **`νTP_lay`**: the terminal preparation's numbering `νTP n p` has layout `(2 K₁ + 2, |TWrX|)` (its
  scratch sits after the index `K₁`, the tag `MixW K₁ 0` and the attenuation flag; its pool `PrepA` is the
  first part of `TPoolX`).
* **`mixT_runs`**: the mixed exchange table is three runs: the tag `[K₁, 2 K₁]`, the label word
  `[2 K₁ + 2, 3 K₁ + 1]`, the exchange's ancillas after `PrepA` in the pool.
* `νTP_injective`, `νTM_injective`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW12

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW PrepG TwinRC TwinLX LX CopyW TW11

section T

variable (n p : ℕ)

theorem νT_inl (y : TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) :
    νT n p (Sum.inl y) = num y := by
  exact num_inl (A := WRE n p 0) (B := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) y

theorem νT_inr (a : TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) :
    νT n p (Sum.inr a) = Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) +
      num a := by
  show num (Sum.inr (Sum.inl (Sum.inl a)) : WL n p 0) = _
  rw [num_inr, num_inl, num_inl]
  rfl


theorem ιTX_apply {K₁ q Kh r β : ℕ} {PT : Type*}
    (x : XW (MixW K₁ 0) (ppW K₁ q Kh r β) PT r) : ιTX K₁ q Kh r β PT x = ιTXF K₁ q Kh r β PT x := rfl

theorem tpPrX_apply {K₁ q Kh r β : ℕ} (a : PrepA K₁ q Kh r β) : tpPrX K₁ q Kh r β a = Sum.inl a := rfl

theorem tpMxX_apply {K₁ q Kh r β : ℕ} (a : LX.LPMixA (ppW K₁ q Kh r β) K₁ 0 (tLX K₁)) :
    tpMxX K₁ q Kh r β a = Sum.inr (Sum.inl a) := rfl

/-- Unfold the terminal numbering on a constructor, then count. -/
macro "trm_tac" : tactic => `(tactic| (
  (try simp only [νTP, νTM, Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
    id_eq, ιTX_apply, ιTXF,
    tpPrX_apply, tpMxX_apply, νT_inl, νT_inr]) <;>
  (try simp only [num_inl, num_inr, num_fin, Enum.card_sum, Enum.card_fin, Fin.val_zero, Fin.val_mk]) <;>
  (try simp only [PPar.KW, ppW, CoefW.KW, CoefR.KC] at *) <;>
  (try split_ifs) <;> omega))

/-- **The terminal preparation's numbering has layout `(2 K₁ + 2, |TWrX|)`.** -/
theorem νTP_lay : Lay (νTP n p) (2 * Prm.K₁ n p + 2)
    (Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) where
  lab j := by trm_tac
  rcw j := by trm_tac
  pad j := by trm_tac
  off j := by trm_tac
  flg u := by have := u.isLt; trm_tac
  pool a := by trm_tac
  br u := by have := u.isLt; trm_tac
  int j := by trm_tac
  fail u := by have := u.isLt; trm_tac

/-- **The mixed exchange table, as runs.** -/
theorem mixT_runs :
    (Enum.labels (TwinLX.LocW
      (LX.lpMixWd (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0)
      (pMixN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0) 1
      (LX.lpMixG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0
        (tLX (Prm.K₁ n p))))).map (νTM n p) =
      runsN [(Prm.K₁ n p, Prm.K₁ n p + 1), (2 * Prm.K₁ n p + 2, Prm.K₁ n p),
        (Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) +
          Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)),
          Enum.card (LX.LPMixA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
            (Prm.K₁ n p) 0 (tLX (Prm.K₁ n p))))] := by
  rw [labels_sum, List.map_append, List.map_map, List.map_map, labels_fin, runsN_two_one]
  have hN : (([(Prm.K₁ n p, Prm.K₁ n p + 1), (2 * Prm.K₁ n p + 2, Prm.K₁ n p)] : List (ℕ × ℕ)).map
      Prod.snd).sum = 1 * pMixN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p) 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pMixN]
    omega
  refine congrArg₂ (· ++ ·) ?_ (tab_num_of _ _ fun a => ?_)
  · refine finRange_eq_runs _ _ hN fun j => ?_
    have hj := j.isLt
    simp only [pMixN, ppW] at hj
    simp only [runsN_getD_cons, runsN_getD_nil, Function.comp_apply, νTM, Sum.elim_inl, LX.lpMixIn,
      Function.Embedding.coeFn_mk, pMixIn, pMixInF]
    split_ifs <;> trm_tac
  · simp only [Function.comp_apply]
    trm_tac

/-- `νTP` is injective. -/
theorem νTP_injective : Function.Injective (νTP n p) :=
  (νT_injective n p).comp ((ιTX _ _ _ _ _ _).injective.comp
    (xwE (tpPrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (A := PW (MixW (Prm.K₁ n p) 0) (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
      (B := WSW (rCh n p))).injective)


end T

end TW12

end GenA2

end RS

end Refined

end LinearQuerySynthesis
