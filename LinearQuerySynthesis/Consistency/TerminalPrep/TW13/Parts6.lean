import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Parts4
set_option autoImplicit false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 1000000

/-! The two reflections (`ni_np`, `ru_np`) and the mixed exchange (`mix_np`, at `νTM`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW Refined.CoefG

noncomputable section

/-! ### The reflections -/

theorem ni_np : NPTwin fun n p => prtNi (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) :=
  np_congr (phs_np (fun n p => qq n p + (rr n p + 2) + 1 + 2) (fun n p => qq n p + (rr n p + 2) + 1)
    (fun _ _ => 1) (fun n p => gNι (qq n p) (rr n p)) XWn
    (fun n p => rιIn1 (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p))
    (fun n p q' => poolW (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (raT n p (.inl (.inl q'))))
    (fun n p g => poolW (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (raT n p (.inl (.inr g))))
    (fun n p => rTgt (K1 n p) (kh n p) (bb n p) (WTn n p) (raT n p))
    (fun n p => nzProg (qq n p + (rr n p + 2) + 1)) νTP
    (fun n p => ptScal (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (νTP n p)) 1
    (fun n p => by simp [ptScal]) (fun n p => by simp [ptScal]) (np_congr niPar_np fun n p => rfl)
    ptScalT_twin ptNiDT_twin ptNiPT_twin ptNiWT_twin nzT_np
    (fun n p => ⟨nzProg_ok _, by omega, Nat.lt_add_one 1, νTP_inj n p⟩)
    (2 ^ 20) 1 fun n p => by
      obtain ⟨-, h2, -, h4, -, -⟩ := scal_lin n p; simp only [pow_one, gNι]; nlinarith) fun n p => by
    rw [prtNi, nRιC]

theorem ru_np : NPTwin fun n p => prtRu (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) :=
  np_congr (phs_np (fun n p => rr n p + 2 + 1 + 2) (fun n p => rr n p + 2 + 1)
    (fun _ _ => 1) (fun n p => gNυ (rr n p)) XWn
    (fun n p => rυIn1 (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p))
    (fun n p q' => poolW (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p)
      (raT n p (.inr (.inl (.inl q')))))
    (fun n p g => poolW (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p)
      (raT n p (.inr (.inl (.inr g)))))
    (fun n p => rTgt (K1 n p) (kh n p) (bb n p) (WTn n p) (raT n p))
    (fun n p => eqProg (rr n p + 2 + 1) (2 ^ (rr n p + 2))) νTP
    (fun n p => ptScal (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (νTP n p)) 1
    (fun n p => by simp [ptScal]) (fun n p => by simp [ptScal]) (np_congr ruPar_np fun n p => rfl)
    ptScalT_twin ptRuDT_twin ptRuPT_twin ptRuWT_twin eqT_np
    (fun n p => ⟨eqProg_ok _ _, by omega, Nat.lt_add_one 1, νTP_inj n p⟩)
    (2 ^ 20) 1 fun n p => by
      obtain ⟨-, -, -, h4, -, -⟩ := scal_lin n p; simp only [pow_one, gNυ]; nlinarith) fun n p => by
    rw [prtRu, rυC]

/-! ### The mixed exchange -/

theorem dflt_idx (Wd K nn G : ℕ) (h : 0 < G) :
    ((Enum.equiv (.inr (.inr (.inr ⟨0, h⟩)) : LocW Wd K nn G) : Fin (Enum.card (LocW Wd K nn G))) : ℕ) =
      2 * (nn * K) + nn * (Wd - K) := by
  simp [Enum.equiv, Enum.card]
  ring

theorem lmixProg_length (K ℓ D : ℕ) : (lmixProg K 0 K ℓ 1 D).length = 19 + 13 * ℓ := by
  simp [lmixProg, lmixHead_length, mulSteps_length, lmixMid_length, divSteps_length]
  ring

theorem mix_np : NPTwin fun n p => mixPart (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.d₀ n) (νT n p) := by
  refine np_congr (perm_np
    (fun n p => lpMixWd (ppW (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p)) (K1 n p) 0)
    (fun n p => pMixN (ppW (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p)) (K1 n p) 0) (fun _ _ => 1)
    (fun n p => lpMixG (ppW (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p)) (K1 n p) 0 (tLX (K1 n p)))
    (fun n p => .inr (.inr (.inr ⟨0, lpMixG_pos _ _ _ _⟩)))
    (fun n p => lmixProg (K1 n p) 0 (K1 n p) (tLX (K1 n p)) 1 (Prm.d₀ n * 1 * 2))
    (fun n p => lmixProg (K1 n p) 0 (K1 n p) (tLX (K1 n p)) 1 (Prm.d₀ n * 1 * 2))
    (fun n p => lmixO (K1 n p) 0 (K1 n p) (tLX (K1 n p))) νTM
    (np_congr mixPar_np fun n p => by
      rw [dflt_idx]
      simp only [K1, lpMixWd, pMixN, lpMixG, List.cons.injEq, and_true, true_and]
      omega)
    mixT_twin lmix_np lmix_np lmixO_np
    (fun n p => by
      have hK' : 1 ≤ Prm.K₁ n p := K₁_pos n p
      have hK : 1 ≤ K1 n p := hK'
      have hl1 : 1 ≤ tLX (K1 n p) := by simp only [tLX]; omega
      have hdq : dqPos (20 + 6 * tLX (K1 n p)) 10 (tLX (K1 n p)) = 13 * tLX (K1 n p) + 19 := by
        obtain ⟨i, hi⟩ : ∃ i, tLX (K1 n p) = i + 1 := ⟨tLX (K1 n p) - 1, by omega⟩
        rw [hi, dqPos_succ]; ring
      refine ⟨lmixProg_ok _ _ _ _ _ _, lmixProg_ok _ _ _ _ _ _, by simp [lpMixWd], ?_, ?_⟩ <;>
      · intro j
        have := j.2
        simp only [pMixN, one_mul] at this
        unfold lmixO
        split_ifs <;> simp [lmixProg_length, hdq, lpMixWd] <;> omega)
    (2 ^ 24) 1 fun n p => by
      obtain ⟨h1, -, -, -, -, -⟩ := scal_lin n p
      have hl : tLX (K1 n p) ≤ 8 := min_le_left _ _
      simp only [pow_one, lpMixWd, pMixN, lpMixG]
      nlinarith) fun n p => ?_
  rw [encCz_zero, mixPart, nuM_eq]

end

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
