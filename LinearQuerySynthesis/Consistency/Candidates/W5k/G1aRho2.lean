import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aRho
set_option autoImplicit false

/-! Supporting definitions and lemmas (`pass1`, `pass2`, `rL`, `kL`, `pass1_ptp`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-- Pass 1 at bit `p` (level 10); `bU` at 7, the previous block at 8, `[k = 0]` at 9. -/
def pass1 : LProg :=
  .bind .mul (.var 10) (.lit 4) (.bind .add (.var 7) (.var 11) (.hget (.var 12)
    (.bind .lt (.var 10) (.lit 2) (.ite (.var 14)
      (.bind .eq (.var 10) (.lit 0) (.ite (.var 15)
        (P1 (.lit 0) (.lit 1) (.lit 0) 16)
        (.bind .mul (.var 2) (.lit 4) (.bind .add (.var 8) (.var 16) (.bind .add (.var 17) (.lit 2)
          (.hget (.var 18) (P1 (.var 9) (.lit 0) (.var 19) 20)))))))
      (.bind .monus (.var 10) (.lit 2) (.bind .mul (.var 15) (.lit 2) (.bind .mul (.var 2) (.lit 4)
        (.bind .add (.var 8) (.var 17) (.bind .add (.var 18) (.var 16) (.bind .add (.var 19) (.lit 1)
          (.hget (.var 20) (.bind .add (.var 20) (.lit 1) (.hget (.var 22) (.bind .add (.var 20) (.lit 3)
            (.hget (.var 24) (P1 (.var 21) (.var 23) (.var 25) 26))))))))))))))))

/-- Pass 2 at bit `p` (level 14); the new bit `c` at 13. -/
def pass2 : LProg :=
  .bind .mul (.var 14) (.lit 4) (.bind .add (.var 7) (.var 15) (.bind .add (.var 16) (.lit 1)
    (.hget (.var 17) (.bind .add (.var 17) (.lit 1) (.hget (.var 19) (.bind .add (.var 17) (.lit 2)
      (.hget (.var 21) (.bind .mul (.var 13) (.var 22) (.bind .sub (.lit 1) (.var 13)
        (.bind .mul (.var 24) (.var 18) (.bind .add (.var 23) (.var 25) (.bind .eq (.var 14) (.lit 0)
          (.bind .mul (.var 27) (.var 13) (.bind .add (.var 20) (.var 28)
            (.seq (.push (.var 26)) (.push (.var 29)))))))))))))))))

/-- The parameters `[b, W]`, `b + 3`, `6 (b + 3)`, the block length, the start of the stream. -/
abbrev rL (b W h0 : ℕ) : List ℤ :=
  [(b : ℤ), (W : ℤ)] ++ [((b + 3 : ℕ) : ℤ)] ++ [(((b + 3) * 6 : ℕ) : ℤ)] ++ [(((b + 3) * 6 + 1 : ℕ) : ℤ)] ++
    [(h0 : ℤ)]

/-- Round `k + 1`: `k`, its block, the previous block, `[k = 0]`. -/
abbrev kL (b W h0 k Q : ℕ) : List ℤ :=
  rL b W h0 ++ [(k : ℤ)] ++ [((h0 + (Q + ((b + 3) * 6 + 1)) : ℕ) : ℤ)] ++ [((h0 + Q : ℕ) : ℤ)] ++
    [((if k = 0 then 1 else 0 : ℕ) : ℤ)]

section Pass

variable {b W h0 k Q : ℕ}

theorem pass1_ptp (hkb : k < b) (hQ : k * ((b + 3) * 6 + 1) = Q) (p : ℕ) (hp : p < b + 3) :
    PTP pass1 (kL b W h0 k Q ++ [(p : ℤ)]) (HR h0 (S1 b (k + 1) p)) []
      (1 + (1 + (2 + (1 + (1 + 27))))) ((b + W + 1).size + 5) (HR h0 (S1 b (k + 1) (p + 1))) := by
  have hU : (k + 1) * ((b + 3) * 6 + 1) = Q + ((b + 3) * 6 + 1) := by rw [← hQ]; ring
  have hlenS := S1_length b (k + 1) p
  rw [hU] at hlenS
  have hk1 : k + 1 - 1 = k := by omega
  unfold pass1
  refine ptp_bind .mul (.var 10) (.lit 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((p * 4 : ℕ) : ℤ))
    (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .add (.var 7) (.var 11) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h0 + (Q + ((b + 3) * 6 + 1)) + p * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
      have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
  refine ptp_hget (.var 12) (by simp [Atom.WS]) (x := ((binF (AU b (k + 1)) (BU b (k + 1)) p : ℕ) : ℤ))
    (fun mm hm => (hs_read hm ((k + 1) * ((b + 3) * 6 + 1) + 4 * p) (by rw [S1_length]; omega) _
      (by simp [Atom.ev]; omega)).trans (S1_bin b (k + 1) p))
    (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
  refine ptp_bind .lt (.var 10) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((if p < 2 then 1 else 0 : ℕ) : ℤ)) (by cmp_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; have : (if p < 2 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
      simp only [Int.natAbs_natCast]; omega)
  have hbin := (bits_le b (k + 1) p).2.2
  by_cases hp2 : p < 2
  · refine ptp_iteT (.var 14) (by simp [Atom.WS]) (by simp [Atom.ev, hp2]) ?_
      (by simp [P1, LProg.WS, Atom.WS])
    refine ptp_mono (W := 1 + (1 + 18)) ?_ (by norm_num) le_rfl
    refine ptp_bind .eq (.var 10) (.lit 0) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((if p = 0 then 1 else 0 : ℕ) : ℤ)) (by cmp_tac) ?_ (fun Z mm hB _ _ _ _ => by
        have := dB_le hB; have : (if p = 0 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
        simp only [Int.natAbs_natCast]; omega)
    by_cases hp0 : p = 0
    · subst hp0
      refine ptp_iteT (.var 15) (by simp [Atom.WS]) (by simp [Atom.ev]) ?_
        (by simp [P1, LProg.WS, Atom.WS])
      refine ptp_mono (P1_ptp 16 _ (by simp) (by norm_num) (.lit 0) (.lit 1) (.lit 0) (by simp [Atom.WS])
        (by simp [Atom.WS]) (by simp [Atom.WS]) rfl rfl ?_ ?_ ?_ (by simp)) (by norm_num) le_rfl
      · rw [aB_eq _ _ _ (by omega)]; simp [Atom.ev]
      · rw [bB_eq _ _ _ (by omega)]; simp [Atom.ev]
      · simp [Atom.ev, rshB]
    · have hp1 : p = 1 := by omega
      subst hp1
      refine ptp_iteF (.var 15) (by simp [Atom.WS]) (by simp [Atom.ev]) ?_
        (by simp [P1, LProg.WS, Atom.WS])
      refine ptp_mono (W := 1 + (1 + (1 + (2 + 13)))) ?_ (by norm_num) le_rfl
      refine ptp_bind .mul (.var 2) (.lit 4) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (((b + 3) * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
          have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
      refine ptp_bind .add (.var 8) (.var 16) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((h0 + Q + (b + 3) * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
          have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
      refine ptp_bind .add (.var 17) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((h0 + Q + (b + 3) * 4 + 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
          have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
      refine ptp_hget (.var 18) (by simp [Atom.WS]) (x := ((rshB b (k + 1) 1 : ℕ) : ℤ))
        (fun mm hm => (hs_read hm (k * ((b + 3) * 6 + 1) + (1 + 4 * (b + 3) + 2 * 0 + 1))
          (by rw [S1_length]; omega) _ (by simp [Atom.ev]; omega)).trans ?_)
        (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
      · have := S1_prev b (k + 1) 1 0 1 (by omega) (by omega) (by norm_num)
        rw [hk1] at this; rw [this]; simp [p2, rshB]
      refine ptp_mono (P1_ptp 20 _ (by simp) (by norm_num) (.var 9) (.lit 0) (.var 19) (by simp [Atom.WS])
        (by simp [Atom.WS]) (by simp [Atom.WS]) rfl rfl ?_ ?_ ?_ (by simp)) (by norm_num) le_rfl
      · rw [aB_eq _ _ _ (by omega)]; simp [Atom.ev]
      · rw [bB_eq _ _ _ (by omega)]; simp [Atom.ev]
      · simp [Atom.ev]
  · refine ptp_iteF (.var 14) (by simp [Atom.WS]) (by simp [Atom.ev, hp2]) ?_
      (by simp [P1, LProg.WS, Atom.WS])
    have hp2' : 2 ≤ p := by omega
    refine ptp_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (2 + (1 + (2 + (1 + (2 + 13))))))))))) ?_ (by norm_num) le_rfl
    refine ptp_bind .monus (.var 10) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((p - 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
        have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
    refine ptp_bind .mul (.var 15) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (((p - 2) * 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
        have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
    refine ptp_bind .mul (.var 2) (.lit 4) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (((b + 3) * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
        have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
    refine ptp_bind .add (.var 8) (.var 17) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + Q + (b + 3) * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
    refine ptp_bind .add (.var 18) (.var 16) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + Q + (b + 3) * 4 + (p - 2) * 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
    refine ptp_bind .add (.var 19) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + Q + (b + 3) * 4 + (p - 2) * 2 + 1 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
    refine ptp_hget (.var 20) (by simp [Atom.WS]) (x := ((aB b (k + 1) p : ℕ) : ℤ))
      (fun mm hm => (hs_read hm (k * ((b + 3) * 6 + 1) + (1 + 4 * (b + 3) + 2 * (p - 2) + 0))
        (by rw [S1_length]; omega) _ (by simp [Atom.ev]; omega)).trans ?_)
      (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
    · have := S1_prev b (k + 1) p (p - 2) 0 (by omega) (by omega) (by norm_num)
      rw [hk1] at this; rw [this, aB_eq _ _ _ (by omega)]
      simp [p2, show p ≠ 0 by omega, show p ≠ 1 by omega, hk1]
    refine ptp_bind .add (.var 20) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + Q + (b + 3) * 4 + (p - 2) * 2 + 1 + 1 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
    refine ptp_hget (.var 22) (by simp [Atom.WS]) (x := ((bB b (k + 1) p : ℕ) : ℤ))
      (fun mm hm => (hs_read hm (k * ((b + 3) * 6 + 1) + (1 + 4 * (b + 3) + 2 * (p - 2) + 1))
        (by rw [S1_length]; omega) _ (by simp [Atom.ev]; omega)).trans ?_)
      (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
    · have := S1_prev b (k + 1) p (p - 2) 1 (by omega) (by omega) (by norm_num)
      rw [hk1] at this; rw [this, bB_eq _ _ _ (by omega)]
      simp [p2, show p ≠ 0 by omega, show p ≠ 1 by omega, hk1]
    refine ptp_bind .add (.var 20) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + Q + (b + 3) * 4 + (p - 2) * 2 + 1 + 3 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
    refine ptp_hget (.var 24) (by simp [Atom.WS]) (x := ((rshB b (k + 1) p : ℕ) : ℤ))
      (fun mm hm => (hs_read hm (k * ((b + 3) * 6 + 1) + (1 + 4 * (b + 3) + 2 * (p - 1) + 1))
        (by rw [S1_length]; omega) _ (by simp [Atom.ev]; omega)).trans ?_)
      (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
    · have := S1_prev b (k + 1) p (p - 1) 1 (by omega) (by omega) (by norm_num)
      rw [hk1] at this; rw [this]
      simp [p2, rshB, show p ≠ 0 by omega, hk1]
    refine ptp_mono (P1_ptp 26 _ (by simp) (by norm_num) (.var 21) (.var 23) (.var 25) (by simp [Atom.WS])
      (by simp [Atom.WS]) (by simp [Atom.WS]) rfl rfl (by simp [Atom.ev]) (by simp [Atom.ev])
      (by simp [Atom.ev]) (by simp)) (by norm_num) le_rfl

end Pass

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
