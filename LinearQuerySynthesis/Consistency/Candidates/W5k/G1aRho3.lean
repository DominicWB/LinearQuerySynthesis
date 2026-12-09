import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aRho2
set_option autoImplicit false

/-! Supporting definitions and lemmas (`rndR`, `push0`, `initB`, `outL`, `rhoP`, `pass2_ptp`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-- A round `k + 1` (`k` at level 6): its block, the previous block, `[k = 0]`, pass 1, the new bit, pass 2. -/
def rndR : LProg :=
  .hlen (.bind .monus (.var 7) (.var 4) (.bind .eq (.var 6) (.lit 0)
    (.seq (.push (.lit 0)) (.seq (.loop (.var 2) pass1)
      (.bind .mul (.var 2) (.lit 4) (.bind .add (.var 7) (.var 10) (.hget (.var 11)
        (.bind .sub (.lit 1) (.var 12) (.loop (.var 2) pass2)))))))))

/-- One zero cell. -/
def push0 : LProg := .push (.lit 0)

/-- Block `0`: zeros. -/
def initB : LProg :=
  .seq push0 (.seq (.loop (.var 2) (.seq push0 (.seq push0 (.seq push0 push0)))) (.loop (.var 2) (.seq push0 push0)))

/-- Bit `t` (level 6) of `rho b`: the root cell `t` of the last block, or `0` from bit `b + 3` on. -/
def outL : LProg :=
  .bind .lt (.var 6) (.var 2) (.ite (.var 7)
    (.hlen (.bind .monus (.var 8) (.var 4) (.bind .mul (.var 2) (.lit 4) (.bind .add (.var 9) (.var 10)
      (.bind .mul (.var 6) (.lit 2) (.bind .add (.var 11) (.var 12) (.bind .add (.var 13) (.lit 2)
        (.hget (.var 14) (TW5.outs [.var 15])))))))))
    (TW5.outs [.lit 0]))

/-- Parameters `[b, W]`. -/
def rhoP : LProg :=
  .bind .add (.var 0) (.lit 3) (.bind .mul (.var 2) (.lit 6) (.bind .add (.var 3) (.lit 1)
    (.hlen (.seq initB (.seq (.loop (.var 0) rndR) (.loop (.var 1) outL))))))

section Rounds

variable {b W h0 : ℕ}

theorem pass2_ptp {k Q : ℕ} (hkb : k < b) (hQ : k * ((b + 3) * 6 + 1) = Q) (p : ℕ) (hp : p < b + 3) :
    PTP pass2 (kL b W h0 k Q ++ [(((b + 3) * 4 : ℕ) : ℤ)] ++ [((h0 + (Q + ((b + 3) * 6 + 1)) + (b + 3) * 4 : ℕ) : ℤ)] ++
        [((binF (AU b (k + 1)) (BU b (k + 1)) (b + 3) : ℕ) : ℤ)] ++ [((cU b (k + 1) : ℕ) : ℤ)] ++ [(p : ℤ)])
      (HR h0 (S2 b (k + 1) p)) []
      (1 + (1 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2))))))))))))))))
      ((b + W + 1).size + 5) (HR h0 (S2 b (k + 1) (p + 1))) := by
  have hU : (k + 1) * ((b + 3) * 6 + 1) = Q + ((b + 3) * 6 + 1) := by rw [← hQ]; ring
  have hlenS := S2_length b (k + 1) p
  rw [hU] at hlenS
  obtain ⟨ha1, hb1, hn1⟩ := bits_le b (k + 1) p
  have hc1 : cU b (k + 1) ≤ 1 := by unfold cU; split_ifs <;> omega
  have hr1 : rshB b (k + 1) p ≤ 1 := by unfold rshB; split_ifs <;> omega
  have e26 : cU b (k + 1) * ((aB b (k + 1) p + bB b (k + 1) p + binF (AU b (k + 1)) (BU b (k + 1)) p) % 2) +
      (1 - cU b (k + 1)) * aB b (k + 1) p = remU b (k + 1) / 2 ^ p % 2 := by
    rw [rem_bit b (k + 1) p (by omega) (by omega)]
    rcases Nat.lt_or_ge (cU b (k + 1)) 1 with h | h
    · rw [show cU b (k + 1) = 0 by omega]; simp
    · rw [show cU b (k + 1) = 1 by omega]; simp
  have e29 : rshB b (k + 1) p + (if p = 0 then 1 else 0) * cU b (k + 1) = rrU b (k + 1) / 2 ^ p % 2 := by
    rw [rr_bit b (k + 1) p (by omega) (by omega)]
    unfold rshB; split_ifs <;> simp_all
  unfold pass2
  refine ptp_bind .mul (.var 14) (.lit 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((p * 4 : ℕ) : ℤ))
    (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .add (.var 7) (.var 15) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h0 + (Q + ((b + 3) * 6 + 1)) + p * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
      have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .add (.var 16) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h0 + (Q + ((b + 3) * 6 + 1)) + p * 4 + 1 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
      have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
  refine ptp_hget (.var 17) (by simp [Atom.WS]) (x := ((aB b (k + 1) p : ℕ) : ℤ))
    (fun mm hm => (hs_read hm ((k + 1) * ((b + 3) * 6 + 1) + (1 + 4 * p + 0)) (by rw [S2_length]; omega) _
      (by simp [Atom.ev]; omega)).trans (by rw [S2_p1 b (k + 1) p p 0 hp (by norm_num)]; rfl))
    (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
  refine ptp_bind .add (.var 17) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h0 + (Q + ((b + 3) * 6 + 1)) + p * 4 + 1 + 1 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
      have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
  refine ptp_hget (.var 19) (by simp [Atom.WS]) (x := ((rshB b (k + 1) p : ℕ) : ℤ))
    (fun mm hm => (hs_read hm ((k + 1) * ((b + 3) * 6 + 1) + (1 + 4 * p + 1)) (by rw [S2_length]; omega) _
      (by simp [Atom.ev]; omega)).trans (by rw [S2_p1 b (k + 1) p p 1 hp (by norm_num)]; rfl))
    (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
  refine ptp_bind .add (.var 17) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h0 + (Q + ((b + 3) * 6 + 1)) + p * 4 + 1 + 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
      have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
  refine ptp_hget (.var 21) (by simp [Atom.WS])
    (x := (((aB b (k + 1) p + bB b (k + 1) p + binF (AU b (k + 1)) (BU b (k + 1)) p) % 2 : ℕ) : ℤ))
    (fun mm hm => (hs_read hm ((k + 1) * ((b + 3) * 6 + 1) + (1 + 4 * p + 2)) (by rw [S2_length]; omega) _
      (by simp [Atom.ev]; omega)).trans (by rw [S2_p1 b (k + 1) p p 2 hp (by norm_num)]; rfl))
    (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
  refine ptp_bind .mul (.var 13) (.var 22) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((cU b (k + 1) * ((aB b (k + 1) p + bB b (k + 1) p + binF (AU b (k + 1)) (BU b (k + 1)) p) % 2) : ℕ) : ℤ))
    (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB
      have : cU b (k + 1) * ((aB b (k + 1) p + bB b (k + 1) p + binF (AU b (k + 1)) (BU b (k + 1)) p) % 2) ≤ 1 :=
        by rcases Nat.lt_or_ge (cU b (k + 1)) 1 with h | h <;> [rw [show cU b (k + 1) = 0 by omega];
          rw [show cU b (k + 1) = 1 by omega]] <;> omega
      simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .sub (.lit 1) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((1 - cU b (k + 1) : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .mul (.var 24) (.var 18) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := (((1 - cU b (k + 1)) * aB b (k + 1) p : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB
      have : (1 - cU b (k + 1)) * aB b (k + 1) p ≤ 1 := by
        rcases Nat.lt_or_ge (cU b (k + 1)) 1 with h | h <;> [rw [show cU b (k + 1) = 0 by omega];
          rw [show cU b (k + 1) = 1 by omega]] <;> omega
      simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .add (.var 23) (.var 25) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((remU b (k + 1) / 2 ^ p % 2 : ℕ) : ℤ)) (by rw [← e26]; simp [Atom.ev, Op.app]) ?_
    (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; have : remU b (k + 1) / 2 ^ p % 2 < 2 := Nat.mod_lt _ (by norm_num)
      simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .eq (.var 14) (.lit 0) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((if p = 0 then 1 else 0 : ℕ) : ℤ)) (by cmp_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; have : (if p = 0 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
      simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .mul (.var 27) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := (((if p = 0 then 1 else 0) * cU b (k + 1) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z mm hB _ _ _ _ => by
      have := dB_le hB
      have : (if p = 0 then 1 else 0) * cU b (k + 1) ≤ 1 := by split_ifs <;> omega
      simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .add (.var 20) (.var 28) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((rrU b (k + 1) / 2 ^ p % 2 : ℕ) : ℤ)) (by rw [← e29]; simp [Atom.ev, Op.app]) ?_
    (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; have : rrU b (k + 1) / 2 ^ p % 2 < 2 := Nat.mod_lt _ (by norm_num)
      simp only [Int.natAbs_natCast]; omega)
  refine ptp_eq (o := [] ++ []) (ptp_mono (B' := (b + W + 1).size + 5)
    (ptp_seq (B₁ := 0) (B₂ := 0) (Q₁ := HR h0 (S2 b (k + 1) p ++ [((remU b (k + 1) / 2 ^ p % 2 : ℕ) : ℤ)])) ?_ ?_)
    le_rfl (by simp)) rfl
  · refine ptp_push' (.var 26) (by simp [Atom.WS]) (by simp [Atom.ev]) (fun mm hm => hs_push hm _)
  · refine ptp_push' (.var 29) (by simp [Atom.WS]) (v := ((rrU b (k + 1) / 2 ^ p % 2 : ℕ) : ℤ))
      (by simp [Atom.ev]) (fun mm hm => ?_)
    have := hs_push hm ((rrU b (k + 1) / 2 ^ p % 2 : ℕ) : ℤ)
    rw [S2_succ, show p2 b (k + 1) p = [((remU b (k + 1) / 2 ^ p % 2 : ℕ) : ℤ)] ++
      [((rrU b (k + 1) / 2 ^ p % 2 : ℕ) : ℤ)] from rfl, ← List.append_assoc]
    exact this

end Rounds

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
