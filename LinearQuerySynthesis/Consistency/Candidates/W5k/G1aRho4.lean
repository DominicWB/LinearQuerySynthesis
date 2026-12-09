import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfMisc
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aRho3
set_option autoImplicit false

/-! Supporting definitions and lemmas (`flatMap_nil'`, `rnd_ptpR`, `p1_zero`, `p2_zero`, `pz`, `init_ptp`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

theorem flatMap_nil' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.flatMapNil :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin.flatMapNil

section Rounds

variable {b W h0 : ℕ}

theorem rnd_ptpR (k : ℕ) (hk : k < b) :
    PTP rndR (rL b W h0 ++ [(k : ℤ)]) (HR h0 (strR b (k + 1))) []
      (1 + (1 + (1 + (2 + ((2 + (b + 3) * 35) + (1 + (1 + (2 + (1 + (2 + (b + 3) * 24))))))))))
      ((b + W + 1).size + 5) (HR h0 (strR b (k + 2))) := by
  set Q := k * ((b + 3) * 6 + 1) with hQ
  have hU : (k + 1) * ((b + 3) * 6 + 1) = Q + ((b + 3) * 6 + 1) := by rw [hQ]; ring
  have hlen := strR_length b (k + 1)
  rw [hU] at hlen
  have hlen1 := S1_length b (k + 1) (b + 3)
  rw [hU] at hlen1
  unfold rndR
  refine ptp_hlen (x := ((h0 + (Q + ((b + 3) * 6 + 1)) : ℕ) : ℤ)) (fun mm hm => by rw [hm.2.2, hlen]) ?_
  refine ptp_bind .monus (.var 7) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((h0 + Q : ℕ) : ℤ))
    (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
      have := hm.2.2; rw [hlen] at this; simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .eq (.var 6) (.lit 0) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((if k = 0 then 1 else 0 : ℕ) : ℤ)) (by cmp_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; have : (if k = 0 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
      simp only [Int.natAbs_natCast]; omega)
  have hpush : PTP (.push (.lit 0)) (kL b W h0 k Q) (HR h0 (strR b (k + 1))) [] 2 0 (HR h0 (S1 b (k + 1) 0)) :=
    ptp_push' (.lit 0) (by simp [Atom.WS]) (v := 0) rfl (fun mm hm => by rw [S1_zero]; exact hs_push hm 0)
  have hl1 := ptp_loop (L := kL b W h0 k Q) (.var 2) (by simp [Atom.WS]) rfl (C := b + 3) (by simp [Atom.ev]; omega)
    (by simp [pass1, P1, LProg.WS, Atom.WS]) (fun p => HR h0 (S1 b (k + 1) p)) (fun _ => []) (fun _ => 33)
    ((b + W + 1).size + 5) (fun p hp => ptp_mono (pass1_ptp hk hQ.symm p hp) (by norm_num) le_rfl)
  have hl2 := ptp_loop (L := kL b W h0 k Q ++ [(((b + 3) * 4 : ℕ) : ℤ)] ++
      [((h0 + (Q + ((b + 3) * 6 + 1)) + (b + 3) * 4 : ℕ) : ℤ)] ++
      [((binF (AU b (k + 1)) (BU b (k + 1)) (b + 3) : ℕ) : ℤ)] ++ [((cU b (k + 1) : ℕ) : ℤ)])
    (.var 2) (by simp [Atom.WS]) rfl (C := b + 3) (by simp [Atom.ev]; omega)
    (by simp [pass2, LProg.WS, Atom.WS]) (fun p => HR h0 (S2 b (k + 1) p)) (fun _ => []) (fun _ => 22)
    ((b + W + 1).size + 5) (fun p hp => pass2_ptp hk hQ.symm p hp)
  have htail : PTP (.bind .mul (.var 2) (.lit 4) (.bind .add (.var 7) (.var 10) (.hget (.var 11)
      (.bind .sub (.lit 1) (.var 12) (.loop (.var 2) pass2))))) (kL b W h0 k Q)
      (HR h0 (S1 b (k + 1) (b + 3))) [] (1 + (1 + (2 + (1 + (2 + (b + 3) * 24))))) ((b + W + 1).size + 5)
      (HR h0 (strR b (k + 2))) := by
    refine ptp_bind .mul (.var 2) (.lit 4) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (((b + 3) * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
        have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
    refine ptp_bind .add (.var 7) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + (Q + ((b + 3) * 6 + 1)) + (b + 3) * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlen1] at this; simp only [Int.natAbs_natCast]; omega)
    refine ptp_hget (.var 11) (by simp [Atom.WS]) (x := ((binF (AU b (k + 1)) (BU b (k + 1)) (b + 3) : ℕ) : ℤ))
      (fun mm hm => (hs_read hm ((k + 1) * ((b + 3) * 6 + 1) + 4 * (b + 3)) (by rw [S1_length]; omega) _
        (by simp [Atom.ev]; omega)).trans (S1_bin b (k + 1) (b + 3)))
      (fun mm hm => by have := hm.2.2; rw [hlen1] at this; simp [Atom.ev]; omega) ?_
    have hn1 := (bits_le b (k + 1) (b + 3)).2.2
    refine ptp_bind .sub (.lit 1) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((cU b (k + 1) : ℕ) : ℤ)) (by rw [cU_eq b (k + 1) (by omega)]; ev_tac) ?_
      (fun Z mm hB _ _ _ _ => by
        have := dB_le hB; have : cU b (k + 1) ≤ 1 := by unfold cU; split_ifs <;> omega
        simp only [Int.natAbs_natCast]; omega)
    refine ptp_post (ptp_pre (ptp_eq (ptp_mono hl2 (W' := 2 + (b + 3) * 24) (by simp) le_rfl) (flatMap_nil' _))
      (fun mm hm => ?_)) (fun mm hm => ?_)
    · rw [S2_zero]; exact hm
    · rw [S2_end] at hm; exact hm
  refine ptp_eq (o := [] ++ ((List.range (b + 3)).flatMap (fun _ => []) ++ [])) (ptp_mono
    (ptp_seq hpush (ptp_seq (ptp_mono hl1 (W' := 2 + (b + 3) * 35) (by simp) le_rfl) htail))
    le_rfl (by simp)) (by rw [flatMap_nil']; rfl)

theorem p1_zero (b p : ℕ) : p1 b 0 p = [0, 0, 0, 0] := by
  simp [p1, aB, bB, rshB, AU, BU, binF, rrU_zero]

theorem p2_zero (b p : ℕ) : p2 b 0 p = [0, 0] := by simp [p2, remU_zero, rrU_zero]

theorem pz (L : List ℤ) (X : List ℤ) : PTP push0 L (HR h0 X) [] 2 0 (HR h0 (X ++ [0])) :=
  ptp_push' (.lit 0) (by simp [Atom.WS]) (v := 0) rfl (fun mm hm => hs_push hm 0)

theorem init_ptp :
    PTP initB (rL b W h0) (HR h0 []) [] (2 + ((2 + (b + 3) * 10) + (2 + (b + 3) * 6))) 0 (HR h0 (strR b 1)) := by
  have h1 := ptp_loop (L := rL b W h0) (.var 2) (by simp [Atom.WS]) rfl (C := b + 3) (by simp [Atom.ev]; omega)
    (by simp [push0, LProg.WS, Atom.WS]) (fun p => HR h0 (S1 b 0 p)) (fun _ => []) (fun _ => 8) 0
    (fun p _ => ptp_post (ptp_eq (ptp_seq (pz _ (S1 b 0 p)) (ptp_seq (pz _ (S1 b 0 p ++ [0]))
      (ptp_seq (pz _ (S1 b 0 p ++ [0] ++ [0])) (pz _ (S1 b 0 p ++ [0] ++ [0] ++ [0]))))) (by simp))
      (fun mm hm => by rw [S1_succ, p1_zero]; simpa using hm))
  have h2 := ptp_loop (L := rL b W h0) (.var 2) (by simp [Atom.WS]) rfl (C := b + 3) (by simp [Atom.ev]; omega)
    (by simp [push0, LProg.WS, Atom.WS]) (fun p => HR h0 (S2 b 0 p)) (fun _ => []) (fun _ => 4) 0
    (fun p _ => ptp_post (ptp_eq (ptp_seq (pz _ (S2 b 0 p)) (pz _ (S2 b 0 p ++ [0]))) (by simp))
      (fun mm hm => by rw [S2_succ, p2_zero]; simpa using hm))
  unfold initB
  refine ptp_eq (o := [] ++ ((List.range (b + 3)).flatMap (fun _ => []) ++ (List.range (b + 3)).flatMap (fun _ => [])))
    (ptp_mono (ptp_seq (ptp_post (pz _ []) (fun mm hm => by rw [S1_zero]; simpa [strR] using hm))
      (ptp_seq (ptp_mono h1 (W' := 2 + (b + 3) * 10) (by simp) le_rfl)
        (ptp_post (ptp_pre (ptp_mono h2 (W' := 2 + (b + 3) * 6) (by simp) le_rfl)
          (fun mm hm => by rw [S2_zero]; exact hm)) (fun mm hm => by rw [S2_end] at hm; exact hm))))
      le_rfl (by simp)) (by simp [flatMap_nil'])

theorem outL_pt (t : ℕ) :
    PT outL (rL b W h0 ++ [(t : ℤ)]) (HR h0 (strR b (b + 1)))
      [((WiredRowsFinish.rho b / 2 ^ t % 2 : ℕ) : ℤ)] (1 + (1 + 12)) ((b + W + 1).size + 5) := by
  set Q := b * ((b + 3) * 6 + 1) with hQ
  have hU : (b + 1) * ((b + 3) * 6 + 1) = Q + ((b + 3) * 6 + 1) := by rw [hQ]; ring
  have hlen := strR_length b (b + 1)
  rw [hU] at hlen
  unfold outL
  refine pt_bind .lt (.var 6) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((if t < b + 3 then 1 else 0 : ℕ) : ℤ)) (by cmp_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; have : (if t < b + 3 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
      simp only [Int.natAbs_natCast]; omega)
  by_cases ht : t < b + 3
  · refine pt_iteT (.var 7) (by simp [Atom.WS]) (by simp [Atom.ev, ht]) ?_ (by simp [TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2)))))))) ?_ (by norm_num) le_rfl
    refine pt_hlen (x := ((h0 + (Q + ((b + 3) * 6 + 1)) : ℕ) : ℤ)) (fun mm hm => by rw [hm.2.2, hlen]) ?_
    refine pt_bind .monus (.var 8) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((h0 + Q : ℕ) : ℤ))
      (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlen] at this; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .mul (.var 2) (.lit 4) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (((b + 3) * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
        have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 9) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + Q + (b + 3) * 4 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlen] at this; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .mul (.var 6) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((t * 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
        have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 11) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + Q + (b + 3) * 4 + t * 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlen] at this; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 13) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + Q + (b + 3) * 4 + t * 2 + 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlen] at this; simp only [Int.natAbs_natCast]; omega)
    refine pt_hget (.var 14) (by simp [Atom.WS]) (x := ((WiredRowsFinish.rho b / 2 ^ t % 2 : ℕ) : ℤ))
      (fun mm hm => (hs_read hm (b * ((b + 3) * 6 + 1) + (1 + 4 * (b + 3) + 2 * t + 1))
        (by rw [strR_length]; omega) _ (by simp [Atom.ev]; omega)).trans ?_)
      (fun mm hm => by have := hm.2.2; rw [hlen] at this; simp [Atom.ev]; omega) ?_
    · have := strR_p2 b (b + 1) t 1 (by omega) ht (by norm_num)
      rw [show b + 1 - 1 = b by omega] at this
      rw [this]; simp [p2, rrU_b]
    exact pt_mono (pt_eq (pt_outs [.var 15] (by simp [Atom.WS])) (by simp [Atom.ev])) (by simp)
      (by simp [argsLmax, Atom.lmax])
  · refine pt_iteF (.var 7) (by simp [Atom.WS]) (by simp [Atom.ev, ht]) ?_
      (by simp [TW5.outs, LProg.WS, Atom.WS])
    have h0' : WiredRowsFinish.rho b / 2 ^ t = 0 := by
      apply Nat.div_eq_of_lt
      have h1 := WiredRowsFinish.rho_le b
      have h2 : 2 ^ b < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    refine pt_mono (pt_eq (pt_outs [.lit 0] (by simp [Atom.WS])) (by simp [Atom.ev, h0'])) (by simp)
      (by simp [argsLmax, Atom.lmax])

end Rounds

theorem rho_pt {b W : ℕ} :
    PT rhoP [(b : ℤ), (W : ℤ)] (fun _ => True) (encL (rhoBits b W))
      (1 + (1 + (1 + (1 + ((2 + ((2 + (b + 3) * 10) + (2 + (b + 3) * 6))) +
        ((2 + b * ((1 + (1 + (1 + (2 + ((2 + (b + 3) * 35) + (1 + (1 + (2 + (1 + (2 + (b + 3) * 24)))))))))) + 2)) +
          (2 + W * (1 + (1 + 12) + 2))))))))
      ((b + W + 1).size + 5) := by
  unfold rhoP
  refine pt_bind .add (.var 0) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((b + 3 : ℕ) : ℤ))
    (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .mul (.var 2) (.lit 6) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := (((b + 3) * 6 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 3) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := (((b + 3) * 6 + 1 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_exists (R := fun h0 mm => mm.heap.length = h0) 0 (fun h0 => ?_) (fun mm _ => ⟨_, rfl⟩)
  refine pt_hlen (x := (h0 : ℤ)) (fun mm hm => by rw [hm.2]) ?_
  have hr := ptp_loop (L := rL b W h0) (.var 0) (by simp [Atom.WS]) rfl (C := b) (by simp [Atom.ev])
    (by simp [rndR, pass1, pass2, P1, LProg.WS, Atom.WS]) (fun k => HR h0 (strR b (k + 1))) (fun _ => [])
    (fun _ => 1 + (1 + (1 + (2 + ((2 + (b + 3) * 35) + (1 + (1 + (2 + (1 + (2 + (b + 3) * 24))))))))))
    ((b + W + 1).size + 5) (fun k hk => rnd_ptpR k hk)
  have ho := ptp_loop (L := rL b W h0) (.var 1) (by simp [Atom.WS]) rfl (C := W) (by simp [Atom.ev])
    (by simp [outL, TW5.outs, LProg.WS, Atom.WS]) (fun _ => HR h0 (strR b (b + 1)))
    (fun t => [((WiredRowsFinish.rho b / 2 ^ t % 2 : ℕ) : ℤ)]) (fun _ => 1 + (1 + 12)) ((b + W + 1).size + 5)
    (fun t _ => ptp_of (outL_pt t) rfl (hs_heapOnly _ _ _ _))
  refine pt_eq (o := [] ++ ((List.range b).flatMap (fun _ => []) ++
    (List.range W).flatMap (fun t => [((WiredRowsFinish.rho b / 2 ^ t % 2 : ℕ) : ℤ)]))) ?_ ?_
  · refine pt_weak (pt_mono (ptp_seq (ptp_mono init_ptp le_rfl (B' := (b + W + 1).size + 5) (Nat.zero_le _))
      (ptp_seq (ptp_mono hr (by simp) le_rfl) (ptp_mono ho (by simp) le_rfl))).1
      le_rfl (by simp)) (fun mm hm => ⟨⟨by simp, fun j hj => by simp at hj⟩, ⟨by simp; omega, fun j hj => by simp at hj⟩,
        by simp [hm.2]⟩)
  · rw [flatMap_nil', List.nil_append, List.nil_append, flatMap_single]
    simp only [encL, rhoBits, List.map_map]
    rfl

/-- **The bits of `rho b`** (`rhoBits_twin` of the interface). -/
theorem rhoBits_twin : ∃ (T : LProg) (C : ℕ), ∀ (b W : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(b : ℤ), (W : ℤ)])
      (fun _ _ => encL (rhoBits b W))
      (fun _ => C * ((b + 1) ^ 2 + W + 1)) (fun _ => (b + W + 1).size + C) := by
  refine ⟨rhoP, 600, fun b W => ?_⟩
  have h := of_pt (rho_pt (b := b) (W := W)) rfl (W' := 600 * ((b + 1) ^ 2 + W + 1))
    (B' := (b + W + 1).size + 600) ?_ (by omega)
  · exact IBC.LP.TW5.weaken h (fun xs m _ hp => ⟨hp, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
  · ring_nf; omega

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
