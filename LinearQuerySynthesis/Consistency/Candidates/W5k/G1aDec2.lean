import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDec
set_option autoImplicit false

/-! Supporting definitions and lemmas (`hs_read`, `heapAt_read`, `stp_ptp`, `emit_pt`, `rnd_ptp`, `dec_pt`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-- Evaluate an operation on looked-up naturals. -/
macro "ev_tac" : tactic => `(tactic| (simp [Atom.ev, Op.app] <;> omega))

/-- Evaluate a look-up and finish by arithmetic. -/
macro "evo_tac" : tactic => `(tactic| (simp [Atom.ev] <;> omega))

/-- Evaluate a comparison of looked-up naturals. -/
macro "cmp_tac" : tactic => `(tactic| (simp [Atom.ev, Op.app] <;> (try split_ifs) <;> omega))

theorem hs_read {a : ℕ} {l : List ℤ} {h0 : ℕ} {X : List ℤ} {mm : Mem} (h : HS a l h0 X mm) (j : ℕ)
    (hj : j < X.length) (i : ℕ) (hi : i = h0 + j) : mm.heap.getD i 0 = X.getD j 0 := by
  rw [hi]; exact hs_get h j hj

theorem heapAt_read {mm : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt mm a l) (j : ℕ) (hj : j < l.length) (i : ℕ)
    (hi : i = a + j) : mm.heap.getD i 0 = l.getD j 0 := by
  rw [hi]; exact h.2 j hj

section Dec

variable {m g K a h0 : ℕ} {w : Fin K → ZMod 2}

theorem stp_ptp (i s : ℕ) (hs : s < K) :
    PTP stp (dL m g K a ++ [(h0 : ℤ)] ++ [(i : ℤ)] ++ [(s : ℤ)])
      (HS a (encBits w) h0 (strS (GateFields.radix m) (bitsNatFast w) K i s)) []
      (1 + (1 + (2 + (1 + (1 + (1 + 14)))))) ((m + 1).size + 5)
      (HS a (encBits w) h0 (strS (GateFields.radix m) (bitsNatFast w) K i (s + 1))) := by
  set R := GateFields.radix m with hRdef
  set N := bitsNatFast w with hN
  have hR : 0 < R := radix_pos m
  have hNK : N < 2 ^ K := bnf_lt w
  have hlenS := strS_length R N K i s
  have hrd := strS_last R N K i s hs.le hNK
  set P := i * (2 * K + 1) with hP
  unfold stp
  refine ptp_hlen (x := ((h0 + (P + 1 + 2 * s) : ℕ) : ℤ)) (fun mm hm => by rw [hm.2.2, hlenS]) ?_
  refine ptp_bind .monus (.var 11) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h0 + (P + 1 + 2 * s) - 1 : ℕ) : ℤ)) (by ev_tac) ?_
    (fun Z mm _ _ _ hm hh => by have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
  refine ptp_hget (.var 12) (by simp [Atom.WS]) (x := ((rv R (N / R ^ i) (K - s) : ℕ) : ℤ))
    (fun mm hm => (hs_read hm (P + 2 * s) (by rw [hlenS]; omega) _ (by evo_tac)).trans hrd)
    (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
  refine ptp_bind .monus (.var 2) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((K - 1 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ hE _ _ _ => by
      have := envB_mem hE (x := K) (by simp); simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .monus (.var 14) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((K - 1 - s : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ hE _ _ _ => by
      have := envB_mem hE (x := K) (by simp); simp only [Int.natAbs_natCast]; omega)
  by_cases hi : i = 0
  · subst hi
    refine ptp_iteF (.var 9) (by simp [Atom.WS]) (by simp [Atom.ev]) ?_ (by simp [sBody, LProg.WS, Atom.WS])
    refine ptp_mono (W := 1 + (2 + 9)) ?_ (by norm_num) le_rfl
    refine ptp_bind .add (.var 3) (.var 15) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((a + (K - 1 - s) : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.1.1; rw [encBits_length] at this; simp only [Int.natAbs_natCast]; omega)
    refine ptp_hget (.var 16) (by simp [Atom.WS]) (x := ((N / R ^ 0 / 2 ^ (K - 1 - s) % 2 : ℕ) : ℤ))
      (fun mm hm => ?_) (fun mm hm => by
        have := hm.1.1; rw [encBits_length] at this; simp [Atom.ev]; omega) ?_
    · refine (heapAt_read hm.1 (K - 1 - s) (by rw [encBits_length]; omega) _ (by evo_tac)).trans ?_
      rw [encBits_getD w _ (by omega), ← bnf_bit w _ (by omega)]
      simp [hN]
    exact sBody_ptp (m := m) (g := g) (a := a) (h0 := h0) (w := w) 0 s hs 17 18 _ (by simp) (by simp)
      (by omega) (by omega) (by simp [hRdef, hN]) (by simp [hRdef, hN])
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have e1 : P = i' * (2 * K + 1) + (2 * K + 1) := by rw [hP]; ring
    refine ptp_iteT (.var 9) (by simp [Atom.WS]) (by simp [Atom.ev]; omega) ?_
      (by simp [sBody, LProg.WS, Atom.WS])
    refine ptp_mono (W := 1 + (1 + (1 + (2 + 9)))) ?_ (by norm_num) le_rfl
    refine ptp_bind .mul (.var 2) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((K * 2 : ℕ) : ℤ))
      (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
    refine ptp_bind .add (.var 16) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((K * 2 + 1 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
    refine ptp_bind .monus (.var 11) (.var 17) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((h0 + (P + 1 + 2 * s) - (K * 2 + 1) : ℕ) : ℤ)) (by ev_tac) ?_
      (fun Z mm _ _ _ hm hh => by
        have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
    have hlt : i' * (2 * K + 1) + (1 + 2 * s) < (strP R N K (i' + 1)).length := by
      rw [strP_length, ← hP]; omega
    refine ptp_hget (.var 18) (by simp [Atom.WS]) (x := ((N / R ^ (i' + 1) / 2 ^ (K - 1 - s) % 2 : ℕ) : ℤ))
      (fun mm hm => ?_) (fun mm hm => by
        have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
    · refine (hs_read hm (i' * (2 * K + 1) + (1 + 2 * s)) (by rw [hlenS]; omega) _ (by evo_tac)).trans ?_
      rw [strS, List.getD_append _ _ _ _ hlt]
      have := strP_q R N K (i' + 1) s (by omega) hs
      rwa [show i' + 1 - 1 = i' by omega] at this
    exact sBody_ptp (m := m) (g := g) (a := a) (h0 := h0) (w := w) (i' + 1) s hs 19 20 _ (by simp) (by simp)
      (by omega) (by omega) (by simp [hRdef, hN]) (by simp [hRdef, hN])

theorem emit_pt (i : ℕ) :
    PT emitG (dL m g K a ++ [(h0 : ℤ)] ++ [(i : ℤ)])
      (HS a (encBits w) h0 (strS (GateFields.radix m) (bitsNatFast w) K i K))
      (gOut m (bitsNatFast w / GateFields.radix m ^ i % GateFields.radix m))
      (1 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + 19)))))))) ((m + 1).size + 5) := by
  set R := GateFields.radix m with hRdef
  set N := bitsNatFast w with hN
  have hR : 0 < R := radix_pos m
  have hRle : R ≤ 9 * m + 1 := radix_le m
  have hNK : N < 2 ^ K := bnf_lt w
  have hlenS := strS_length R N K i K
  have hd0 := strS_last R N K i K le_rfl hNK
  set P := i * (2 * K + 1) with hP
  have hdR : N / R ^ i % R < R := Nat.mod_lt _ hR
  have hd' : (strS R N K i K).getD (P + 2 * K) 0 = ((N / R ^ i % R : ℕ) : ℤ) := by
    rw [hd0, Nat.sub_self]; simp [rv]
  generalize N / R ^ i % R = d at hdR hd' ⊢
  have hd9 : d / 9 ≤ d := Nat.div_le_self _ _
  have hk9 : d % 9 < 9 := Nat.mod_lt _ (by norm_num)
  unfold emitG
  refine pt_hlen (x := ((h0 + (P + 1 + 2 * K) : ℕ) : ℤ)) (fun mm hm => by rw [hm.2.2, hlenS]) ?_
  refine pt_bind .monus (.var 10) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h0 + (P + 1 + 2 * K) - 1 : ℕ) : ℤ)) (by ev_tac) ?_
    (fun Z mm _ _ _ hm hh => by have := hm.2.2; rw [hlenS] at this; simp only [Int.natAbs_natCast]; omega)
  refine pt_hget (.var 11) (by simp [Atom.WS]) (x := ((d : ℕ) : ℤ))
    (fun mm hm => (hs_read hm (P + 2 * K) (by rw [hlenS]; omega) _ (by evo_tac)).trans hd')
    (fun mm hm => by have := hm.2.2; rw [hlenS] at this; simp [Atom.ev]; omega) ?_
  refine pt_bind .div (.var 12) (.lit 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d / 9 : ℕ) : ℤ))
    (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .mod (.var 12) (.lit 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d % 9 : ℕ) : ℤ))
    (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 13) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d / 9 + 1 : ℕ) : ℤ))
    (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .lt (.var 15) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((if d / 9 + 1 < m then 1 else 0 : ℕ) : ℤ))
    (by cmp_tac) ?_
    (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; have : (if d / 9 + 1 < m then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
      simp only [Int.natAbs_natCast]; omega)
  by_cases hlm : d / 9 + 1 < m
  · refine pt_iteT (.var 16) (by simp [Atom.WS]) (by simp [Atom.ev, hlm]) ?_ (by simp [LProg.WS])
    refine pt_mono (W := 1 + (1 + 16)) ?_ (by norm_num) le_rfl
    unfold gk
    refine pt_bind .lt (.var 14) (.lit 6) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((if d % 9 < 6 then 1 else 0 : ℕ) : ℤ))
      (by cmp_tac) ?_
      (fun Z mm hB _ _ _ _ => by
        have := dB_le hB; have : (if d % 9 < 6 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
        simp only [Int.natAbs_natCast]; omega)
    by_cases hk6 : d % 9 < 6
    · refine pt_iteT (.var 17) (by simp [Atom.WS]) (by simp [Atom.ev, hk6]) ?_
        (by simp [TW5.outs, LProg.WS, Atom.WS])
      refine pt_mono (W := 1 + (1 + (1 + 6))) ?_ (by norm_num) le_rfl
      refine pt_bind .div (.var 14) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((d % 9 / 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
          have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
      refine pt_bind .mod (.var 14) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((d % 9 % 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
          have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
      refine pt_bind .add (.var 13) (.var 19) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((d / 9 + d % 9 % 2 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
          have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
      refine pt_mono (pt_eq (pt_outs [.var 18, .var 20, .lit 0] (by simp [Atom.WS])) ?_) (by simp)
        (by simp [argsLmax, Atom.lmax])
      rw [gOut_eq]; simp only [hlm, hk6, ↓reduceIte]; simp [Atom.ev]
    · refine pt_iteF (.var 17) (by simp [Atom.WS]) (by simp [Atom.ev, hk6]) ?_
        (by simp [TW5.outs, LProg.WS, Atom.WS])
      refine pt_mono (W := 1 + (1 + 8)) ?_ (by norm_num) le_rfl
      refine pt_bind .eq (.var 14) (.lit 6) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((if d % 9 = 6 then 1 else 0 : ℕ) : ℤ))
        (by cmp_tac) ?_
        (fun Z mm hB _ _ _ _ => by
          have := dB_le hB; have : (if d % 9 = 6 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
          simp only [Int.natAbs_natCast]; omega)
      by_cases hk7 : d % 9 = 6
      · refine pt_iteT (.var 18) (by simp [Atom.WS]) (by simp [Atom.ev, hk7]) ?_
          (by simp [TW5.outs, LProg.WS, Atom.WS])
        refine pt_mono (pt_eq (pt_outs [.lit 3, .var 13, .var 15] (by simp [Atom.WS])) ?_) (by simp)
          (by simp [argsLmax, Atom.lmax])
        rw [gOut_eq]; simp only [hlm, hk7, ↓reduceIte]; simp [Atom.ev]
      · refine pt_iteF (.var 18) (by simp [Atom.WS]) (by simp [Atom.ev, hk7]) ?_
          (by simp [TW5.outs, LProg.WS, Atom.WS])
        refine pt_mono (W := 1 + (1 + 6)) ?_ (by norm_num) le_rfl
        refine pt_bind .eq (.var 14) (.lit 7) (by simp [Atom.WS]) (by simp [Atom.WS])
          (x := ((if d % 9 = 7 then 1 else 0 : ℕ) : ℤ))
          (by cmp_tac) ?_
          (fun Z mm hB _ _ _ _ => by
            have := dB_le hB; have : (if d % 9 = 7 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
            simp only [Int.natAbs_natCast]; omega)
        by_cases hk8 : d % 9 = 7
        · refine pt_iteT (.var 19) (by simp [Atom.WS]) (by simp [Atom.ev, hk8]) ?_ (by simp [LProg.WS])
          refine pt_mono (pt_eq (pt_outs [.lit 3, .var 15, .var 13] (by simp [Atom.WS])) ?_) (by simp)
            (by simp [argsLmax, Atom.lmax])
          rw [gOut_eq]; simp only [hlm, hk8, ↓reduceIte]; simp [Atom.ev]
        · refine pt_iteF (.var 19) (by simp [Atom.WS]) (by simp [Atom.ev, hk8]) ?_
            (by simp [TW5.outs, LProg.WS, Atom.WS])
          refine pt_mono (pt_eq pt_skip ?_) (by norm_num) (by simp)
          rw [gOut_eq]; simp only [hlm, hk6, hk7, hk8, ↓reduceIte]
  · refine pt_iteF (.var 16) (by simp [Atom.WS]) (by simp [Atom.ev, hlm]) ?_
      (by simp [gk, TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (pt_eq pt_skip ?_) (by norm_num) (by simp)
    rw [gOut_eq]; simp only [hlm, ↓reduceIte]

theorem rnd_ptp (i : ℕ) :
    PTP rnd (dL m g K a ++ [(h0 : ℤ)] ++ [(i : ℤ)])
      (HS a (encBits w) h0 (strP (GateFields.radix m) (bitsNatFast w) K i))
      (gOut m (bitsNatFast w / GateFields.radix m ^ i % GateFields.radix m)) (2 + ((2 + K * 23) + 28))
      ((m + 1).size + 5) (HS a (encBits w) h0 (strP (GateFields.radix m) (bitsNatFast w) K (i + 1))) := by
  have h1 : PTP (.push (.lit 0)) (dL m g K a ++ [(h0 : ℤ)] ++ [(i : ℤ)])
      (HS a (encBits w) h0 (strP (GateFields.radix m) (bitsNatFast w) K i)) [] 2 0
      (HS a (encBits w) h0 (strS (GateFields.radix m) (bitsNatFast w) K i 0)) :=
    ptp_push' (.lit 0) (by simp [Atom.WS]) (v := 0) rfl (fun mm hm => by rw [strS_zero]; exact hs_push hm 0)
  have h2 := ptp_loop (L := dL m g K a ++ [(h0 : ℤ)] ++ [(i : ℤ)]) (.var 2) (by simp [Atom.WS]) rfl (C := K)
    (by simp [Atom.ev]) (by simp [stp, sBody, LProg.WS, Atom.WS])
    (fun s => HS a (encBits w) h0 (strS (GateFields.radix m) (bitsNatFast w) K i s)) (fun _ => [])
    (fun _ => 21) ((m + 1).size + 5) (fun s hs => ptp_mono (stp_ptp i s hs) (by norm_num) le_rfl)
  have h3 := ptp_of (emit_pt (m := m) (h0 := h0) (g := g) (a := a) (w := w) i) rfl (hs_heapOnly _ _ _ _)
  refine ptp_post (ptp_eq (ptp_mono (ptp_seq h1 (ptp_seq h2 h3)) ?_ ?_) ?_) ?_
  · simp
  · simp
  · simp
  · intro mm hm; rw [← strS_K]; exact hm

theorem dec_pt :
    PT decP [(m : ℤ), (g : ℤ), (K : ℤ), (a : ℤ)] (fun mm => HeapAt mm a (encBits w))
      ((List.range g).flatMap fun i => gOut m (bitsNatFast w / GateFields.radix m ^ i % GateFields.radix m))
      (1 + (1 + (1 + (1 + (1 + (2 + g * (2 + ((2 + K * 23) + 28) + 2))))))) ((m + 1).size + 5) := by
  have hRle : GateFields.radix m ≤ 9 * m + 1 := radix_le m
  unfold decP
  refine pt_bind .monus (.var 0) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((m - 1 : ℕ) : ℤ))
    (by ev_tac) ?_ (fun Z mm _ hE _ _ _ => by
      have := envB_mem hE (x := m) (by simp); simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .mul (.var 4) (.lit 9) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := (((m - 1) * 9 : ℕ) : ℤ)) (by ev_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .le (.var 0) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((if m ≤ 1 then 1 else 0 : ℕ) : ℤ))
    (by cmp_tac) ?_ (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; have : (if m ≤ 1 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
      simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 5) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((GateFields.radix m : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app, radix_eq']) ?_
    (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_exists (R := fun h0 mm => mm.heap.length = h0) 0 (fun h0 => ?_) (fun mm _ => ⟨_, rfl⟩)
  refine pt_hlen (x := (h0 : ℤ)) (fun mm hm => by rw [hm.2]) ?_
  have hl := ptp_loop (L := dL m g K a ++ [(h0 : ℤ)]) (.var 1) (by simp [Atom.WS]) rfl (C := g) (by simp [Atom.ev])
    (by simp [rnd, stp, sBody, emitG, gk, TW5.outs, LProg.WS, Atom.WS])
    (fun i => HS a (encBits w) h0 (strP (GateFields.radix m) (bitsNatFast w) K i))
    (fun i => gOut m (bitsNatFast w / GateFields.radix m ^ i % GateFields.radix m))
    (fun _ => 2 + ((2 + K * 23) + 28)) ((m + 1).size + 5) (fun i _ => rnd_ptp i)
  refine pt_mono (pt_weak hl.1 (fun mm hm => ⟨hm.1, ⟨by simp [strP]; omega, fun j hj => by simp [strP] at hj⟩,
    by simp [strP, hm.2]⟩)) (by simp) le_rfl

/-- **The gate word of a code word** (`decode_twin` of the interface). -/
theorem decode_twin : ∃ (T : LProg) (C : ℕ), ∀ (m g K : ℕ) (w : Fin K → ZMod 2) (a : ℕ),
    IsTwin T 4 (fun xs mm => xs = [(m : ℤ), (g : ℤ), (K : ℤ), (a : ℤ)] ∧ HeapAt mm a (encBits w))
      (fun _ _ => encGs (GateFields.decode m g w))
      (fun _ => C * (g + 1) * (K + 1)) (fun _ => (m + 1).size + C) := by
  refine ⟨decP, 40, fun m g K w a => of_pt dec_pt ?_ ?_ (by omega)⟩
  · rw [encGs_decode]
  · have e1 : 1 + (1 + (1 + (1 + (1 + (2 + g * (2 + ((2 + K * 23) + 28) + 2)))))) = 7 + 34 * g + 23 * (g * K) := by
      ring
    have e2 : 40 * (g + 1) * (K + 1) = 40 * (g * K) + 40 * g + 40 * K + 40 := by ring
    rw [e1, e2]; omega

end Dec

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
