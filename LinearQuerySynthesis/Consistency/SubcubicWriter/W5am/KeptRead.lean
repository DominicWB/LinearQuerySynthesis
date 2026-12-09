import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptStage
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PinGeometry
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Read
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Arith

set_option autoImplicit false

/-!
# Three-field reads, input pins, and scheduled size bounds

* `reads3_twin`: emits the three sequential field reads `frV q0 ++ frV q1 ++ frV q2`.
* `pins3_twin`: emits the flattened `3 * B` output pins `fpV q0 ++ fpV q1 ++ fpV q2`.
* Value and bound lemmas connecting `RecordColumnKept.{inReads, inPins, divs, mods, bigA, aa, zPin, oPin}`
  at every level `i < (final C₀ n p).J` to the public parameters of `partArgs C₀ n p i q`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule BodyTwin ColumnKinds RecordColumnKept W5akF W5akR W5akA

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-! ## 1. `reads3_twin` and `pins3_twin` -/

/-- `[base, W, D0, M0, D1, M1, D2, M2, aR]`: gates of three sequential field reads. -/
def reads3P (Tfr : LProg) : LProg :=
  .count (shiftP (Tfr.call 5 9 [av 0, av 1, av 2, av 3, av 8]) 9 1) <|
  .bind .div (av 9) (al 3) <|
  .bind .add (av 0) (av 10) <|
  .count (shiftP (Tfr.call 5 12 [av 11, av 1, av 4, av 5, av 8]) 12 1) <|
  .bind .div (av 12) (al 3) <|
  .bind .add (av 11) (av 13) <|
  .seq (Tfr.call 5 15 [av 0, av 1, av 2, av 3, av 8]) <|
  .seq (Tfr.call 5 15 [av 11, av 1, av 4, av 5, av 8]) <|
  Tfr.call 5 15 [av 14, av 1, av 6, av 7, av 8]

/-- `[base, W, D0, M0, D1, M1, D2, M2, B, aR]`: concatenated `B`-bit output pins of three sequential reads. -/
def pins3P (Tfr Tfp : LProg) : LProg :=
  .count (shiftP (Tfr.call 5 10 [av 0, av 1, av 2, av 3, av 9]) 10 1) <|
  .bind .div (av 10) (al 3) <|
  .bind .add (av 0) (av 11) <|
  .count (shiftP (Tfr.call 5 13 [av 12, av 1, av 4, av 5, av 9]) 13 1) <|
  .bind .div (av 13) (al 3) <|
  .bind .add (av 12) (av 14) <|
  .seq (Tfp.call 6 16 [av 0, av 1, av 2, av 3, av 8, av 9]) <|
  .seq (Tfp.call 6 16 [av 12, av 1, av 4, av 5, av 8, av 9]) <|
  Tfp.call 6 16 [av 15, av 1, av 6, av 7, av 8, av 9]

theorem reads3_twin : ∃ (T : LProg) (C : ℕ), ∀ (base W D0 M0 D1 M1 D2 M2 aR : ℕ) (reg : List ℕ),
    reg.length = W →
    let g0 := frV base W D0 M0 reg
    let q1 := base + g0.length
    let g1 := frV q1 W D1 M1 reg
    let q2 := q1 + g1.length
    let g2 := frV q2 W D2 M2 reg
    IsTwin T 9 (fun xs m => xs = [(base : ℤ), (W : ℤ), (D0 : ℤ), (M0 : ℤ), (D1 : ℤ), (M1 : ℤ),
        (D2 : ℤ), (M2 : ℤ), (aR : ℤ)] ∧ HeapAt m aR (encL reg))
      (fun _ _ => encGtL (g0 ++ (g1 ++ g2)))
      (fun _ => C * (W + 1) ^ 3)
      (fun _ => (base + 4 * (D0 + M0 + D1 + M1 + D2 + M2) + C * (W + 1) ^ 3).size + C) := by
  obtain ⟨Tq, Cq, hq⟩ := quotT_ex
  obtain ⟨Tr, Cr, hr⟩ := refsT_ex
  obtain ⟨Tm, Cm, hm⟩ := remT_ex
  let K := KF Cq Cr Cm
  let CC := 10 * K + 30
  refine ⟨reads3P (frP Tq Tr Tm), CC, fun base W D0 M0 D1 M1 D2 M2 aR reg hreg => ?_⟩
  dsimp only
  set g0 := frV base W D0 M0 reg with hg0
  set q1 := base + g0.length with hq1
  set g1 := frV q1 W D1 M1 reg with hg1
  set q2 := q1 + g1.length with hq2
  set g2 := frV q2 W D2 M2 reg with hg2
  set W3 := (W + 1) ^ 3 with hW3
  set cap := base + 4 * (D0 + M0 + D1 + M1 + D2 + M2) + CC * W3 with hcap
  set fit := cap.size + CC with hfit
  have hW3pos : 1 ≤ W3 := Nat.one_le_pow _ _ (by omega)
  have hCCW : CC * W3 = 10 * (K * W3) + 30 * W3 := by dsimp [CC]; ring
  have hl0 : 3 * g0.length ≤ K * W3 := by
    have := W5akA.read_len hq hr hm base W D0 M0 reg hreg
    rwa [W5ak.encGtL_length] at this
  have hl1 : 3 * g1.length ≤ K * W3 := by
    have := W5akA.read_len hq hr hm q1 W D1 M1 reg hreg
    rwa [W5ak.encGtL_length] at this
  let H0 : Mem → Prop := fun m => HeapAt m aR (encL reg)
  have hH0 : HM H0 := hm_heapAt _ _
  let E9 : List ℤ := [(base : ℤ), (W : ℤ), (D0 : ℤ), (M0 : ℤ), (D1 : ℤ), (M1 : ℤ), (D2 : ℤ), (M2 : ℤ), (aR : ℤ)]
  let E12 : List ℤ := E9 ++ [((3 * g0.length : ℕ) : ℤ), (g0.length : ℤ), (q1 : ℤ)]
  let E15 : List ℤ := E12 ++ [((3 * g1.length : ℕ) : ℤ), (g1.length : ℤ), (q2 : ℤ)]
  have mkFr : ∀ (k : ℕ) (E : List ℤ) (args : List Atom) (pos D M : ℕ)
      (hpos : pos ≤ base + 2 * (K * W3)) (hDM : D + M ≤ D0 + M0 + D1 + M1 + D2 + M2)
      (hal : args.length = 5) (hws : ∀ a ∈ args, a.WS k) (hlm : TW5.argsLmax args = 0)
      (hev : argVals E args = [(pos : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (aR : ℤ)]),
      IsTwin ((frP Tq Tr Tm).call 5 k args) k (Pin E H0) (fun _ _ => encGtL (frV pos W D M reg))
        (fun _ => K * W3) (fun _ => fit) := by
    intro k E args pos D M hpos hDM hal hws hlm hev
    have hpt : IsTwin (frP Tq Tr Tm) 5 (Pin [(pos : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (aR : ℤ)] H0)
        (fun _ _ => encGtL (frV pos W D M reg)) (fun _ => K * W3) (fun _ => frB Cq Cr Cm pos W D M) :=
      fr_pt hq hr hm pos W D M aR reg hreg
    refine weakC (callP hpt args hal hws (fun m hm => ⟨hev, hm⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
    rw [hlm]
    have s1 : (pos + 4 * D + 4 * M + K * W3).size ≤ cap.size :=
      Nat.size_le_size (by rw [hcap, hCCW]; omega)
    have hKle : K ≤ CC := by dsimp [CC]; omega
    unfold frB; simp only [max_le_iff]; rw [hfit, ← hW3]; dsimp only [K] at s1 hKle; omega
  have hBody : IsTwin (.seq ((frP Tq Tr Tm).call 5 15 [av 0, av 1, av 2, av 3, av 8]) <|
        .seq ((frP Tq Tr Tm).call 5 15 [av 11, av 1, av 4, av 5, av 8]) <|
        (frP Tq Tr Tm).call 5 15 [av 14, av 1, av 6, av 7, av 8])
      15 (Pin E15 H0) (fun _ _ => encGtL (g0 ++ (g1 ++ g2))) (fun _ => 3 * (K * W3)) (fun _ => fit) := by
    have c0 := mkFr 15 E15 [av 0, av 1, av 2, av 3, av 8] base D0 M0 (by omega) (by omega)
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E15, E12, E9])
    have c1 := mkFr 15 E15 [av 11, av 1, av 4, av 5, av 8] q1 D1 M1 (by omega) (by omega)
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E15, E12, E9])
    have c2 := mkFr 15 E15 [av 14, av 1, av 6, av 7, av 8] q2 D2 M2 (by omega) (by omega)
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E15, E12, E9])
    have hs := seqC (hH0.pin E15) c0 (seqC (hH0.pin E15) c1 c2)
    refine weakC hs (fun _ _ _ hp => hp) ?_ (by omega) (by simp)
    simp only [W5ak.encGtL_append, hg0, hg1, hg2]
  have hc2 : ∀ t : ℤ, IsTwin (shiftP ((frP Tq Tr Tm).call 5 12 [av 11, av 1, av 4, av 5, av 8]) 12 1) 13
      (Pin (E12 ++ [t]) H0) (fun _ _ => encGtL g1) (fun _ => K * W3) (fun _ => fit) :=
    shiftP1 (by simp [E12, E9]) (mkFr 12 E12 [av 11, av 1, av 4, av 5, av 8] q1 D1 M1 (by omega) (by omega)
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E12, E9]))
  have h13 : IsTwin (.bind .div (av 12) (al 3) <| .bind .add (av 11) (av 13) <|
        .seq ((frP Tq Tr Tm).call 5 15 [av 0, av 1, av 2, av 3, av 8]) <|
        .seq ((frP Tq Tr Tm).call 5 15 [av 11, av 1, av 4, av 5, av 8]) <|
        (frP Tq Tr Tm).call 5 15 [av 14, av 1, av 6, av 7, av 8])
      13 (Pin (E12 ++ [((encGtL g1).length : ℤ)]) H0) (fun _ _ => encGtL (g0 ++ (g1 ++ g2)))
      (fun _ => 3 * (K * W3) + 2) (fun _ => fit) := by
    rw [W5ak.encGtL_length g1]
    apply weakC (pre := Pin (E12 ++ [((3 * g1.length : ℕ) : ℤ)]) H0) (v := encGtL (g0 ++ (g1 ++ g2)))
    · apply bindP (s := (g1.length : ℤ)) (bV := cap.size)
      · simp [Atom.WS]
      · trivial
      · simp [E12, E9]
      · simp [Atom.ev, E12, E9, Op.app]
      · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCW]; omega)
      apply bindP (s := (q2 : ℤ)) (bV := cap.size)
      · simp [Atom.WS]
      · simp [Atom.WS]
      · simp [E12, E9]
      · simp [Atom.ev, E12, E9, hq2, Op.app]
      · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCW]; omega)
      exact rePin (by simp [E15, E12, E9, List.append_assoc]) hBody
    · exact fun _ _ _ hp => hp
    · rfl
    · omega
    · simp only [max_le_iff]; rw [hfit]; omega
  have hcnt2 := countP hH0 (by simp [E12, E9]) hc2 h13
  have hc1 : ∀ t : ℤ, IsTwin (shiftP ((frP Tq Tr Tm).call 5 9 [av 0, av 1, av 2, av 3, av 8]) 9 1) 10
      (Pin (E9 ++ [t]) H0) (fun _ _ => encGtL g0) (fun _ => K * W3) (fun _ => fit) :=
    shiftP1 (by simp [E9]) (mkFr 9 E9 [av 0, av 1, av 2, av 3, av 8] base D0 M0 (by omega) (by omega)
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E9]))
  have h10 : IsTwin (.bind .div (av 9) (al 3) <| .bind .add (av 0) (av 10) <|
        .count (shiftP ((frP Tq Tr Tm).call 5 12 [av 11, av 1, av 4, av 5, av 8]) 12 1) <|
        .bind .div (av 12) (al 3) <| .bind .add (av 11) (av 13) <|
        .seq ((frP Tq Tr Tm).call 5 15 [av 0, av 1, av 2, av 3, av 8]) <|
        .seq ((frP Tq Tr Tm).call 5 15 [av 11, av 1, av 4, av 5, av 8]) <|
        (frP Tq Tr Tm).call 5 15 [av 14, av 1, av 6, av 7, av 8])
      10 (Pin (E9 ++ [((encGtL g0).length : ℤ)]) H0) (fun _ _ => encGtL (g0 ++ (g1 ++ g2)))
      (fun _ => 4 + K * W3 + (3 * (K * W3) + 2) + 2) (fun _ => fit) := by
    rw [W5ak.encGtL_length g0]
    apply weakC (pre := Pin (E9 ++ [((3 * g0.length : ℕ) : ℤ)]) H0) (v := encGtL (g0 ++ (g1 ++ g2)))
    · apply bindP (s := (g0.length : ℤ)) (bV := cap.size)
      · simp [Atom.WS]
      · trivial
      · simp [E9]
      · simp [Atom.ev, E9, Op.app]
      · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCW]; omega)
      apply bindP (s := (q1 : ℤ)) (bV := cap.size)
      · simp [Atom.WS]
      · simp [Atom.WS]
      · simp [E9]
      · simp [Atom.ev, E9, hq1, Op.app]
      · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCW]; omega)
      exact rePin (by simp [E12, E9]) hcnt2
    · exact fun _ _ _ hp => hp
    · rfl
    · omega
    · simp only [max_le_iff]; rw [hfit]; omega
  have hcnt1 := countP hH0 (by simp [E9]) hc1 h10
  exact weakC hcnt1 (fun _ _ _ hp => hp) rfl (by rw [hCCW]; omega) (by simp)

theorem pins3_twin : ∃ (T : LProg) (C : ℕ), ∀ (base W D0 M0 D1 M1 D2 M2 B aR : ℕ) (reg : List ℕ),
    reg.length = W → 0 < W → 0 < M0 → 0 < M1 → 0 < M2 → M0 ≤ 2 ^ W → M1 ≤ 2 ^ W → M2 ≤ 2 ^ W →
    let g0 := frV base W D0 M0 reg
    let q1 := base + g0.length
    let g1 := frV q1 W D1 M1 reg
    let q2 := q1 + g1.length
    IsTwin T 10 (fun xs m => xs = [(base : ℤ), (W : ℤ), (D0 : ℤ), (M0 : ℤ), (D1 : ℤ), (M1 : ℤ),
        (D2 : ℤ), (M2 : ℤ), (B : ℤ), (aR : ℤ)] ∧ HeapAt m aR (encL reg))
      (fun _ _ => encL (fpV base W D0 M0 B reg ++ (fpV q1 W D1 M1 B reg ++ fpV q2 W D2 M2 B reg)))
      (fun _ => C * ((W + 1) ^ 3 + B))
      (fun _ => (base + 4 * (D0 + M0 + D1 + M1 + D2 + M2) + C * (W + 1) ^ 3).size + C) := by
  obtain ⟨Tq, Cq, hq⟩ := quotT_ex
  obtain ⟨Tr, Cr, hr⟩ := refsT_ex
  obtain ⟨Tm, Cm, hm⟩ := remT_ex
  obtain ⟨Tp, Cp, hp⟩ := remPT_ex
  let K := KF Cq Cr Cm
  let KPc := KP Cq Cr Cp
  let CC := 10 * (K + KPc) + 50
  refine ⟨pins3P (frP Tq Tr Tm) (fpP Tq Tr Tp), CC,
    fun base W D0 M0 D1 M1 D2 M2 B aR reg hreg hW hM0 hM1 hM2 hM0W hM1W hM2W => ?_⟩
  dsimp only
  set g0 := frV base W D0 M0 reg with hg0
  set q1 := base + g0.length with hq1
  set g1 := frV q1 W D1 M1 reg with hg1
  set q2 := q1 + g1.length with hq2
  set W3 := (W + 1) ^ 3 with hW3
  set cap := base + 4 * (D0 + M0 + D1 + M1 + D2 + M2) + CC * W3 with hcap
  set fit := cap.size + CC with hfit
  have hW3pos : 1 ≤ W3 := Nat.one_le_pow _ _ (by omega)
  have hCCW : CC * W3 = 10 * (K * W3) + 10 * (KPc * W3) + 50 * W3 := by dsimp [CC]; ring
  have hl0 : 3 * g0.length ≤ K * W3 := by
    have := W5akA.read_len hq hr hm base W D0 M0 reg hreg
    rwa [W5ak.encGtL_length] at this
  have hl1 : 3 * g1.length ≤ K * W3 := by
    have := W5akA.read_len hq hr hm q1 W D1 M1 reg hreg
    rwa [W5ak.encGtL_length] at this
  let H0 : Mem → Prop := fun m => HeapAt m aR (encL reg)
  have hH0 : HM H0 := hm_heapAt _ _
  let E10 : List ℤ := [(base : ℤ), (W : ℤ), (D0 : ℤ), (M0 : ℤ), (D1 : ℤ), (M1 : ℤ),
    (D2 : ℤ), (M2 : ℤ), (B : ℤ), (aR : ℤ)]
  let E13 : List ℤ := E10 ++ [((3 * g0.length : ℕ) : ℤ), (g0.length : ℤ), (q1 : ℤ)]
  let E16 : List ℤ := E13 ++ [((3 * g1.length : ℕ) : ℤ), (g1.length : ℤ), (q2 : ℤ)]
  have mkFr : ∀ (k : ℕ) (E : List ℤ) (args : List Atom) (pos D M : ℕ)
      (hpos : pos ≤ base + 2 * (K * W3)) (hDM : D + M ≤ D0 + M0 + D1 + M1 + D2 + M2)
      (hal : args.length = 5) (hws : ∀ a ∈ args, a.WS k) (hlm : TW5.argsLmax args = 0)
      (hev : argVals E args = [(pos : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (aR : ℤ)]),
      IsTwin ((frP Tq Tr Tm).call 5 k args) k (Pin E H0) (fun _ _ => encGtL (frV pos W D M reg))
        (fun _ => K * W3) (fun _ => fit) := by
    intro k E args pos D M hpos hDM hal hws hlm hev
    have hpt : IsTwin (frP Tq Tr Tm) 5 (Pin [(pos : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (aR : ℤ)] H0)
        (fun _ _ => encGtL (frV pos W D M reg)) (fun _ => K * W3) (fun _ => frB Cq Cr Cm pos W D M) :=
      fr_pt hq hr hm pos W D M aR reg hreg
    refine weakC (callP hpt args hal hws (fun m hm => ⟨hev, hm⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
    rw [hlm]
    have s1 : (pos + 4 * D + 4 * M + K * W3).size ≤ cap.size :=
      Nat.size_le_size (by rw [hcap, hCCW]; omega)
    have hKle : K ≤ CC := by dsimp [CC]; omega
    unfold frB; simp only [max_le_iff]; rw [hfit, ← hW3]; dsimp only [K] at s1 hKle; omega
  have mkFp : ∀ (args : List Atom) (pos D M : ℕ)
      (hpos : pos ≤ base + 2 * (K * W3)) (hDM : D + M ≤ D0 + M0 + D1 + M1 + D2 + M2)
      (hM : 0 < M) (hMW : M ≤ 2 ^ W)
      (hal : args.length = 6) (hws : ∀ a ∈ args, a.WS 16) (hlm : TW5.argsLmax args = 0)
      (hev : argVals E16 args = [(pos : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (B : ℤ), (aR : ℤ)]),
      IsTwin ((fpP Tq Tr Tp).call 6 16 args) 16 (Pin E16 H0) (fun _ _ => encL (fpV pos W D M B reg))
        (fun _ => KPc * W3 + 10 * B) (fun _ => fit) := by
    intro args pos D M hpos hDM hM hMW hal hws hlm hev
    have hpt : IsTwin (fpP Tq Tr Tp) 6 (Pin [(pos : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (B : ℤ), (aR : ℤ)] H0)
        (fun _ _ => encL (fpV pos W D M B reg)) (fun _ => KPc * W3 + 10 * B) (fun _ => fpB Cq Cr Cp pos W D M) :=
      fp_pt hq hr hp pos W D M B aR reg hreg hW hM hMW
    refine weakC (callP hpt args hal hws (fun m hm => ⟨hev, hm⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
    rw [hlm]
    have s1 : (pos + 4 * D + 4 * M + KPc * W3).size ≤ cap.size :=
      Nat.size_le_size (by rw [hcap, hCCW]; omega)
    have hKPle : KPc ≤ CC := by dsimp [CC]; omega
    unfold fpB; simp only [max_le_iff]; rw [hfit, ← hW3]; dsimp only [KPc] at s1 hKPle; omega
  have hBody : IsTwin (.seq ((fpP Tq Tr Tp).call 6 16 [av 0, av 1, av 2, av 3, av 8, av 9]) <|
        .seq ((fpP Tq Tr Tp).call 6 16 [av 12, av 1, av 4, av 5, av 8, av 9]) <|
        (fpP Tq Tr Tp).call 6 16 [av 15, av 1, av 6, av 7, av 8, av 9])
      16 (Pin E16 H0) (fun _ _ => encL (fpV base W D0 M0 B reg ++ (fpV q1 W D1 M1 B reg ++ fpV q2 W D2 M2 B reg)))
      (fun _ => 3 * (KPc * W3 + 10 * B)) (fun _ => fit) := by
    have c0 := mkFp [av 0, av 1, av 2, av 3, av 8, av 9] base D0 M0 (by omega) (by omega) hM0 hM0W
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E16, E13, E10])
    have c1 := mkFp [av 12, av 1, av 4, av 5, av 8, av 9] q1 D1 M1 (by omega) (by omega) hM1 hM1W
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E16, E13, E10])
    have c2 := mkFp [av 15, av 1, av 6, av 7, av 8, av 9] q2 D2 M2 (by omega) (by omega) hM2 hM2W
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E16, E13, E10])
    have hs := seqC (hH0.pin E16) c0 (seqC (hH0.pin E16) c1 c2)
    refine weakC hs (fun _ _ _ hp => hp) ?_ (by omega) (by simp)
    simp only [encL_append]
  have hc2 : ∀ t : ℤ, IsTwin (shiftP ((frP Tq Tr Tm).call 5 13 [av 12, av 1, av 4, av 5, av 9]) 13 1) 14
      (Pin (E13 ++ [t]) H0) (fun _ _ => encGtL g1) (fun _ => K * W3) (fun _ => fit) :=
    shiftP1 (by simp [E13, E10]) (mkFr 13 E13 [av 12, av 1, av 4, av 5, av 9] q1 D1 M1 (by omega) (by omega)
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E13, E10]))
  have h14 : IsTwin (.bind .div (av 13) (al 3) <| .bind .add (av 12) (av 14) <|
        .seq ((fpP Tq Tr Tp).call 6 16 [av 0, av 1, av 2, av 3, av 8, av 9]) <|
        .seq ((fpP Tq Tr Tp).call 6 16 [av 12, av 1, av 4, av 5, av 8, av 9]) <|
        (fpP Tq Tr Tp).call 6 16 [av 15, av 1, av 6, av 7, av 8, av 9])
      14 (Pin (E13 ++ [((encGtL g1).length : ℤ)]) H0)
      (fun _ _ => encL (fpV base W D0 M0 B reg ++ (fpV q1 W D1 M1 B reg ++ fpV q2 W D2 M2 B reg)))
      (fun _ => 3 * (KPc * W3 + 10 * B) + 2) (fun _ => fit) := by
    rw [W5ak.encGtL_length g1]
    apply weakC (pre := Pin (E13 ++ [((3 * g1.length : ℕ) : ℤ)]) H0)
      (v := encL (fpV base W D0 M0 B reg ++ (fpV q1 W D1 M1 B reg ++ fpV q2 W D2 M2 B reg)))
    · apply bindP (s := (g1.length : ℤ)) (bV := cap.size)
      · simp [Atom.WS]
      · trivial
      · simp [E13, E10]
      · simp [Atom.ev, E13, E10, Op.app]
      · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCW]; omega)
      apply bindP (s := (q2 : ℤ)) (bV := cap.size)
      · simp [Atom.WS]
      · simp [Atom.WS]
      · simp [E13, E10]
      · simp [Atom.ev, E13, E10, hq2, Op.app]
      · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCW]; omega)
      exact rePin (by simp [E16, E13, E10, List.append_assoc]) hBody
    · exact fun _ _ _ hp => hp
    · rfl
    · omega
    · simp only [max_le_iff]; rw [hfit]; omega
  have hcnt2 := countP hH0 (by simp [E13, E10]) hc2 h14
  have hc1 : ∀ t : ℤ, IsTwin (shiftP ((frP Tq Tr Tm).call 5 10 [av 0, av 1, av 2, av 3, av 9]) 10 1) 11
      (Pin (E10 ++ [t]) H0) (fun _ _ => encGtL g0) (fun _ => K * W3) (fun _ => fit) :=
    shiftP1 (by simp [E10]) (mkFr 10 E10 [av 0, av 1, av 2, av 3, av 9] base D0 M0 (by omega) (by omega)
      rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax]) (by simp [argVals, Atom.ev, E10]))
  have h11 : IsTwin (.bind .div (av 10) (al 3) <| .bind .add (av 0) (av 11) <|
        .count (shiftP ((frP Tq Tr Tm).call 5 13 [av 12, av 1, av 4, av 5, av 9]) 13 1) <|
        .bind .div (av 13) (al 3) <| .bind .add (av 12) (av 14) <|
        .seq ((fpP Tq Tr Tp).call 6 16 [av 0, av 1, av 2, av 3, av 8, av 9]) <|
        .seq ((fpP Tq Tr Tp).call 6 16 [av 12, av 1, av 4, av 5, av 8, av 9]) <|
        (fpP Tq Tr Tp).call 6 16 [av 15, av 1, av 6, av 7, av 8, av 9])
      11 (Pin (E10 ++ [((encGtL g0).length : ℤ)]) H0)
      (fun _ _ => encL (fpV base W D0 M0 B reg ++ (fpV q1 W D1 M1 B reg ++ fpV q2 W D2 M2 B reg)))
      (fun _ => 4 + K * W3 + (3 * (KPc * W3 + 10 * B) + 2) + 2) (fun _ => fit) := by
    rw [W5ak.encGtL_length g0]
    apply weakC (pre := Pin (E10 ++ [((3 * g0.length : ℕ) : ℤ)]) H0)
      (v := encL (fpV base W D0 M0 B reg ++ (fpV q1 W D1 M1 B reg ++ fpV q2 W D2 M2 B reg)))
    · apply bindP (s := (g0.length : ℤ)) (bV := cap.size)
      · simp [Atom.WS]
      · trivial
      · simp [E10]
      · simp [Atom.ev, E10, Op.app]
      · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCW]; omega)
      apply bindP (s := (q1 : ℤ)) (bV := cap.size)
      · simp [Atom.WS]
      · simp [Atom.WS]
      · simp [E10]
      · simp [Atom.ev, E10, hq1, Op.app]
      · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCW]; omega)
      exact rePin (by simp [E13, E10]) hcnt2
    · exact fun _ _ _ hp => hp
    · rfl
    · omega
    · simp only [max_le_iff]; rw [hfit]; omega
  have hcnt1 := countP hH0 (by simp [E10]) hc1 h11
  refine weakC hcnt1 (fun _ _ _ hp => hp) rfl ?_ (by simp)
  have hCCtot : CC * (W3 + B) = 10 * (K * W3) + 10 * (KPc * W3) + 50 * W3 + CC * B := by dsimp [CC]; ring
  have hB30 : 30 * B ≤ CC * B := Nat.mul_le_mul_right B (by dsimp [CC]; omega)
  omega

/-! ## 2. Scheduled configuration value and bound lemmas for `RecordColumnKept` -/

theorem zPin_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) : zPin C es i = 0 := rfl
theorem oPin_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) : oPin C es i = 1 := rfl

theorem kept_regPins_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) :
    RecordRowKinds.regPins C es i = (List.range (AssembledBit.W C)).map fun t => (AssembledBit.W C + 2) + 1 * t := by
  change cRegP C es i = _
  rw [cRegP_eq]
  apply List.map_congr_left
  intro t _; omega

theorem kept_divs_eq (C : Config) (i : ℕ) :
    RecordColumnKept.divs C i 0 = FieldRead.Div.target C i ∧
      RecordColumnKept.divs C i 1 = FieldRead.Div.wct C i ∧
      RecordColumnKept.divs C i 2 = lDiv C i := ⟨rfl, rfl, rfl⟩

theorem kept_mods_eq (C : Config) (i : ℕ) :
    RecordColumnKept.mods C i 0 = dim C (i + 1) + C.L ∧
      RecordColumnKept.mods C i 1 = C.Q ∧
      RecordColumnKept.mods C i 2 = 2 ^ C.K₁ := ⟨tgt_eq C i, rfl, rfl⟩

private theorem reads_zero (W : ℕ) (ds ms : ℕ → ℕ) (reg : List ℕ) (q : ℕ) :
    RecordRowKinds.reads W ds ms reg q 0 = [] := rfl

private theorem reads_succ (W : ℕ) (ds ms : ℕ → ℕ) (reg : List ℕ) (q k : ℕ) :
    RecordRowKinds.reads W ds ms reg q (k + 1) =
      RecordRowKinds.reads W ds ms reg q k ++
        FieldRead.gates (q + (RecordRowKinds.reads W ds ms reg q k).length) W (ds k) (ms k) reg := rfl

private theorem readPins_eq (W B : ℕ) (ds ms : ℕ → ℕ) (reg : List ℕ) (q j : ℕ) :
    RecordRowKinds.readPins W B ds ms reg q j =
      FieldRead.pins (q + (RecordRowKinds.reads W ds ms reg q j).length) W (ds j) (ms j) B reg := rfl

private theorem kept_inReads_cfg (C : Config) [NeZero C.Q] (es : ℕ → ℕ) (i q : ℕ) (hi : i < C.J) :
    let reg := RecordRowKinds.regPins C es i
    let W := AssembledBit.W C
    let g0 := frV q W (FieldRead.Div.target C i) (dim C (i + 1) + C.L) reg
    let q1 := q + g0.length
    let g1 := frV q1 W (FieldRead.Div.wct C i) C.Q reg
    let q2 := q1 + g1.length
    let g2 := frV q2 W (lDiv C i) (2 ^ C.K₁) reg
    inReads C es i q = g0 ++ (g1 ++ g2) := by
  intro reg W g0 q1 g1 q2 g2
  obtain ⟨hb0, hb1, hb2⟩ := W5akP.bits_reads C i hi
  have h0 : FieldRead.gates q W (divs C i 0) (mods C i 0) reg = g0 := by
    rw [show divs C i 0 = FieldRead.Div.target C i from rfl,
      show mods C i 0 = Enum.card (TgtT C i) from rfl,
      fr_gates hb0, tgt_eq C i]; rfl
  have h1 : FieldRead.gates q1 W (divs C i 1) (mods C i 1) reg = g1 := by
    rw [show divs C i 1 = FieldRead.Div.wct C i from rfl,
      show mods C i 1 = C.Q from rfl, fr_gates hb1]; rfl
  have h2 : FieldRead.gates q2 W (divs C i 2) (mods C i 2) reg = g2 := by
    rw [show divs C i 2 = lDiv C i from rfl,
      show mods C i 2 = 2 ^ C.K₁ from rfl, fr_gates hb2]; rfl
  have hr1 : RecordRowKinds.reads W (divs C i) (mods C i) reg q 1 = g0 := by
    rw [reads_succ, reads_zero, List.length_nil, Nat.add_zero, List.nil_append, h0]
  have hr2 : RecordRowKinds.reads W (divs C i) (mods C i) reg q 2 = g0 ++ g1 := by
    rw [reads_succ, hr1, h1]
  change RecordRowKinds.reads W (divs C i) (mods C i) reg q 3 = _
  rw [reads_succ, hr2, List.length_append, show q + (g0.length + g1.length) = q2 by omega, h2, List.append_assoc]

theorem kept_inReads_eq (C₀ n p i q : ℕ) (hi : i < (final C₀ n p).J) :
    let C := final C₀ n p
    let es := exponent C₀ n p
    let reg := RecordRowKinds.regPins C es i
    let W := AssembledBit.W C
    let g0 := frV q W (FieldRead.Div.target C i) (dim C (i + 1) + C.L) reg
    let q1 := q + g0.length
    let g1 := frV q1 W (FieldRead.Div.wct C i) C.Q reg
    let q2 := q1 + g1.length
    let g2 := frV q2 W (lDiv C i) (2 ^ C.K₁) reg
    inReads C es i q = g0 ++ (g1 ++ g2) :=
  kept_inReads_cfg (final C₀ n p) (exponent C₀ n p) i q hi

private theorem kept_inPins_cfg (C : Config) [NeZero C.Q] (es : ℕ → ℕ) (i q : ℕ) (hi : i < C.J) :
    let reg := RecordRowKinds.regPins C es i
    let W := AssembledBit.W C
    let g0 := frV q W (FieldRead.Div.target C i) (dim C (i + 1) + C.L) reg
    let q1 := q + g0.length
    let g1 := frV q1 W (FieldRead.Div.wct C i) C.Q reg
    let q2 := q1 + g1.length
    inPins C es i q =
      fpV q W (FieldRead.Div.target C i) (dim C (i + 1) + C.L) (WL C i) reg ++
      (fpV q1 W (FieldRead.Div.wct C i) C.Q (WL C i) reg ++
       fpV q2 W (lDiv C i) (2 ^ C.K₁) (WL C i) reg) := by
  intro reg W g0 q1 g1 q2
  obtain ⟨hb0, hb1, hb2⟩ := W5akP.bits_reads C i hi
  have hg0 : FieldRead.gates q W (divs C i 0) (mods C i 0) reg = g0 := by
    rw [show divs C i 0 = FieldRead.Div.target C i from rfl,
      show mods C i 0 = Enum.card (TgtT C i) from rfl, fr_gates hb0, tgt_eq C i]; rfl
  have hg1 : FieldRead.gates q1 W (divs C i 1) (mods C i 1) reg = g1 := by
    rw [show divs C i 1 = FieldRead.Div.wct C i from rfl,
      show mods C i 1 = C.Q from rfl, fr_gates hb1]; rfl
  have hr1 : RecordRowKinds.reads W (divs C i) (mods C i) reg q 1 = g0 := by
    rw [reads_succ, reads_zero, List.length_nil, Nat.add_zero, List.nil_append, hg0]
  have hr2 : RecordRowKinds.reads W (divs C i) (mods C i) reg q 2 = g0 ++ g1 := by
    rw [reads_succ, hr1, hg1]
  have hp0 : RecordRowKinds.readPins W (WL C i) (divs C i) (mods C i) reg q 0 =
      fpV q W (FieldRead.Div.target C i) (dim C (i + 1) + C.L) (WL C i) reg := by
    rw [readPins_eq, reads_zero, List.length_nil, Nat.add_zero,
      show divs C i 0 = FieldRead.Div.target C i from rfl,
      show mods C i 0 = Enum.card (TgtT C i) from rfl, fr_pins hb0, tgt_eq C i]; rfl
  have hp1 : RecordRowKinds.readPins W (WL C i) (divs C i) (mods C i) reg q 1 =
      fpV q1 W (FieldRead.Div.wct C i) C.Q (WL C i) reg := by
    rw [readPins_eq, hr1,
      show divs C i 1 = FieldRead.Div.wct C i from rfl,
      show mods C i 1 = C.Q from rfl, fr_pins hb1]; rfl
  have hp2 : RecordRowKinds.readPins W (WL C i) (divs C i) (mods C i) reg q 2 =
      fpV q2 W (lDiv C i) (2 ^ C.K₁) (WL C i) reg := by
    rw [readPins_eq, hr2, List.length_append, show q + (g0.length + g1.length) = q2 by omega,
      show divs C i 2 = lDiv C i from rfl, show mods C i 2 = 2 ^ C.K₁ from rfl, fr_pins hb2]; rfl
  unfold inPins
  rw [flat_of_len (WL C i) 3 _ (fun j _ => by rw [readPins_eq]; unfold FieldRead.pins; exact WiredScreen.resize_length _ _)]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_singleton,
    List.append_assoc]
  exact congrArg₂ (· ++ ·) hp0 (congrArg₂ (· ++ ·) hp1 hp2)

theorem kept_inPins_eq (C₀ n p i q : ℕ) (hi : i < (final C₀ n p).J) :
    let C := final C₀ n p
    let es := exponent C₀ n p
    let reg := RecordRowKinds.regPins C es i
    let W := AssembledBit.W C
    let g0 := frV q W (FieldRead.Div.target C i) (dim C (i + 1) + C.L) reg
    let q1 := q + g0.length
    let g1 := frV q1 W (FieldRead.Div.wct C i) C.Q reg
    let q2 := q1 + g1.length
    inPins C es i q =
      fpV q W (FieldRead.Div.target C i) (dim C (i + 1) + C.L) (WL C i) reg ++
      (fpV q1 W (FieldRead.Div.wct C i) C.Q (WL C i) reg ++
       fpV q2 W (lDiv C i) (2 ^ C.K₁) (WL C i) reg) :=
  kept_inPins_cfg (final C₀ n p) (exponent C₀ n p) i q hi

theorem dim_le_succ (C : Config) (i : ℕ) : dim C i ≤ dim C (i + 1) := by
  change dimR C.d₀ C.drop i ≤ dimR C.d₀ C.drop i + C.drop (i + 1); omega

theorem dd_pos (C : Config) (i : ℕ) : 1 ≤ dd C i := by
  have h1 : 1 ≤ dim C i := dim_pos C i
  change 1 ≤ (C.L + 1) * dim C i
  exact Nat.mul_pos (by omega) h1

theorem bigA_lt_pow (C₀ n p i : ℕ) (hi : i < (final C₀ n p).J) :
    let C := final C₀ n p
    bigA C i < 2 ^ (AssembledBit.D C + C.Bbits + C.L + 10) := by
  intro C
  obtain ⟨_, hm0, _, hm1, _, hm2⟩ := reads_le C i
  have hcard : card C (i + 1) ≤ 2 ^ AssembledBit.D C := card_le hi
  have hdim_le : dim C i ≤ dim C (i + 1) := dim_le_succ C i
  have hdim_sum : dim C i + C.drop (i + 1) = dim C (i + 1) := rfl
  set S := AssembledBit.D C + C.Bbits + C.L with hS
  have hP0 : 2 ^ AssembledBit.D C ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPB : 2 ^ C.Bbits ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : C.L + 1 ≤ 2 ^ (C.L + 1) := le_of_lt Nat.lt_two_pow_self
  have hdd : dd C i ≤ 2 ^ (AssembledBit.D C + C.L + 1) := by
    change (C.L + 1) * dim C i ≤ _
    calc (C.L + 1) * dim C i ≤ 2 ^ (C.L + 1) * 2 ^ AssembledBit.D C := Nat.mul_le_mul hL (by omega)
      _ = 2 ^ (AssembledBit.D C + C.L + 1) := by rw [← pow_add]; congr 1; omega
  have hddS : dd C i ≤ 2 * 2 ^ S := by
    have : AssembledBit.D C + C.L + 1 ≤ S + 1 := by omega
    calc dd C i ≤ 2 ^ (AssembledBit.D C + C.L + 1) := hdd
      _ ≤ 2 ^ (S + 1) := Nat.pow_le_pow_right (by norm_num) this
      _ = 2 * 2 ^ S := by rw [pow_succ]; ring
  have hS10 : 2 ^ (S + 10) = 1024 * 2 ^ S := by rw [pow_add]; ring
  have hSpos : 1 ≤ 2 ^ S := Nat.one_le_two_pow
  unfold bigA
  rw [hdim_sum, show AssembledBit.D C + C.Bbits + C.L + 10 = S + 10 by omega, hS10]
  omega

theorem aa_bound (C₀ n p i : ℕ) (hi : i < (final C₀ n p).J) :
    let C := final C₀ n p
    aa C i ≤ AssembledBit.D C + C.Bbits + C.L + C.K₂ + 10 ∧
      aa C i ≤ 4 * tailSmall C₀ n p i + 10 ∧
      wa (aa C i) ≤ 25000 * (tailSmall C₀ n p i + 1) := by
  intro C
  have hbig := bigA_lt_pow C₀ n p i hi
  have hsz : (bigA C i).size ≤ AssembledBit.D C + C.Bbits + C.L + 10 := Nat.size_le.mpr hbig
  have haa : aa C i ≤ AssembledBit.D C + C.Bbits + C.L + C.K₂ + 10 := by unfold aa; omega
  have hts : AssembledBit.D C + C.Bbits + C.L + C.K₂ ≤ 4 * tailSmall C₀ n p i := by
    unfold tailSmall; dsimp only [C]; omega
  refine ⟨haa, by omega, ?_⟩
  unfold wa; omega


end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis
