import LinearQuerySynthesis.Consistency.ElemJ1V7a

/-! # Theorem J.1 on all phase histories and its named three-traversal circuit -/

namespace LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule
noncomputable section
open Matrix OracleRecords RecordHistory SampledCodeBank RecursiveCircuit RecursiveSchedule RecordPrecision
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192

/-- **The tapes on which some phase history fails** (`ScheduledBank.seed_terminal`, in the notation of
`supplied`): under `ScheduledBank.Mixing C₀`, for a supplied array `X` within the input budget of a
unitary `U`, at most a `2^{-r}` fraction of the `2^{fairBits}` tapes leaves the event
`JoinedHistory.AllPaths` that every phase history of the compiled oracle is accurate. -/
theorem allPaths_count (C₀ n p r : ℕ) (mix : ScheduledBank.Mixing C₀) (X : Data C₀ n p)
    (U : Target C₀ n p) (hU : U∈unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u n p+8) (scheduled C₀ n p).J) :
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let g := ScheduledBank.steps (scheduled C₀ n p) C₀
    let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) X
    2^r * badCount C₀ n p r (fun t => JoinedHistory.AllPaths S
      (GateBank.mixer (C := C) g (GateFactor.front C)) U (PrecisionSchedule.budget (u n p+8)) t) ≤
      2^(RecursiveTape.fairBits C₀ n p r) := by
  intro C g S
  have ub := ScheduledBank.seed_terminal (config n p) C₀ n (u n p) r mix X U hU hin
  rw [← RecursiveTape.denominator]
  exact ub

/--
**The output event on all phase histories**: (i) on every tape
on which all phase histories are accurate (`JoinedHistory.AllPaths`), the output event `event` holds
(no mixing premise); (ii) under `ScheduledBank.Mixing C₀` the count of the tapes on which they are not
(`allPaths_count`). `supplied` is the count of the output event that follows (`supplied_of_allPaths`).
-/
theorem supplied_allPaths {k rank : ℕ} (s : Bilinear.Scheme k rank) (correct : Bilinear.BaseIdentity s)
    (hk : 1<k) (C₀ n p : ℕ)
    (X : Data C₀ n p) (U : Target C₀ n p) (hU : U∈unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u n p+8) (scheduled C₀ n p).J)
    {ε : ℝ} (hp : (1/2:ℝ)^p ≤ ε) :
    let D := scheduled C₀ n p
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let g := ScheduledBank.steps D C₀
    let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) X
    (∀ t : Pipeline.SeedPrefix, t.length = D.J →
      JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
        (PrecisionSchedule.budget (u n p+8)) t →
      event s hk C₀ n p X U ε t) ∧
    ∀ r : ℕ, ScheduledBank.Mixing C₀ →
      2^r * badCount C₀ n p r (fun t => JoinedHistory.AllPaths S
        (GateBank.mixer (C := C) g (GateFactor.front C)) U (PrecisionSchedule.budget (u n p+8)) t) ≤
        2^(RecursiveTape.fairBits C₀ n p r) := by
  intro D C g S
  let _ : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
  let bits := ScheduledBank.seedBits C₀ n
  have prm := parameters C₀ n p
  refine ⟨fun t ht ha => ?_, fun r mix => allPaths_count C₀ n p r mix X U hU hin⟩
  have H := PhysicalBank.accuracy D (u n p+8) n (by omega) g bits X U hU hin
    (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).1)
    (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).2.2.2.1) t
  have G := StageRecordPaths.of_allPaths S t g H prm.terminal prm.stages ha ht
  have er := RecursiveAccuracy.error C PublicDepth.cutoff p (precision n p)
    (show trunc n p≤trunc n p from le_rfl) (Nat.le_add_left _ _)
  exact JointOutputRoot.whole s correct hk g (fill S t) _ prm.circuit X U hU G (er.trans hp)

/-- The statement of `supplied`, re-derived from `supplied_allPaths` (bad-path counting is monotone,
`ElemJ1.count_le'`). -/
theorem supplied_of_allPaths {k rank : ℕ} (s : Bilinear.Scheme k rank) (correct : Bilinear.BaseIdentity s)
    (hk : 1<k) (C₀ n p r : ℕ) (mix : ScheduledBank.Mixing C₀)
    (X : Data C₀ n p) (U : Target C₀ n p) (hU : U∈unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u n p+8) (scheduled C₀ n p).J)
    {ε : ℝ} (hp : (1/2:ℝ)^p ≤ ε) :
    2^r * badCount C₀ n p r (event s hk C₀ n p X U ε) ≤ 2^(RecursiveTape.fairBits C₀ n p r) := by
  obtain ⟨hi, hc⟩ := supplied_allPaths s correct hk C₀ n p X U hU hin hp
  exact (Nat.mul_le_mul_left (2 ^ r) (ElemJ1.count_le' _ _ (scheduled C₀ n p).J _ _ hi
    (scheduled C₀ n p).J [] (by simp))).trans (hc r mix)

end
end LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open Matrix Channels OracleRecords JointOutputSchedule RecursiveSchedule RecordPrecision
  RecordHistory RecursiveCircuit
attribute [local instance] RecursiveCircuit.nzDim
set_option synthInstance.maxSize 8192

/-- The top dimension of the public schedule (stated for `final`, so that the cast from the
walk configuration happens outside the main proof). -/
theorem final_top (C₀ n p : ℕ) : dim (final C₀ n p) (final C₀ n p).J = 2 ^ n :=
  ScheduledBank.top (config n p) C₀ n

/-- The error budget of one output test: `2^{-(p+5)} + e ≤ 2^{-p}/8` when `4 √2 e ≤ 2^{-(p+1)}`. -/
theorem budget_le (p : ℕ) (e x : ℝ) (her : 4 * Real.sqrt 2 * e ≤ (1 / 2 : ℝ) ^ (p + 1))
    (hx : x ≤ (1 / 2 : ℝ) ^ (p + 5) + e) : x ≤ (1 / 2 : ℝ) ^ p / 8 := by
  have e1 : (1 / 2 : ℝ) ^ (p + 1) = (1 / 2 : ℝ) ^ p / 2 := by rw [pow_succ]; ring
  have hp5 : (1 / 2 : ℝ) ^ (p + 5) = (1 / 2 : ℝ) ^ p / 32 := by rw [pow_add]; norm_num; ring
  rw [e1] at her
  rw [hp5] at hx
  have hs2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  have herr : e ≤ 3 * (1 / 2 : ℝ) ^ p / 32 := by
    rcases le_or_gt 0 e with h0 | h0
    · have := mul_le_mul_of_nonneg_right hs2 h0
      nlinarith
    · linarith
  linarith

/-- Clean-block elementary theorem parameterized by any valid public accuracy allocation
`(ν, η, δ)` for `C := final C₀ n (p + 1)`: whenever `localGood g b η ν C.J Xd U` holds on a
bank `b` and `(1 / 2)^(p + 5) + err C PublicDepth.cutoff ν η C.J ≤ (1 / 2)^p / 8`, the clean
block of `ops` between the designated data codes `eD dW` is within `(1 / 2)^p / 8` of `U`. -/
theorem j1_elementary_localGood_of_top (hRz : Elem.RzSynth) (C₀ : ℕ) (hT : TopSpecT C₀) : ∃ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X)),
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        {ν η δ : ℝ} (_ : RecursiveCircuit.Public C PublicDepth.cutoff ν η δ)
        (_ : (1 / 2 : ℝ) ^ (p + 5) + err C PublicDepth.cutoff ν η C.J ≤ (1 / 2 : ℝ) ^ p / 8)
        (b : Bank C) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        localGood g b η ν C.J Xd U →
        ‖(Matrix.of fun a a' => Elem.EOps.eval
            (bitQuery aW (fastBitE s hk b Xd Kh bF)) ops
            (eD dW (final_top C₀ n (p + 1)) a) (eD dW (final_top C₀ n (p + 1)) a')) - U‖ ≤
          (1 / 2 : ℝ) ^ p / 8 := by
  classical
  obtain ⟨crz, ez, hw⟩ := hRz.words
  obtain ⟨cW, kW, hV5⟩ := hT
  obtain ⟨c, k, hc⟩ := counts_poly C₀ cW kW ⌈crz⌉₊ ez
  refine ⟨c, k, fun n p => ?_⟩
  intro D C g
  let _inst : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
  /- the rotation words at precision `ηr = 2^{-(p+5+m)}`, `M ≤ 2^m` -/
  set m : ℕ := Nat.clog 2 (MxB C₀ cW kW n p) with hm
  set ηr : ℝ := (1 / 2 : ℝ) ^ (p + 5 + m) with hηr
  have hη0 : 0 < ηr := by positivity
  have hη1 : ηr ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨wd, hwd, hlen⟩ := hw ηr hη0 hη1
  have hlog : Real.logb 2 (1 / ηr) = ((p + 5 + m : ℕ) : ℝ) := by
    rw [hηr, _root_.one_div_pow, one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  have hmM : m ≤ MxB C₀ cW kW n p := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hLw : ⌈crz * (Real.logb 2 (1 / ηr) + 1) ^ ez⌉₊ ≤ LwB C₀ cW kW ⌈crz⌉₊ ez n p := by
    apply Nat.ceil_le.2
    rw [hlog]
    unfold LwB
    push_cast
    have hmM' : (m : ℝ) ≤ (MxB C₀ cW kW n p : ℝ) := by exact_mod_cast hmM
    calc crz * ((p : ℝ) + 5 + m + 1) ^ ez ≤ (⌈crz⌉₊ : ℝ) * ((p : ℝ) + 5 + m + 1) ^ ez :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
      _ ≤ (⌈crz⌉₊ : ℝ) * ((p : ℝ) + 6 + (MxB C₀ cW kW n p : ℝ)) ^ ez := by
          have h1 : (p : ℝ) + 5 + m + 1 ≤ (p : ℝ) + 6 + (MxB C₀ cW kW n p : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 ez) (by positivity)
  /- the top level of the flagged recursion in elementary gates (`TopSpecT`, at target `2^{-(p+5)}`) -/
  have hεr : ηr * ((MxB C₀ cW kW n p : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 5) := by
    have hMxle : ((MxB C₀ cW kW n p : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) _
    have e1 : ηr = (1 / 2 : ℝ) ^ (p + 5) * (1 / 2 : ℝ) ^ m := by rw [hηr, pow_add]
    have e2 : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [e1]
    calc (1 / 2 : ℝ) ^ (p + 5) * (1 / 2 : ℝ) ^ m * ((MxB C₀ cW kW n p : ℕ) : ℝ)
        ≤ (1 / 2 : ℝ) ^ (p + 5) * (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m := by gcongr
      _ = (1 / 2 : ℝ) ^ (p + 5) := by rw [mul_assoc, e2, mul_one]
  have hV := hV5 n (p + 1) (p + 5) hwd hη0 hη1 hlen
  dsimp only at hV
  obtain ⟨Kh, bF, nR, nP, gc, εt, F, hF, hεt, hwid, hgc, hspec⟩ := hV hεr
  change Kh + bF + nR + nP ≤ MxB C₀ cW kW n p at hwid
  change gc ≤ MxB C₀ cW kW n p * (⌈crz * (Real.logb 2 (1 / ηr) + 1) ^ ez⌉₊ + 1) at hgc
  set nd := RecursiveCircuitF.buildF C F PublicDepth.cutoff g C.J with hnd
  set K : ℕ := C.K₁ + (C.K₂ + (Kh + bF)) with hK
  obtain ⟨WR, WP, i1, i2, i3, i4, NE, ci, cX, e, hread, hz, hce, hnR, hnP, hg⟩ := hspec
  have hN0 : 0 < dim C C.J := Nat.pos_of_neZero _
  have hd : dim C C.J = 2 ^ n := final_top C₀ n (p + 1)
  have hcR0 : 0 < card C C.J := (nd.read (childPort nd.idx nd.z 0)).pos
  have hnum : ∀ y, Elem.wNum cX (NE.E.enc y) < card C C.J := fun y => by
    rw [hread]; exact (nd.read y).isLt
  have hnK : n ≤ C.K₁ := by
    show n ≤ 2 * (n + trunc n (p + 1)) + 2
    omega
  set aw : ℕ := addrW (2 * C.J + 1) (dim C C.J) (card C C.J) with haw
  set nW : ℕ := Fintype.card (WR ⊕ WP) with hnW
  have hpow : ((2 * C.J + 1 + 1) * 8 + 1) * (dim C C.J * card C C.J) ≤ 2 ^ aw :=
    Nat.le_pow_clog (by norm_num) _
  have hcRaw : card C C.J ≤ 2 ^ aw :=
    le_trans (Nat.le_mul_of_pos_left _ hN0) (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hpow)
  /- the data wires -/
  set dW : Fin n ↪ Elem.CW (WR ⊕ WP) K (Elem.AW nW (aw + 1) (Elem.convG nW (aw + 1)) aw) :=
    ⟨fun j => Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))), fun j j' h => by
      have h1 : ci.ι (Fin.castLE hnK j) = ci.ι (Fin.castLE hnK j') := by simpa using h
      exact Fin.castLE_injective hnK (ci.ι.injective h1)⟩ with hdW
  /- the address computation -/
  set cT : Tag C → ℕ := fun t => card C C.J * (0 + dim C C.J * tagIdx (2 * C.J + 1) (some t))
    with hcT
  set cX' : WR → ℕ := fun w => if cX w < 2 ^ aw then cX w else 0 with hcX'
  set cf : WR ⊕ WP → ℕ := Sum.elim cX' 0 with hcf
  set eW : Fin nW ≃ WR ⊕ WP := (Fintype.equivFin _).symm with heW
  have hWd2 : 2 ≤ aw + 1 := by
    rcases Nat.eq_zero_or_pos aw with h0 | h0
    · exfalso
      rw [h0, pow_zero] at hpow
      have h1 : 1 ≤ dim C C.J * card C C.J := Nat.mul_pos hN0 hcR0
      have h2 : 9 * 1 ≤ ((2 * C.J + 1 + 1) * 8 + 1) * (dim C C.J * card C C.J) :=
        Nat.mul_le_mul (by omega) h1
      omega
    · omega
  have hcT_lt : ∀ t, cT t < 2 ^ aw := fun t => by
    have h := addrCode_lt_pow (J := 2 * C.J + 1) (K := 0) (N := dim C C.J)
      (Equiv.refl (Fin (card C C.J)))
      ((0 : Fin 0 → ZMod 2), (some t, ((⟨0, hN0⟩ : Fin (dim C C.J)),
        (⟨0, hcR0⟩ : Fin (card C C.J)))))
    have e1 : addrCode (Equiv.refl (Fin (card C C.J)))
        ((0 : Fin 0 → ZMod 2), (some t, ((⟨0, hN0⟩ : Fin (dim C C.J)),
          (⟨0, hcR0⟩ : Fin (card C C.J))))) = cT t := by
      show 0 + card C C.J * (0 + dim C C.J * tagIdx (2 * C.J + 1) (some t)) = _
      rw [zero_add]
    rw [e1] at h
    exact h
  have hCb : ∀ t, (cT t : ℤ) < 2 ^ (aw + 1 - 1) := fun t => by
    rw [Nat.add_sub_cancel]
    exact_mod_cast hcT_lt t
  have hcfb : ∀ v, (cf v : ℤ) < 2 ^ (aw + 1 - 1) := by
    intro v
    rw [Nat.add_sub_cancel]
    rcases v with w | q
    · show ((if cX w < 2 ^ aw then cX w else 0 : ℕ) : ℤ) < 2 ^ aw
      split_ifs with h
      · exact_mod_cast h
      · exact_mod_cast Nat.two_pow_pos aw
    · show ((0 : ℕ) : ℤ) < 2 ^ aw
      exact_mod_cast Nat.two_pow_pos aw
  set conv : Tag C → Elem.RCirc (Elem.CW (WR ⊕ WP) K
      (Elem.AW nW (aw + 1) (Elem.convG nW (aw + 1)) aw)) := fun t =>
    Elem.convRC K (aw + 1) aw eW cf (cT t) with hconvdef
  have hconv : ∀ t, Elem.ConvSpec (conv t) (Elem.convA K (aw + 1) aw eW cf (cT t)) :=
    fun t => Elem.convRC_spec K aw eW cf (cT t) hWd2 (by omega) hcfb (hCb t)
  have hclen : ∀ t, (conv t).length ≤ 4 * Elem.convG nW (aw + 1) + aw := fun t =>
    Elem.length_convRC_le eW cf (cT t) hWd2 hcfb (hCb t)
  /- the counts -/
  have hAw : aw ≤ RecordRoot.Acap C₀ n (p + 1) := (RecordRoot.sched_address C₀ n (p + 1)).1
  have hnWM : nW ≤ MxB C₀ cW kW n p := by
    rw [hnW, Fintype.card_sum]
    omega
  have hKM : K ≤ C.K₁ + C.K₂ + MxB C₀ cW kW n p := by
    rw [hK]
    omega
  have hGM : Elem.convG nW (aw + 1) ≤
      Elem.convG (MxB C₀ cW kW n p) (RecordRoot.Acap C₀ n (p + 1) + 1) :=
    Elem.convG_mono hnWM (by omega)
  have hX : Fintype.card (Elem.CW (WR ⊕ WP) K (Elem.AW nW (aw + 1) (Elem.convG nW (aw + 1)) aw)) ≤
      WXB C₀ cW kW n p := by
    rw [Elem.card_CW_AW, Nat.add_sub_cancel, ← hnW]
    have h1 : nW * aw ≤ MxB C₀ cW kW n p * RecordRoot.Acap C₀ n (p + 1) := Nat.mul_le_mul hnWM hAw
    show _ ≤ MxB C₀ cW kW n p + ((C.K₁ + C.K₂ + MxB C₀ cW kW n p) +
      (MxB C₀ cW kW n p * RecordRoot.Acap C₀ n (p + 1) +
        (Elem.convG (MxB C₀ cW kW n p) (RecordRoot.Acap C₀ n (p + 1) + 1) +
          RecordRoot.Acap C₀ n (p + 1)))) + 1
    omega
  have hgE : Elem.EOps.gates e ≤ MxB C₀ cW kW n p * (LwB C₀ cW kW ⌈crz⌉₊ ez n p + 1) :=
    hg.trans (hgc.trans (Nat.mul_le_mul_left _ (by omega)))
  have hgates : Elem.EOps.gates (Elem.ecompile conv e) ≤ GXB C₀ cW kW ⌈crz⌉₊ ez n p := by
    have h := Elem.gates_ecompile_le (conv := conv) hclen e
    rw [hce.looks_eq, RecursiveCircuitF.queriesF] at h
    have hq : 28 * C.J + 2 * (2 * FixedTerminal.rounds PublicDepth.cutoff + 1) = QB n := by
      show 28 * PublicDepth.levels n + 2 * (2 * FixedTerminal.rounds PublicDepth.cutoff + 1) = _
      rw [rounds_cutoff]
      rfl
    rw [hq] at h
    have h2 : 2 * (19 * (3 * K + (4 * Elem.convG nW (aw + 1) + aw)) + 7 + K) ≤
        2 * (19 * (3 * (C.K₁ + C.K₂ + MxB C₀ cW kW n p) +
          (4 * Elem.convG (MxB C₀ cW kW n p) (RecordRoot.Acap C₀ n (p + 1) + 1) +
            RecordRoot.Acap C₀ n (p + 1))) + 7 + (C.K₁ + C.K₂ + MxB C₀ cW kW n p)) := by
      omega
    exact h.trans (Nat.add_le_add hgE (Nat.mul_le_mul_left _ h2))
  refine ⟨Kh, bF, Elem.CW (WR ⊕ WP) K (Elem.AW nW (aw + 1) (Elem.convG nW (aw + 1)) aw),
    inferInstance, inferInstance,
    bufAddrW (WR ⊕ WP) K nW (aw + 1) (Elem.convG nW (aw + 1)) aw, dW,
    Elem.ecompile conv e,
    ?_, Elem.looks_amp3Ops dW _,
    look_ecompile_ne conv e, Elem.mem_amp3Ops dW _, ?_, ?_, ?_, ?_⟩
  · rw [Elem.looks_ecompile, hce.looks_eq, RecursiveCircuitF.queriesF]
    exact le_rfl
  · have h3 := Elem.card_ampW dW
    exact h3.trans ((by omega : 3 * Fintype.card (Elem.CW (WR ⊕ WP) K
      (Elem.AW nW (aw + 1) (Elem.convG nW (aw + 1)) aw)) + 9 ≤ 3 * WXB C₀ cW kW n p + 9).trans
        (hc n p).1)
  · exact hgates.trans (hc n p).2.1
  · have h3 := Elem.gates_amp3Ops dW (Elem.ecompile conv e)
    exact h3.trans ((by omega : 3 * Elem.EOps.gates (Elem.ecompile conv e) + 608 * Fintype.card
      (Elem.CW (WR ⊕ WP) K (Elem.AW nW (aw + 1) (Elem.convG nW (aw + 1)) aw)) + 1762 ≤
        3 * GXB C₀ cW kW ⌈crz⌉₊ ez n p + 608 * WXB C₀ cW kW n p + 1762).trans (hc n p).2.2)
  /- the clean-block bound for any valid public accuracy allocation -/
  intro kk rank s hs hk ν η δ hPub herr b Xd U hU good
  -- the oracle
  set Wd : Tag C → ℕ → Fin K → ZMod 2 := fun t v =>
    gWord C.K₁ C.K₂ C.Q (2 ^ C.Bbits) Kh bF (word b C.J Xd t v) with hWd
  set gO : Elem.St (Elem.AW nW (aw + 1) (Elem.convG nW (aw + 1)) aw) × Elem.St (WR ⊕ WP) →
      Fin K → ZMod 2 := fun ax =>
    Elem.oWord (2 * C.J + 1) (dim C C.J) (card C C.J) K Wd fun j => ax.1 (Sum.inr (Sum.inr j))
    with hgO
  have hFo : (fun q : (Fin K → ZMod 2) ×
      (Elem.St (Elem.AW nW (aw + 1) (Elem.convG nW (aw + 1)) aw) × Elem.St (WR ⊕ WP)) =>
      fastBitE s hk b Xd Kh bF (Fin.append q.1 fun j => q.2.1 (Sum.inr (Sum.inr j)))) =
      wordFn gO := by
    funext q
    show oracleN (2 * C.J + 1) (C.K₁ + (C.K₂ + (Kh + bF))) (dim C C.J) (card C C.J) (fun t v =>
      gWord C.K₁ C.K₂ C.Q (2 ^ C.Bbits) Kh bF
        (readWord b (engine b (ExactQArr.fastKernel s hk)) C.J Xd t v)) _ = _
    rw [RecursiveCircuitF.fastBitE_words s hs hk b Xd]
    exact Elem.oracleN_append Wd q.1 _
  -- the oracle on the codes
  have hsum : ∀ (t : Tag C) (y : nd.R), cT t + ∑ i : Fin nW, cf (eW i) *
      (((NE.addClean WP).E.enc y) (eW i)).val =
      Elem.wNum cX (NE.E.enc y) + card C C.J * (0 + dim C C.J * tagIdx (2 * C.J + 1) (some t)) := by
    intro t y
    rw [Equiv.sum_comp eW (fun v => cf v * (((NE.addClean WP).E.enc y) v).val),
      Fintype.sum_sum_type]
    simp only [hcf, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, Elem.NumEnc.addClean_enc]
    have h2 : ∑ w : WR, cX' w * (NE.E.enc y w).val = Elem.wNum cX (NE.E.enc y) := by
      show Elem.wNum cX' (NE.E.enc y) = _
      refine Elem.wNum_le_of _ fun w hw => ?_
      have hb : (NE.E.enc y w).val = 1 := by
        have := ZMod.val_lt (NE.E.enc y w)
        omega
      have hle : cX w ≤ Elem.wNum cX (NE.E.enc y) := by
        have := Finset.single_le_sum (f := fun w' => cX w' * (NE.E.enc y w').val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
        simpa [Elem.wNum, hb] using this
      have hlt : cX w < 2 ^ aw := lt_of_le_of_lt hle ((hnum y).trans_le hcRaw)
      simp [hcX', hlt]
    rw [h2]
    exact add_comm _ _
  have hG : ∀ (t : Tag C) (y : nd.R), gO (Elem.convA K (aw + 1) aw eW cf (cT t)
      ((NE.addClean WP).E.enc y), (NE.addClean WP).E.enc y) =
      RecursiveCircuitF.valuesF nd b Xd t y := by
    intro t y
    have hlt : Elem.wNum cX (NE.E.enc y) +
        card C C.J * (0 + dim C C.J * tagIdx (2 * C.J + 1) (some t)) < 2 ^ aw :=
      addrCode_lt_pow (J := 2 * C.J + 1) (K := 0) (N := dim C C.J)
        (Equiv.refl (Fin (card C C.J)))
        ((0 : Fin 0 → ZMod 2), (some t, ((⟨0, hN0⟩ : Fin (dim C C.J)), (⟨_, hnum y⟩ : Fin _))))
    have hbits : (fun j : Fin aw => Elem.convA K (aw + 1) aw eW cf (cT t)
        ((NE.addClean WP).E.enc y) (Sum.inr (Sum.inr j))) =
        natBits aw (Elem.wNum cX (NE.E.enc y) +
          card C C.J * (0 + dim C C.J * tagIdx (2 * C.J + 1) (some t))) := by
      funext j
      have h := Elem.convA_addr K aw eW cf (cT t) hWd2 (by omega) hcfb
        ((NE.addClean WP).E.enc y) (by rw [hsum]; exact hlt) j
      rw [hsum] at h
      exact h
    have hw := Elem.oWord_addr (J := 2 * C.J + 1) (N := dim C C.J) (cR := card C C.J) (K := K)
      Wd t hN0 (hnum y)
    show Elem.oWord (2 * C.J + 1) (dim C C.J) (card C C.J) K Wd _ = _
    rw [hbits, hw, hread]
    rfl
  have hI := Elem.ecompile_impl hce (RecursiveCircuitF.isUnitaryF F PublicDepth.cutoff g C.J)
    (conv := conv) hconv gO (RecursiveCircuitF.valuesF nd b Xd) hG
  -- the data ports
  set port : Fin (dim C C.J) → nd.R := fun a => childPort nd.idx nd.z a with hport
  have hportI : Function.Injective port := fun a a' h => by
    have := nd.idx.symm.injective h
    simp only [Prod.mk.injEq, Sum.inl.injEq, and_true] at this
    exact this
  set E' := ((NE.addClean WP).E.clean : Elem.Enc nd.R
    (Elem.CW (WR ⊕ WP) K (Elem.AW nW (aw + 1) (Elem.convG nW (aw + 1)) aw))) with hE'
  have hb1 := Elem.block_of_impl hI port hportI
  have hb2 := RecursiveCircuitF.boundF_entries hF g b PublicDepth.cutoff hPub C.J le_rfl
    Xd U hU good
  -- the code of a data value
  have hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))) := fun j => rfl
  have hcode : ∀ a, eD dW hd a = E'.enc (port a) := by
    intro a
    have hu : (a : ℕ) < 2 ^ n := lt_of_lt_of_eq a.2 hd
    have hidx : (nd.idx (port a)).1 = Sum.inl a := by
      simp [hport, childPort]
    have hval : ((Enum.equiv (nd.idx (port a)).1 :
        Fin (Enum.card (Fin (dim C C.J) ⊕ Fin C.L))) : ℕ) = (a : ℕ) := by
      rw [hidx]
      rfl
    funext x
    rw [eD_apply, Elem.dataSplit_symm_zero]
    rcases x with (w | q) | r
    · show _ = NE.E.enc (port a) w
      by_cases hw : ∃ i, ci.ι i = w
      · obtain ⟨i, rfl⟩ := hw
        rw [ci.idx (port a) i, hval]
        by_cases hi : (i : ℕ) < n
        · have hex : ∃ j, dW j = Sum.inl (Sum.inl (ci.ι i)) :=
            ⟨⟨i, hi⟩, by rw [hdWa]; rfl⟩
          rw [dite_eq_left hex]
          have hch : hex.choose = ⟨i, hi⟩ := by
            have h1 := hex.choose_spec
            rw [hdWa] at h1
            have h2 := ci.ι.injective (Sum.inl_injective (Sum.inl_injective h1))
            exact Fin.ext (by simpa using congrArg Fin.val h2)
          rw [hch]
          apply ZMod.val_injective
          rw [natBits_apply, natBits_apply]
          have h2K : 2 ^ n ≤ 2 ^ C.K₁ := Nat.pow_le_pow_right (by norm_num) hnK
          show (a : ℕ) % 2 ^ n / 2 ^ (i : ℕ) % 2 = (a : ℕ) % 2 ^ C.K₁ / 2 ^ (i : ℕ) % 2
          rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (lt_of_lt_of_le hu h2K)]
        · have hnex : ¬ ∃ j, dW j = Sum.inl (Sum.inl (ci.ι i)) := by
            rintro ⟨j, hj⟩
            rw [hdWa] at hj
            have h2 := congrArg Fin.val
              (ci.ι.injective (Sum.inl_injective (Sum.inl_injective hj)))
            simp at h2
            omega
          rw [dite_eq_right hnex]
          apply ZMod.val_injective
          rw [natBits_apply]
          have h2K : 2 ^ n ≤ 2 ^ C.K₁ := Nat.pow_le_pow_right (by norm_num) hnK
          have h2i : 2 ^ n ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hu h2K), Nat.div_eq_of_lt (lt_of_lt_of_le hu h2i)]
          rfl
      · have hnex : ¬ ∃ j, dW j = Sum.inl (Sum.inl w) := by
          rintro ⟨j, hj⟩
          rw [hdWa] at hj
          exact hw ⟨_, Sum.inl_injective (Sum.inl_injective hj)⟩
        rw [dite_eq_right hnex]
        have hrest := ci.rest (port a) (childPort nd.idx nd.z 0)
          (by
            show (nd.idx (nd.idx.symm (Sum.inl a, nd.z))).2 = (nd.idx (nd.idx.symm (Sum.inl 0, nd.z))).2
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]) w (fun j hj => hw ⟨j, hj⟩)
        rw [hrest, hz]
        rfl
    · have hnex : ¬ ∃ j, dW j = Sum.inl (Sum.inr q) := by
        rintro ⟨j, hj⟩
        rw [hdWa] at hj
        simp at hj
      rw [dite_eq_right hnex]
      rfl
    · have hnex : ¬ ∃ j, dW j = Sum.inr r := by
        rintro ⟨j, hj⟩
        rw [hdWa] at hj
        simp at hj
      rw [dite_eq_right hnex]
      rcases r with (k | a) | v <;> rfl
  -- the block
  have hK2 : (Matrix.of fun a a' => Elem.EOps.eval (bitQuery (bufAddrW (WR ⊕ WP) K nW (aw + 1)
      (Elem.convG nW (aw + 1)) aw) (fastBitE s hk b Xd Kh bF)) (Elem.ecompile conv e)
        (eD dW hd a) (eD dW hd a')) =
      Matrix.of fun a a' => Elem.EOps.eval (Elem.qWord (wordFn gO)) (Elem.ecompile conv e)
        (E'.enc (port a)) (E'.enc (port a')) := by
    rw [bitQuery_bufAddrW, Elem.qWordA_eq_qWord, hFo]
    ext a a'
    simp only [Matrix.of_apply, hcode]
  rw [hK2]
  refine (calc ‖(Matrix.of fun a a' => Elem.EOps.eval (Elem.qWord (wordFn gO)) (Elem.ecompile conv e)
        (E'.enc (port a)) (E'.enc (port a'))) - U‖
      ≤ ‖(Matrix.of fun a a' => Elem.EOps.eval (Elem.qWord (wordFn gO)) (Elem.ecompile conv e)
          (E'.enc (port a)) (E'.enc (port a'))) - Matrix.of fun a a' =>
            nd.prog.evalW (RecursiveCircuitF.valuesF nd b Xd) (port a) (port a')‖ +
        ‖(Matrix.of fun a a' => nd.prog.evalW (RecursiveCircuitF.valuesF nd b Xd)
          (port a) (port a')) - U‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 / 2 : ℝ) ^ (p + 5) + err C PublicDepth.cutoff ν η C.J :=
        add_le_add (hb1.trans hεt) hb2).trans herr

/-- Clean-block form of `j1_elementary_allPaths_of_top`: exposes the underlying clean-block
operator-norm bound `≤ (1 / 2)^p / 8` on the designated data wires `dW` directly on every tape
where all phase histories are accurate. -/
theorem j1_elementary_block_of_top (hRz : Elem.RzSynth) (C₀ : ℕ) (hT : TopSpecT C₀) : ∃ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X)),
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd
        (∀ t : Pipeline.SeedPrefix, t.length = D.J →
          JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
            (PrecisionSchedule.budget (u n (p+1) + 8)) t →
          ‖(Matrix.of fun a a' => Elem.EOps.eval
              (bitQuery aW (fastBitE s hk (SampledCodeBank.fill S t) Xd Kh bF)) ops
              (eD dW (final_top C₀ n (p + 1)) a) (eD dW (final_top C₀ n (p + 1)) a')) - U‖ ≤
            (1 / 2 : ℝ) ^ p / 8) ∧
        ∀ r : ℕ, ScheduledBank.Mixing C₀ →
          2^r * badCount C₀ n (p+1) r (fun t =>
            JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
              (PrecisionSchedule.budget (u n (p+1) + 8)) t) ≤
            2^(RecursiveTape.fairBits C₀ n (p+1) r) := by
  obtain ⟨c, k, h⟩ := j1_elementary_localGood_of_top hRz C₀ hT
  refine ⟨c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, i1, i2, aW, dW, ops, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h n p
  refine ⟨Kh, bF, X, i1, i2, aW, dW, ops, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro kk rank s hs hk Xd U hU hin
  let D := scheduled C₀ n (p + 1)
  let C := final C₀ n (p + 1)
  let g := ScheduledBank.steps D C₀
  let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd
  let _ : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
  have prm := parameters C₀ n (p + 1)
  have er := RecursiveAccuracy.error C PublicDepth.cutoff (p + 1)
    (precision n (p + 1)) (show trunc n (p + 1) ≤ trunc n (p + 1) from le_rfl) (Nat.le_add_left _ _)
  have herr := budget_le p _ _ er le_rfl
  refine ⟨fun t ht ha => ?_, fun r mix => ?_⟩
  · have H := PhysicalBank.accuracy D (u n (p + 1) + 8) n (by omega)
      g (ScheduledBank.seedBits C₀ n) Xd U hU hin
      (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n (p + 1)) C₀ n) n i hi).1)
      (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n (p + 1)) C₀ n) n i hi).2.2.2.1) t
    have G := StageRecordPaths.of_allPaths S t g H prm.terminal prm.stages ha ht
    exact h10 s hs hk prm.circuit herr (SampledCodeBank.fill S t) Xd U hU G
  · have ub := ScheduledBank.seed_terminal (config n (p + 1)) C₀ n (u n (p + 1)) r mix Xd U hU hin
    rw [← RecursiveTape.denominator]
    exact ub

/--
**Theorem J.1 in elementary gates on the all-phase-histories event, the three-traversal circuit
named, from the top-level product**: the witnesses of `j1_elementary_of_top` with
`X3 = X ⊕ Elem.Sc dW`, `ι = Elem.inlEmb` and `ops3 = Elem.amp3Ops dW ops`; for every scheme, supplied
array `Xd` and unitary `U` within the input budget, (i) on every tape of length `D.J` on which all phase
histories are accurate the three output tests hold at `2^{-p}`, and (ii) under `ScheduledBank.Mixing C₀`
the tapes on which they are not are at most a `2^{-r}` fraction.
-/
theorem j1_elementary_allPaths_of_top (hRz : Elem.RzSynth) (C₀ : ℕ) (hT : TopSpecT C₀) : ∃ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd
        (∀ t : Pipeline.SeedPrefix, t.length = D.J →
          JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
            (PrecisionSchedule.budget (u n (p+1) + 8)) t →
          usesE (fastBitE s hk (SampledCodeBank.fill S t) Xd Kh bF)
            aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1/2 : ℝ)^p)) ∧
        ∀ r : ℕ, ScheduledBank.Mixing C₀ →
          2^r * badCount C₀ n (p+1) r (fun t =>
            JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
              (PrecisionSchedule.budget (u n (p+1) + 8)) t) ≤
            2^(RecursiveTape.fairBits C₀ n (p+1) r) := by
  obtain ⟨c, k, h⟩ := j1_elementary_block_of_top hRz C₀ hT
  refine ⟨c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, i1, i2, aW, dW, ops, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h n p
  refine ⟨Kh, bF, X, i1, i2, aW, dW, ops, eD dW (final_top C₀ n (p + 1)),
    eD (Elem.dWA dW) (final_top C₀ n (p + 1)),
    dataPort_eD dW _, dataPort_eD (Elem.dWA dW) _, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro kk rank s hs hk Xd U hU hin
  obtain ⟨hi, hc⟩ := h10 s hs hk Xd U hU hin
  exact ⟨fun t ht ha => usesE_of_block (final_top C₀ n (p + 1)) dW aW _ ops U hU (hi t ht ha), hc⟩

/--
**Theorem J.1 in elementary gates, the three-traversal circuit named, from the top-level product**: `j1_elementary_of_top` with `ops3 = Elem.amp3Ops dW ops` on the wires `X ⊕ Elem.Sc dW`,
`ι = Elem.inlEmb`.
-/
theorem j1_elementary_amp3_of_top (hRz : Elem.RzSynth) (C₀ : ℕ) (hT : TopSpecT C₀) : ∃ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (r : ℕ) (_ : ScheduledBank.Mixing C₀) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        2^r * badCount C₀ n (p+1) r (fun t =>
            usesE (fastBitE s hk (SampledCodeBank.fill
              (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1/2 : ℝ)^p)) ≤
          2^(RecursiveTape.fairBits C₀ n (p+1) r) := by
  obtain ⟨c, k, h⟩ := j1_elementary_allPaths_of_top hRz C₀ hT
  refine ⟨c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, i1, i2, aW, dW, ops, e, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h n p
  refine ⟨Kh, bF, X, i1, i2, aW, dW, ops, e, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro kk rank s hs hk r mix Xd U hU hin
  obtain ⟨hi, hc⟩ := h10 s hs hk Xd U hU hin
  exact (Nat.mul_le_mul_left (2 ^ r) (count_le' _ _ (scheduled C₀ n (p + 1)).J _ _ hi
    (scheduled C₀ n (p + 1)).J [] (by simp))).trans (hc r mix)

/-- The target elementary-gate statement follows by using the named circuit as its witness. -/
theorem j1_elementary_of_top (hRz : Elem.RzSynth) (C₀ : ℕ) (hT : TopSpecT C₀) : ∃ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X X3 : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype X3)
      (_ : DecidableEq X3)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ι : X ↪ X3) (ops : List (Elem.EOp Unit 1 X))
      (ops3 : List (Elem.EOp Unit 1 X3))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St X3),
      DataPort dW e ∧ DataPort (dW.trans ι) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks ops3 = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ ops3, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans ι)) ∧
      Fintype.card X3 ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops3 ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (r : ℕ) (_ : ScheduledBank.Mixing C₀) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        2^r * badCount C₀ n (p+1) r (fun t =>
            usesE (fastBitE s hk (SampledCodeBank.fill
              (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW ι ops ops3 e e3 U ((1/2 : ℝ)^p)) ≤
          2^(RecursiveTape.fairBits C₀ n (p+1) r) := by
  obtain ⟨c, k, h⟩ := LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3_of_top hRz C₀ hT
  refine ⟨c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, i1, i2, aW, dW, ops, e, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h n p
  exact ⟨Kh, bF, X, X ⊕ LinearQuerySynthesis.Elem.Sc dW, i1, i2, inferInstance, inferInstance, aW, dW, LinearQuerySynthesis.Elem.inlEmb, ops,
    LinearQuerySynthesis.Elem.amp3Ops dW ops, e, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1
