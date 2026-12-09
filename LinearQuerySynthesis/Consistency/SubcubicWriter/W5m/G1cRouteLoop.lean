import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cRouteSite

set_option autoImplicit false

/-! Supporting definitions and lemmas (`mul_le_one_nat`, `eqN_le`, `x0N_le`, `uN_le`, `SVG_le`, `sumP_le`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute

theorem mul_le_one_nat (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := by
  interval_cases a <;> interval_cases b <;> simp

theorem eqN_le (a b : ℕ) : eqN a b ≤ 1 := by unfold eqN; split_ifs <;> omega

theorem x0N_le (d s I : ℕ) : x0N d s I ≤ 1 := by unfold x0N; split_ifs <;> omega

theorem uN_le (d s I : ℕ) : uN d s I ≤ 1 := by unfold uN; split_ifs <;> omega

theorem SVG_le (d s I J : ℕ) : ∀ n ∈ SVG d s I J, n ≤ 1 := by
  have a := x0N_le d s I
  have b := x0N_le d s J
  have c := uN_le d s I
  have c' := uN_le d s J
  have e1 := eqN_le (iiN d s (i0N d s I)) (iiN d s (i0N d s J))
  have e2 := eqN_le (rN d s I) (rN d s J)
  intro n hn
  simp only [SVG, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | exact mul_le_one_nat _ _ (by omega) (by omega)
    | exact mul_le_one_nat _ _ (mul_le_one_nat _ _ (by omega) (by omega)) (by omega)
    | exact mul_le_one_nat _ _ (mul_le_one_nat _ _ (mul_le_one_nat _ _ (by omega) (by omega)) (by omega)) (by omega)

theorem sumP_le (d s I J : ℕ) : x0N d s I * x0N d s J + (1 - uN d s I) * (1 - uN d s J) ≤ 1 := by
  rcases cls3 d s I with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;>
  rcases cls3 d s J with ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩ <;> simp [a1, a2, b1, b2]

theorem SVP_le (d s I J : ℕ) : ∀ n ∈ SVP d s I J, n ≤ 1 := by
  have a := x0N_le d s I
  have b := x0N_le d s J
  have c := uN_le d s I
  have c' := uN_le d s J
  have e1 := eqN_le (iiN d s (i0N d s I)) (iiN d s (i0N d s J))
  have e2 := eqN_le (rN d s I) (rN d s J)
  have sp := sumP_le d s I J
  intro n hn
  simp only [SVP, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | exact mul_le_one_nat _ _ (by omega) (by omega)
    | exact mul_le_one_nat _ _ (mul_le_one_nat _ _ (by omega) (by omega)) (by omega)

theorem RV_le (d s I : ℕ) (hI : I < d + s + d + (d + s + d)) : ∀ n ∈ RV d s I, n ≤ d + s + d := by
  have hx := i0N_lt' d s I hI
  have hr := rN_le d s I
  have a := x0N_le d s I
  have c := uN_le d s I
  have hii : iiN d s (i0N d s I) ≤ i0N d s I := by unfold iiN; split_ifs <;> omega
  have h1 : rN d s I * (d + s + d) ≤ d + s + d := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with h | h <;> rw [h] <;> omega
  have h2 : (uN d s I - x0N d s I) * d ≤ d := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show uN d s I - x0N d s I ≤ 1 by omega) with h | h <;> rw [h] <;> omega
  have h3 : (1 - uN d s I) * (d + s) ≤ d + s := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show 1 - uN d s I ≤ 1 by omega) with h | h <;> rw [h] <;> omega
  intro n hn
  simp only [RV, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

section Loop

variable (d s W e z o aA aB aC aD aZ : ℕ) (R : Ports d s)

theorem px_G38 (I J : ℕ) (l : List ℤ) :
    px (G38 d s W e z o aA aB aC aD aZ I J ++ l) 14 = I ∧ px (G38 d s W e z o aA aB aC aD aZ I J ++ l) 26 = J := by
  simp [G38, G26, L14, RV, encL, px]

theorem px_G26 (I : ℕ) (l : List ℤ) : px (G26 d s W e z o aA aB aC aD aZ I ++ l) 14 = I := by
  simp [G26, L14, RV, encL, px]

variable (Bc : ℕ) (hB1 : 1 ≤ Bc)
  (hv : ∀ Z, Bc ≤ Z → 8 * (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e) + 8 ≤ 2 ^ Z)

include hv in
theorem hb_of : ∀ Z, Bc ≤ Z → (d + s + (d + s)) * ((d + s + (d + s)) * (W + 1)) < 2 ^ Z := by
  intro Z hZ
  have := hv Z hZ
  have : (d + s + (d + s)) * ((d + s + (d + s)) * (W + 1)) ≤ 16 * (d + s + 1) * (d + s + 1) * (W + 1) := by
    calc (d + s + (d + s)) * ((d + s + (d + s)) * (W + 1)) = 4 * ((d + s) * (d + s)) * (W + 1) := by ring
      _ ≤ 16 * ((d + s + 1) * (d + s + 1)) * (W + 1) := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul (by omega); nlinarith
      _ = _ := by ring
  omega

include hv in
theorem side_lt : ∀ Z, Bc ≤ Z → d + s + d + (d + s + d) < 2 ^ Z := by
  intro Z hZ
  have := hv Z hZ
  have : d + s + d + (d + s + d) ≤ 16 * (d + s + 1) * (d + s + 1) * (W + 1) := by
    calc d + s + d + (d + s + d) ≤ 16 * (d + s + 1) * (d + s + 1) := by nlinarith
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The precondition of a site (level `38`). -/
def P38 (xs : List ℤ) (mm : Mem) : Prop :=
  (∃ I J : ℕ, I < d + s + d + (d + s + d) ∧ J < d + s + d + (d + s + d) ∧ xs = G38 d s W e z o aA aB aC aD aZ I J) ∧
    PortsAt mm W R aA aB aC aD aZ

theorem stepsWS_9 (l : List Step) (hl : l = siteGSt ∨ l = sitePSt) : StepsWS 38 l := by
  rcases hl with rfl | rfl
  · simp only [siteGSt, StepsWS, Atom.WS, and_true]
    and_intros <;> trivial
  · simp only [sitePSt, StepsWS, Atom.WS, and_true]
    and_intros <;> trivial

include hB1 hv in
theorem siteG_twin : IsTwin siteG 38 (P38 d s W e z o aA aB aC aD aZ R)
    (fun xs _ => outG d s W e z o R xs) (fun _ => 9 + (15 + W * 9)) (fun _ => Bc) := by
  have hst := stepsWS_9 siteGSt (Or.inl rfl)
  refine steps_twin siteGSt hst (chainA_twin d s W e z o aA aB aC aD aZ R Bc hB1 (hb_of d s W e Bc hv)) ?_ ?_
  · intro xs mm _ hp
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, hP⟩ := hp
    rw [sched_siteG]
    obtain ⟨a14, a26⟩ := px_G38 d s W e z o aA aB aC aD aZ I J (encL (SVG d s I J))
    obtain ⟨b14, b26⟩ := px_G38 d s W e z o aA aB aC aD aZ I J []
    rw [List.append_nil] at b14 b26
    refine ⟨⟨⟨I, J, hI, hJ, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, hP⟩, ?_, by simp [stepsW, siteGSt],
      le_refl _, stepsAdr_of mm _ 38 _ hst (G38_length d s W e z o aA aB aC aD aZ I J) (by simp [hreads, siteGSt])⟩
    simp only [outG, a14, a26, b14, b26]
  · intro Z xs mm _ hp hB hE _
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, -⟩ := hp
    rw [sched_siteG]
    refine envB_append hE ?_
    have h1 : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
    intro n hn
    have := SVG_le d s I J n hn
    omega

include hB1 hv in
theorem siteP_twin : IsTwin siteP 38 (P38 d s W e z o aA aB aC aD aZ R)
    (fun xs _ => outP d s W e z o R xs) (fun _ => 9 + (12 + W * 9)) (fun _ => Bc) := by
  have hst := stepsWS_9 sitePSt (Or.inr rfl)
  refine steps_twin sitePSt hst (chainP_twin d s W e z o aA aB aC aD aZ R Bc hB1 (hb_of d s W e Bc hv)) ?_ ?_
  · intro xs mm _ hp
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, hP⟩ := hp
    rw [sched_siteP]
    obtain ⟨a14, a26⟩ := px_G38 d s W e z o aA aB aC aD aZ I J (encL (SVP d s I J))
    obtain ⟨b14, b26⟩ := px_G38 d s W e z o aA aB aC aD aZ I J []
    rw [List.append_nil] at b14 b26
    refine ⟨⟨⟨I, J, hI, hJ, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, hP⟩, ?_, by simp [stepsW, sitePSt],
      le_refl _, stepsAdr_of mm _ 38 _ hst (G38_length d s W e z o aA aB aC aD aZ I J) (by simp [hreads, sitePSt])⟩
    simp only [outP, a14, a26, b14, b26]
  · intro Z xs mm _ hp hB hE _
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, -⟩ := hp
    rw [sched_siteP]
    refine envB_append hE ?_
    have h1 : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
    intro n hn
    have := SVP_le d s I J n hn
    omega

variable (site : LProg) (F : ℕ → ℕ → ℕ → ℕ) (Ws : ℕ)
  (hsite : IsTwin site 38 (P38 d s W e z o aA aB aC aD aZ R)
    (fun xs _ => encL ((List.range W).map (F (px xs 14) (px xs 26)))) (fun _ => Ws) (fun _ => Bc))

include hv hsite in
theorem colR_twin : IsTwin (colR site) 27
    (fun xs mm => (∃ I J : ℕ, I < d + s + d + (d + s + d) ∧ J < d + s + d + (d + s + d) ∧
      xs = G26 d s W e z o aA aB aC aD aZ I ++ [(J : ℤ)]) ∧ PortsAt mm W R aA aB aC aD aZ)
    (fun xs _ => encL ((List.range W).map (F (px xs 14) (px xs 26)))) (fun _ => 11 + Ws) (fun _ => Bc) := by
  have hst : StepsWS 27 colRSt := by
    simp only [colRSt, StepsWS, Atom.WS, and_true]
    and_intros <;> trivial
  refine steps_twin colRSt hst hsite ?_ ?_
  · intro xs mm _ hp
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, hP⟩ := hp
    rw [sched_colR]
    obtain ⟨b14, b26⟩ := px_G38 d s W e z o aA aB aC aD aZ I J []
    rw [List.append_nil] at b14 b26
    have c14 := px_G26 d s W e z o aA aB aC aD aZ I [(J : ℤ)]
    have c26 : px (G26 d s W e z o aA aB aC aD aZ I ++ [(J : ℤ)]) 26 = J := by
      simp [G26, L14, RV, encL, px]
    refine ⟨⟨⟨I, J, hI, hJ, rfl⟩, hP⟩, by rw [b14, b26, c14, c26], by simp [stepsW, colRSt], le_refl _,
      stepsAdr_of mm _ 27 _ hst (by simp [G26, L14, RV, encL]) (by simp [hreads, colRSt])⟩
  · intro Z xs mm _ hp hB hE _
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, -⟩ := hp
    rw [sched_colR, G38]
    refine envB_append hE ?_
    have := side_lt d s W e Bc hv Z hB
    intro n hn
    have := RV_le d s J hJ n hn
    omega

include hv hsite in
theorem jLoopR_twin : IsTwin (.loop (av 13) (colR site)) 26
    (fun xs mm => (∃ I : ℕ, I < d + s + d + (d + s + d) ∧ xs = G26 d s W e z o aA aB aC aD aZ I) ∧
      PortsAt mm W R aA aB aC aD aZ)
    (fun xs _ => (List.range (d + s + d + (d + s + d))).flatMap fun J =>
      encL ((List.range W).map (F (px xs 14) J)))
    (fun _ => 2 + (d + s + d + (d + s + d)) * (11 + Ws + 2)) (fun _ => Bc) := by
  have e13 : ∀ I : ℕ, ((av 13).ev (G26 d s W e z o aA aB aC aD aZ I)).toNat = d + s + d + (d + s + d) := by
    intro I; simp [Atom.ev, G26, L14, RV, encL]; omega
  have hS : Stable (fun xs mm => (∃ I : ℕ, I < d + s + d + (d + s + d) ∧ xs = G26 d s W e z o aA aB aC aD aZ I) ∧
      PortsAt mm W R aA aB aC aD aZ) := by
    intro _ _ Q env hp
    obtain ⟨h1, hA, hB, hC, hD, hZ⟩ := hp
    exact ⟨h1, heapAt_run hA Q env, heapAt_run hB Q env, heapAt_run hC Q env, heapAt_run hD Q env,
      heapAt_run hZ Q env⟩
  refine weaken (loopS (B := fun _ => Bc) (av 13) (by show 13 < 26; omega) rfl hS
    (colR_twin d s W e z o aA aB aC aD aZ R Bc hv site F Ws hsite) ?_ (fun _ _ _ _ _ _ => le_refl _))
    (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_refl _)
  · intro xs mm J _ hp hJ
    obtain ⟨⟨I, hI, rfl⟩, hP⟩ := hp
    rw [e13] at hJ
    exact ⟨⟨I, J, hI, hJ, rfl⟩, hP⟩
  · intro xs mm _ hp
    obtain ⟨⟨I, hI, rfl⟩, -⟩ := hp
    rw [e13]
    apply List.flatMap_congr
    intro J _
    have c14 := px_G26 d s W e z o aA aB aC aD aZ I [(J : ℤ)]
    have d14 := px_G26 d s W e z o aA aB aC aD aZ I []
    rw [List.append_nil] at d14
    have c26 : px (G26 d s W e z o aA aB aC aD aZ I ++ [(J : ℤ)]) 26 = J := by
      simp [G26, L14, RV, encL, px]
    rw [c14, c26, d14]
  · intro xs mm _ hp
    obtain ⟨⟨I, hI, rfl⟩, -⟩ := hp
    rw [e13, Finset.sum_const, Finset.card_range, smul_eq_mul]

include hv hsite in
theorem rowR_twin : IsTwin (rowR site) 15
    (fun xs mm => (∃ I : ℕ, I < d + s + d + (d + s + d) ∧ xs = L14 d s W e z o aA aB aC aD aZ ++ [(I : ℤ)]) ∧
      PortsAt mm W R aA aB aC aD aZ)
    (fun xs _ => (List.range (d + s + d + (d + s + d))).flatMap fun J =>
      encL ((List.range W).map (F (px xs 14) J)))
    (fun _ => 11 + (2 + (d + s + d + (d + s + d)) * (11 + Ws + 2))) (fun _ => Bc) := by
  have hst : StepsWS 15 rowRSt := by
    simp only [rowRSt, StepsWS, Atom.WS, and_true]
    and_intros <;> trivial
  refine steps_twin rowRSt hst (jLoopR_twin d s W e z o aA aB aC aD aZ R Bc hv site F Ws hsite) ?_ ?_
  · intro xs mm _ hp
    obtain ⟨⟨I, hI, rfl⟩, hP⟩ := hp
    rw [sched_rowR]
    have d14 := px_G26 d s W e z o aA aB aC aD aZ I []
    rw [List.append_nil] at d14
    have c14 : px (L14 d s W e z o aA aB aC aD aZ ++ [(I : ℤ)]) 14 = I := by simp [L14, encL, px]
    refine ⟨⟨⟨I, hI, rfl⟩, hP⟩, by rw [d14, c14], by simp [stepsW, rowRSt], le_refl _,
      stepsAdr_of mm _ 15 _ hst (by simp [L14, encL]) (by simp [hreads, rowRSt])⟩
  · intro Z xs mm _ hp hB hE _
    obtain ⟨⟨I, hI, rfl⟩, -⟩ := hp
    rw [sched_rowR, G26]
    refine envB_append hE ?_
    have := side_lt d s W e Bc hv Z hB
    intro n hn
    have := RV_le d s I hI n hn
    omega

include hv hsite in
theorem iLoopR_twin : IsTwin (.loop (av 13) (rowR site)) 14
    (fun xs mm => xs = L14 d s W e z o aA aB aC aD aZ ∧ PortsAt mm W R aA aB aC aD aZ)
    (fun _ _ => (List.range (d + s + d + (d + s + d))).flatMap fun I =>
      (List.range (d + s + d + (d + s + d))).flatMap fun J => encL ((List.range W).map (F I J)))
    (fun _ => 2 + (d + s + d + (d + s + d)) * (11 + (2 + (d + s + d + (d + s + d)) * (11 + Ws + 2)) + 2))
    (fun _ => Bc) := by
  have e13 : ((av 13).ev (L14 d s W e z o aA aB aC aD aZ)).toNat = d + s + d + (d + s + d) := by
    simp [Atom.ev, L14, encL]; omega
  have hS : Stable (fun xs mm => xs = L14 d s W e z o aA aB aC aD aZ ∧ PortsAt mm W R aA aB aC aD aZ) := by
    intro _ _ Q env hp
    obtain ⟨h1, hA, hB, hC, hD, hZ⟩ := hp
    exact ⟨h1, heapAt_run hA Q env, heapAt_run hB Q env, heapAt_run hC Q env, heapAt_run hD Q env,
      heapAt_run hZ Q env⟩
  refine weaken (loopS (B := fun _ => Bc) (av 13) (by show 13 < 14; omega) rfl hS
    (rowR_twin d s W e z o aA aB aC aD aZ R Bc hv site F Ws hsite) ?_ (fun _ _ _ _ _ _ => le_refl _))
    (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_refl _)
  · intro xs mm I _ hp hI
    obtain ⟨rfl, hP⟩ := hp
    rw [e13] at hI
    exact ⟨⟨I, hI, rfl⟩, hP⟩
  · intro xs mm _ hp
    obtain ⟨rfl, -⟩ := hp
    rw [e13]
    apply List.flatMap_congr
    intro I _
    have c14 : px (L14 d s W e z o aA aB aC aD aZ ++ [(I : ℤ)]) 14 = I := by simp [L14, encL, px]
    rw [c14]
  · intro xs mm _ hp
    obtain ⟨rfl, -⟩ := hp
    rw [e13, Finset.sum_const, Finset.card_range, smul_eq_mul]

include hv hsite in
/-- **A routed factor, generic in its site.** -/
theorem routeGen_twin : IsTwin (routeP site) 11
    (fun xs mm => xs = [(d : ℤ), (s : ℤ), (W : ℤ), (e : ℤ), (z : ℤ), (o : ℤ), (aA : ℤ), (aB : ℤ), (aC : ℤ), (aD : ℤ),
      (aZ : ℤ)] ∧ PortsAt mm W R aA aB aC aD aZ)
    (fun _ _ => (List.range (d + s + d + (d + s + d))).flatMap fun I =>
      (List.range (d + s + d + (d + s + d))).flatMap fun J => encL ((List.range W).map (F I J)))
    (fun _ => 3 + (2 + (d + s + d + (d + s + d)) * (11 + (2 + (d + s + d + (d + s + d)) * (11 + Ws + 2)) + 2)))
    (fun _ => Bc) := by
  have hst : StepsWS 11 [.b .add (av 0) (av 1), .b .add (av 11) (av 0), .b .add (av 12) (av 12)] := by
    simp only [StepsWS, Atom.WS, and_true]
    and_intros <;> trivial
  have hc : ∀ mm : Mem, sched mm [(d : ℤ), (s : ℤ), (W : ℤ), (e : ℤ), (z : ℤ), (o : ℤ), (aA : ℤ), (aB : ℤ), (aC : ℤ),
      (aD : ℤ), (aZ : ℤ)] [.b .add (av 0) (av 1), .b .add (av 11) (av 0), .b .add (av 12) (av 12)] =
      L14 d s W e z o aA aB aC aD aZ := by
    intro mm
    simp only [sched, Step.val, L14, encL, List.map_cons, List.map_nil, Atom.ev, Op.app, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    rfl
  refine steps_twin _ hst (iLoopR_twin d s W e z o aA aB aC aD aZ R Bc hv site F Ws hsite) ?_ ?_
  · intro xs mm _ hp
    obtain ⟨rfl, hP⟩ := hp
    rw [hc mm]
    exact ⟨⟨rfl, hP⟩, rfl, by simp [stepsW], le_refl _, trivial⟩
  · intro Z xs mm _ hp hB hE _
    obtain ⟨rfl, -⟩ := hp
    rw [hc mm, L14]
    refine envB_append hE ?_
    have := side_lt d s W e Bc hv Z hB
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> omega

end Loop

theorem route_flat {d s : ℕ} (R : Ports d s) (W e z o : ℕ) (f : Idx d s → Idx d s → Entry d s)
    (F : ℕ → ℕ → ℕ → ℕ)
    (hF : ∀ I J t, I < side d s + side d s → J < side d s + side d s → t < W → extPort (route R W e z o f) I J t = F I J t) :
    encPort W (route R W e z o f) = (List.range (d + s + d + (d + s + d))).flatMap fun I =>
      (List.range (d + s + d + (d + s + d))).flatMap fun J => encL ((List.range W).map (F I J)) := by
  rw [encPort_eq]
  apply List.flatMap_congr; intro I hI
  apply List.flatMap_congr; intro J hJ
  congr 1
  apply List.map_congr_left
  intro t ht
  exact hF I J t (List.mem_range.1 hI) (List.mem_range.1 hJ) (List.mem_range.1 ht)

/-- **The first factor, explicit twin (`routeG_twin_explicit`)**. -/
theorem routeG_twin_explicit (d s W e z o : ℕ) (R : Ports d s) (aA aB aC aD aZ : ℕ) :
    IsTwin (routeP siteG) 11 (fun xs m => xs = [(d : ℤ), (s : ℤ), (W : ℤ), (e : ℤ), (z : ℤ), (o : ℤ), (aA : ℤ),
          (aB : ℤ), (aC : ℤ), (aD : ℤ), (aZ : ℤ)] ∧ PortsAt m W R aA aB aC aD aZ)
      (fun _ _ => encPort W (route R W e z o gSite))
      (fun _ => 3 + (2 + (d + s + d + (d + s + d)) * (11 + (2 + (d + s + d + (d + s + d)) *
        (11 + (9 + (15 + W * 9)) + 2)) + 2)))
      (fun _ => (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e).size + 3) := by
  have hv : ∀ Z, (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e).size + 3 ≤ Z →
      8 * (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e) + 8 ≤ 2 ^ Z := fun Z hZ => pow_bound _ 3 Z (le_refl _) hZ
  refine weaken (routeGen_twin d s W e z o aA aB aC aD aZ R _ hv siteG (gV R e z o) (9 + (15 + W * 9))
    (siteG_twin d s W e z o aA aB aC aD aZ R _ (by omega) hv)) (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)
  intro _ _ _ _
  exact (route_flat R W e z o gSite (gV R e z o) (fun I J t hI hJ ht => routeG_val R W e z o I J t hI hJ ht)).symm

/-- **The second factor, explicit twin (`routeP_twin_explicit`)**. -/
theorem routeP_twin_explicit (d s W e z o : ℕ) (R : Ports d s) (aA aB aC aD aZ : ℕ) :
    IsTwin (routeP siteP) 11 (fun xs m => xs = [(d : ℤ), (s : ℤ), (W : ℤ), (e : ℤ), (z : ℤ), (o : ℤ), (aA : ℤ),
          (aB : ℤ), (aC : ℤ), (aD : ℤ), (aZ : ℤ)] ∧ PortsAt m W R aA aB aC aD aZ)
      (fun _ _ => encPort W (route R W e z o pSite))
      (fun _ => 3 + (2 + (d + s + d + (d + s + d)) * (11 + (2 + (d + s + d + (d + s + d)) *
        (11 + (9 + (12 + W * 9)) + 2)) + 2)))
      (fun _ => (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e).size + 3) := by
  have hv : ∀ Z, (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e).size + 3 ≤ Z →
      8 * (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e) + 8 ≤ 2 ^ Z := fun Z hZ => pow_bound _ 3 Z (le_refl _) hZ
  refine weaken (routeGen_twin d s W e z o aA aB aC aD aZ R _ hv siteP (pV R e z o) (9 + (12 + W * 9))
    (siteP_twin d s W e z o aA aB aC aD aZ R _ (by omega) hv)) (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)
  intro _ _ _ _
  exact (route_flat R W e z o pSite (pV R e z o) (fun I J t hI hJ ht => routeP_val R W e z o I J t hI hJ ht)).symm

theorem route_work (d s W : ℕ) (Ws : ℕ) (hW : Ws ≤ 24 + W * 9) :
    3 + (2 + (d + s + d + (d + s + d)) * (11 + (2 + (d + s + d + (d + s + d)) * (11 + Ws + 2)) + 2)) ≤
      700 * ((d + s + 1) * (d + s + 1) * (W + 1)) := by
  have h1 : d + s + d + (d + s + d) ≤ 4 * (d + s + 1) := by omega
  have h2 : 11 + Ws + 2 ≤ 37 * (W + 1) := by omega
  have h3 : (d + s + d + (d + s + d)) * (11 + Ws + 2) ≤ 4 * (d + s + 1) * (37 * (W + 1)) :=
    Nat.mul_le_mul h1 h2
  have h4 : 11 + (2 + (d + s + d + (d + s + d)) * (11 + Ws + 2)) + 2 ≤ 15 * (W + 1) + 148 * (d + s + 1) * (W + 1) := by
    nlinarith
  have h5 : (d + s + d + (d + s + d)) * (11 + (2 + (d + s + d + (d + s + d)) * (11 + Ws + 2)) + 2) ≤
      4 * (d + s + 1) * (15 * (W + 1) + 148 * (d + s + 1) * (W + 1)) := Nat.mul_le_mul h1 h4
  have h6 : 1 ≤ (d + s + 1) * (d + s + 1) * (W + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
