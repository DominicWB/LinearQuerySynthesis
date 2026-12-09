import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Mid

set_option autoImplicit false

/-! Supporting definitions and lemmas (`sm`, `levelBits`, `pArgs`, `alen_int`, `radix_int`, `sm_int`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5 G5Iter

/-- The letter flag: `0` below two qubits, else `1`. -/
def sm (m : ℕ) : ℕ := if m < 2 then 0 else 1

/-- The bits of the `R` seeds of a level on the tape. -/
def levelBits (m g K P₂ R : ℕ) (seeds : ℕ → ℕ) : List ℤ :=
  (List.range R).flatMap fun c => bitsOf K (seedVal (P₂ / alen m ^ g * alen m ^ g) (alen m ^ g) g (alen m)
    (GateFields.radix m) (sm m) (seeds c))

/-- The parameters of a level on the tape. -/
def pArgs (m g R K P₂ base : ℕ) : List ℤ := [(m : ℤ), (g : ℤ), (R : ℤ), (K : ℤ), (P₂ : ℤ), (base : ℤ)]

theorem alen_int (m : ℕ) :
    (1 - (if (m : ℤ) < 2 then (1 : ℤ) else 0)) * (((m : ℤ) - 1) * 11) + (if (m : ℤ) < 2 then (1 : ℤ) else 0) =
      ((alen m : ℕ) : ℤ) := by
  unfold alen
  by_cases h : m < 2
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h]; push_cast; ring
  · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h]; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring

theorem radix_int (m : ℕ) :
    (1 - (if (m : ℤ) < 2 then (1 : ℤ) else 0)) * (((m : ℤ) - 1) * 9) + (if (m : ℤ) < 2 then (1 : ℤ) else 0) =
      ((GateFields.radix m : ℕ) : ℤ) := by
  unfold GateFields.radix
  by_cases h : m < 2
  · rw [ite_eq_left (by exact_mod_cast h)]
    rw [show 9 * (m - 1) = 0 by omega]; simp
  · rw [ite_eq_right (by exact_mod_cast h), show max 1 (9 * (m - 1)) = 9 * (m - 1) by omega]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring

theorem sm_int (m : ℕ) : 1 - (if (m : ℤ) < 2 then (1 : ℤ) else 0) = ((sm m : ℕ) : ℤ) := by
  unfold sm
  by_cases h : m < 2
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h]; simp
  · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h]; simp

theorem top_range_map (Hh : List ℤ) (f : ℕ → ℤ) (g : ℕ) :
    (Hh ++ (List.range (g + 1)).map f).getD ((((Hh ++ (List.range (g + 1)).map f).length : ℤ) - 1).toNat) 0 =
      f g := by
  rw [List.range_succ, List.map_append, ← List.append_assoc, List.map_singleton]
  exact top_snoc _ _

theorem div_cast (a b : ℕ) : (a : ℤ) / (b : ℤ) = ((a / b : ℕ) : ℤ) := by norm_cast

theorem mul_cast (a b : ℕ) : (a : ℤ) * (b : ℤ) = ((a * b : ℕ) : ℤ) := by norm_cast

theorem add_cast (a b : ℕ) : (a : ℤ) + (b : ℤ) = ((a + b : ℕ) : ℤ) := by norm_cast

theorem sm_le (m : ℕ) : sm m ≤ 1 := by unfold sm; split_ifs <;> omega

/-- The body of the seed loop of `presentP2`. -/
def seedBody : LProg :=
  .bind .add (av 5) (av 20) (seedStep.call 8 22 [av 19, av 17, av 1, av 11, av 14, av 7, av 3, av 21])

/-- The seed loop of `presentP2`. -/
def seedLoop : LProg := .loop (av 2) seedBody

theorem presentP2_eq : presentP2 =
    .seq (.out (av 2))
    (.bind .lt (av 0) (al 2) (.bind .sub (al 1) (av 6) (.bind .sub (av 0) (al 1)
    (.bind .mul (av 8) (al 11) (.bind .mul (av 7) (av 9) (.bind .add (av 10) (av 6)
    (.bind .mul (av 8) (al 9) (.bind .mul (av 7) (av 12) (.bind .add (av 13) (av 6)
    (.seq (powP.call 2 15 [av 11, av 1])
    (.hlen (.bind .sub (av 15) (al 1) (.hget (av 16) (.bind .div (av 4) (av 17) (.bind .mul (av 18) (av 17)
    seedLoop))))))))))))))) := rfl

theorem getD_snoc2_lt {l : List ℤ} {x y : ℤ} {n : ℕ} (h : n < l.length) :
    (l ++ [x] ++ [y]).getD n 0 = l.getD n 0 := by
  rw [getD_snoc_of_lt (by simp; omega), getD_snoc_of_lt h]

theorem seedBody_run (env : List ℤ) (hl : env.length = 20) (Bq M g L r s K base : ℕ)
    (hb : env.getD 5 0 = (base : ℤ)) (h19 : env.getD 19 0 = (Bq : ℤ)) (h17 : env.getD 17 0 = (M : ℤ))
    (h1 : env.getD 1 0 = (g : ℤ)) (h11 : env.getD 11 0 = (L : ℤ)) (h14 : env.getD 14 0 = (r : ℤ))
    (h7 : env.getD 7 0 = (s : ℤ)) (h3 : env.getD 3 0 = (K : ℤ)) (c : ℕ) (m' : Mem) :
    seedBody.run (env ++ [(c : ℤ)]) m' = seedStep.run (sArgs Bq M g L r s K (base + c)) m' := by
  simp only [seedBody, av, LProg.run, Op.app, ev_var]
  rw [getD_snoc_of_lt (by omega), hb, getD_snoc_of_eq (by omega), add_cast,
    run_call (by simp [hl]) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var]
  rw [getD_snoc2_lt (by omega), getD_snoc2_lt (by omega), getD_snoc2_lt (by omega), getD_snoc2_lt (by omega),
    getD_snoc2_lt (by omega), getD_snoc2_lt (by omega), getD_snoc2_lt (by omega),
    getD_snoc_of_eq (by simp [hl]), h19, h17, h1, h11, h14, h7, h3]
  rfl

theorem seedLoop_exists (env : List ℤ) (hl : env.length = 20) (Bq M g L r s K base R : ℕ) (hs : s ≤ 1)
    (hL : 0 < L) (hR : env.getD 2 0 = (R : ℤ))
    (hb : env.getD 5 0 = (base : ℤ)) (h19 : env.getD 19 0 = (Bq : ℤ)) (h17 : env.getD 17 0 = (M : ℤ))
    (h1 : env.getD 1 0 = (g : ℤ)) (h11 : env.getD 11 0 = (L : ℤ)) (h14 : env.getD 14 0 = (r : ℤ))
    (h7 : env.getD 7 0 = (s : ℤ)) (h3 : env.getD 3 0 = (K : ℤ)) (seeds : ℕ → ℕ) (b b' Hh Hp P0 : List ℤ)
    (hp : Hp = Hh ++ P0)
    (hseed : ∀ c < R, base + c < Hp.length ∧ Hp.getD (base + c) 0 = ((seeds c : ℕ) : ℤ))
    (hb' : b' = b ++ (List.range R).flatMap fun c => bitsOf K (seedVal Bq M g L r s (seeds c))) :
    ∃ X : List ℤ, seedLoop.run env ⟨b, Hp⟩ = ⟨b', Hh ++ X⟩ := by
  simp only [seedLoop, av, LProg.run, ev_var, hR, Int.toNat_natCast]
  obtain ⟨a1, a2, -⟩ := iter_inv (fun c m' => seedBody.run (env ++ [(c : ℤ)]) m') (fun _ _ => True)
    (fun _ m' => ∃ X, m'.heap = Hp ++ X) (fun c => bitsOf K (seedVal Bq M g L r s (seeds c))) R
    (fun c m' hc hP => by
      rcases m' with ⟨bf, hq⟩
      obtain ⟨X, hX⟩ := hP
      simp only at hX
      have hrd : hq.getD (base + c) 0 = ((seeds c : ℕ) : ℤ) := by
        rw [hX, getD_append_lt (hseed c hc).1]; exact (hseed c hc).2
      obtain ⟨H', -, he⟩ := seedStep_run Bq M g L r s K (base + c) (seeds c) hs hL hq bf hrd
      have hrun := seedBody_run env hl Bq M g L r s K base hb h19 h17 h1 h11 h14 h7 h3 c ⟨bf, hq⟩
      refine ⟨?_, ?_, trivial⟩
      · rw [hrun, he]
      · rw [hrun]
        obtain ⟨t, ht⟩ := run_hprefix seedStep (sArgs Bq M g L r s K (base + c)) ⟨bf, hq⟩
        exact ⟨X ++ t, by rw [ht]; simp only [hX, List.append_assoc]⟩)
    R 0 ⟨b, Hp⟩ (by omega) ⟨[], by simp⟩
  obtain ⟨X, hX⟩ := a2
  refine ⟨P0 ++ X, ?_⟩
  generalize iterM (fun c m' => seedBody.run (env ++ [(c : ℤ)]) m') 0 R ⟨b, Hp⟩ = res at a1 hX ⊢
  rcases res with ⟨bf, hq⟩
  simp only at a1 hX
  rw [a1, hX, hb', hp, List.range_eq_range']
  simp only [List.append_assoc]

theorem idx_cast (a i : ℕ) : ((a : ℤ) + (i : ℤ) * 2).toNat = a + 2 * i := by omega

theorem idx_cast1 (a i : ℕ) : ((a : ℤ) + (i : ℤ) * 2 + 1).toNat = a + 2 * i + 1 := by omega

theorem alen_int' (m : ℕ) :
    ((sm m : ℕ) : ℤ) * (((m : ℤ) - 1) * 11) + (if (m : ℤ) < 2 then (1 : ℤ) else 0) = ((alen m : ℕ) : ℤ) := by
  rw [← sm_int]; exact alen_int m

theorem radix_int' (m : ℕ) :
    ((sm m : ℕ) : ℤ) * (((m : ℤ) - 1) * 9) + (if (m : ℤ) < 2 then (1 : ℤ) else 0) =
      ((GateFields.radix m : ℕ) : ℤ) := by
  rw [← sm_int]; exact radix_int m

theorem presentP2_run (m g R K P₂ base : ℕ) (seeds : ℕ → ℕ) (Hh b : List ℤ)
    (hseed : ∀ c < R, base + c < Hh.length ∧ Hh.getD (base + c) 0 = ((seeds c : ℕ) : ℤ)) :
    ∃ X : List ℤ, presentP2.run (pArgs m g R K P₂ base) ⟨b, Hh⟩ =
      ⟨b ++ ((R : ℤ) :: levelBits m g K P₂ R seeds), Hh ++ X⟩ := by
  rw [presentP2_eq]
  simp only [pArgs, av, al, LProg.run, Op.app, ev_var, ev_lit, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ, sm_int, alen_int', radix_int']
  rw [run_call (by simp) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ]
  rw [powP_run]
  simp only [top_range_map, div_cast, mul_cast]
  apply seedLoop_exists _ (by simp) (P₂ / alen m ^ g * alen m ^ g) (alen m ^ g) g (alen m) (GateFields.radix m)
    (sm m) K base R (sm_le m) (alen_pos m) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) seeds
  · rfl
  · intro c hc
    refine ⟨by simp; have := (hseed c hc).1; omega, ?_⟩
    rw [getD_append_lt (hseed c hc).1]; exact (hseed c hc).2
  · simp [levelBits]

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
