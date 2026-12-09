import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColMats

set_option autoImplicit false

/-!
# The gates twin of the column part at one instance

`gates_inst`: from the component twins at one instance (`Good`), `Progs.gatesP` is a twin of
`encGtL (ColKinds.gates H b)` with work `tailWork … (cT c Cm Ca) j`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin

/-- The constant of the assembled work. -/
def cT (c Cm Ca : ℕ) : ℕ := 100 * c + 4 * (Cm + Ca) * (c + 1) + 200

/-- Common bounds of one instance. -/
theorem inst_bounds {C₀ n p i c j Cm Ca : ℕ} (hj : 1 ≤ j) :
    100 * tailWork C₀ n p i c j + 200 * X C₀ n p i j + 4 * (Cm + Ca) * (tailWork C₀ n p i c j + 1) ≤
      tailWork C₀ n p i (cT c Cm Ca) j ∧ AssembledBit.K (final C₀ n p) + 1 ≤ X C₀ n p i j ∧
      c ≤ cT c Cm Ca ∧ Cm + Ca ≤ cT c Cm Ca := by
  have hX := X_pos (C₀ := C₀) (n := n) (p := p) (i := i) j
  refine ⟨?_, K_le_X hj, by unfold cT; nlinarith, by unfold cT; nlinarith⟩
  rw [tailWork_eq, tailWork_eq]
  unfold cT
  have h1 : (Cm + Ca) * 1 ≤ (Cm + Ca) * X C₀ n p i j := Nat.mul_le_mul_left _ hX
  nlinarith

/-- **From the kept-block count on** (level 32, abstract environment). -/
theorem tail32 {P : Progs} {C₀ n p i : ℕ} {H : ChildFrame C₀ n p i (final C₀ n p)} {b aC aπ t c Cm Ca : ℕ}
    (G : Good P C₀ n p i H b aC aπ t c Cm Ca) {xs₀ : List ℤ} (hl : xs₀.length = 32)
    {Bt K q7 : ℕ} (e21 : (Atom.var 21).ev xs₀ = (K : ℤ)) (e31 : (Atom.var 31).ev xs₀ = (q7 : ℤ))
    (hv27 : argVals xs₀ (idArgs 27) = partArgs C₀ n p i b)
    (hv29 : argVals xs₀ (idArgs 29) = colArgs C₀ n p i b aC aπ)
    (hvk : argVals xs₀ (idArgs 26 ++ [.var 31]) = partArgs C₀ n p i q7)
    (hBA : (b + t).size + c * (tailSmall C₀ n p i + 1) ≤ Bt)
    (hBK : (q7 + t).size + c * (tailSmall C₀ n p i + 1) ≤ Bt)
    (lkp : 3 * (kb C₀ n p i q7).length ≤ t)
    (hval : ∀ N : ℕ, N ≤ q7 + t + 9 * K + t → ∀ Z, Bt ≤ Z → ((N : ℕ) : ℤ).natAbs < 2 ^ Z)
    (hBM : ∀ k : ℕ, k ≤ q7 + (kb C₀ n p i q7).length + 9 * K → (k + 3 * t).size + Cm ≤ Bt) :
    IsTwin (.count (Progs.kc P.kp 33 31) (.bind .div (.var 32) (.lit 3) (.bind .add (.var 31) (.var 33)
        (.seq (P.p4 35) (.seq (Progs.kc P.kp 35 31) P.muxS))))) 32
      (fun xs m => xs = xs₀ ∧ ColHeap H aC aπ m)
      (fun _ _ => (encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full ++
        (encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b) ++ (encGtL (plan0 H b).code ++
          encGtL (adjB H b)))) ++ (encGtL (kb C₀ n p i q7) ++
        (encGtL (muxW (q7 + (kb C₀ n p i q7).length) (ctl (final C₀ n p) (exponent C₀ n p) i b)
            (plan0 H b).c₁.out (k0p C₀ n p i q7)) ++
          (encGtL (muxW (q7 + (kb C₀ n p i q7).length + 3 * K) (ctl (final C₀ n p) (exponent C₀ n p) i b)
              (plan0 H b).c₂.out (k1p C₀ n p i q7)) ++
            (encGtL (muxW (q7 + (kb C₀ n p i q7).length + 6 * K) (ctl (final C₀ n p) (exponent C₀ n p) i b)
                (plan1 H b).c₁.out (k0p C₀ n p i q7)) ++
              encGtL (muxW (q7 + (kb C₀ n p i q7).length + 9 * K) (ctl (final C₀ n p) (exponent C₀ n p) i b)
                (plan1 H b).c₂.out (k1p C₀ n p i q7)))))))
      (fun _ => 4 + t + (1 + (1 + (t + (t + (t + t)) + (t + (8 * t + (2 + (8 * t + (8 * t + (8 * t + (8 * t + (8 * t + (8 * t + (12 + 4 * (Cm * (t + 1))) + 10) + 10) + 10) + 10) + 10) + 10)) + 10)))))) (fun _ => Bt) := by
  generalize hL5 : (kb C₀ n p i q7).length = L5 at lkp hBM ⊢
  apply count_K (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ)]) (stable_colHeap H aC aπ)
  · exact kc_twin G.kp hBK (by norm_num) (by norm_num) (fun _ h => by
      obtain ⟨_, rfl⟩ := h
      rw [argVals_app hl (ws_id_var (by norm_num) (by norm_num))]; exact hvk)
  · rw [encGtL_length, hL5]
  apply bind_K .div (wsv 32 33 (by norm_num)) (wsl 3 33) (x := ((L5 : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_hi' (j := 32) hl (by norm_num)]
    show ((3 * L5 : ℕ) : ℤ) / 3 = _; push_cast; omega
  apply bind_K .add (wsv 31 34 (by norm_num)) (wsv 33 34 (by norm_num)) (x := ((q7 + L5 : ℕ) : ℤ))
    (hxB := hval _ (by omega)) (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ)])
    (hnext := by simp)
  · rw [ev_lo' (j := 31) hl (by norm_num), e31, ev_hi' (j := 33) hl (by norm_num)]
    show (q7 : ℤ) + ((L5 : ℕ) : ℤ) = _; push_cast; ring
  have hl' : (xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ)]).length = 35 := by simp [hl]
  apply seqP (stable_colHeap H aC aπ)
  · exact p4_twin G hBA (by norm_num)
      (fun _ h => by subst h; rw [argVals_app hl (ws_id (by norm_num))]; exact hv27)
      (fun _ h => by subst h; rw [argVals_app hl (ws_id (by norm_num))]; exact hv29)
      (stable_colHeap H aC aπ) (fun _ h => h)
  apply seqP (stable_colHeap H aC aπ)
  · have := kc_twin (R := ColHeap H aC aπ) G.kp hBK (d := 35) (j := 31) (by norm_num) (by norm_num)
      (Pr := fun xs => xs = xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ)])
      (fun _ h => by subst h; rw [argVals_app hl (ws_id_var (by norm_num) (by norm_num))]; exact hvk)
    exact this
  exact mats_twin G hl' (by rw [ev_lo' (j := 21) hl (by norm_num)]; exact e21)
    (by rw [ev_hi' (j := 34) hl (by norm_num)]; rfl)
    (by rw [argVals_app hl (ws_id (by norm_num))]; exact hv27)
    (by rw [argVals_app hl (ws_id (by norm_num))]; exact hv29)
    (by rw [argVals_app hl (ws_id_var (by norm_num) (by norm_num))]; exact hvk)
    hBA hBK (fun N hN => hval N (by omega)) (fun k hk => hBM k (by omega))

/-- **The gates twin at one instance.** -/
theorem gates_inst (P : Progs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ c j Cm Ca : ℕ) (hj : 1 ≤ j)
    (G : Good P C₀ n p i H b aC aπ (tailWork C₀ n p i c j) c Cm Ca) :
    IsTwin P.gatesP 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL (ColKinds.gates H b)) (fun _ => tailWork C₀ n p i (cT c Cm Ca) j)
      (fun _ => (b + tailWork C₀ n p i (cT c Cm Ca) j).size + cT c Cm Ca * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨big, hKX, hcc, hCC⟩ := inst_bounds (C₀ := C₀) (n := n) (p := p) (i := i) (c := c) (Cm := Cm)
    (Ca := Ca) hj
  generalize tailWork C₀ n p i c j = t at G big
  generalize tailWork C₀ n p i (cT c Cm Ca) j = tW at big ⊢
  generalize hK : AssembledBit.K (final C₀ n p) = K at hKX
  have hX1 : 1 ≤ X C₀ n p i j := X_pos j
  generalize X C₀ n p i j = Xv at hKX hX1 big
  have big' : 100 * t + 200 * Xv ≤ tW := le_trans (Nat.le_add_right _ _) big
  -- fits
  have hval : ∀ N : ℕ, N ≤ b + tW → ∀ Z,
      (b + tW).size + cT c Cm Ca * (tailSmall C₀ n p i + 1) ≤ Z → ((N : ℕ) : ℤ).natAbs < 2 ^ Z :=
    fun N hN Z hZ => fits_val hN (by omega)
  have hBq : ∀ q : ℕ, q + t ≤ b + tW → (q + t).size + c * (tailSmall C₀ n p i + 1) ≤
      (b + tW).size + cT c Cm Ca * (tailSmall C₀ n p i + 1) := fun q hq => by
    have h1 := Nat.size_le_size hq
    have h2 := Nat.mul_le_mul_right (tailSmall C₀ n p i + 1) hcc
    omega
  have hBA := hBq b (by omega)
  -- lengths
  have lph := lenA rfl G.ph
  have lrd := lenA rfl G.rd
  have lw0 := G.lw0
  have ladj := G.ladj
  have hL4 : (encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full ++
      (encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b) ++ (encGtL (plan0 H b).code ++
        encGtL (adjB H b)))).length = 3 * len4 H b := by
    simp only [len4, encGtL_length, List.length_append]; ring
  have l4 : 3 * len4 H b ≤ 4 * t := by
    rw [← hL4]; simp only [List.length_append]; omega
  have e7 := q7_eq H b
  have lkp := lenA rfl (G.kp (q7 H b))
  rw [encGtL_length] at lkp
  have e8 : q8 H b = q7 H b + (kb C₀ n p i (q7 H b)).length := rfl
  have hBK := hBq (q7 H b) (by omega)
  have l0c1 := G.lw0c1
  have l0c2 := G.lw0c2
  have l1c1 := G.lw1c1
  have l1c2 := G.lw1c2
  have lk0 := lenA rfl (G.k0 (q7 H b))
  have lk1 := lenA rfl (G.k1 (q7 H b))
  simp only [encL, List.length_map] at l0c1 l0c2 l1c1 l1c2 lk0 lk1
  have hq8 : q8 H b ≤ b + 3 * t := by omega
  have hBM : ∀ k : ℕ, k ≤ q8 H b + 9 * K → (k + 3 * t).size + Cm ≤
      (b + tW).size + cT c Cm Ca * (tailSmall C₀ n p i + 1) := fun k hk => by
    have h1 : k + 3 * t ≤ b + tW := by omega
    have h2 := Nat.size_le_size h1
    have h3 : Cm ≤ cT c Cm Ca * (tailSmall C₀ n p i + 1) :=
      le_trans (le_trans (Nat.le_add_right _ _) hCC) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  -- the value in the program's shape
  suffices hmain : IsTwin P.gatesP 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => (encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full ++
        (encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b) ++ (encGtL (plan0 H b).code ++
          encGtL (adjB H b)))) ++ (encGtL (kb C₀ n p i (q7 H b)) ++
        (encGtL (muxW (q8 H b) (ctl (final C₀ n p) (exponent C₀ n p) i b) (plan0 H b).c₁.out
            (k0p C₀ n p i (q7 H b))) ++
          (encGtL (muxW (q8 H b + 3 * K) (ctl (final C₀ n p) (exponent C₀ n p) i b) (plan0 H b).c₂.out
              (k1p C₀ n p i (q7 H b))) ++
            (encGtL (muxW (q8 H b + 6 * K) (ctl (final C₀ n p) (exponent C₀ n p) i b) (plan1 H b).c₁.out
                (k0p C₀ n p i (q7 H b))) ++
              encGtL (muxW (q8 H b + 9 * K) (ctl (final C₀ n p) (exponent C₀ n p) i b) (plan1 H b).c₂.out
                (k1p C₀ n p i (q7 H b))))))))
      (fun _ => tW) (fun _ => (b + tW).size + cT c Cm Ca * (tailSmall C₀ n p i + 1)) by
    refine hmain.mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_refl _) (fun _ => le_refl _)
    rw [gates_split, hK]
    simp only [W5aeK.encGtL_append, List.append_assoc]
  apply mono_K (hB := le_refl _)
  case h =>
    -- 1. the length of stages 1-5
    apply count_K (xs₁ := colArgs C₀ n p i b aC aπ ++ [((3 * len4 H b : ℕ) : ℤ)]) (stable_colHeap H aC aπ)
    · exact p4_twin G hBA (by norm_num) (fun _ h => by obtain ⟨_, rfl⟩ := h; exact args27 _ _ _ _ _ _ _ _)
        (fun _ h => by obtain ⟨_, rfl⟩ := h; exact args29 _ _ _ _ _ _ _ _) (stable_colHeap H aC aπ)
        (fun _ h => h)
    · rw [hL4]
    apply bind_K .div (wsv 29 30 (by norm_num)) (wsl 3 30)
      (x := ((len4 H b : ℕ) : ℤ)) (hxB := hval _ (by omega)) (hnext := rfl)
    · show ((3 * len4 H b : ℕ) : ℤ) / 3 = _; push_cast; omega
    apply bind_K .add (wsv 26 31 (by norm_num)) (wsv 30 31 (by norm_num))
      (x := ((q7 H b : ℕ) : ℤ)) (hxB := hval _ (by omega)) (hnext := rfl)
    · show (b : ℤ) + ((len4 H b : ℕ) : ℤ) = _; rw [e7]; push_cast; ring
    -- 2. the kept block, stages 1-5 again, the kept block, the multiplexers
    exact tail32 G (by simp [colArgs_length]) (by rw [← hK]; rfl) rfl
      (by simp only [List.append_assoc]; exact args27 _ _ _ _ _ _ _ _)
      (by simp only [List.append_assoc]; exact args29 _ _ _ _ _ _ _ _)
      (by simp only [List.append_assoc]; exact args26 _ _ _ _ _ _ _ _ 31 _ rfl)
      hBA hBK lkp (fun N hN => hval N (by omega)) (fun k hk => hBM k hk)
  case hW =>
    have h4 : 4 * (Cm * (t + 1)) ≤ 4 * (Cm + Ca) * (t + 1) := by
      have : Cm * (t + 1) ≤ (Cm + Ca) * (t + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_assoc]; omega
    generalize Cm * (t + 1) = y at h4 ⊢
    generalize 4 * (Cm + Ca) * (t + 1) = z at h4 big
    omega

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
