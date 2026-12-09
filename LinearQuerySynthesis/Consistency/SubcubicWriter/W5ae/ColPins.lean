import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColGates

set_option autoImplicit false

/-!
# The pins twin of the column part at one instance

`br_twin` (one output word, `muxOut` by `affine_twin`), `branch42` (the choice of the kind),
`ptail33` (the counts), `pins_inst`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin

section Pins

variable {P : Progs} {C₀ n p i : ℕ} {H : ChildFrame C₀ n p i (final C₀ n p)} {b aC aπ t c Cm Ca : ℕ}

/-- **One output word** `muxOut kk as bs` (level `d`, abstract environment). -/
theorem br_twin (G : Good P C₀ n p i H b aC aπ t c Cm Ca) {d la lb ka : ℕ} {xs₀ : List ℤ}
    (hl : xs₀.length = d) {Q : Mem → Prop} {kk : ℕ} {as bs : List ℕ} (hla : la < d) (hlb : lb < d)
    (hka : ka < d) (hlt : as.length ≤ t)
    (ea : (Atom.var la).ev xs₀ = (as.length : ℤ)) (eb : (Atom.var lb).ev xs₀ = (bs.length : ℤ))
    (ek : (Atom.var ka).ev xs₀ = (kk : ℤ)) {Bt : ℕ} (h2 : 2 ≤ Bt)
    (hval : ∀ N : ℕ, N ≤ kk + 2 + as.length → ∀ Z, Bt ≤ Z → ((N : ℕ) : ℤ).natAbs < 2 ^ Z)
    (hB : (kk + 2 + 3 * as.length).size + Ca ≤ Bt) :
    IsTwin (P.brP d la lb (.var ka)) d (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => encL (muxOut kk as bs))
      (fun _ => 1 + (1 + (1 + Ca * (t + 1)))) (fun _ => Bt) := by
  have hm : min as.length bs.length ≤ as.length := Nat.min_le_left _ _
  unfold Progs.brP
  apply bind_K .monus (wsv la d hla) (wsv lb d hlb) (x := ((as.length - bs.length : ℕ) : ℤ))
    (hxB := hval _ (by omega)) (hnext := rfl)
  · rw [ea, eb]; exact monus_nat _ _
  apply bind_K .sub (wsv la (d + 1) (by omega)) (wsv d (d + 1) (by omega))
    (x := ((min as.length bs.length : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((as.length - bs.length : ℕ) : ℤ), ((min as.length bs.length : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_lo' (j := la) hl hla, ea, ev_hi' (j := d) hl le_rfl, Nat.sub_self]
    show Op.app .sub (as.length : ℤ) ((as.length - bs.length : ℕ) : ℤ) = _
    rw [← monus_nat]; exact monus_min _ _
  apply bind_K .add (wsv ka (d + 2) (by omega)) (wsl 2 (d + 2)) (x := ((kk + 2 : ℕ) : ℤ))
    (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((as.length - bs.length : ℕ) : ℤ), ((min as.length bs.length : ℕ) : ℤ), ((kk + 2 : ℕ) : ℤ)])
    (hnext := by simp)
  · rw [ev_lo' (j := ka) hl hka, ek]
    show (kk : ℤ) + 2 = _; push_cast; ring
  have hc := callP (pureT (G.aff (kk + 2) 3 (min as.length bs.length))) (d := d + 3)
    (args := [.var (d + 2), .lit 3, .var (d + 1)]) rfl
    (by
      intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact wsv _ _ (by omega)
      · trivial
      · exact wsv _ _ (by omega))
    (P := fun xs => xs = xs₀ ++ [((as.length - bs.length : ℕ) : ℤ), ((min as.length bs.length : ℕ) : ℤ),
      ((kk + 2 : ℕ) : ℤ)])
    (fun xs h => by
      subst h
      simp only [argVals, List.map_cons, List.map_nil]
      rw [ev_hi' (j := d + 2) hl (by omega), ev_hi' (j := d + 1) hl (by omega), Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left]
      rfl)
    (R := Q) (fun _ _ => trivial) Bt
    (by
      have := Nat.size_le_size (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hm) (kk + 2))
      omega)
    (by
      intro Z hZ a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · trivial
      · show (3 : ℤ).natAbs < 2 ^ Z
        have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by omega) (by omega)
        simp; omega
      · trivial)
  refine hc.mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => ?_) (fun _ => le_refl _)
  · rw [muxOut_range]
  · exact Nat.mul_le_mul_left Ca (by omega)

/-- **The choice of the kind and the output word** (level 42, abstract environment). -/
theorem branch42 (G : Good P C₀ n p i H b aC aπ t c Cm Ca) {xs₀ : List ℤ} (hl : xs₀.length = 42)
    {Q : Mem → Prop} {K q8 : ℕ} (k : Fin 8) {a0 b0 a1 b1 a4 a5 : List ℕ}
    (e21 : (Atom.var 21).ev xs₀ = (K : ℤ)) (e29 : (Atom.var 29).ev xs₀ = ((k : ℕ) : ℤ))
    (e35 : (Atom.var 35).ev xs₀ = (q8 : ℤ))
    (e36 : (Atom.var 36).ev xs₀ = (a0.length : ℤ)) (e37 : (Atom.var 37).ev xs₀ = (b0.length : ℤ))
    (e38 : (Atom.var 38).ev xs₀ = (a1.length : ℤ)) (e39 : (Atom.var 39).ev xs₀ = (b1.length : ℤ))
    (e40 : (Atom.var 40).ev xs₀ = (a4.length : ℤ)) (e41 : (Atom.var 41).ev xs₀ = (a5.length : ℤ))
    {Bt : ℕ} (h2 : 2 ≤ Bt) (l0 : a0.length ≤ t) (l1 : a1.length ≤ t) (l4 : a4.length ≤ t)
    (l5 : a5.length ≤ t)
    (hval : ∀ N : ℕ, N ≤ q8 + 9 * K + 2 + t → ∀ Z, Bt ≤ Z → ((N : ℕ) : ℤ).natAbs < 2 ^ Z)
    (hB : ∀ kk : ℕ, kk ≤ q8 + 9 * K → (kk + 2 + 3 * t).size + Ca ≤ Bt) :
    IsTwin (.bind .mul (.lit 3) (.var 21)
      (.bind .eq (.var 29) (.lit 0)
      (.ite (.var 43) (P.brP 44 36 37 (.var 35))
      (.bind .eq (.var 29) (.lit 1)
      (.ite (.var 44) (.bind .add (.var 35) (.var 42) (P.brP 46 38 39 (.var 45)))
      (.bind .eq (.var 29) (.lit 4)
      (.ite (.var 45) (.bind .add (.var 42) (.var 42) (.bind .add (.var 35) (.var 46) (P.brP 48 40 37 (.var 47))))
        (.bind .mul (.lit 3) (.var 42) (.bind .add (.var 35) (.var 46) (P.brP 48 41 39 (.var 47)))))))))))
      42 (fun xs m => xs = xs₀ ∧ Q m)
      (fun _ _ => encL (if k = 0 then muxOut q8 a0 b0 else if k = 1 then muxOut (q8 + 3 * K) a1 b1
        else if k = 4 then muxOut (q8 + 6 * K) a4 b0 else muxOut (q8 + 9 * K) a5 b1))
      (fun _ => 20 + Ca * (t + 1)) (fun _ => Bt) := by
  have hB' : ∀ kk : ℕ, ∀ l : List ℕ, l.length ≤ t → kk ≤ q8 + 9 * K →
      (kk + 2 + 3 * l.length).size + Ca ≤ Bt := fun kk l hl hk => by
    have := Nat.size_le_size (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hl) (kk + 2))
    have := hB kk hk
    omega
  apply mono_K (hB := le_refl _)
  · apply bind_K .mul (wsl 3 42) (wsv 21 42 (by norm_num)) (x := ((3 * K : ℕ) : ℤ))
      (hxB := hval _ (by omega)) (hnext := rfl)
    · rw [e21]; show (3 : ℤ) * (K : ℤ) = _; push_cast; ring
    apply bind_K .eq (wsv 29 43 (by norm_num)) (wsl 0 43) (x := (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ))
      (hxB := hval _ (by split_ifs <;> omega))
      (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ)]) (hnext := by simp)
    · rw [ev_lo' (j := 29) hl (by norm_num), e29]
      show (if ((k : ℕ) : ℤ) = 0 then (1 : ℤ) else 0) = _
      split_ifs <;> omega
    have hl2 : (xs₀ ++ [((3 * K : ℕ) : ℤ), (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ)]).length = 44 := by
      simp [hl]
    apply ite_K (wsv 43 44 (by norm_num)) (u₁ := encL (muxOut q8 a0 b0))
      (u₂ := encL (if k = 1 then muxOut (q8 + 3 * K) a1 b1
        else if k = 4 then muxOut (q8 + 6 * K) a4 b0 else muxOut (q8 + 9 * K) a5 b1))
    · exact br_twin G hl2 (by norm_num) (by norm_num) (by norm_num) l0
        (by rw [ev_lo' (j := 36) hl (by norm_num)]; exact e36) (by rw [ev_lo' (j := 37) hl (by norm_num)]; exact e37)
        (by rw [ev_lo' (j := 35) hl (by norm_num)]; exact e35) h2 (fun N hN => hval N (by omega))
        (hB' _ _ l0 (by omega))
    · apply bind_K .eq (wsv 29 44 (by norm_num)) (wsl 1 44) (x := (((if (k : ℕ) = 1 then 1 else 0 : ℕ)) : ℤ))
        (hxB := hval _ (by split_ifs <;> omega)) (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ), (((if (k : ℕ) = 1 then 1 else 0 : ℕ)) : ℤ)])
        (hnext := by simp)
      · rw [ev_lo' (j := 29) hl (by norm_num), e29]
        show (if ((k : ℕ) : ℤ) = 1 then (1 : ℤ) else 0) = _
        split_ifs <;> omega
      apply ite_K (wsv 44 45 (by norm_num)) (u₁ := encL (muxOut (q8 + 3 * K) a1 b1))
        (u₂ := encL (if k = 4 then muxOut (q8 + 6 * K) a4 b0 else muxOut (q8 + 9 * K) a5 b1))
      · apply bind_K .add (wsv 35 45 (by norm_num)) (wsv 42 45 (by norm_num)) (x := ((q8 + 3 * K : ℕ) : ℤ))
          (hxB := hval _ (by omega))
          (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ),
            (((if (k : ℕ) = 1 then 1 else 0 : ℕ)) : ℤ), ((q8 + 3 * K : ℕ) : ℤ)]) (hnext := by simp)
        · rw [ev_lo' (j := 35) hl (by norm_num), e35, ev_hi' (j := 42) hl (by norm_num)]
          show (q8 : ℤ) + ((3 * K : ℕ) : ℤ) = _; push_cast; ring
        exact br_twin G (by simp [hl]) (by norm_num) (by norm_num) (by norm_num) l1
          (by rw [ev_lo' (j := 38) hl (by norm_num)]; exact e38) (by rw [ev_lo' (j := 39) hl (by norm_num)]; exact e39)
          (by rw [ev_hi' (j := 45) hl (by norm_num)]; rfl) h2 (fun N hN => hval N (by omega))
          (hB' _ _ l1 (by omega))
      · apply bind_K .eq (wsv 29 45 (by norm_num)) (wsl 4 45) (x := (((if (k : ℕ) = 4 then 1 else 0 : ℕ)) : ℤ))
          (hxB := hval _ (by split_ifs <;> omega))
          (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ),
            (((if (k : ℕ) = 1 then 1 else 0 : ℕ)) : ℤ), (((if (k : ℕ) = 4 then 1 else 0 : ℕ)) : ℤ)])
          (hnext := by simp)
        · rw [ev_lo' (j := 29) hl (by norm_num), e29]
          show (if ((k : ℕ) : ℤ) = 4 then (1 : ℤ) else 0) = _
          split_ifs <;> omega
        apply ite_K (wsv 45 46 (by norm_num)) (u₁ := encL (muxOut (q8 + 6 * K) a4 b0))
          (u₂ := encL (muxOut (q8 + 9 * K) a5 b1))
        · apply bind_K .add (wsv 42 46 (by norm_num)) (wsv 42 46 (by norm_num)) (x := ((6 * K : ℕ) : ℤ))
            (hxB := hval _ (by omega)) (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ), (((if (k : ℕ) = 1 then 1 else 0 : ℕ)) : ℤ), (((if (k : ℕ) = 4 then 1 else 0 : ℕ)) : ℤ), ((6 * K : ℕ) : ℤ)])
            (hnext := by simp)
          · rw [ev_hi' (j := 42) hl (by norm_num)]
            show ((3 * K : ℕ) : ℤ) + ((3 * K : ℕ) : ℤ) = _; push_cast; ring
          apply bind_K .add (wsv 35 47 (by norm_num)) (wsv 46 47 (by norm_num)) (x := ((q8 + 6 * K : ℕ) : ℤ))
            (hxB := hval _ (by omega))
            (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ),
              (((if (k : ℕ) = 1 then 1 else 0 : ℕ)) : ℤ), (((if (k : ℕ) = 4 then 1 else 0 : ℕ)) : ℤ),
              ((6 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ)]) (hnext := by simp)
          · rw [ev_lo' (j := 35) hl (by norm_num), e35, ev_hi' (j := 46) hl (by norm_num)]
            show (q8 : ℤ) + ((6 * K : ℕ) : ℤ) = _; push_cast; ring
          exact br_twin G (by simp [hl]) (by norm_num) (by norm_num) (by norm_num) l4
            (by rw [ev_lo' (j := 40) hl (by norm_num)]; exact e40) (by rw [ev_lo' (j := 37) hl (by norm_num)]; exact e37)
            (by rw [ev_hi' (j := 47) hl (by norm_num)]; rfl) h2 (fun N hN => hval N (by omega))
            (hB' _ _ l4 (by omega))
        · apply bind_K .mul (wsl 3 46) (wsv 42 46 (by norm_num)) (x := ((9 * K : ℕ) : ℤ))
            (hxB := hval _ (by omega)) (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ), (((if (k : ℕ) = 1 then 1 else 0 : ℕ)) : ℤ), (((if (k : ℕ) = 4 then 1 else 0 : ℕ)) : ℤ), ((9 * K : ℕ) : ℤ)])
            (hnext := by simp)
          · rw [ev_hi' (j := 42) hl (by norm_num)]
            show (3 : ℤ) * ((3 * K : ℕ) : ℤ) = _; push_cast; ring
          apply bind_K .add (wsv 35 47 (by norm_num)) (wsv 46 47 (by norm_num)) (x := ((q8 + 9 * K : ℕ) : ℤ))
            (hxB := hval _ (by omega))
            (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ),
              (((if (k : ℕ) = 1 then 1 else 0 : ℕ)) : ℤ), (((if (k : ℕ) = 4 then 1 else 0 : ℕ)) : ℤ),
              ((9 * K : ℕ) : ℤ), ((q8 + 9 * K : ℕ) : ℤ)]) (hnext := by simp)
          · rw [ev_lo' (j := 35) hl (by norm_num), e35, ev_hi' (j := 46) hl (by norm_num)]
            show (q8 : ℤ) + ((9 * K : ℕ) : ℤ) = _; push_cast; ring
          exact br_twin G (by simp [hl]) (by norm_num) (by norm_num) (by norm_num) l5
            (by rw [ev_lo' (j := 41) hl (by norm_num)]; exact e41) (by rw [ev_lo' (j := 39) hl (by norm_num)]; exact e39)
            (by rw [ev_hi' (j := 47) hl (by norm_num)]; rfl) h2 (fun N hN => hval N (by omega))
            (hB' _ _ l5 (by omega))
        · rw [ev_hi' (j := 45) hl (by norm_num)]
          show (if (((if (k : ℕ) = 4 then 1 else 0 : ℕ)) : ℤ) ≠ 0 then _ else _) = _
          by_cases h4 : (k : ℕ) = 4
          · have : k = 4 := Fin.ext h4
            simp [this]
          · have : k ≠ 4 := fun e => h4 (by rw [e]; rfl)
            simp [h4, this]
      · rw [ev_hi' (j := 44) hl (by norm_num)]
        show (if (((if (k : ℕ) = 1 then 1 else 0 : ℕ)) : ℤ) ≠ 0 then _ else _) = _
        by_cases h1 : (k : ℕ) = 1
        · have : k = 1 := Fin.ext h1
          simp [this]
        · have : k ≠ 1 := fun e => h1 (by rw [e]; rfl)
          simp [h1, this]
    · rw [ev_hi' (j := 43) hl (by norm_num)]
      show (if (((if (k : ℕ) = 0 then 1 else 0 : ℕ)) : ℤ) ≠ 0 then _ else _) = _
      by_cases h0 : (k : ℕ) = 0
      · have : k = 0 := Fin.ext h0
        simp [this]
      · have : k ≠ 0 := fun e => h0 (by rw [e]; rfl)
        simp [h0, this]
  · generalize Ca * (t + 1) = y
    omega

/-- **The counts of the pins twin** (level 33, abstract environment). -/
theorem ptail33 (G : Good P C₀ n p i H b aC aπ t c Cm Ca) {xs₀ : List ℤ} (hl : xs₀.length = 33)
    {Bt K q7 : ℕ} (k : Fin 8) (e21 : (Atom.var 21).ev xs₀ = (K : ℤ))
    (e29 : (Atom.var 29).ev xs₀ = ((k : ℕ) : ℤ)) (e32 : (Atom.var 32).ev xs₀ = (q7 : ℤ))
    (hv29 : argVals xs₀ (idArgs 29) = colArgs C₀ n p i b aC aπ)
    (hvk : argVals xs₀ (idArgs 26 ++ [.var 32]) = partArgs C₀ n p i q7)
    (hBA : (b + t).size + c * (tailSmall C₀ n p i + 1) ≤ Bt)
    (hBK : (q7 + t).size + c * (tailSmall C₀ n p i + 1) ≤ Bt) (h2 : 2 ≤ Bt)
    (lkp : 3 * (kb C₀ n p i q7).length ≤ t)
    (hval : ∀ N : ℕ, N ≤ q7 + t + 9 * K + 2 + t → ∀ Z, Bt ≤ Z → ((N : ℕ) : ℤ).natAbs < 2 ^ Z)
    (hB : ∀ kk : ℕ, kk ≤ q7 + (kb C₀ n p i q7).length + 9 * K → (kk + 2 + 3 * t).size + Ca ≤ Bt) :
    IsTwin (.count (Progs.kc P.kp 34 32) (.bind .div (.var 33) (.lit 3) (.bind .add (.var 32) (.var 34)
      (.count (P.w0c1.call 29 37 (idArgs 29))
      (.count (Progs.kc P.k0 38 32)
      (.count (P.w0c2.call 29 39 (idArgs 29))
      (.count (Progs.kc P.k1 40 32)
      (.count (P.w1c1.call 29 41 (idArgs 29))
      (.count (P.w1c2.call 29 42 (idArgs 29))
      (.bind .mul (.lit 3) (.var 21)
      (.bind .eq (.var 29) (.lit 0)
      (.ite (.var 43) (P.brP 44 36 37 (.var 35))
      (.bind .eq (.var 29) (.lit 1)
      (.ite (.var 44) (.bind .add (.var 35) (.var 42) (P.brP 46 38 39 (.var 45)))
      (.bind .eq (.var 29) (.lit 4)
      (.ite (.var 45) (.bind .add (.var 42) (.var 42) (.bind .add (.var 35) (.var 46) (P.brP 48 40 37 (.var 47))))
        (.bind .mul (.lit 3) (.var 42) (.bind .add (.var 35) (.var 46) (P.brP 48 41 39 (.var 47))))))))))))))))))))
      33 (fun xs m => xs = xs₀ ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (if k = 0 then muxOut (q7 + (kb C₀ n p i q7).length) (plan0 H b).c₁.out (k0p C₀ n p i q7)
        else if k = 1 then muxOut (q7 + (kb C₀ n p i q7).length + 3 * K) (plan0 H b).c₂.out (k1p C₀ n p i q7)
        else if k = 4 then muxOut (q7 + (kb C₀ n p i q7).length + 6 * K) (plan1 H b).c₁.out (k0p C₀ n p i q7)
        else muxOut (q7 + (kb C₀ n p i q7).length + 9 * K) (plan1 H b).c₂.out (k1p C₀ n p i q7)))
      (fun _ => 4 + t + (1 + (1 + (4 + t + (4 + t + (4 + t + (4 + t + (4 + t + (4 + t +
        (20 + Ca * (t + 1))))))))))) (fun _ => Bt) := by
  have l0 := G.lw0c1
  have l1 := G.lw0c2
  have l4 := G.lw1c1
  have l5 := G.lw1c2
  rw [encL_len] at l0 l1 l4 l5
  generalize hL5 : (kb C₀ n p i q7).length = L5 at lkp hB ⊢
  have hcall : ∀ (r : List ℤ) (xs : List ℤ), (∃ u : ℤ, xs = xs₀ ++ r ++ [u]) →
      argVals xs (idArgs 29) = colArgs C₀ n p i b aC aπ := by
    rintro r _ ⟨_, rfl⟩
    rw [List.append_assoc, argVals_app hl (ws_id (by norm_num))]; exact hv29
  have hcallk : ∀ (r : List ℤ) (xs : List ℤ), (∃ u : ℤ, xs = xs₀ ++ r ++ [u]) →
      argVals xs (idArgs 26 ++ [.var 32]) = partArgs C₀ n p i q7 := by
    rintro r _ ⟨_, rfl⟩
    rw [List.append_assoc, argVals_app hl (ws_id_var (by norm_num) (by norm_num))]; exact hvk
  apply count_K (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ)]) (stable_colHeap H aC aπ)
  · exact kc_twin G.kp hBK (by norm_num) (by norm_num) (fun xs h => by
      obtain ⟨u, rfl⟩ := h
      exact hcallk [] _ ⟨u, by simp⟩)
  · rw [encGtL_length, hL5]
  apply bind_K .div (wsv 33 34 (by norm_num)) (wsl 3 34) (x := ((L5 : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_hi' (j := 33) hl (by norm_num)]
    show ((3 * L5 : ℕ) : ℤ) / 3 = _; push_cast; omega
  apply bind_K .add (wsv 32 35 (by norm_num)) (wsv 34 35 (by norm_num)) (x := ((q7 + L5 : ℕ) : ℤ))
    (hxB := hval _ (by omega)) (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ)])
    (hnext := by simp)
  · rw [ev_lo' (j := 32) hl (by norm_num), e32, ev_hi' (j := 34) hl (by norm_num)]
    show (q7 : ℤ) + ((L5 : ℕ) : ℤ) = _; push_cast; ring
  apply count_K (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ),
    ((encL (plan0 H b).c₁.out).length : ℤ)]) (stable_colHeap H aC aπ)
  · exact callP G.w0c1 (idArgs_length 29) (ws_id (by norm_num)) (hcall _) (fun _ h => h) _ hBA
      (fun _ _ => lit_id)
  · simp
  apply count_K (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ),
    ((encL (plan0 H b).c₁.out).length : ℤ), ((encL (k0p C₀ n p i q7)).length : ℤ)]) (stable_colHeap H aC aπ)
  · exact kc_twin G.k0 hBK (by norm_num) (by norm_num) (hcallk _)
  · simp
  apply count_K (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ),
    ((encL (plan0 H b).c₁.out).length : ℤ), ((encL (k0p C₀ n p i q7)).length : ℤ),
    ((encL (plan0 H b).c₂.out).length : ℤ)]) (stable_colHeap H aC aπ)
  · exact callP G.w0c2 (idArgs_length 29) (ws_id (by norm_num)) (hcall _) (fun _ h => h) _ hBA
      (fun _ _ => lit_id)
  · simp
  apply count_K (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ),
    ((encL (plan0 H b).c₁.out).length : ℤ), ((encL (k0p C₀ n p i q7)).length : ℤ),
    ((encL (plan0 H b).c₂.out).length : ℤ), ((encL (k1p C₀ n p i q7)).length : ℤ)]) (stable_colHeap H aC aπ)
  · exact kc_twin G.k1 hBK (by norm_num) (by norm_num) (hcallk _)
  · simp
  apply count_K (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ),
    ((encL (plan0 H b).c₁.out).length : ℤ), ((encL (k0p C₀ n p i q7)).length : ℤ),
    ((encL (plan0 H b).c₂.out).length : ℤ), ((encL (k1p C₀ n p i q7)).length : ℤ),
    ((encL (plan1 H b).c₁.out).length : ℤ)]) (stable_colHeap H aC aπ)
  · exact callP G.w1c1 (idArgs_length 29) (ws_id (by norm_num)) (hcall _) (fun _ h => h) _ hBA
      (fun _ _ => lit_id)
  · simp
  apply count_K (xs₁ := xs₀ ++ [((3 * L5 : ℕ) : ℤ), ((L5 : ℕ) : ℤ), ((q7 + L5 : ℕ) : ℤ),
    ((encL (plan0 H b).c₁.out).length : ℤ), ((encL (k0p C₀ n p i q7)).length : ℤ),
    ((encL (plan0 H b).c₂.out).length : ℤ), ((encL (k1p C₀ n p i q7)).length : ℤ),
    ((encL (plan1 H b).c₁.out).length : ℤ), ((encL (plan1 H b).c₂.out).length : ℤ)]) (stable_colHeap H aC aπ)
  · exact callP G.w1c2 (idArgs_length 29) (ws_id (by norm_num)) (hcall _) (fun _ h => h) _ hBA
      (fun _ _ => lit_id)
  · simp
  exact branch42 G (by simp [hl]) k (by rw [ev_lo' (j := 21) hl (by norm_num)]; exact e21)
    (by rw [ev_lo' (j := 29) hl (by norm_num)]; exact e29) (by rw [ev_hi' (j := 35) hl (by norm_num)]; rfl)
    (by rw [ev_hi' (j := 36) hl (by norm_num)]; exact congrArg Nat.cast (encL_len _))
    (by rw [ev_hi' (j := 37) hl (by norm_num)]; exact congrArg Nat.cast (encL_len _))
    (by rw [ev_hi' (j := 38) hl (by norm_num)]; exact congrArg Nat.cast (encL_len _))
    (by rw [ev_hi' (j := 39) hl (by norm_num)]; exact congrArg Nat.cast (encL_len _))
    (by rw [ev_hi' (j := 40) hl (by norm_num)]; exact congrArg Nat.cast (encL_len _))
    (by rw [ev_hi' (j := 41) hl (by norm_num)]; exact congrArg Nat.cast (encL_len _))
    h2 l0 l1 l4 l5 (fun N hN => hval N (by omega)) (fun kk hk => hB kk (by omega))

/-- **The pins twin at one instance.** -/
theorem pins_inst (P : Progs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ c j Cm Ca : ℕ) (hj : 1 ≤ j)
    (G : Good P C₀ n p i H b aC aπ (tailWork C₀ n p i c j) c Cm Ca) (k : Fin 8) :
    IsTwin P.pinsP 30 (fun xs m => xs = colArgs C₀ n p i b aC aπ ++ [((k : ℕ) : ℤ)] ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (ColKinds.pins H b k)) (fun _ => tailWork C₀ n p i (cT c Cm Ca) j)
      (fun _ => (b + tailWork C₀ n p i (cT c Cm Ca) j).size + cT c Cm Ca * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨big, hKX, hcc, hCC⟩ := inst_bounds (C₀ := C₀) (n := n) (p := p) (i := i) (c := c) (Cm := Cm)
    (Ca := Ca) hj
  generalize tailWork C₀ n p i c j = t at G big
  generalize tailWork C₀ n p i (cT c Cm Ca) j = tW at big ⊢
  generalize hK : AssembledBit.K (final C₀ n p) = K at hKX
  have hX1 : 1 ≤ X C₀ n p i j := X_pos j
  generalize X C₀ n p i j = Xv at hKX hX1 big
  have big' : 100 * t + 200 * Xv ≤ tW := le_trans (Nat.le_add_right _ _) big
  have hval : ∀ N : ℕ, N ≤ b + tW → ∀ Z,
      (b + tW).size + cT c Cm Ca * (tailSmall C₀ n p i + 1) ≤ Z → ((N : ℕ) : ℤ).natAbs < 2 ^ Z :=
    fun N hN Z hZ => fits_val hN (by omega)
  have hBq : ∀ q : ℕ, q + t ≤ b + tW → (q + t).size + c * (tailSmall C₀ n p i + 1) ≤
      (b + tW).size + cT c Cm Ca * (tailSmall C₀ n p i + 1) := fun q hq => by
    have h1 := Nat.size_le_size hq
    have h2 := Nat.mul_le_mul_right (tailSmall C₀ n p i + 1) hcc
    omega
  have hBA := hBq b (by omega)
  have hL4 : (encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full ++
      (encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b) ++ (encGtL (plan0 H b).code ++
        encGtL (adjB H b)))).length = 3 * len4 H b := by
    simp only [len4, encGtL_length, List.length_append]; ring
  have l4 : 3 * len4 H b ≤ 4 * t := by
    have lph := lenA rfl G.ph
    have lrd := lenA rfl G.rd
    have lw0 := G.lw0
    have ladj := G.ladj
    rw [← hL4]; simp only [List.length_append]; omega
  have e7 := q7_eq H b
  have lkp := lenA rfl (G.kp (q7 H b))
  rw [encGtL_length] at lkp
  have hBK := hBq (q7 H b) (by omega)
  have h2 : 2 ≤ (b + tW).size + cT c Cm Ca * (tailSmall C₀ n p i + 1) := by
    have : 200 ≤ cT c Cm Ca := Nat.le_add_left _ _
    have := Nat.le_mul_of_pos_right (cT c Cm Ca) (by omega : 0 < tailSmall C₀ n p i + 1)
    omega
  have hBa : ∀ kk : ℕ, kk ≤ q7 H b + (kb C₀ n p i (q7 H b)).length + 9 * K → (kk + 2 + 3 * t).size + Ca ≤
      (b + tW).size + cT c Cm Ca * (tailSmall C₀ n p i + 1) := fun kk hk => by
    have h1 : kk + 2 + 3 * t ≤ b + tW := by omega
    have h2 := Nat.size_le_size h1
    have h3 : Ca ≤ cT c Cm Ca * (tailSmall C₀ n p i + 1) :=
      le_trans (le_trans (Nat.le_add_left _ _) hCC) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  suffices hmain : IsTwin P.pinsP 30
      (fun xs m => xs = colArgs C₀ n p i b aC aπ ++ [((k : ℕ) : ℤ)] ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (if k = 0 then muxOut (q7 H b + (kb C₀ n p i (q7 H b)).length) (plan0 H b).c₁.out
          (k0p C₀ n p i (q7 H b))
        else if k = 1 then muxOut (q7 H b + (kb C₀ n p i (q7 H b)).length + 3 * K) (plan0 H b).c₂.out
          (k1p C₀ n p i (q7 H b))
        else if k = 4 then muxOut (q7 H b + (kb C₀ n p i (q7 H b)).length + 6 * K) (plan1 H b).c₁.out
          (k0p C₀ n p i (q7 H b))
        else muxOut (q7 H b + (kb C₀ n p i (q7 H b)).length + 9 * K) (plan1 H b).c₂.out (k1p C₀ n p i (q7 H b))))
      (fun _ => tW) (fun _ => (b + tW).size + cT c Cm Ca * (tailSmall C₀ n p i + 1)) by
    refine hmain.mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_refl _) (fun _ => le_refl _)
    rw [pins_split, hK]; rfl
  apply mono_K (hB := le_refl _)
  case h =>
    apply count_K (xs₁ := colArgs C₀ n p i b aC aπ ++ [((k : ℕ) : ℤ)] ++ [((3 * len4 H b : ℕ) : ℤ)])
      (stable_colHeap H aC aπ)
    · exact p4_twin G hBA (by norm_num)
        (fun _ h => by obtain ⟨_, rfl⟩ := h; simp only [List.append_assoc]; exact args27 _ _ _ _ _ _ _ _)
        (fun _ h => by obtain ⟨_, rfl⟩ := h; simp only [List.append_assoc]; exact args29 _ _ _ _ _ _ _ _)
        (stable_colHeap H aC aπ) (fun _ h => h)
    · rw [hL4]
    apply bind_K .div (wsv 30 31 (by norm_num)) (wsl 3 31)
      (x := ((len4 H b : ℕ) : ℤ)) (hxB := hval _ (by omega)) (hnext := rfl)
    · show ((3 * len4 H b : ℕ) : ℤ) / 3 = _; push_cast; omega
    apply bind_K .add (wsv 26 32 (by norm_num)) (wsv 31 32 (by norm_num))
      (x := ((q7 H b : ℕ) : ℤ)) (hxB := hval _ (by omega)) (hnext := rfl)
    · show (b : ℤ) + ((len4 H b : ℕ) : ℤ) = _; rw [e7]; push_cast; ring
    exact ptail33 G (by simp [colArgs_length]) k (by rw [← hK]; rfl) rfl rfl
      (by simp only [List.append_assoc]; exact args29 _ _ _ _ _ _ _ _)
      (by simp only [List.append_assoc]; exact args26 _ _ _ _ _ _ _ _ 32 _ rfl)
      hBA hBK h2 lkp (fun N hN => hval N (by omega)) hBa
  case hW =>
    have h4 : Ca * (t + 1) ≤ 4 * (Cm + Ca) * (t + 1) := by
      have : Ca * (t + 1) ≤ (Cm + Ca) * (t + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_assoc]; omega
    generalize Ca * (t + 1) = y at h4 ⊢
    generalize 4 * (Cm + Ca) * (t + 1) = z at h4 big
    omega

end Pins

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
