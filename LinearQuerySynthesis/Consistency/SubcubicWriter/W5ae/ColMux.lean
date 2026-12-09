import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColProg

set_option autoImplicit false

/-!
# The multiplexer stage of the column part (abstract environments)

`muxT_twin` (the four multiplexers, level 57) and `mats_twin` (the control wire and the six pin
words to the heap, level 35) over an abstract environment whose relevant entries are hypotheses, so
that no step evaluates the public numbers.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin

theorem wsv (j d : ℕ) (h : j < d) : (Atom.var j).WS d := h

theorem wsl (k : ℤ) (d : ℕ) : (Atom.lit k).WS d := trivial

/-- Stability of nested heap facts. -/
macro "stab_cm" : tactic =>
  `(tactic| repeat (first | exact stable_colHeap _ _ _ | exact stableH_heapAt _ _ | assumption | apply stableH_and))

theorem ev_lo' {xs₀ r : List ℤ} {d j : ℕ} (hl : xs₀.length = d) (hj : j < d) :
    (Atom.var j).ev (xs₀ ++ r) = (Atom.var j).ev xs₀ := atom_ev_append hl (a := .var j) hj r

theorem ev_hi' {xs₀ r : List ℤ} {d j : ℕ} (hl : xs₀.length = d) (hj : d ≤ j) :
    (Atom.var j).ev (xs₀ ++ r) = r.getD (j - d) 0 := getD_hi hl r hj

theorem argVals_app {xs₀ r : List ℤ} {d : ℕ} {args : List Atom} (hl : xs₀.length = d)
    (hws : ∀ a ∈ args, a.WS d) : argVals (xs₀ ++ r) args = argVals xs₀ args := by
  unfold argVals
  exact List.map_congr_left fun a ha => atom_ev_append hl (hws a ha) r

theorem monus_min (a b : ℕ) :
    Op.app .sub (a : ℤ) (Op.app .monus (a : ℤ) (b : ℤ)) = ((min a b : ℕ) : ℤ) := by
  simp only [Op.app]
  rw [max_def]
  split_ifs <;> omega

theorem monus_nat (a b : ℕ) : Op.app .monus (a : ℤ) (b : ℤ) = ((a - b : ℕ) : ℤ) := by
  simp only [Op.app]
  rw [max_def]
  split_ifs <;> omega

theorem encL_len (l : List ℕ) : (encL l).length = l.length := by simp [encL]

section Mux

variable {P : Progs} {C₀ n p i : ℕ} {H : ChildFrame C₀ n p i (final C₀ n p)} {b aC aπ t c Cm Ca : ℕ}

/-- **The four multiplexers** (level 57). -/
theorem muxT_twin (G : Good P C₀ n p i H b aC aπ t c Cm Ca) {xs₀ : List ℤ} (hl : xs₀.length = 57)
    {R : Mem → Prop} (hR : StableH R) {K q8 cv h2 h3 h4 h5 h6 h7 : ℕ} {a0 b0 a1 b1 a4 a5 : List ℕ}
    (e21 : (Atom.var 21).ev xs₀ = (K : ℤ)) (e34 : (Atom.var 34).ev xs₀ = (q8 : ℤ))
    (e38 : (Atom.var 38).ev xs₀ = (cv : ℤ))
    (e39 : (Atom.var 39).ev xs₀ = ((encL a0).length : ℤ)) (e41 : (Atom.var 41).ev xs₀ = (h2 : ℤ))
    (e42 : (Atom.var 42).ev xs₀ = ((encL b0).length : ℤ)) (e44 : (Atom.var 44).ev xs₀ = (h3 : ℤ))
    (e45 : (Atom.var 45).ev xs₀ = ((encL a1).length : ℤ)) (e47 : (Atom.var 47).ev xs₀ = (h4 : ℤ))
    (e48 : (Atom.var 48).ev xs₀ = ((encL b1).length : ℤ)) (e50 : (Atom.var 50).ev xs₀ = (h5 : ℤ))
    (e51 : (Atom.var 51).ev xs₀ = ((encL a4).length : ℤ)) (e53 : (Atom.var 53).ev xs₀ = (h6 : ℤ))
    (e54 : (Atom.var 54).ev xs₀ = ((encL a5).length : ℤ)) (e56 : (Atom.var 56).ev xs₀ = (h7 : ℤ))
    (hH : ∀ m, R m → HeapAt m h2 (encL a0) ∧ HeapAt m h3 (encL b0) ∧ HeapAt m h4 (encL a1) ∧
      HeapAt m h5 (encL b1) ∧ HeapAt m h6 (encL a4) ∧ HeapAt m h7 (encL a5))
    (l0 : a0.length ≤ t) (l1 : a1.length ≤ t) (l4 : a4.length ≤ t) (l5 : a5.length ≤ t)
    {Bt : ℕ} (hval : ∀ N : ℕ, N ≤ q8 + 9 * K + t → ∀ Z, Bt ≤ Z → ((N : ℕ) : ℤ).natAbs < 2 ^ Z)
    (hBM : ∀ k : ℕ, k ≤ q8 + 9 * K → (k + 3 * t).size + Cm ≤ Bt) :
    IsTwin P.muxT 57 (fun xs m => xs = xs₀ ∧ R m)
      (fun _ _ => encGtL (muxW q8 cv a0 b0) ++ (encGtL (muxW (q8 + 3 * K) cv a1 b1) ++
        (encGtL (muxW (q8 + 6 * K) cv a4 b0) ++ encGtL (muxW (q8 + 9 * K) cv a5 b1))))
      (fun _ => 12 + 4 * (Cm * (t + 1))) (fun _ => Bt) := by
  rw [encL_len] at e39 e42 e45 e48 e51 e54
  apply mono_K (hB := le_refl _)
  unfold Progs.muxT
  apply bind_K .mul (wsl 3 57) (wsv 21 57 (by norm_num)) (x := ((3 * K : ℕ) : ℤ))
    (hxB := hval _ (by omega)) (hnext := rfl)
  · rw [e21]; show (3 : ℤ) * (K : ℤ) = _; push_cast; ring
  apply bind_K .add (wsv 34 58 (by norm_num)) (wsv 57 58 (by norm_num))
    (x := ((q8 + 3 * K : ℕ) : ℤ)) (hxB := hval _ (by omega)) (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ)])
    (hnext := by simp)
  · rw [ev_lo' (j := 34) hl (by norm_num), e34, ev_hi' (j := 57) hl (by norm_num)]
    show (q8 : ℤ) + ((3 * K : ℕ) : ℤ) = _; push_cast; ring
  apply bind_K .add (wsv 58 59 (by norm_num)) (wsv 57 59 (by norm_num))
    (x := ((q8 + 6 * K : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_hi' (j := 58) hl (by norm_num), ev_hi' (j := 57) hl (by norm_num)]
    show ((q8 + 3 * K : ℕ) : ℤ) + ((3 * K : ℕ) : ℤ) = _; push_cast; ring
  apply bind_K .add (wsv 59 60 (by norm_num)) (wsv 57 60 (by norm_num))
    (x := ((q8 + 9 * K : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ),
      ((q8 + 9 * K : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_hi' (j := 59) hl (by norm_num), ev_hi' (j := 57) hl (by norm_num)]
    show ((q8 + 6 * K : ℕ) : ℤ) + ((3 * K : ℕ) : ℤ) = _; push_cast; ring
  -- the four minimum lengths
  apply bind_K .monus (wsv 39 61 (by norm_num)) (wsv 42 61 (by norm_num))
    (x := ((a0.length - b0.length : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ),
      ((q8 + 9 * K : ℕ) : ℤ), ((a0.length - b0.length : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_lo' (j := 39) hl (by norm_num), e39, ev_lo' (j := 42) hl (by norm_num), e42]; exact monus_nat _ _
  apply bind_K .sub (wsv 39 62 (by norm_num)) (wsv 61 62 (by norm_num))
    (x := ((min a0.length b0.length : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ),
      ((q8 + 9 * K : ℕ) : ℤ), ((a0.length - b0.length : ℕ) : ℤ), ((min a0.length b0.length : ℕ) : ℤ)])
    (hnext := by simp)
  · rw [ev_lo' (j := 39) hl (by norm_num), e39, ev_hi' (j := 61) hl (by norm_num)]
    show Op.app .sub (a0.length : ℤ) ((a0.length - b0.length : ℕ) : ℤ) = _
    rw [← monus_nat]; exact monus_min _ _
  apply bind_K .monus (wsv 45 63 (by norm_num)) (wsv 48 63 (by norm_num))
    (x := ((a1.length - b1.length : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ),
      ((q8 + 9 * K : ℕ) : ℤ), ((a0.length - b0.length : ℕ) : ℤ), ((min a0.length b0.length : ℕ) : ℤ),
      ((a1.length - b1.length : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_lo' (j := 45) hl (by norm_num), e45, ev_lo' (j := 48) hl (by norm_num), e48]; exact monus_nat _ _
  apply bind_K .sub (wsv 45 64 (by norm_num)) (wsv 63 64 (by norm_num))
    (x := ((min a1.length b1.length : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ),
      ((q8 + 9 * K : ℕ) : ℤ), ((a0.length - b0.length : ℕ) : ℤ), ((min a0.length b0.length : ℕ) : ℤ),
      ((a1.length - b1.length : ℕ) : ℤ), ((min a1.length b1.length : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_lo' (j := 45) hl (by norm_num), e45, ev_hi' (j := 63) hl (by norm_num)]
    show Op.app .sub (a1.length : ℤ) ((a1.length - b1.length : ℕ) : ℤ) = _
    rw [← monus_nat]; exact monus_min _ _
  apply bind_K .monus (wsv 51 65 (by norm_num)) (wsv 42 65 (by norm_num))
    (x := ((a4.length - b0.length : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ),
      ((q8 + 9 * K : ℕ) : ℤ), ((a0.length - b0.length : ℕ) : ℤ), ((min a0.length b0.length : ℕ) : ℤ),
      ((a1.length - b1.length : ℕ) : ℤ), ((min a1.length b1.length : ℕ) : ℤ),
      ((a4.length - b0.length : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_lo' (j := 51) hl (by norm_num), e51, ev_lo' (j := 42) hl (by norm_num), e42]; exact monus_nat _ _
  apply bind_K .sub (wsv 51 66 (by norm_num)) (wsv 65 66 (by norm_num))
    (x := ((min a4.length b0.length : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ),
      ((q8 + 9 * K : ℕ) : ℤ), ((a0.length - b0.length : ℕ) : ℤ), ((min a0.length b0.length : ℕ) : ℤ),
      ((a1.length - b1.length : ℕ) : ℤ), ((min a1.length b1.length : ℕ) : ℤ),
      ((a4.length - b0.length : ℕ) : ℤ), ((min a4.length b0.length : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_lo' (j := 51) hl (by norm_num), e51, ev_hi' (j := 65) hl (by norm_num)]
    show Op.app .sub (a4.length : ℤ) ((a4.length - b0.length : ℕ) : ℤ) = _
    rw [← monus_nat]; exact monus_min _ _
  apply bind_K .monus (wsv 54 67 (by norm_num)) (wsv 48 67 (by norm_num))
    (x := ((a5.length - b1.length : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ),
      ((q8 + 9 * K : ℕ) : ℤ), ((a0.length - b0.length : ℕ) : ℤ), ((min a0.length b0.length : ℕ) : ℤ),
      ((a1.length - b1.length : ℕ) : ℤ), ((min a1.length b1.length : ℕ) : ℤ),
      ((a4.length - b0.length : ℕ) : ℤ), ((min a4.length b0.length : ℕ) : ℤ),
      ((a5.length - b1.length : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_lo' (j := 54) hl (by norm_num), e54, ev_lo' (j := 48) hl (by norm_num), e48]; exact monus_nat _ _
  apply bind_K .sub (wsv 54 68 (by norm_num)) (wsv 67 68 (by norm_num))
    (x := ((min a5.length b1.length : ℕ) : ℤ)) (hxB := hval _ (by omega))
    (xs₁ := xs₀ ++ [((3 * K : ℕ) : ℤ), ((q8 + 3 * K : ℕ) : ℤ), ((q8 + 6 * K : ℕ) : ℤ),
      ((q8 + 9 * K : ℕ) : ℤ), ((a0.length - b0.length : ℕ) : ℤ), ((min a0.length b0.length : ℕ) : ℤ),
      ((a1.length - b1.length : ℕ) : ℤ), ((min a1.length b1.length : ℕ) : ℤ),
      ((a4.length - b0.length : ℕ) : ℤ), ((min a4.length b0.length : ℕ) : ℤ),
      ((a5.length - b1.length : ℕ) : ℤ), ((min a5.length b1.length : ℕ) : ℤ)]) (hnext := by simp)
  · rw [ev_lo' (j := 54) hl (by norm_num), e54, ev_hi' (j := 67) hl (by norm_num)]
    show Op.app .sub (a5.length : ℤ) ((a5.length - b1.length : ℕ) : ℤ) = _
    rw [← monus_nat]; exact monus_min _ _
  -- the four calls
  have hws : ∀ (l : List ℕ), (∀ j ∈ l, j < 69) → ∀ a ∈ l.map Atom.var, a.WS 69 := by
    intro l hl a ha
    simp only [List.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact hl j hj
  have hlt : ∀ (l : List ℕ) (Z : ℕ), ∀ a ∈ l.map Atom.var, a.Lit Z := fun l Z => lit_vars l
  apply seqP hR
  · exact mux_call G (args := [34, 38, 41, 44, 62].map Atom.var) (hws _ (by decide)) (hlt _) rfl
      (by simp only [argVals, List.map_cons, List.map_nil]
          rw [ev_lo' (j := 34) hl (by norm_num), e34, ev_lo' (j := 38) hl (by norm_num), e38, ev_lo' (j := 41) hl (by norm_num), e41, ev_lo' (j := 44) hl (by norm_num), e44, ev_hi' (j := 62) hl (by norm_num)]; rfl)
      (fun m hm => ⟨(hH m hm).1, (hH m hm).2.1⟩) (by omega) (hBM _ (by omega))
  apply seqP hR
  · exact mux_call G (args := [58, 38, 47, 50, 64].map Atom.var) (hws _ (by decide)) (hlt _) rfl
      (by simp only [argVals, List.map_cons, List.map_nil]
          rw [ev_hi' (j := 58) hl (by norm_num), ev_lo' (j := 38) hl (by norm_num), e38, ev_lo' (j := 47) hl (by norm_num), e47, ev_lo' (j := 50) hl (by norm_num), e50, ev_hi' (j := 64) hl (by norm_num)]; rfl)
      (fun m hm => ⟨(hH m hm).2.2.1, (hH m hm).2.2.2.1⟩) (by omega) (hBM _ (by omega))
  apply seqP hR
  · exact mux_call G (args := [59, 38, 53, 44, 66].map Atom.var) (hws _ (by decide)) (hlt _) rfl
      (by simp only [argVals, List.map_cons, List.map_nil]
          rw [ev_hi' (j := 59) hl (by norm_num), ev_lo' (j := 38) hl (by norm_num), e38, ev_lo' (j := 53) hl (by norm_num), e53, ev_lo' (j := 44) hl (by norm_num), e44, ev_hi' (j := 66) hl (by norm_num)]; rfl)
      (fun m hm => ⟨(hH m hm).2.2.2.2.1, (hH m hm).2.1⟩) (by omega) (hBM _ (by omega))
  exact mux_call G (args := [60, 38, 56, 50, 68].map Atom.var) (hws _ (by decide)) (hlt _) rfl
    (by simp only [argVals, List.map_cons, List.map_nil]
        rw [ev_hi' (j := 60) hl (by norm_num), ev_lo' (j := 38) hl (by norm_num), e38, ev_lo' (j := 56) hl (by norm_num), e56, ev_lo' (j := 50) hl (by norm_num), e50, ev_hi' (j := 68) hl (by norm_num)]; rfl)
    (fun m hm => ⟨(hH m hm).2.2.2.2.2, (hH m hm).2.2.2.1⟩) (by omega) (hBM _ (by omega))
  generalize Cm * (t + 1) = y
  omega

end Mux

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
