import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngGen
set_option autoImplicit false

/-! Supporting definitions and lemmas (`num_z`, `num_val`, `word_tag`, `word_reg`, `matrix_length`, `encL_matrix`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP

/-- The zero pin is wire `0`. -/
theorem num_z (d W e : ℕ) : RecordRoot.num (RecordRoot.z d W e) = 0 := by
  rfl


/-- The number of a value bit. -/
theorem num_val (d W e : ℕ) (i j : Fin d) (k : Fin 2) (l : Fin (e + 4)) :
    RecordRoot.num (RecordRoot.valSlot (W := W) (e := e) i j k l) =
      2 + (W + (W + (l + (e + 4) * k + (2 * (e + 4)) * j + d * (2 * (e + 4)) * i))) := by
  simp only [RecordRoot.num, RecordRoot.valSlot]
  rfl

/-- The tag word is wires `2, …, W + 1`. -/
theorem word_tag (d W e : ℕ) :
    RecordRoot.word (@RecordRoot.tag d W e) = (List.range W).map fun t => 2 + t := by
  unfold RecordRoot.word WiredScreen.wordPins
  rw [List.range_eq_range']
  apply List.map_congr_left
  intro t ht
  have h : t < W := by simpa using ht
  simp only [RecordRoot.idx, h, ↓reduceDIte]
  rfl

/-- The register word is wires `W + 2, …, 2W + 1`. -/
theorem word_reg (d W e : ℕ) :
    RecordRoot.word (@RecordRoot.reg d W e) = (List.range W).map fun t => 2 + W + t := by
  unfold RecordRoot.word WiredScreen.wordPins
  rw [List.range_eq_range']
  apply List.map_congr_left
  intro t ht
  have h : t < W := by simpa using ht
  simp only [RecordRoot.idx, h, ↓reduceDIte]
  show 2 + (W + t) = 2 + W + t
  omega

/-- The value words have width `e + 4`. -/
theorem matrix_length (d W e : ℕ) (i j : Fin d) (k : Fin 2) :
    (RecordRoot.matrix d W e i j k).length = e + 4 := by
  simp [RecordRoot.matrix, RecordRoot.word, WiredScreen.wordPins]

/-! ### The array of value words in closed form -/

/-- One value word, encoded. -/
theorem encL_matrix (d W e : ℕ) (i j : Fin d) (k : Fin 2) :
    encL (RecordRoot.matrix d W e i j k) = (List.range (e + 4)).map (fun l =>
      (((2 + (W + (W + ((e + 4) * 2 * d * (i : ℕ) + (e + 4) * 2 * (j : ℕ) + (e + 4) * (k : ℕ) + l)))) : ℕ) : ℤ)) := by
  unfold encL RecordRoot.matrix RecordRoot.word WiredScreen.wordPins
  rw [List.range_eq_range', List.map_map]
  apply List.map_congr_left
  intro l hl
  have h : l < e + 4 := by simpa using hl
  simp only [Function.comp_apply, RecordRoot.idx, h, ↓reduceDIte]
  rw [num_val]
  congr 4
  simp only
  ring

theorem flatMap_range_map (b c : ℕ) (F : ℕ → ℤ) : ∀ a : ℕ,
    (List.range a).flatMap (fun i => (List.range b).map (fun t => F (c + b * i + t))) =
      (List.range (b * a)).map (fun t => F (c + t))
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_map b c F a, Nat.mul_succ, List.range_add,
      List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 2
    funext t
    simp only [Function.comp_apply]
    congr 1
    ring

theorem flatMap_finRange_map (a b c : ℕ) (F : ℕ → ℤ) :
    (List.finRange a).flatMap (fun i : Fin a => (List.range b).map (fun t => F (c + b * (i : ℕ) + t))) =
      (List.range (b * a)).map (fun t => F (c + t)) := by
  have key : ∀ G : ℕ → List ℤ, (List.finRange a).flatMap (fun i : Fin a => G i) = (List.range a).flatMap G := by
    intro G
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  rw [← flatMap_range_map b c F a]
  exact key (fun i => (List.range b).map (fun t => F (c + b * i + t)))

/-- **The array of value words** is the progression `2 + 2W, 2 + 2W + 1, …` of length `2 d d (e + 4)`. -/
theorem encAP_matrix (d W e : ℕ) :
    encAP (RecordRoot.matrix d W e) =
      (List.range ((d * d * e + d * d * 4) * 2)).map (fun t => ((2 + (W + (W + t)) : ℕ) : ℤ)) := by
  set F : ℕ → ℤ := fun t => ((2 + (W + (W + t)) : ℕ) : ℤ) with hF
  have s1 : ∀ i j : Fin d, (List.finRange 2).flatMap (fun k => encL (RecordRoot.matrix d W e i j k)) =
      (List.range ((e + 4) * 2)).map (fun t => F ((e + 4) * 2 * d * (i : ℕ) + (e + 4) * 2 * (j : ℕ) + t)) := by
    intro i j
    simp only [encL_matrix]
    exact flatMap_finRange_map 2 (e + 4) ((e + 4) * 2 * d * (i : ℕ) + (e + 4) * 2 * (j : ℕ)) F
  have s2 : ∀ i : Fin d, (List.finRange d).flatMap (fun j => (List.finRange 2).flatMap
      (fun k => encL (RecordRoot.matrix d W e i j k))) =
      (List.range ((e + 4) * 2 * d)).map (fun t => F ((e + 4) * 2 * d * (i : ℕ) + t)) := by
    intro i
    simp only [s1]
    exact flatMap_finRange_map d ((e + 4) * 2) ((e + 4) * 2 * d * (i : ℕ)) F
  unfold encAP
  simp only [s2]
  have h3 := flatMap_finRange_map d ((e + 4) * 2 * d) 0 F
  simp only [Nat.zero_add] at h3
  rw [h3, show (e + 4) * 2 * d * d = (d * d * e + d * d * 4) * 2 by ring]

/-! ### The twin -/

/-- **The twin of the array of value words** (parameters `d, W, e`): the count
`(d d e + d d 4) 2` (no intermediate above it, also at `d = 0`), the base `W + W + 2`, then one loop. -/
def matT : LProg :=
  .bind .mul (.var 0) (.var 0) <| .bind .mul (.var 3) (.var 2) <| .bind .mul (.var 3) (.lit 4) <|
    .bind .add (.var 4) (.var 5) <| .bind .mul (.var 6) (.lit 2) <| .bind .add (.var 1) (.var 1) <|
    .bind .add (.var 8) (.lit 2) <| .loop (.var 7) (.bind .add (.var 9) (.var 10) (.out (.var 11)))

theorem flatMap_single (l : List ℕ) (f : ℕ → ℤ) : l.flatMap (fun t => [f t]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

/-- **The twin with explicit constants**: work `10 (d d (e + 4) + 1)`, width bound `cap.size + 3`. -/
theorem matrix_twin_explicit (d W e : ℕ) :
    IsTwin matT 3 (fun xs _ => xs = [(d : ℤ), (W : ℤ), (e : ℤ)])
      (fun _ _ => encAP (RecordRoot.matrix d W e))
      (fun _ => 10 * (d * d * (e + 4) + 1)) (fun _ => (RecordRoot.cap d W e).size + 3) := by
  obtain ⟨c, hc⟩ : ∃ c, c = (d * d * e + d * d * 4) * 2 := ⟨_, rfl⟩
  have hcz : (((d : ℤ) * d * e + d * d * 4) * 2) = (c : ℤ) := by rw [hc]; push_cast; ring
  have hcap : RecordRoot.cap d W e = W + W + 2 + c := by
    rw [RecordRoot.length_formula, hc]; ring
  set E : List ℤ := [(d : ℤ), (W : ℤ), (e : ℤ), (d : ℤ) * d, (d : ℤ) * d * e, (d : ℤ) * d * 4,
    (d : ℤ) * d * e + d * d * 4, (c : ℤ), (W : ℤ) + W, (W : ℤ) + W + 2] with hE
  have hrun : ∀ m : Mem, matT.run [(d : ℤ), (W : ℤ), (e : ℤ)] m = (LProg.loop (.var 7)
      (.bind .add (.var 9) (.var 10) (.out (.var 11)))).run E m := by
    intro m
    simp only [matT, LProg.run, W5q.ev_var, W5q.ev_lit, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hcz, hE]
  have hwork : ∀ m : Mem, matT.work [(d : ℤ), (W : ℤ), (e : ℤ)] m = 7 + (LProg.loop (.var 7)
      (.bind .add (.var 9) (.var 10) (.out (.var 11)))).work E m := by
    intro m
    simp only [matT, LProg.work, W5q.ev_var, W5q.ev_lit, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hcz, hE]
    omega
  have hcE : ((Atom.var 7).ev E).toNat = c := by
    simp only [hE, W5q.ev_var, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
  have hbody : ∀ i < c, ∀ m : Mem, (fun _ : List ℤ => True) m.heap →
      ((LProg.bind .add (.var 9) (.var 10) (.out (.var 11))).run (E ++ [(i : ℤ)]) m).buf =
        m.buf ++ [(W : ℤ) + W + 2 + i] ∧
      (LProg.bind .add (.var 9) (.var 10) (.out (.var 11))).work (E ++ [(i : ℤ)]) m ≤ 3 := by
    intro i _ m _
    simp [hE, LProg.run, LProg.work, Op.app]
  have hout : (List.range c).flatMap (fun i : ℕ => [(W : ℤ) + W + 2 + (i : ℤ)]) = encAP (RecordRoot.matrix d W e) := by
    rw [encAP_matrix, ← hc, flatMap_single]
    apply List.map_congr_left
    intro t _
    push_cast; ring
  have hW : 7 + (2 + c * (3 + 2)) ≤ 10 * (d * d * (e + 4) + 1) := by
    rw [hc]; ring_nf; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [matT, LProg.WS, Atom.WS]
  · intro xs m _ hxs
    subst hxs
    obtain ⟨c1, -⟩ := W5q.loopOut_spec (env := E) (c := .var 7) (K := c) (Q := fun _ => True)
      (F := fun i => [(W : ℤ) + W + 2 + i]) (Wo := 3) hcE (fun _ _ _ => trivial) hbody (m := m) trivial
    rw [hrun, c1, hout]
  · intro xs m _ hxs
    subst hxs
    obtain ⟨-, c2⟩ := W5q.loopOut_spec (env := E) (c := .var 7) (K := c) (Q := fun _ => True)
      (F := fun i => [(W : ℤ) + W + 2 + i]) (Wo := 3) hcE (fun _ _ _ => trivial) hbody (m := m) trivial
    rw [hwork]
    omega
  · intro Z xs m _ hxs hB hEnv hM h1 h2
    subst hxs
    have hsz : RecordRoot.cap d W e < 2 ^ Z :=
      lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hcap] at hsz
    have h8 : 8 ≤ 2 ^ Z := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 3 ≤ Z by omega); simpa using this
    have hcapZ : ((W : ℤ) + W + 2 + c) < 2 ^ Z := by exact_mod_cast hsz
    have hdd : d * d ≤ c := by
      rw [hc]; nlinarith
    have hdde : d * d * e ≤ c := by rw [hc]; nlinarith
    have hF : matT.Fits Z [(d : ℤ), (W : ℤ), (e : ℤ)] m := by
      have hfl := W5q.loopOut_fits (env := E) (c := .var 7) (K := c) (Q := fun _ => True)
        (F := fun i => [(W : ℤ) + W + 2 + i]) (Wo := 3) (Z := Z) hcE (fun _ _ _ => trivial) hbody
        (fun i hi m' _ hb1 _ => by
          simp only [hE, LProg.Fits, W5q.ev_var, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
            List.getD_cons_zero]
          have hic : (i : ℤ) < c := by exact_mod_cast hi
          exact ⟨W5q.nab (by positivity) (by linarith), by omega⟩)
        (m := m) trivial (by omega) (by omega)
      have z1 : (d : ℤ) * d ≤ c := by exact_mod_cast hdd
      have z2 : (d : ℤ) * d * e ≤ c := by exact_mod_cast hdde
      have z3 : (d : ℤ) * d * 4 ≤ c := by exact_mod_cast (show d * d * 4 ≤ c by rw [hc]; omega)
      have z4 : (d : ℤ) * d * e + d * d * 4 ≤ c := by
        exact_mod_cast (show d * d * e + d * d * 4 ≤ c by rw [hc]; omega)
      rw [hE] at hfl
      simp only [matT, LProg.Fits, W5q.ev_var, W5q.ev_lit, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, hcz]
      refine ⟨W5q.nab (by positivity) (by linarith), W5q.nab (by positivity) (by linarith),
        W5q.nab (by positivity) (by linarith), W5q.nab (by positivity) (by linarith),
        W5q.nab (by positivity) (by linarith), W5q.nab (by positivity) (by linarith),
        W5q.nab (by positivity) (by linarith), hfl⟩
    exact ⟨hF, memB_run matT _ m (lit_of_lmax matT (by
      have hl : matT.lmax ≤ 4 := by decide
      omega)) hEnv hM hF⟩


end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

