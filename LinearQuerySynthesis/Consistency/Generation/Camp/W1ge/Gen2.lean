import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Gen1

set_option autoImplicit false

/-!
`ordP`: `j:= eJ` (`y % M`) into `c + 21`, `r₁:= 0`, `r₂:= 0`, `L + 1` into `c + 33`, the loop over the `L + 1`
rounds, `r₁:= acc` (`= oRdL n p i`), the loop over `j` rounds, `r₂:= acc` (`= oRd j`). **`ordP_spec`**: the block
`b25 n p y i j oc (oRdL n p i) (oRd j)`, the registers below `w` other than `c + 21`, `c + 23 … c + 28`, `c + 33`
kept, time `ordC`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB

theorem p10aMr_length (n p y i : ℕ) : (p10 n p y i ++ PrmC.aMr n p i).length = 21 := rfl

theorem regsAt_b25 {s : St} {c n p y i j oc r1 r2 : ℕ} :
    RegsAt s c (b25 n p y i j oc r1 r2) ↔ RegsAt s c (p10 n p y i ++ PrmC.aMr n p i) ∧ s.reg (c + 21) = j ∧
      s.reg (c + 22) = oc ∧ s.reg (c + 23) = r1 ∧ s.reg (c + 24) = r2 := by
  show RegsAt s c ((p10 n p y i ++ PrmC.aMr n p i) ++ [j, oc, r1, r2]) ↔ _
  rw [regsAt_append, p10aMr_length, regsAt_cons, regsAt_cons, regsAt_cons, regsAt_single]

theorem b25_split (n p y i j oc r1 r2 : ℕ) : b25 n p y i j oc r1 r2 = gL n p ++ ([y, i, itS n (Prm.J n - i),
    itS n (Prm.J n - i - 1), itS n (Prm.J n - i - 1 - 1)] ++ (PrmC.aMr n p i ++ [j, oc, r1, r2])) := by
  simp only [b25, p10, List.append_assoc, List.cons_append, List.nil_append]

theorem p10aMr_split (n p y i : ℕ) : p10 n p y i ++ PrmC.aMr n p i = (gL n p ++ [y]) ++ ([i, itS n (Prm.J n - i),
    itS n (Prm.J n - i - 1), itS n (Prm.J n - i - 1 - 1)] ++ PrmC.aMr n p i) := by
  simp only [p10, List.append_assoc, List.cons_append, List.nil_append]

/-- **The rounds of an entry.** -/
def ordP (c w zr : ℕ) (eJ : AE) : Prog :=
  .seq (W1ga.evP c 6 zr w (c + 21) eJ)
    (.seq (W1ga.evPL c 0 zr w (c + 23) [.lit 0, .lit 0])
      (.seq (W1ga.evP c 5 zr w (c + 33) lp1E)
        (.seq (rsP c zr w (c + 33))
          (.seq (W1ga.evP c 26 zr w (c + 23) cpyE)
            (.seq (rsP c zr w (c + 21))
              (W1ga.evP c 26 zr w (c + 24) cpyE))))))

/-- The time of `ordP`. -/
def ordC (eJ : AE) (n p Zi : ℕ) : ℕ :=
  8 * (eJ.ops + 1) * AE.opC (Zs n p) * cB Zi +
    8 * (AE.opsL [.lit 0, .lit 0] + ([.lit 0, .lit 0] : List AE).length) * AE.opC (Zs n p) * cB Zi +
    8 * (lp1E.ops + 1) * AE.opC (Zs n p) * cB Zi + rsC (Prm.L n p + 1) (Zs n p) Zi +
    8 * (cpyE.ops + 1) * AE.opC (Zs n p) * cB Zi + rsC (Prm.L n p + 1) (Zs n p) Zi +
    8 * (cpyE.ops + 1) * AE.opC (Zs n p) * cB Zi

theorem rsC_mono {a b Z Zi : ℕ} (h : a ≤ b) : rsC a Z Zi ≤ rsC b Z Zi := by
  unfold rsC
  have := Nat.mul_le_mul_right (cB Zi + 8 * opsR * AE.opC Z * cB Zi) h
  omega

theorem opsR_eq : opsR = 60 := by decide

theorem getD_last (L : List ℕ) (x : ℕ) : ((L ++ [x]).getD L.length 0 : ℕ) = x  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.SelT.getD_snoc_self, *]

/-- **The rounds of an entry.** -/
theorem ordP_spec (n p k i j oc c w zr Zi : ℕ) (eJ : AE) (s : St)
    (hi : i < Prm.J n) (heJ : eJ.eval (gL n p ++ [k]) = j) (hLtJ : eJ.Lt (gL n p ++ [k]) (Zs n p))
    (hj : j ≤ Prm.L n p + 1) (hk : k ≤ 2 ^ (20 * vA2 n p)) (hoc : oc ≤ 2 ^ (214 * vA2 n p))
    (hw : c + 64 ≤ w) (hzr : zr = c + 30) (hW : w + 4 * (eJ.ops + 64) + 8 < 2 ^ Zi)
    (hZi : Zs n p ≤ Zi)
    (hs : RegsAt s c (p10 n p k i ++ PrmC.aMr n p i)) (hoc' : s.reg (c + 22) = oc)
    (hz : s.reg zr = (Zs n p : ℤ)) :
    RegsAt ((ordP c w zr eJ).run s).val c (b25 n p k i j oc (PrmC.oRdL n p i) ((PrmC.dP0 n p i).oRd j)) ∧
    (∀ r, r < w → r ≠ c + 21 → (r < c + 23 ∨ c + 29 ≤ r) → r ≠ c + 33 →
      ((ordP c w zr eJ).run s).val.reg r = s.reg r) ∧
    ((ordP c w zr eJ).run s).val.arr = s.arr ∧ ((ordP c w zr eJ).run s).val.out = s.out ∧
    ((ordP c w zr eJ).run s).cost ≤ ordC eJ n p Zi := by
  subst hzr
  have hZ2 : 2 ≤ Zs n p := by have := Zs_ge n p; omega
  have hL := L2_le20 n p
  have hL9 := L2_le n p
  have hj20 : j ≤ 2 ^ (20 * vA2 n p) := by omega
  have hZpow : 2 ^ Zs n p ≤ 2 ^ Zi := Nat.pow_le_pow_right (by norm_num) hZi
  have hL9Z : 2 ^ (9 * vA2 n p) ≤ 2 ^ Zs n p := Nat.pow_le_pow_right (by norm_num) (by unfold Zs; omega)
  have hcnt : Prm.L n p + 1 < 2 ^ Zi := by omega
  have hjZ : j < 2 ^ Zi := by omega
  have hZi1 : 1 ≤ Zi := by have := Zs_ge n p; omega
  have hops : opsR = 60 := opsR_eq
  have hA0 := atomsOK_blk (y := k) (i := i) (j := j) (oc := oc) (r1 := 0) (r2 := 0) (a := 0) (jj := 0) (tt := 0)
    (t := 0) hi.le hk hj20 hoc (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _)
  have hgk : RegsAt s c (gL n p ++ [k]) := by
    rw [p10aMr_split] at hs; exact (regsAt_append.1 hs).1
  -- step 1: `j`
  obtain ⟨a1, a2, a3, a4, ac⟩ := evP_step (c := c) (k := 6) (zr := c + 30) (w := w) (d := c + 21) (e := eJ)
    (as := gL n p ++ [k]) (Z := Zs n p) (Zi := Zi) (s := s) rfl (by omega) (by omega) hZ2 hLtJ (by omega)
    (by unfold W1ga.scr; omega) ⟨hgk, hz⟩
  set s1 := ((W1ga.evP c 6 (c + 30) w (c + 21) eJ).run s).val with hs1
  rw [heJ] at a1
  have hz1 : s1.reg (c + 30) = Zs n p := by rw [a2 _ (by omega) (by omega), hz]
  -- step 2: `r₁ := 0`, `r₂ := 0`
  obtain ⟨b1, b2, b3, b4, bc⟩ := evPL_step (c := c) (k := 0) (zr := c + 30) (w := w) (d := c + 23)
    (es := [.lit 0, .lit 0]) (as := []) (Z := Zs n p) (Zi := Zi) (s := s1) rfl (by omega) (by omega) hZ2
    (by show c + 23 + 2 ≤ w; omega) (Or.inr (by omega)) (Or.inr (by show c + 23 + 2 ≤ c + 30; omega))
    (fun e he => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> exact lit_lt hZ2 (by norm_num))
    (by have h0 : W1ga.scrL [AE.lit 0, AE.lit 0] = 8 := rfl; rw [h0]; omega) ⟨regsAt_nil _ _, hz1⟩
  set s2 := ((W1ga.evPL c 0 (c + 30) w (c + 23) [.lit 0, .lit 0]).run s1).val with hs2
  have k2 : ∀ r, r < w → (r < c + 23 ∨ c + 25 ≤ r) → s2.reg r = s1.reg r := fun r hr h => b2 r (by
    show r < c + 23 ∨ c + 23 + 2 ≤ r; omega) hr
  have hB2 : RegsAt s2 c (b25 n p k i j oc 0 0) := by
    refine regsAt_b25.2 ⟨regsAt_frame_lt hs fun r h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
    · rw [p10aMr_length] at h2
      rw [k2 r (by omega) (by omega), a2 r (by omega) (by omega)]
    · rw [k2 _ (by omega) (by omega)]; exact a1
    · rw [k2 _ (by omega) (by omega), a2 _ (by omega) (by omega)]; exact hoc'
    · exact (regsAt_cons.1 b1).1
    · exact regsAt_single.1 (regsAt_cons.1 b1).2
  have hz2 : s2.reg (c + 30) = Zs n p := by rw [k2 _ (by omega) (by omega), hz1]
  -- step 3: `L + 1`
  have hgL : RegsAt s2 c (gL n p) := by
    rw [b25_split] at hB2; exact (regsAt_append.1 hB2).1
  have hAg : AtomsOK (vA2 n p) (gL n p) caS := by
    rw [b25_split, List.append_assoc] at hA0; exact atomsOK_prefix hA0
  obtain ⟨c1, c2, c3, c4, cc⟩ := evP_step (c := c) (k := 5) (zr := c + 30) (w := w) (d := c + 33) (e := lp1E)
    (as := gL n p) (Z := Zs n p) (Zi := Zi) (s := s2) rfl (by omega) (by omega) hZ2
    (ltS hAg lp1E f_lp1E.1 f_lp1E.2) (by omega) (by unfold W1ga.scr; have h6 : lp1E.ops = 6 := (by decide); omega)
    ⟨hgL, hz2⟩
  set s3 := ((W1ga.evP c 5 (c + 30) w (c + 33) lp1E).run s2).val with hs3
  rw [lp1E_val] at c1
  have hB3 : RegsAt s3 c (b25 n p k i j oc 0 0) :=
    regsAt_frame_lt hB2 fun r h1 h2 => c2 r (by rw [b25_length] at h2; omega) (by rw [b25_length] at h2; omega)
  have hz3 : s3.reg (c + 30) = Zs n p := by rw [c2 _ (by omega) (by omega), hz2]
  -- step 4: the `L + 1` rounds
  obtain ⟨d1, d2, d3, d4, d5, dc⟩ := rsP_spec n p k i j oc 0 0 (Prm.L n p + 1) c (c + 30) w (c + 33) (Zs n p) Zi s3
    (Or.inr (by omega)) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by rw [hops]; omega) hZ2 hcnt hZi1
    (rsLt_of hi.le hk hj20 hoc (Nat.zero_le _) (Nat.zero_le _) le_rfl) ⟨hB3, hz3⟩ c1
  set s4 := ((rsP c (c + 30) w (c + 33)).run s3).val with hs4
  have hB4 : RegsAt s4 c (b25 n p k i j oc 0 0) :=
    regsAt_frame_lt hB3 fun r h1 h2 => d3 r (by rw [b25_length] at h2; omega) (by rw [b25_length] at h2; omega)
  have hz4 : s4.reg (c + 30) = Zs n p := by rw [d3 _ (by omega) (by omega), hz3]
  -- step 5: `r₁ := acc`
  have hA5 := atomsOK_blk (y := k) (i := i) (j := j) (oc := oc) (r1 := 0) (r2 := 0) (a := PrmC.oRdL n p i)
    (jj := 0) (tt := 0) (t := 0) hi.le hk hj20 hoc (Nat.zero_le _) (Nat.zero_le _) (oRdL_le hi.le) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨e1, e2, e3, e4, ec⟩ := evP_step (c := c) (k := 26) (zr := c + 30) (w := w) (d := c + 23) (e := cpyE)
    (as := b25 n p k i j oc 0 0 ++ [PrmC.oRdL n p i]) (Z := Zs n p) (Zi := Zi) (s := s4) (by simp [b25_length])
    (by omega) (by omega) hZ2
    (ltS (atomsOK_prefix (L₂ := [0, 0, 0]) (by rw [List.append_assoc]; exact hA5)) cpyE f_cpyE.1 f_cpyE.2)
    (by omega) (by unfold W1ga.scr; have : cpyE.ops = 0 := rfl; omega)
    ⟨regsAt_append.2 ⟨hB4, by rw [b25_length]; exact regsAt_single.2 d1⟩, hz4⟩
  set s5 := ((W1ga.evP c 26 (c + 30) w (c + 23) cpyE).run s4).val with hs5
  have e1' : s5.reg (c + 23) = (PrmC.oRdL n p i : ℤ) := by
    rw [e1]; show (((b25 n p k i j oc 0 0 ++ [PrmC.oRdL n p i]).getD (b25 n p k i j oc 0 0).length 0 : ℕ) : ℤ) = _
    rw [getD_last]
  obtain ⟨q1, q2, q3, -, q5⟩ := regsAt_b25.1 hB4
  have hB5 : RegsAt s5 c (b25 n p k i j oc (PrmC.oRdL n p i) 0) := by
    refine regsAt_b25.2 ⟨regsAt_frame_lt q1 fun r h1 h2 => ?_, ?_, ?_, e1', ?_⟩
    · rw [p10aMr_length] at h2; exact e2 r (by omega) (by omega)
    · rw [e2 _ (by omega) (by omega)]; exact q2
    · rw [e2 _ (by omega) (by omega)]; exact q3
    · rw [e2 _ (by omega) (by omega)]; exact q5
  have hz5 : s5.reg (c + 30) = Zs n p := by rw [e2 _ (by omega) (by omega), hz4]
  have hj5 : s5.reg (c + 21) = j := (regsAt_b25.1 hB5).2.1
  -- step 6: the `j` rounds
  obtain ⟨f1, f2, f3, f4, f5, fc⟩ := rsP_spec n p k i j oc (PrmC.oRdL n p i) 0 j c (c + 30) w (c + 21) (Zs n p) Zi
    s5 (Or.inl (by omega)) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by rw [hops]; omega) hZ2 hjZ
    hZi1 (rsLt_of hi.le hk hj20 hoc (oRdL_le hi.le) (Nat.zero_le _) hj) ⟨hB5, hz5⟩ hj5
  set s6 := ((rsP c (c + 30) w (c + 21)).run s5).val with hs6
  have hB6 : RegsAt s6 c (b25 n p k i j oc (PrmC.oRdL n p i) 0) :=
    regsAt_frame_lt hB5 fun r h1 h2 => f3 r (by rw [b25_length] at h2; omega) (by rw [b25_length] at h2; omega)
  have hz6 : s6.reg (c + 30) = Zs n p := by rw [f3 _ (by omega) (by omega), hz5]
  -- step 7: `r₂ := acc`
  have hA7 := atomsOK_blk (y := k) (i := i) (j := j) (oc := oc) (r1 := PrmC.oRdL n p i) (r2 := 0)
    (a := (PrmC.dP0 n p i).oRd j) (jj := 0) (tt := 0) (t := 0) hi.le hk hj20 hoc (oRdL_le hi.le) (Nat.zero_le _)
    (oRd_le hi.le hj20) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨g1, g2, g3, g4, gc⟩ := evP_step (c := c) (k := 26) (zr := c + 30) (w := w) (d := c + 24) (e := cpyE)
    (as := b25 n p k i j oc (PrmC.oRdL n p i) 0 ++ [(PrmC.dP0 n p i).oRd j]) (Z := Zs n p) (Zi := Zi) (s := s6)
    (by simp [b25_length]) (by omega) (by omega) hZ2
    (ltS (atomsOK_prefix (L₂ := [0, 0, 0]) (by rw [List.append_assoc]; exact hA7)) cpyE f_cpyE.1 f_cpyE.2)
    (by omega) (by unfold W1ga.scr; have : cpyE.ops = 0 := rfl; omega)
    ⟨regsAt_append.2 ⟨hB6, by rw [b25_length]; exact regsAt_single.2 f1⟩, hz6⟩
  set s7 := ((W1ga.evP c 26 (c + 30) w (c + 24) cpyE).run s6).val with hs7
  have g1' : s7.reg (c + 24) = ((PrmC.dP0 n p i).oRd j : ℤ) := by
    rw [g1]; show (((b25 n p k i j oc (PrmC.oRdL n p i) 0 ++ [(PrmC.dP0 n p i).oRd j]).getD
      (b25 n p k i j oc (PrmC.oRdL n p i) 0).length 0 : ℕ) : ℤ) = _
    rw [getD_last]
  have hval : ((ordP c w (c + 30) eJ).run s).val = s7 := rfl
  have hcost : ((ordP c w (c + 30) eJ).run s).cost = ((W1ga.evP c 6 (c + 30) w (c + 21) eJ).run s).cost +
      (((W1ga.evPL c 0 (c + 30) w (c + 23) [.lit 0, .lit 0]).run s1).cost +
      (((W1ga.evP c 5 (c + 30) w (c + 33) lp1E).run s2).cost +
      (((rsP c (c + 30) w (c + 33)).run s3).cost +
      (((W1ga.evP c 26 (c + 30) w (c + 23) cpyE).run s4).cost +
      (((rsP c (c + 30) w (c + 21)).run s5).cost +
      ((W1ga.evP c 26 (c + 30) w (c + 24) cpyE).run s6).cost))))) := rfl
  rw [hval, hcost]
  obtain ⟨u1, u2, u3, u4, -⟩ := regsAt_b25.1 hB6
  refine ⟨regsAt_b25.2 ⟨regsAt_frame_lt u1 fun r h1 h2 => ?_, ?_, ?_, ?_, g1'⟩, fun r hr h1 h2 h3 => ?_, ?_, ?_, ?_⟩
  · rw [p10aMr_length] at h2; exact g2 r (by omega) (by omega)
  · rw [g2 _ (by omega) (by omega)]; exact u2
  · rw [g2 _ (by omega) (by omega)]; exact u3
  · rw [g2 _ (by omega) (by omega)]; exact u4
  · rw [g2 r (by omega) hr, f3 r hr (by omega), e2 r (by omega) hr, d3 r hr (by omega), c2 r h3 hr,
      k2 r hr (by omega), a2 r h1 hr]
  · rw [g3, f4, e3, d4, c3, b3, a3]
  · rw [g4, f5, e4, d5, c4, b4, a4]
  · unfold ordC
    have r2 := rsC_mono (Z := Zs n p) (Zi := Zi) hj
    omega

end W1ge

end IBC

end LinearQuerySynthesis
