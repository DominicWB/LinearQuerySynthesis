import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Bounds

set_option autoImplicit false

/-!
The block at `c` (`Exprs.lean`), the small width in register `zr = c + 30`, scratch from `w ≥ c + 64`:

* **`levP`**: from `gL ++ [y]` in the block, `i:= eI` (`y / M`), `J - i, J - i - 1, J - i - 2` into
  `c + 34 … c + 36`, `X_k:= itS n (J - i - k)` (`pwXr`, scratch `c + 37 … c + 39`) and `aMr n p i` into the
  block (`levP_spec`);
* Downstream in `W1ge/Gen2.lean`: `ordP` and `ordP_spec` (computing `r₁:= oRdL n p i` and `r₂:= oRd j`);
* `rsLt_of`: the bounds of the loop over the rounds, from the static analysis at `vA2`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB

/-! ### Static facts used here -/

theorem mem_wf {D : ℕ} {ca : List SB} {es : List AE} (h : wfL D ca es = true) {e : AE} (he : e ∈ es) :
    e.wf D ca = true := List.all_eq_true.1 h e he


theorem mem_mx {ca : List SB} {es : List AE} {K : ℕ} (h : mxL ca es ≤ K) {e : AE} (he : e ∈ es) :
    e.mx ca ≤ K := (_root_.LinearQuerySynthesis.IBC.W1z.le_foldr_max _ _ (List.mem_map_of_mem he)).trans h

set_option maxRecDepth 100000 in
theorem f_ttE : ttE.wf 1 caS = true ∧ ttE.mx caS ≤ 256 := by decide
set_option maxRecDepth 100000 in
theorem f_nrdE : nrdE.wf 1 caS = true ∧ nrdE.mx caS ≤ 256 := by decide
set_option maxRecDepth 100000 in
theorem f_addE : addE.wf 1 caS = true ∧ addE.mx caS ≤ 256 := by decide
set_option maxRecDepth 100000 in
theorem f_incE : incE.wf 1 caS = true ∧ incE.mx caS ≤ 256 := by decide
set_option maxRecDepth 100000 in
theorem f_cpyE : cpyE.wf 1 caS = true ∧ cpyE.mx caS ≤ 256 := by decide
set_option maxRecDepth 100000 in
theorem f_lp1E : lp1E.wf 1 caS = true ∧ lp1E.mx caS ≤ 256 := by decide
set_option maxRecDepth 100000 in
theorem f_uE : wfL 1 caS uE = true ∧ mxL caS uE ≤ 256 := by decide
set_option maxRecDepth 100000 in
theorem f_amE : wfL 1 ca9 amE = true ∧ mxL ca9 amE ≤ 256 := by decide

theorem atomsOK_tail {T x : ℕ} {L : List ℕ} {c : SB} {ca : List SB} (h : AtomsOK T (x :: L) (c :: ca)) :
    AtomsOK T L ca := fun i => h (i + 1)

/-! ### The bounds of the loop over the rounds -/

theorem Zs_ge (n p : ℕ) : 770 ≤ Zs n p := by have := V_ge n p; unfold Zs; omega

theorem rsLt_of {n p y i j oc r1 r2 cnt : ℕ} (hi : i ≤ Prm.J n) (hy : y ≤ 2 ^ (20 * vA2 n p))
    (hj : j ≤ 2 ^ (20 * vA2 n p)) (hoc : oc ≤ 2 ^ (214 * vA2 n p)) (hr1 : r1 ≤ 2 ^ (36 * vA2 n p))
    (hr2 : r2 ≤ 2 ^ (36 * vA2 n p)) (hcnt : cnt ≤ Prm.L n p + 1) :
    RsLt n p y i j oc r1 r2 cnt (Zs n p) := by
  intro jj hjj
  have hL := L2_le20 n p
  have hjj' : jj ≤ 2 ^ (20 * vA2 n p) := by omega
  have hjj1 : jj + 1 ≤ 2 ^ (20 * vA2 n p) := by omega
  have hA := atomsOK_blk (a := (PrmC.dP0 n p i).oRd jj) (jj := jj) (tt := (PrmC.dP0 n p i).tt jj)
    (t := (PrmC.dP0 n p i).nRd jj) hi hy hj hoc hr1 hr2 (oRd_le hi hjj') hjj' (tt_le n p i jj) (nRd_le hi hjj')
  have hA1 := atomsOK_blk (a := (PrmC.dP0 n p i).oRd (jj + 1)) (jj := jj) (tt := 0) (t := 0) hi hy hj hoc hr1 hr2
    (oRd_le hi hjj1) hjj' (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨ltS (atomsOK_prefix (L₂ := [(PrmC.dP0 n p i).tt jj, (PrmC.dP0 n p i).nRd jj])
      (by rw [List.append_assoc]; exact hA)) ttE f_ttE.1 f_ttE.2,
    ltS (atomsOK_prefix (L₂ := [(PrmC.dP0 n p i).nRd jj]) (by rw [List.append_assoc]; exact hA)) nrdE
      f_nrdE.1 f_nrdE.2,
    ltS hA addE f_addE.1 f_addE.2,
    ltS (atomsOK_prefix (L₂ := [0, 0]) (by rw [List.append_assoc]; exact hA1)) incE f_incE.1 f_incE.2⟩

/-! ### The level of an entry -/

/-- **The level**: `i`, the schedule iterates, `aMr n p i`. -/
def levP (c w zr : ℕ) (eI : AE) : Prog :=
  .seq (W1ga.evP c 6 zr w (c + 6) eI)
    (.seq (W1ga.evPL c 7 zr w (c + 34) uE)
      (.seq (pwXr c w zr (c + 7) (c + 34) (c + 37) (c + 38) (c + 39))
        (.seq (pwXr c w zr (c + 8) (c + 35) (c + 37) (c + 38) (c + 39))
          (.seq (pwXr c w zr (c + 9) (c + 36) (c + 37) (c + 38) (c + 39))
            (W1ga.evPL (c + 1) 9 zr w (c + 10) amE)))))

/-- The time of `levP`. -/
def levC (eI : AE) (n p Zi : ℕ) : ℕ :=
  8 * (eI.ops + 1) * AE.opC (Zs n p) * cB Zi + 8 * (AE.opsL uE + 3) * AE.opC (Zs n p) * cB Zi +
    3 * pwXc n (Prm.J n) (Zs n p) Zi (Zs n p) + 8 * (AE.opsL amE + 11) * AE.opC (Zs n p) * cB Zi

theorem pwXc_mono {n B B' Z Zi D : ℕ} (h : B ≤ B') : pwXc n B Z Zi D ≤ pwXc n B' Z Zi D := by
  unfold pwXc
  have := Nat.mul_le_mul_right (6 * cB D + 15 * (Zi + D + 1)) h
  omega

theorem uE_eval (n p k i : ℕ) :
    uE.map (AE.eval (gL n p ++ [k, i])) = [Prm.J n - i, Prm.J n - i - 1, Prm.J n - i - 1 - 1] := uE_val n p k i

theorem sched_width (n p : ℕ) : 2 ^ (n + 1) < 2 ^ Zs n p ∧ n < 2 ^ Zs n p ∧ Prm.J n + 1 < 2 ^ Zs n p ∧
    256 < 2 ^ Zs n p := by
  have hV := V_ge n p
  have hJ := Prm.J_le n
  have hZn : n + 9 ≤ Zs n p := by unfold Zs; omega
  have h9 : 2 ^ (n + 9) ≤ 2 ^ Zs n p := Nat.pow_le_pow_right (by norm_num) hZn
  have e9 : 2 ^ (n + 9) = 512 * 2 ^ n := by rw [pow_add]; ring
  have e1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **The level of an entry.** -/
theorem levP_spec (n p k i c w zr Zi : ℕ) (eI : AE) (s : St)
    (hi : i < Prm.J n) (heI : eI.eval (gL n p ++ [k]) = i) (hLtI : eI.Lt (gL n p ++ [k]) (Zs n p))
    (hk : k ≤ 2 ^ (20 * vA2 n p)) (hc : 1 ≤ c) (hw : c + 64 ≤ w) (hzr : zr = c + 30)
    (hW : w + 4 * (eI.ops + 50) + 8 < 2 ^ Zi)
    (hs : RegsAt s c (gL n p ++ [k])) (hz : s.reg zr = (Zs n p : ℤ)) (h0 : s.reg 0 = n) :
    RegsAt ((levP c w zr eI).run s).val c (p10 n p k i ++ PrmC.aMr n p i) ∧
    (∀ r, r < w → (r < c + 6 ∨ (c + 21 ≤ r ∧ r < c + 34) ∨ c + 40 ≤ r) →
      ((levP c w zr eI).run s).val.reg r = s.reg r) ∧
    ((levP c w zr eI).run s).val.arr = s.arr ∧ ((levP c w zr eI).run s).val.out = s.out ∧
    ((levP c w zr eI).run s).cost ≤ levC eI n p Zi := by
  subst hzr
  have hZ2 : 2 ≤ Zs n p := by have := Zs_ge n p; omega
  obtain ⟨sw1, sw2, sw3, sw4⟩ := sched_width n p
  have hops_u : AE.opsL uE = 6 := by decide
  have hops_a : AE.opsL amE = 2 := by decide
  have hJ := Prm.J_le n
  -- the atoms `gL ++ [k, i]` meet their bounds
  have hAblk := atomsOK_blk (y := k) (i := i) (j := 0) (oc := 0) (r1 := 0) (r2 := 0) (a := 0) (jj := 0) (tt := 0)
    (t := 0) hi.le hk (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  -- step 1: `i`
  obtain ⟨a1, a2, a3, a4, ac⟩ := evP_step (c := c) (k := 6) (zr := c + 30) (w := w) (d := c + 6) (e := eI)
    (as := gL n p ++ [k]) (Z := Zs n p) (Zi := Zi) (s := s) rfl (by omega) (by omega) hZ2 hLtI (by omega)
    (by unfold W1ga.scr; omega) ⟨hs, hz⟩
  set s1 := ((W1ga.evP c 6 (c + 30) w (c + 6) eI).run s).val with hs1
  rw [heI] at a1
  have hR1 : RegsAt s1 c (gL n p ++ [k, i]) := by
    rw [show gL n p ++ [k, i] = (gL n p ++ [k]) ++ [i] by simp]
    refine regsAt_append.2 ⟨regsAt_frame_lt hs fun r h1 h2 => a2 r (by simp [gL] at h2; omega) (by
      simp [gL] at h2; omega), regsAt_single.2 ?_⟩
    simpa [gL] using a1
  have hz1 : s1.reg (c + 30) = Zs n p := by rw [a2 _ (by omega) (by omega), hz]
  -- step 2: the counts
  have hAu : AtomsOK (vA2 n p) (gL n p ++ [k, i]) caS := atomsOK_prefix (L₁ := gL n p ++ [k, i])
    (L₂ := [itS n (Prm.J n - i), itS n (Prm.J n - i - 1), itS n (Prm.J n - i - 1 - 1)] ++ PrmC.aMr n p i ++
      [0, 0, 0, 0, 0, 0, 0, 0]) hAblk
  obtain ⟨b1, b2, b3, b4, bc⟩ := evPL_step (c := c) (k := 7) (zr := c + 30) (w := w) (d := c + 34) (es := uE)
    (as := gL n p ++ [k, i]) (Z := Zs n p) (Zi := Zi) (s := s1) rfl (by omega) (by omega) hZ2
    (by show c + 34 + 3 ≤ w; omega) (Or.inr (by omega)) (Or.inl (by omega))
    (fun e he => ltS hAu e (mem_wf f_uE.1 he) (mem_mx f_uE.2 he)) (by unfold W1ga.scrL; omega) ⟨hR1, hz1⟩
  set s2 := ((W1ga.evPL c 7 (c + 30) w (c + 34) uE).run s1).val with hs2
  rw [uE_eval] at b1
  have u0 : s2.reg (c + 34) = ((Prm.J n - i : ℕ) : ℤ) := by simpa using (regsAt_cons.1 b1).1
  have u1 : s2.reg (c + 35) = ((Prm.J n - i - 1 : ℕ) : ℤ) := by
    simpa using (regsAt_cons.1 (regsAt_cons.1 b1).2).1
  have u2 : s2.reg (c + 36) = ((Prm.J n - i - 1 - 1 : ℕ) : ℤ) := by
    simpa using (regsAt_single.1 (regsAt_cons.1 (regsAt_cons.1 b1).2).2)
  have k2 : ∀ r, r < w → (r < c + 34 ∨ c + 37 ≤ r) → s2.reg r = s1.reg r := fun r hr h =>
    b2 r (by simp [uE]; omega) hr
  have hz2 : s2.reg (c + 30) = Zs n p := by rw [k2 _ (by omega) (by omega), hz1]
  have h02 : s2.reg 0 = n := by rw [k2 0 (by omega) (by omega), a2 0 (by omega) (by omega), h0]
  -- steps 3-5: the iterates
  obtain ⟨x1, x2, x3, x4, xc⟩ := pwXr_spec n c w (c + 30) (c + 7) (c + 34) (c + 37) (c + 38) (c + 39) Zi (Zs n p)
    (Zs n p) (Prm.J n - i) s2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hZ2 sw1 sw2 (by omega) sw4 hz2 h02 u0
  set s3 := ((pwXr c w (c + 30) (c + 7) (c + 34) (c + 37) (c + 38) (c + 39)).run s2).val with hs3
  have k3 : ∀ r, r < w → r ≠ c + 7 → r ≠ c + 37 → r ≠ c + 38 → r ≠ c + 39 → s3.reg r = s2.reg r :=
    fun r hr h1 h2 h3 h4 => x2 r h1 h2 h3 h4 hr
  obtain ⟨y1, y2, y3, y4, yc⟩ := pwXr_spec n c w (c + 30) (c + 8) (c + 35) (c + 37) (c + 38) (c + 39) Zi (Zs n p)
    (Zs n p) (Prm.J n - i - 1) s3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hZ2 sw1 sw2 (by omega) sw4 (by rw [k3 _ (by omega) (by omega) (by omega) (by omega) (by omega), hz2])
    (by rw [k3 _ (by omega) (by omega) (by omega) (by omega) (by omega), h02])
    (by rw [k3 _ (by omega) (by omega) (by omega) (by omega) (by omega), u1])
  set s4 := ((pwXr c w (c + 30) (c + 8) (c + 35) (c + 37) (c + 38) (c + 39)).run s3).val with hs4
  have k4 : ∀ r, r < w → r ≠ c + 8 → r ≠ c + 37 → r ≠ c + 38 → r ≠ c + 39 → s4.reg r = s3.reg r :=
    fun r hr h1 h2 h3 h4 => y2 r h1 h2 h3 h4 hr
  obtain ⟨z1, z2, z3, z4, zc⟩ := pwXr_spec n c w (c + 30) (c + 9) (c + 36) (c + 37) (c + 38) (c + 39) Zi (Zs n p)
    (Zs n p) (Prm.J n - i - 1 - 1) s4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hZ2 sw1 sw2 (by omega) sw4
    (by rw [k4 _ (by omega) (by omega) (by omega) (by omega) (by omega),
      k3 _ (by omega) (by omega) (by omega) (by omega) (by omega), hz2])
    (by rw [k4 _ (by omega) (by omega) (by omega) (by omega) (by omega),
      k3 _ (by omega) (by omega) (by omega) (by omega) (by omega), h02])
    (by rw [k4 _ (by omega) (by omega) (by omega) (by omega) (by omega),
      k3 _ (by omega) (by omega) (by omega) (by omega) (by omega), u2])
  set s5 := ((pwXr c w (c + 30) (c + 9) (c + 36) (c + 37) (c + 38) (c + 39)).run s4).val with hs5
  have k5 : ∀ r, r < w → r ≠ c + 9 → r ≠ c + 37 → r ≠ c + 38 → r ≠ c + 39 → s5.reg r = s4.reg r :=
    fun r hr h1 h2 h3 h4 => z2 r h1 h2 h3 h4 hr
  -- the first ten registers
  have hP10 : RegsAt s5 c (p10 n p k i) := by
    show RegsAt s5 c (gL n p ++ [k, i] ++ [itS n (Prm.J n - i), itS n (Prm.J n - i - 1),
      itS n (Prm.J n - i - 1 - 1)])
    refine regsAt_append.2 ⟨regsAt_frame_lt hR1 fun r h1 h2 => ?_, ?_⟩
    · simp [gL] at h2
      rw [k5 r (by omega) (by omega) (by omega) (by omega) (by omega), k4 r (by omega) (by omega) (by omega)
        (by omega) (by omega), k3 r (by omega) (by omega) (by omega) (by omega) (by omega),
        k2 r (by omega) (by omega)]
    · simp only [gL, List.length_append, List.length_cons, List.length_nil]
      refine regsAt_cons.2 ⟨?_, regsAt_cons.2 ⟨?_, regsAt_single.2 ?_⟩⟩
      · rw [k5 _ (by omega) (by omega) (by omega) (by omega) (by omega), k4 _ (by omega) (by omega) (by omega)
          (by omega) (by omega)]; exact x1
      · rw [k5 _ (by omega) (by omega) (by omega) (by omega) (by omega), show c + 7 + 1 = c + 8 by omega]; exact y1
      · rw [show c + 7 + 1 + 1 = c + 9 by omega]; exact z1
  have hz5 : s5.reg (c + 30) = Zs n p := by
    rw [k5 _ (by omega) (by omega) (by omega) (by omega) (by omega), k4 _ (by omega) (by omega) (by omega)
      (by omega) (by omega), k3 _ (by omega) (by omega) (by omega) (by omega) (by omega), hz2]
  -- step 6: `aMr`
  have hS9 : RegsAt s5 (c + 1) [n, p, Prm.J n, Prm.d₀ n, k, i, itS n (Prm.J n - i), itS n (Prm.J n - i - 1),
      itS n (Prm.J n - i - 1 - 1)] := (regsAt_cons.1 hP10).2
  have hA9 : AtomsOK (vA2 n p) [n, p, Prm.J n, Prm.d₀ n, k, i, itS n (Prm.J n - i), itS n (Prm.J n - i - 1),
      itS n (Prm.J n - i - 1 - 1)] ca9 := by
    have e1 : b25 n p k i 0 0 0 0 ++ [0, 0, 0, 0] = WireR.oc n p (RS.rCh n p) 0 :: ([n, p, Prm.J n, Prm.d₀ n, k, i,
        itS n (Prm.J n - i), itS n (Prm.J n - i - 1), itS n (Prm.J n - i - 1 - 1)] ++
        (PrmC.aMr n p i ++ [0, 0, 0, 0, 0, 0, 0, 0])) := by simp [b25, p10, gL]
    have e2 : caS = (0, dInf, 214, 1) :: ca9 := rfl
    rw [e1, e2] at hAblk
    exact atomsOK_prefix (L₂ := PrmC.aMr n p i ++ [0, 0, 0, 0, 0, 0, 0, 0]) (atomsOK_tail hAblk)
  obtain ⟨m1, m2, m3, m4, mc⟩ := evPL_step (c := c + 1) (k := 9) (zr := c + 30) (w := w) (d := c + 10) (es := amE)
    (Z := Zs n p) (Zi := Zi) (s := s5) rfl (by omega) (by omega) hZ2 (by show c + 10 + 11 ≤ w; omega)
    (Or.inr (by omega)) (Or.inr (by show c + 10 + 11 ≤ c + 30; omega)) (fun e he => ltS hA9 e (mem_wf f_amE.1 he) (mem_mx f_amE.2 he))
    (by unfold W1ga.scrL; omega) ⟨hS9, hz5⟩
  rw [amE_val hi] at m1
  set s6 := ((W1ga.evPL (c + 1) 9 (c + 30) w (c + 10) amE).run s5).val with hs6
  have hval : ((levP c w (c + 30) eI).run s).val = s6 := rfl
  have hcost : ((levP c w (c + 30) eI).run s).cost = ((W1ga.evP c 6 (c + 30) w (c + 6) eI).run s).cost +
      (((W1ga.evPL c 7 (c + 30) w (c + 34) uE).run s1).cost +
      (((pwXr c w (c + 30) (c + 7) (c + 34) (c + 37) (c + 38) (c + 39)).run s2).cost +
      (((pwXr c w (c + 30) (c + 8) (c + 35) (c + 37) (c + 38) (c + 39)).run s3).cost +
      (((pwXr c w (c + 30) (c + 9) (c + 36) (c + 37) (c + 38) (c + 39)).run s4).cost +
      ((W1ga.evPL (c + 1) 9 (c + 30) w (c + 10) amE).run s5).cost)))) := rfl
  rw [hval, hcost]
  refine ⟨regsAt_append.2 ⟨regsAt_frame_lt hP10 fun r h1 h2 => m2 r (by simp [p10, gL] at h2; omega) (by
      simp [p10, gL] at h2; omega), by simpa [p10, gL] using m1⟩, fun r hr hr' => ?_, ?_, ?_, ?_⟩
  · rw [m2 r (by simp [amE]; omega) hr, k5 r hr (by omega) (by omega) (by omega) (by omega),
      k4 r hr (by omega) (by omega) (by omega) (by omega), k3 r hr (by omega) (by omega) (by omega) (by omega),
      k2 r hr (by omega), a2 r (by omega) hr]
  · rw [m3, z3, y3, x3, b3, a3]
  · rw [m4, z4, y4, x4, b4, a4]
  · unfold levC
    rw [hops_u] at bc ⊢
    rw [hops_a] at mc ⊢
    have p1 := pwXc_mono (n := n) (Z := Zs n p) (Zi := Zi) (D := Zs n p) (show Prm.J n - i ≤ Prm.J n by omega)
    have p2 := pwXc_mono (n := n) (Z := Zs n p) (Zi := Zi) (D := Zs n p) (show Prm.J n - i - 1 ≤ Prm.J n by omega)
    have p3 := pwXc_mono (n := n) (Z := Zs n p) (Zi := Zi) (D := Zs n p)
      (show Prm.J n - i - 1 - 1 ≤ Prm.J n by omega)
    have e3 : (uE.length : ℕ) = 3 := rfl
    have e11 : (amE.length : ℕ) = 11 := rfl
    rw [e3] at bc; rw [e11] at mc
    omega

end W1ge

end IBC

end LinearQuerySynthesis
