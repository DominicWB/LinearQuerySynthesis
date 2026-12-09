import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Gen3

set_option autoImplicit false

/-!
**`wP_spec`**: for a table of `J M` entries (`1 ≤ M ≤ L + 2`) whose entry `y` is the value of `eV` over the block
`blkY n p M y` (level `i = y / M`, round `j = y % M`), `wP` writes it into array `A` (zero beyond `J M`), keeps the
registers below `b`, the other arrays and the tape, within `totC` at the index width `Zi + 16 + Zs n p`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB W1gd

/-- The block of entry `y`. -/
abbrev blkY (n p M y : ℕ) : List ℕ :=
  b25 n p y (y / M) (y % M) (WireR.oc n p (RS.rCh n p) (y / M)) (PrmC.oRdL n p (y / M))
    ((PrmC.dP0 n p (y / M)).oRd (y % M))

theorem regs_big {b Zi : ℕ} (hb : b < 2 ^ Zi) {j : ℕ} (hj : j ≤ b + 65535) : j < 2 ^ (Zi + 16) := by
  have : 2 ^ (Zi + 16) = 65536 * 2 ^ Zi := by rw [pow_add]; ring
  have : 1 ≤ 2 ^ Zi := Nat.one_le_two_pow
  omega

/-- **The writer of a table of the rounds or of the levels meets its specification.** -/
theorem wP_spec (M : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (eLen eI eJ eV eUpd : AE) (big : Bool)
    (hM1 : ∀ n p, 1 ≤ M n p) (hM2 : ∀ n p, M n p ≤ Prm.L n p + 2)
    (hI : ∀ n p y, eI.eval (gL n p ++ [y]) = y / M n p)
    (hJ : ∀ n p y, eJ.eval (gL n p ++ [y]) = y % M n p)
    (hLen : ∀ n p, eLen.eval [n, p, Prm.J n, Prm.d₀ n] = Prm.J n * M n p)
    (hV : ∀ n p y, y < Prm.J n * M n p → eV.eval (blkY n p (M n p) y) = F n p y)
    (hU : ∀ n p y, y < Prm.J n * M n p → eUpd.eval (blkY n p (M n p) y) =
      if y % M n p + 1 = M n p then WireR.oc n p (RS.rCh n p) (y / M n p) + WireR.nE n p (RS.rCh n p) (y / M n p)
      else WireR.oc n p (RS.rCh n p) (y / M n p))
    (LtI : ∀ n p y, y < Prm.J n * M n p → eI.Lt (gL n p ++ [y]) (Zs n p))
    (LtJ : ∀ n p y, y < Prm.J n * M n p → eJ.Lt (gL n p ++ [y]) (Zs n p))
    (LtLen : ∀ n p, eLen.Lt [n, p, Prm.J n, Prm.d₀ n] (Zb n p))
    (LtV : ∀ n p y, y < Prm.J n * M n p → eV.Lt (blkY n p (M n p) y) (Zv big n p))
    (LtU : ∀ n p y, y < Prm.J n * M n p → eUpd.Lt (blkY n p (M n p) y) (Zs n p))
    (hops : eLen.ops + eI.ops + eJ.ops + eV.ops + eUpd.ops ≤ 4000)
    (A b a Zi : ℕ) (hb : 8 ≤ b) (hA : A < a) (hZ : b + a < 2 ^ Zi) (n p : ℕ) :
    Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ ∀ i, s.arr A i = 0) (wP eLen eI eJ eV eUpd big A b)
      (fun s s' => (∀ i, s'.arr A i = if i < Prm.J n * M n p then ((F n p i : ℕ) : ℤ) else 0) ∧
        (∀ j < b, s'.reg j = s.reg j) ∧ (∀ B, B ≠ A → s'.arr B = s.arr B) ∧ s'.out = s.out)
      (totC eLen eI eJ eV eUpd big (M n p) n p (Zi + 16 + Zs n p)) := by
  intro s ⟨h0, h1, hA0⟩
  set Zx := Zi + 16 + Zs n p with hZx
  have hbZ : b < 2 ^ Zi := by omega
  have hR : ∀ j, j ≤ b + 65535 → j < 2 ^ Zx := fun j hj =>
    lt_of_lt_of_le (regs_big hbZ hj) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZs2 : 2 ≤ Zs n p := by have := Zs_ge n p; omega
  have hZb2 : 2 ≤ Zb n p := by unfold Zb; omega
  have hZx1 : 1 ≤ Zx := by omega
  have hZsx : Zs n p ≤ Zx := by omega
  set len := Prm.J n * M n p with hlen
  have hM1' := hM1 n p
  have hM2' := hM2 n p
  -- the setup
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := setupP_spec n p b KzB Zx hb (hR _ (by omega)) s h0 h1
  have u9 := setupP_d0 n p b KzB Zx hb (hR _ (by omega)) s h0 h1
  set s1 := ((setupP b KzB).run s).val with hs1
  have hzb1 : s1.reg (b + 7) = (Zb n p : ℤ) := by rw [u4, Zb_eq]
  have hN1 : RegsAt s1 b [n, p, Prm.J n, Prm.d₀ n] :=
    regsAt_cons.2 ⟨u1, regsAt_cons.2 ⟨u2, regsAt_cons.2 ⟨by rw [show b + 1 + 1 = b + 2 by omega]; exact u3,
      regsAt_single.2 (by rw [show b + 1 + 1 + 1 = b + 3 by omega]; exact u9)⟩⟩⟩
  -- `Zs`
  have hzo : zsE.ops = 7 := by decide
  obtain ⟨a1, a2, a3, a4, ac⟩ := evP_step (c := b) (k := 4) (zr := b + 7) (w := b + 80) (d := b + 46) (e := zsE)
    (as := [n, p, Prm.J n, Prm.d₀ n]) (Z := Zb n p) (Zi := Zx) (s := s1) rfl (by omega) (by omega) hZb2
    (ltB (atomsOK4b n p) zsE f_big.1 f_big.2) (by omega) (hR _ (by unfold W1ga.scr; omega)) ⟨hN1, hzb1⟩
  set s2 := ((W1ga.evP b 4 (b + 7) (b + 80) (b + 46) zsE).run s1).val with hs2
  have hzs2 : s2.reg (b + 46) = (Zs n p : ℤ) := by rw [a1, zsE_val]; rfl
  have hN2 : RegsAt s2 b [n, p, Prm.J n, Prm.d₀ n] := regsAt_frame_lt hN1 fun r h1 h2 => a2 r (by
    simp at h2; omega) (by simp at h2; omega)
  -- the global atoms
  have hgEo : AE.opsL gE = 172 := by decide
  obtain ⟨g1, g2, g3, g4, gc⟩ := evPL_step (c := b) (k := 4) (zr := b + 46) (w := b + 80) (d := b + 16) (es := gE)
    (as := [n, p, Prm.J n, Prm.d₀ n]) (Z := Zs n p) (Zi := Zx) (s := s2) rfl (by omega) (by omega) hZs2
    (by show b + 16 + 5 ≤ b + 80; omega) (Or.inr (by omega)) (Or.inr (by show b + 16 + 5 ≤ b + 46; omega))
    (fun e he => ltS (atomsOK4 n p) e (mem_wf _root_.LinearQuerySynthesis.IBC.W1ge.gE_small.1 he) (mem_mx _root_.LinearQuerySynthesis.IBC.W1ge.gE_small.2 he))
    (hR _ (by unfold W1ga.scrL; omega)) ⟨hN2, hzs2⟩
  set s3 := ((W1ga.evPL b 4 (b + 46) (b + 80) (b + 16) gE).run s2).val with hs3
  rw [gE_val] at g1
  have k3 : ∀ r, r < b + 80 → (r < b + 16 ∨ b + 21 ≤ r) → s3.reg r = s2.reg r := fun r hr h =>
    g2 r (by show r < b + 16 ∨ b + 16 + 5 ≤ r; omega) hr
  have hN3 : RegsAt s3 b [n, p, Prm.J n, Prm.d₀ n] := regsAt_frame_lt hN2 fun r h1 h2 => k3 r (by
    simp at h2; omega) (by simp at h2; omega)
  have hzb3 : s3.reg (b + 7) = Zb n p := by rw [k3 _ (by omega) (by omega), a2 _ (by omega) (by omega), hzb1]
  have hzs3 : s3.reg (b + 46) = Zs n p := by rw [k3 _ (by omega) (by omega), hzs2]
  -- `len`
  obtain ⟨c1, c2, c3, c4, cc⟩ := evP_step (c := b) (k := 4) (zr := b + 7) (w := b + 80) (d := b + 48) (e := eLen)
    (as := [n, p, Prm.J n, Prm.d₀ n]) (Z := Zb n p) (Zi := Zx) (s := s3) rfl (by omega) (by omega) hZb2
    (LtLen n p) (by omega) (hR _ (by unfold W1ga.scr; omega)) ⟨hN3, hzb3⟩
  set s4 := ((W1ga.evP b 4 (b + 7) (b + 80) (b + 48) eLen).run s3).val with hs4
  rw [hLen] at c1
  have hG4 : RegsAt s4 (b + 16) (gL n p) := regsAt_frame_lt g1 fun r h1 h2 => c2 r (by
    simp [gL] at h2; omega) (by simp [gL] at h2; omega)
  have hzs4 : s4.reg (b + 46) = Zs n p := by rw [c2 _ (by omega) (by omega), hzs3]
  -- `oc := oc 0`
  have hAg : AtomsOK (vA2 n p) (gL n p) caS := by
    have hA0 := atomsOK_blk (y := 0) (i := 0) (j := 0) (oc := 0) (r1 := 0) (r2 := 0) (a := 0) (jj := 0) (tt := 0)
      (t := 0) (n := n) (p := p) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    rw [b25_split, List.append_assoc] at hA0; exact atomsOK_prefix hA0
  obtain ⟨d1, d2, d3, d4, dc⟩ := evP_step (c := b + 16) (k := 5) (zr := b + 46) (w := b + 80) (d := b + 38)
    (e := .atom 0) (as := gL n p) (Z := Zs n p) (Zi := Zx) (s := s4) rfl (by omega) (by omega) hZs2
    (ltS hAg _ f_at0.1 f_at0.2) (by omega) (hR _ (by unfold W1ga.scr; show b + 80 + (4 * 0 + 8) ≤ _; omega))
    ⟨hG4, hzs4⟩
  set s5 := ((W1ga.evP (b + 16) 5 (b + 46) (b + 80) (b + 38) (.atom 0)).run s4).val with hs5
  have d1' : s5.reg (b + 38) = (WireR.oc n p (RS.rCh n p) 0 : ℤ) := d1
  -- the loop
  let body : Prog := .seq (levP (b + 16) (b + 80) (b + 46) eI)
    (.seq (ordP (b + 16) (b + 80) (b + 46) eJ)
      (.seq (W1ga.evP (b + 16) 25 (if big then b + 7 else b + 46) (b + 80) (b + 47) eV)
        (W1ga.evP (b + 16) 25 (b + 46) (b + 80) (b + 38) eUpd)))
  let I : ℕ → St → Prop := fun k t => (∀ r < b, t.reg r = s.reg r) ∧ RegsAt t (b + 16) (gL n p) ∧
    t.reg (b + 38) = (WireR.oc n p (RS.rCh n p) (k / M n p) : ℤ) ∧ t.reg (b + 46) = Zs n p ∧
    t.reg (b + 7) = Zb n p ∧ (∀ B, B ≠ A → t.arr B = s.arr B) ∧ t.out = s.out
  have hfD : ∀ k < len, ((F n p k : ℕ) : ℤ).natAbs < 2 ^ Zv big n p := fun k hk => by
    rw [Int.natAbs_natCast, ← hV n p k hk]; exact lt_of_Lt (by unfold Zv; split <;> omega) _ (LtV n p k hk)
  have hlenZ : len < 2 ^ Zx := by
    have hZs' : Zs n p = 256 * vA2 n p + 2 := rfl
    have h2 : 2 ^ (20 * vA2 n p) * 2 ^ 2 ≤ 2 ^ Zx := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 1 ≤ 2 ^ (20 * vA2 n p) := Nat.one_le_two_pow
    by_cases hl : len = 0
    · rw [hl]; exact Nat.two_pow_pos _
    · have := k_le_V (n := n) (p := p) (k := len - 1) hM2' (by omega)
      omega
  have hbody : ∀ k < len, Triple (fun t => I k t ∧ t.reg (b + 21) = k) body
      (fun t t' => t'.reg (b + 21) = k ∧ t'.reg (b + 47) = ((F n p k : ℕ) : ℤ) ∧ t'.arr A = t.arr A ∧
        I (k + 1) ((t'.setArr A k ((F n p k : ℕ) : ℤ)).setReg (b + 21) ((k : ℤ) + 1)))
      (entC eI eJ eV eUpd big n p Zx) := by
    intro k hk t ⟨⟨t1, t2, t3, t4, t5, t6, t7⟩, tj⟩
    set i := k / M n p with hi_def
    set j := k % M n p with hj_def
    have hi : i < Prm.J n := by
      rw [hi_def]; exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [hlen] at hk; exact hk)
    have hj : j ≤ Prm.L n p + 1 := by have := Nat.mod_lt k (show 0 < M n p by omega); omega
    have hk20 := k_le_V hM2' hk
    have hR0 : RegsAt t (b + 16) (gL n p ++ [k]) :=
      regsAt_append.2 ⟨t2, regsAt_single.2 (by rw [show b + 16 + (gL n p).length = b + 21 from rfl]; exact tj)⟩
    have ht0 : t.reg 0 = n := by rw [t1 0 (by omega), h0]
    -- the level
    obtain ⟨l1, l2, l3, l4, lc⟩ := levP_spec n p k i (b + 16) (b + 80) (b + 46) Zx eI t hi (hI n p k)
      (LtI n p k hk) hk20 (by omega) (by omega) (by omega) (hR _ (by omega)) hR0 (by rw [t4]) ht0
    set t1' := ((levP (b + 16) (b + 80) (b + 46) eI).run t).val with ht1'
    -- the rounds
    obtain ⟨o1, o2, o3, o4, oc⟩ := ordP_spec n p k i j (WireR.oc n p (RS.rCh n p) i) (b + 16) (b + 80) (b + 46) Zx
      eJ t1' hi (hJ n p k) (LtJ n p k hk) hj hk20 (oc_le hi.le) (by omega) (by omega) (hR _ (by omega)) hZsx l1
      (by rw [show b + 16 + 22 = b + 38 by omega, l2 _ (by omega) (by omega)]; exact t3)
      (by rw [l2 _ (by omega) (by omega)]; exact t4)
    set t2' := ((ordP (b + 16) (b + 80) (b + 46) eJ).run t1').val with ht2'
    have k12 : ∀ r, r < b + 16 → t2'.reg r = t.reg r := fun r hr => by
      rw [o2 r (by omega) (by omega) (by omega) (by omega), l2 r (by omega) (by omega)]
    -- the value
    have hzv : t2'.reg (if big then b + 7 else b + 46) = (Zv big n p : ℤ) := by
      cases big
      · show t2'.reg (b + 46) = _
        rw [o2 _ (by omega) (by omega) (by omega) (by omega), l2 _ (by omega) (by omega), t4]; rfl
      · show t2'.reg (b + 7) = _
        rw [k12 _ (by omega), t5]; rfl
    obtain ⟨v1, v2, v3, v4, vc⟩ := evP_step (c := b + 16) (k := 25) (zr := if big then b + 7 else b + 46)
      (w := b + 80) (d := b + 47) (e := eV) (as := blkY n p (M n p) k) (Z := Zv big n p) (Zi := Zx) (s := t2')
      (b25_length _ _ _ _ _ _ _ _) (by omega) (by split <;> omega) (by unfold Zv; split <;> omega) (LtV n p k hk)
      (by omega) (hR _ (by unfold W1ga.scr; omega)) ⟨o1, hzv⟩
    set t3' := ((W1ga.evP (b + 16) 25 (if big then b + 7 else b + 46) (b + 80) (b + 47) eV).run t2').val with ht3'
    rw [hV n p k hk] at v1
    -- the update
    have hR3 : RegsAt t3' (b + 16) (blkY n p (M n p) k) := regsAt_frame_lt o1 fun r h1 h2 => v2 r (by
      rw [b25_length] at h2; omega) (by rw [b25_length] at h2; omega)
    have hzs3' : t3'.reg (b + 46) = Zs n p := by
      rw [v2 _ (by omega) (by omega), o2 _ (by omega) (by omega) (by omega) (by omega), l2 _ (by omega) (by omega),
        t4]
    obtain ⟨w1, w2, w3, w4, wc⟩ := evP_step (c := b + 16) (k := 25) (zr := b + 46) (w := b + 80) (d := b + 38)
      (e := eUpd) (as := blkY n p (M n p) k) (Z := Zs n p) (Zi := Zx) (s := t3') (b25_length _ _ _ _ _ _ _ _)
      (by omega) (by omega) hZs2 (LtU n p k hk) (by omega) (hR _ (by unfold W1ga.scr; omega)) ⟨hR3, hzs3'⟩
    set t4' := ((W1ga.evP (b + 16) 25 (b + 46) (b + 80) (b + 38) eUpd).run t3').val with ht4'
    rw [hU n p k hk, ← oc_upd n p (RS.rCh n p) (M n p) k hM1'] at w1
    have hval : (body.run t).val = t4' := rfl
    have hcost : (body.run t).cost = ((levP (b + 16) (b + 80) (b + 46) eI).run t).cost +
        (((ordP (b + 16) (b + 80) (b + 46) eJ).run t1').cost +
        (((W1ga.evP (b + 16) 25 (if big then b + 7 else b + 46) (b + 80) (b + 47) eV).run t2').cost +
        ((W1ga.evP (b + 16) 25 (b + 46) (b + 80) (b + 38) eUpd).run t3').cost)) := rfl
    have k4 : ∀ r, r < b + 21 → t4'.reg r = t.reg r := fun r hr => by
      rw [w2 r (by omega) (by omega), v2 r (by omega) (by omega), o2 r (by omega) (by omega) (by omega) (by omega),
        l2 r (by omega) (by omega)]
    refine ⟨⟨?_, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, fun B hB => ?_, ?_⟩⟩, ?_⟩
    · show (body.run t).val.reg (b + 21) = k
      rw [hval, w2 _ (by omega) (by omega), v2 _ (by omega) (by omega), o2 _ (by omega) (by omega) (by omega)
        (by omega), l2 _ (by omega) (by omega)]; exact tj
    · show (body.run t).val.reg (b + 47) = _
      rw [hval, w2 _ (by omega) (by omega)]; exact v1
    · show (body.run t).val.arr A = t.arr A
      rw [hval, w3, v3, o3, l3]
    · show (((body.run t).val.setArr A k _).setReg (b + 21) _).reg r = _
      rw [hval, reg_set, ite_eq_right (by omega)]
      show t4'.reg r = _
      rw [k4 r (by omega), t1 r hr]
    · refine regsAt_frame_lt t2 fun r h1 h2 => ?_
      simp only [gL, List.length_cons, List.length_nil] at h2
      show (((body.run t).val.setArr A k _).setReg (b + 21) _).reg r = _
      rw [hval, reg_set, ite_eq_right (by omega)]
      exact k4 r (by omega)
    · show (((body.run t).val.setArr A k _).setReg (b + 21) _).reg (b + 38) = _
      rw [hval, reg_set, ite_eq_right (by omega)]
      exact w1
    · show (((body.run t).val.setArr A k _).setReg (b + 21) _).reg (b + 46) = _
      rw [hval, reg_set, ite_eq_right (by omega)]
      show t4'.reg (b + 46) = _
      rw [w2 _ (by omega) (by omega)]; exact hzs3'
    · show (((body.run t).val.setArr A k _).setReg (b + 21) _).reg (b + 7) = _
      rw [hval, reg_set, ite_eq_right (by omega)]
      show t4'.reg (b + 7) = _
      rw [k4 _ (by omega), t5]
    · show (((body.run t).val.setArr A k _).setReg (b + 21) _).arr B = _
      show Function.update (body.run t).val.arr A _ B = _
      rw [Function.update_of_ne hB, hval, w3, v3, o3, l3]; exact t6 B hB
    · show (((body.run t).val.setArr A k _).setReg (b + 21) _).out = _
      show (body.run t).val.out = _
      rw [hval, w4, v4, o4, l4, t7]
    · rw [hcost]; unfold entC; omega
  have hloop := wrLoopI_spec A (b + 21) (b + 47) (b + 48) body len Zx (Zv big n p) (entC eI eJ eV eUpd big n p Zx)
    (fun k => ((F n p k : ℕ) : ℤ)) I (by omega) (lt_of_lt_of_le (by omega : A < 2 ^ Zi)
      (Nat.pow_le_pow_right (by norm_num) (by omega))) (hR _ (by omega)) (hR _ (by omega)) (hR _ (by omega))
    hlenZ hZx1 hfD hbody
  have hpre : I 0 (s5.setReg (b + 21) 0) ∧ s5.reg (b + 48) = len ∧ ∀ i, s5.arr A i = 0 := by
    have k51 : ∀ r, r < b → s5.reg r = s.reg r := fun r hr => by
      rw [d2 r (by omega) (by omega), c2 r (by omega) (by omega), k3 r (by omega) (by omega),
        a2 r (by omega) (by omega), u5 r (Or.inl hr)]
    refine ⟨⟨fun r hr => ?_, ?_, ?_, ?_, ?_, fun B _ => ?_, ?_⟩, ?_, fun i => ?_⟩
    · rw [reg_set, ite_eq_right (by omega)]; exact k51 r hr
    · refine regsAt_frame_lt hG4 fun r h1 h2 => ?_
      simp only [gL, List.length_cons, List.length_nil] at h2
      rw [reg_set, ite_eq_right (by omega)]; exact d2 r (by omega) (by omega)
    · rw [reg_set, ite_eq_right (by omega), d1', Nat.zero_div]
    · rw [reg_set, ite_eq_right (by omega), d2 _ (by omega) (by omega), hzs4]
    · rw [reg_set, ite_eq_right (by omega), d2 _ (by omega) (by omega), c2 _ (by omega) (by omega), hzb3]
    · show s5.arr B = _; rw [d3, c3, g3, a3, u6]
    · show s5.out = _; rw [d4, c4, g4, a4, u7]
    · rw [d2 _ (by omega) (by omega), c1]
    · rw [d3, c3, g3, a3, u6]; exact hA0 i
  obtain ⟨⟨⟨l1, -, -, -, -, l6, l7⟩, l8⟩, lc⟩ := hloop s5 hpre
  have hval : ((wP eLen eI eJ eV eUpd big A b).run s).val = ((W1jB.wrLoop A (b + 21) (b + 47) (b + 48) body).run s5).val :=
    rfl
  have hcost : ((wP eLen eI eJ eV eUpd big A b).run s).cost = ((setupP b KzB).run s).cost +
      (((W1ga.evP b 4 (b + 7) (b + 80) (b + 46) zsE).run s1).cost +
      (((W1ga.evPL b 4 (b + 46) (b + 80) (b + 16) gE).run s2).cost +
      (((W1ga.evP b 4 (b + 7) (b + 80) (b + 48) eLen).run s3).cost +
      (((W1ga.evP (b + 16) 5 (b + 46) (b + 80) (b + 38) (.atom 0)).run s4).cost +
      ((W1jB.wrLoop A (b + 21) (b + 47) (b + 48) body).run s5).cost)))) := rfl
  refine ⟨⟨fun i => by rw [hval]; exact l8 i, fun j hj => by rw [hval]; exact l1 j hj,
    fun B hB => by rw [hval]; exact l6 B hB, by rw [hval]; exact l7⟩, ?_⟩
  rw [hcost]
  unfold totC
  rw [← hlen]
  omega

end W1ge

end IBC

end LinearQuerySynthesis
