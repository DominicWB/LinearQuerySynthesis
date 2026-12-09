import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.DefsV

set_option autoImplicit false

/-!
# The machine toolkit of the two-width template compiler

Adapted here, the names with suffix `V` and the signatures (index width `F.Z`): `RelV.of_frame`,
`RelV.keep`, `callN_specV`, `callZ_specV`, `callB_specV` (B2V; the read condition), `rdVM_specV`,
`setVM_specV`, `loopP_specV` (let-compile in place of the compile). New: `callZ_specW`, `callB_specW` (the
constant at a width `Zc ≥ F.Z`, for the wide constants), `reads_toD12`, `rowsW_ofV`, `ins_readsV`, `cstW_le`,
`lc_pre`.
-/

/-! ## Section definitions (`RelV.of_frame`, `callN_specV`, `callZ_specW`, `callZ_specV`, `reads_toD12`, ...) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

theorem RelV.of_frame {cs : CS} {s s' : St} {Ch : ℕ → Prop} (h : RelV Y F Zb cs s)
    (hr : ∀ j < Y.BB, ¬ Ch j → s'.reg j = s.reg j) (ha : ∀ A < Y.a, s'.arr A = s.arr A)
    (hC : ∀ j, Ch j → Y.b + 8 ≤ j) (hb : 4 ≤ Y.b) (ha5 : 3 ≤ Y.a) (hga : Y.g + 2 + 2 * Y.T ≤ Y.a) :
    RelV Y F Zb cs s' := by
  have hBB : Y.b + 8 ≤ Y.BB := by simp only [Lay.BB]; omega
  have kr : ∀ j < Y.b + 8, s'.reg j = s.reg j := fun j hj => hr j (by omega) (fun h' => by have := hC j h'; omega)
  obtain ⟨ectx, env, rk, rW, rz0, rz1, rpW, rt, rnv, rsh, rows, vm, hh4, hh5⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := env
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ectx
    refine ⟨?_, ?_, ?_, ?_, fun u hu => ?_, h5, h6, h7⟩
    · rw [kr 0 (by omega)]; exact h0
    · rw [kr 1 (by omega)]; exact h1
    · rw [kr 2 (by omega)]; exact h2
    · rw [kr 3 (by omega)]; exact h3
    · rw [ha 0 (by omega)]; exact h4 u hu
  · refine ⟨fun i => by rw [ha Y.g (by omega)]; exact e1 i, fun i => by rw [ha (Y.g + 1) (by omega)]; exact e2 i,
      fun t ht i => ?_, e4⟩
    rw [ha (Y.g + 2 + 2 * t) (by omega), ha (Y.g + 3 + 2 * t) (by omega)]
    exact e3 t ht i
  · rw [kr _ (by omega)]; exact rk
  · rw [kr _ (by omega)]; exact rW
  · rw [kr _ (by omega)]; exact rz0
  · rw [kr _ (by omega)]; exact rz1
  · rw [kr _ (by omega)]; exact rpW
  · rw [kr _ (by omega)]; exact rt
  · rw [kr _ (by omega)]; exact rnv
  · rw [kr _ (by omega)]; exact rsh
  · intro i hi; refine ⟨(rows i hi).1, fun j hj => ?_⟩; rw [ha 1 (by omega)]; exact (rows i hi).2 j hj
  · intro i; rw [ha 2 (by omega)]; exact vm i
  · rw [kr _ (by omega)]; exact hh4
  · rw [kr _ (by omega)]; exact hh5

theorem callN_specV (H : HypV Y F Zb KN KZ KB) {L : ℕ} (e : NE) {r : ℕ} {ctx : List ℕ} {s : St}
    (hL : L ≤ Y.D) (hctx : ctx.length = L) (he : e.Lt F.E ctx F.Z) (hsz : szNE e ≤ Y.D)
    (henv : EnvAt s Y.g Y.T F.E) (hc : CtxAt s Y.CB ctx) (hr : r < Y.BB) :
    KeepR Y (· = r) s ((Y.callN L e r).run s).val ∧
      ((Y.callN L e r).run s).val.reg r = (e.eval F.E ctx : ℤ) ∧
      ((Y.callN L e r).run s).cost ≤ (e.evalC F.E ctx).cost + (2 * KN * szNE e + 8) * cB F.Z := by
  have hfr := H.fr
  have hBB' : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hBB : Y.CB + L ≤ Y.BB := by simp only [Lay.CB]; omega
  have hga : Y.g + 2 + 2 * Y.T ≤ Y.AA := by have := H.ga; simp only [Lay.AA]; omega
  obtain ⟨⟨h1, h2, h3, h4⟩, hcost⟩ := H.pn Y.g Y.T L e Y.CB Y.BB Y.AA hBB hga (by have := H.g3; omega)
    F.Z F.E ctx hctx hfr he s ⟨henv, hc⟩
  rw [NE.evalC_val] at h1
  have hv : e.eval F.E ctx < 2 ^ F.Z := NE.lt_root he
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hc2 := mv_cost_le (Z := F.Z) (s := ((Y.PN Y.g Y.T L e Y.CB Y.BB Y.AA).run s).val) (d := r) (x := Y.BB)
    (by omega) (by omega) (by rw [h1, Int.natAbs_natCast]; omega)
  have hs : (neSz e).size ≤ cB F.Z := size_le_cB (lt_succ_pow (by have := neSz_le e; omega))
  have hm : KN * neSz e * (cB F.Z + (neSz e).size) ≤ 2 * KN * szNE e * cB F.Z := by
    have := neSz_le e
    calc KN * neSz e * (cB F.Z + (neSz e).size) ≤ KN * szNE e * (cB F.Z + cB F.Z) := by gcongr
      _ = 2 * KN * szNE e * cB F.Z := by ring
  have hx : (2 * KN * szNE e + 8) * cB F.Z = 2 * KN * szNE e * cB F.Z + 8 * cB F.Z := by ring
  refine ⟨⟨fun j hj hne => ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Lay.callN, run_seq_val, mv_run]; rw [sR_ne _ _ hne, h2 j hj]
  · simp only [Lay.callN, run_seq_val, mv_run, sR_arr]; exact h3
  · simp only [Lay.callN, run_seq_val, mv_run, sR_out]; exact h4
  · simp only [Lay.callN, run_seq_val, mv_run, sR_self]; exact h1
  · rw [Lay.callN, run_seq_cost]; simp only at hcost; omega

/--
 **An integer template into register `r` at a width `Zc ≥ F.Z`** (the F1a is per call in its width):
the wide constants are evaluated at `Zb`, the others at the index width.
-/
theorem callZ_specW (H : HypV Y F Zb KN KZ KB) {Zc : ℕ} (hZc : F.Z ≤ Zc) {L : ℕ} (e : ZE) {r : ℕ} {ctx : List ℕ} {s : St}
    (hL : L ≤ Y.D) (hctx : ctx.length = L) (he : e.Lt F.E ctx Zc) (hsz : szZE e ≤ Y.D)
    (henv : EnvAt s Y.g Y.T F.E) (hc : CtxAt s Y.CB ctx) (hr : r < Y.BB) :
    KeepR Y (· = r) s ((Y.callZ L e r).run s).val ∧
      ((Y.callZ L e r).run s).val.reg r = e.eval F.E ctx ∧
      ((Y.callZ L e r).run s).cost ≤ (e.evalC F.E ctx).cost + (2 * KZ * szZE e + 8) * cB Zc := by
  have hZZ : 2 ^ F.Z ≤ 2 ^ Zc := Nat.pow_le_pow_right (by norm_num) hZc
  have hfr : Y.BB + Y.AA < 2 ^ Zc := lt_of_lt_of_le H.fr hZZ
  have hBB' : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hBB : Y.CB + L ≤ Y.BB := by simp only [Lay.CB]; omega
  have hga : Y.g + 2 + 2 * Y.T ≤ Y.AA := by have := H.ga; simp only [Lay.AA]; omega
  obtain ⟨⟨h1, h2, h3, h4⟩, hcost⟩ := H.pz Y.g Y.T L e Y.CB Y.BB Y.AA hBB hga (by have := H.g3; omega)
    Zc F.E ctx hctx hfr he s ⟨henv, hc⟩
  rw [ZE.evalC_val] at h1
  have hv : (e.eval F.E ctx).natAbs < 2 ^ Zc := ZE.lt_root he
  have h2Z : 2 ^ (Zc + 1) = 2 * 2 ^ Zc := by rw [pow_succ]; ring
  have hc2 := mv_cost_le (Z := Zc) (s := ((Y.PZ Y.g Y.T L e Y.CB Y.BB Y.AA).run s).val) (d := r) (x := Y.BB)
    (by omega) (by omega) (by rw [h1]; omega)
  have hs : (zeSz e).size ≤ cB Zc := size_le_cB (lt_succ_pow (by have := zeSz_le e; omega))
  have hm : KZ * zeSz e * (cB Zc + (zeSz e).size) ≤ 2 * KZ * szZE e * cB Zc := by
    have := zeSz_le e
    calc KZ * zeSz e * (cB Zc + (zeSz e).size) ≤ KZ * szZE e * (cB Zc + cB Zc) := by gcongr
      _ = 2 * KZ * szZE e * cB Zc := by ring
  have hx : (2 * KZ * szZE e + 8) * cB Zc = 2 * KZ * szZE e * cB Zc + 8 * cB Zc := by ring
  refine ⟨⟨fun j hj hne => ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Lay.callZ, run_seq_val, mv_run]; rw [sR_ne _ _ hne, h2 j hj]
  · simp only [Lay.callZ, run_seq_val, mv_run, sR_arr]; exact h3
  · simp only [Lay.callZ, run_seq_val, mv_run, sR_out]; exact h4
  · simp only [Lay.callZ, run_seq_val, mv_run, sR_self]; exact h1
  · rw [Lay.callZ, run_seq_cost]; simp only at hcost; omega

/--  **An integer template into register `r`** (`callZ_spec`, index width). -/
theorem callZ_specV (H : HypV Y F Zb KN KZ KB) {L : ℕ} (e : ZE) {r : ℕ} {ctx : List ℕ} {s : St}
    (hL : L ≤ Y.D) (hctx : ctx.length = L) (he : e.Lt F.E ctx F.Z) (hsz : szZE e ≤ Y.D)
    (henv : EnvAt s Y.g Y.T F.E) (hc : CtxAt s Y.CB ctx) (hr : r < Y.BB) :
    KeepR Y (· = r) s ((Y.callZ L e r).run s).val ∧
      ((Y.callZ L e r).run s).val.reg r = e.eval F.E ctx ∧
      ((Y.callZ L e r).run s).cost ≤ (e.evalC F.E ctx).cost + (2 * KZ * szZE e + 8) * cB F.Z :=
  callZ_specW H le_rfl e hL hctx he hsz henv hc hr

/-- Translates local `Reads` to `D12.Reads`. -/
theorem reads_toD12 {Z : ℕ} {κ : XK} {i j m : ℕ} (h : Reads Z κ i j m) : D12.Reads Z κ i j m := by
  cases κ <;> exact h

theorem rowsW_ofV {s : St} {W m Z : ℕ} {R : ℕ → List ℕ} {κ : XK} {i j : ℕ} (h : Rows s W m R)
    (hr : D12.Reads Z κ i j m) : D12.RowsW W R κ i j := by
  cases κ
  · trivial
  · exact ⟨(h i hr.1).1, (h j hr.2).1⟩
  · exact ⟨(h i hr.1).1, (h j hr.2).1⟩
  · exact ⟨(h i hr.1).1, (h j hr.2).1⟩
  · exact (h i hr.1).1
  · exact ⟨(h i hr.1).1, (h j hr.2).1⟩
  · exact (h i hr).1

theorem ins_readsV {Z m i j : ℕ} {c : ℤ} {κ : XK} (hr : D12.Reads Z κ i j m) : (κ.ins i j c).Reads m := by
  cases κ
  · trivial
  · exact hr
  · exact hr
  · exact hr
  · exact hr.1
  · exact hr
  · exact hr

/--
 **One instruction through B2V, the constant at a width `Zc ≥ F.Z`** (`callB_spec` at two widths): the operand `c` (the constant of a `cst`
instruction) below `2^Zc` for a width `Zc ≥ F.Z`, every other number at the index width `F.Z`; the instruction
layer is `B2V` (a twin against the value of the gate compile, no register `2^W`, no `W < Z`), so the
counted gate compile is gone and the constant charge `KB · cstW κ c` appears; the copy of the operands costs
`72 cB Zc`.
-/
theorem callB_specW (H : HypV Y F Zb KN KZ KB) (κ : XK) {ri rj rc rd : ℕ} {cs : CS} {s : St} {i j : ℕ}
    {c : ℤ} {Zc : ℕ} (hZc : F.Z ≤ Zc) (hZcb : Zc ≤ Zb)
    (hrel : RelV Y F Zb cs s) (hg : Good F cs) (hfit : Fit F (cs.adv F [κ.ins i j c]))
    (hri : s.reg ri = i) (hrj : s.reg rj = j) (hrc : s.reg rc = c)
    (hR : D12.Reads F.Z κ i j cs.nv) (hi : i < 2 ^ F.Z) (hj : j < 2 ^ F.Z) (hc : c.natAbs < 2 ^ Zc)
    (hri' : ri < Y.BB) (hrj' : rj < Y.BB) (hrc' : rc < Y.BB) (hrd : rd < Y.BB) (hrd8 : Y.b + 8 ≤ rd) :
    RelV Y F Zb (cs.adv F [κ.ins i j c]) ((Y.callB κ ri rj rc rd).run s).val ∧
    Good F (cs.adv F [κ.ins i j c]) ∧
    ((Y.callB κ ri rj rc rd).run s).val.reg rd = cs.nv ∧
    (∀ r < Y.BB, r ≠ Y.b → r ≠ Y.b + 6 → r ≠ rd → ((Y.callB κ ri rj rc rd).run s).val.reg r = s.reg r) ∧
    (∀ A < Y.AA, A ≠ 1 → ((Y.callB κ ri rj rc rd).run s).val.arr A = s.arr A) ∧
    Win F.W cs.nv (cs.nv + 1) s ((Y.callB κ ri rj rc rd).run s).val ∧
    ((Y.callB κ ri rj rc rd).run s).val.out = s.out ++ tp F (cs.wc F [κ.ins i j c]).val.1 ∧
    ((Y.callB κ ri rj rc rd).run s).cost ≤ KB * D12.cstWH κ c F.Z Zb + 72 * cB Zc +
      (KB + 24) * ((cs.wc F [κ.ins i j c]).val.1.length + F.W + 1) * (F.v + cB F.Z) := by
  -- the numbers
  have hfr := H.fr
  have hW1 := H.W1
  have hZ1 : 1 ≤ F.Z := H.Z1
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hZZ : 2 ^ F.Z ≤ 2 ^ Zc := Nat.pow_le_pow_right (by norm_num) hZc
  have h2Zc : 2 ^ (Zc + 1) = 2 * 2 ^ Zc := by rw [pow_succ]; ring
  obtain ⟨wc1, wc2, wc3⟩ := wc_one F cs (κ.ins i j c)
  have hxi : GenX.xcompInsC F.W F.z0 F.z1 (2 ^ F.W) cs.k cs.R (κ.ins i j c) = cs.xi F (κ.ins i j c) := rfl
  obtain ⟨f1, f2⟩ := hfit
  simp only [adv_k, adv_nv, List.length_singleton] at f1
  rw [wc1] at f1
  have hmW : cs.nv + 3 ≤ (cs.nv + 1 + 2) * (F.W + 1) := by nlinarith
  have hmW' : (cs.nv + 2) * (F.W + 1) ≤ (cs.nv + 1 + 2) * (F.W + 1) := Nat.mul_le_mul_right _ (by omega)
  have hW3 : F.W + 1 ≤ (cs.nv + 1 + 2) * (F.W + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hWp : F.W < 2 ^ F.Z := by omega
  have hk : cs.k + (cs.xi F (κ.ins i j c)).val.1.length < 2 ^ F.Z := by omega
  have hz0 := hg.z0
  have hz1 := hg.z1
  obtain ⟨ectx, env, rk, rW, rz0, rz1, r4, rt, rnv, rsh, rows, vm, hh4, hh5⟩ := hrel
  -- the loads
  have hsrc : ∀ x ∈ [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc], x < Y.BB := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  obtain ⟨l1, l2, l3, l4⟩ := ldN_run Y.BB [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc] 0 s hsrc
  have lc := ldN_cost (Z := Zc) [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc] 0 s hsrc
    (by simp only [List.length_cons, List.length_nil]; omega) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h | h | h | h | h <;> subst h
      · rw [rk]; simp only [Int.natAbs_natCast]; omega
      · rw [rW]; simp only [Int.natAbs_natCast]; omega
      · rw [rz0]; simp only [Int.natAbs_natCast]; omega
      · rw [rz1]; simp only [Int.natAbs_natCast]; omega
      · rw [r4]; simp only [Int.natAbs_zero]; omega
      · rw [rnv]; simp only [Int.natAbs_natCast]; omega
      · rw [hri]; simp only [Int.natAbs_natCast]; omega
      · rw [hrj]; simp only [Int.natAbs_natCast]; omega
      · rw [hrc]; omega)
  set s9 := ((ldN Y.BB [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc] 0).run s).val with hs9
  have k9 : ∀ j < Y.BB, s9.reg j = s.reg j := fun j hj => l1 j (Or.inl (by omega))
  have v9 : ∀ t (ht : t < 9), s9.reg (Y.BB + t) =
      s.reg ([Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc][t]'(by simpa using ht)) :=
    fun t ht => by simpa using l4 t (by simpa using ht)
  -- B2V
  obtain ⟨hlen, htw⟩ := H.pb κ Y.BB Y.AA (by omega) F.Z F.v F.W F.z0 F.z1 cs.k cs.nv i j F.Z Zb c cs.R hR hfr
    (by omega) (by omega) (by omega) (fun l hl x hx => by have := hg.below l hl x hx; omega)
    (by rw [hxi]; exact hk) (fun _ => lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hZcb))
  have hlen' := hlen (rowsW_ofV rows hR)
  rw [hxi] at hlen'
  have pre9 : s9.reg 4 = F.Z ∧ s9.reg 5 = Zb ∧ s9.reg Y.BB = cs.k ∧ s9.reg (Y.BB + 1) = F.W ∧ s9.reg (Y.BB + 2) = F.z0 ∧
      s9.reg (Y.BB + 3) = F.z1 ∧ s9.reg (Y.BB + 5) = cs.nv ∧
      s9.reg (Y.BB + 6) = i ∧ s9.reg (Y.BB + 7) = j ∧ s9.reg (Y.BB + 8) = c ∧ Rows s9 F.W cs.nv cs.R := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun l hl => ⟨(rows l hl).1, fun t ht => ?_⟩⟩
    · rw [k9 4 (by omega)]; exact hh4
    · rw [k9 5 (by omega)]; exact hh5
    · have := v9 0 (by norm_num); simp only [add_zero] at this; rw [this]; exact rk
    · rw [v9 1 (by norm_num)]; exact rW
    · rw [v9 2 (by norm_num)]; exact rz0
    · rw [v9 3 (by norm_num)]; exact rz1
    · rw [v9 5 (by norm_num)]; exact rnv
    · rw [v9 6 (by norm_num)]; exact hri
    · rw [v9 7 (by norm_num)]; exact hrj
    · rw [v9 8 (by norm_num)]; exact hrc
    · rw [l2]; exact (rows l hl).2 t ht
  have ectx9 : ECtx F.Z s9 F.v F.kr F.B F.tab F.e :=
    _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame ectx (fun j hj => k9 j (by omega)) (by rw [l2])
  obtain ⟨⟨o1, o2, o3, o4⟩, ocost⟩ := htw F.e F.kr F.B F.tab s9 ⟨ectx9, pre9⟩
  rw [hxi] at o1 o2 o3 o4 ocost
  simp only [val_pure, cost_pure, zero_add] at o1 o2 o3 o4 ocost
  set s10 := ((Y.PB κ Y.BB Y.AA).run s9).val with hs10
  obtain ⟨q1, q2, q3⟩ := o4
  rw [hlen'] at q3
  -- the three closing instructions
  set s11 := ((mv Y.b Y.BB).run s10).val with hs11
  set s12 := ((mv rd (Y.b + 6)).run s11).val with hs12
  set s13 := ((opi .add (Y.b + 6) (Y.b + 6) 1).run s12).val with hs13
  have e11 : s11 = s10.setReg Y.b (s10.reg Y.BB) := rfl
  have e12 : s12 = s11.setReg rd (s11.reg (Y.b + 6)) := rfl
  have e13 : s13 = s12.setReg (Y.b + 6) (s12.reg (Y.b + 6) + 1) := rfl
  have r6 : s12.reg (Y.b + 6) = cs.nv := by
    rw [e12, sR_ne _ _ (by omega), e11, sR_ne _ _ (by omega), q1 _ (by omega), k9 _ (by omega)]; exact rnv
  have r11 : s11.reg (Y.b + 6) = cs.nv := by
    rw [e11, sR_ne _ _ (by omega), q1 _ (by omega), k9 _ (by omega)]; exact rnv
  have fin : ∀ r, r ≠ Y.b → r ≠ Y.b + 6 → r ≠ rd → s13.reg r = s10.reg r := fun r h1 h2 h3 => by
    rw [e13, sR_ne _ _ h2, e12, sR_ne _ _ h3, e11, sR_ne _ _ h1]
  have kfin : ∀ r < Y.BB, r ≠ Y.b → r ≠ Y.b + 6 → r ≠ rd → s13.reg r = s.reg r := fun r hr h1 h2 h3 => by
    rw [fin r h1 h2 h3, q1 r hr, k9 r hr]
  have arr13 : s13.arr = s10.arr := by rw [e13, sR_arr, e12, sR_arr, e11, sR_arr]
  have out13 : s13.out = s10.out := by rw [e13, sR_out, e12, sR_out, e11, sR_out]
  have afin : ∀ A < Y.AA, A ≠ 1 → s13.arr A = s.arr A := fun A hA h1 => by
    rw [arr13, q2 A hA h1, l2]
  have w13 : Win F.W cs.nv (cs.nv + 1) s s13 := by
    intro x hx
    rw [arr13, q3 x (by rw [Nat.succ_mul] at hx; omega), l2]
  have eval : ((Y.callB κ ri rj rc rd).run s).val = s13 := rfl
  rw [eval]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, kfin, afin, w13, ?_, ?_⟩
  · exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame ectx (fun j hj => kfin j (by omega) (by omega) (by omega) (by omega)) (afin 0 (by omega) (by omega))
  · obtain ⟨e1, e2, e3, e4⟩ := env
    refine ⟨fun x => by rw [afin _ (by omega) (by omega)]; exact e1 x,
      fun x => by rw [afin _ (by omega) (by omega)]; exact e2 x, fun t ht x => ?_, e4⟩
    rw [afin _ (by omega) (by omega), afin (Y.g + 3 + 2 * t) (by omega) (by omega)]
    exact e3 t ht x
  · rw [e13, sR_ne _ _ (by omega), e12, sR_ne _ _ (by omega), e11, sR_self, o3, pre9.2.2.1]
    simp only [adv_k, wc1, Nat.cast_add]
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rW
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rz0
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rz1
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact r4
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rt
  · rw [e13, sR_self, r6]; simp
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rsh
  · intro l hl
    simp only [adv_nv, adv_R, List.length_singleton] at hl ⊢
    rw [wc2]
    by_cases hl' : l = cs.nv
    · subst hl'
      rw [Function.update_self]
      refine ⟨hlen', fun t ht => ?_⟩
      rw [arr13]; exact o2 t ht
    · rw [Function.update_of_ne hl']
      have hl2 : l < cs.nv := by omega
      obtain ⟨r1, r2⟩ := rows l hl2
      refine ⟨r1, fun t ht => ?_⟩
      have : l * F.W + t < cs.nv * F.W := by
        rw [r1] at ht
        have : (l + 1) * F.W ≤ cs.nv * F.W := Nat.mul_le_mul_right _ hl2
        rw [Nat.succ_mul] at this; omega
      rw [arr13, q3 _ (Or.inl this), l2]; exact r2 t ht
  · intro x; rw [afin 2 (by omega) (by omega)]; exact vm x
  · rw [kfin 4 (by omega) (by omega) (by omega) (by omega)]; exact hh4
  · rw [kfin 5 (by omega) (by omega) (by omega) (by omega)]; exact hh5
  · exact good_adv1 F hg hW1 (fun l hl => (rows l hl).1) (ins_readsV hR)
  · rw [e13, sR_ne _ _ (by omega), e12, sR_self, r11]
  · rw [out13, o1, l3, wc1]; rfl
  · -- the cost
    have c11 := mv_cost_le (Z := F.Z) (s := s10) (d := Y.b) (x := Y.BB) (by omega) (by omega)
      (by rw [o3, pre9.2.2.1]; simp only [← Nat.cast_add, Int.natAbs_natCast]; omega)
    have c12 := mv_cost_le (Z := F.Z) (s := s11) (d := rd) (x := Y.b + 6) (by omega) (by omega)
      (by rw [r11]; simp only [Int.natAbs_natCast]; omega)
    have c13 := opi_cost_le (Z := F.Z) (s := s12) (o := .add) (d := Y.b + 6) (x := Y.b + 6) (k := 1)
      (by omega) (by omega) (by omega) (by norm_num) (by rw [r6]; simp only [Int.natAbs_natCast]; omega)
      (by rw [r6]; show ((cs.nv : ℤ) + 1).natAbs < _; omega)
    have ecost : ((Y.callB κ ri rj rc rd).run s).cost =
        ((ldN Y.BB [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc] 0).run s).cost +
        (((Y.PB κ Y.BB Y.AA).run s9).cost + (((mv Y.b Y.BB).run s10).cost +
        (((mv rd (Y.b + 6)).run s11).cost + ((opi .add (Y.b + 6) (Y.b + 6) 1).run s12).cost))) := rfl
    rw [ecost]
    simp only [List.length_cons, List.length_nil] at lc
    rw [wc1]
    have hX : cB F.Z ≤ ((cs.xi F (κ.ins i j c)).val.1.length + F.W + 1) * (F.v + cB F.Z) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
    have hsplit : (KB + 24) * ((cs.xi F (κ.ins i j c)).val.1.length + F.W + 1) * (F.v + cB F.Z) =
        KB * ((cs.xi F (κ.ins i j c)).val.1.length + F.W + 1) * (F.v + cB F.Z) +
        24 * (((cs.xi F (κ.ins i j c)).val.1.length + F.W + 1) * (F.v + cB F.Z)) := by ring
    omega

/--
 **One instruction through B2V, every operand at the index width** (`callB_spec`, its shape kept: the
read condition; the counted gate compile replaced by the constant charge `KB · cstW κ c`, which is `0` except
for `cst`).
-/
theorem callB_specV (H : HypV Y F Zb KN KZ KB) (κ : XK) {ri rj rc rd : ℕ} {cs : CS} {s : St} {i j : ℕ}
    {c : ℤ} (hrel : RelV Y F Zb cs s) (hg : Good F cs) (hfit : Fit F (cs.adv F [κ.ins i j c]))
    (hri : s.reg ri = i) (hrj : s.reg rj = j) (hrc : s.reg rc = c)
    (hR : Reads F.Z κ i j cs.nv) (hi : i < 2 ^ F.Z) (hj : j < 2 ^ F.Z) (hc : c.natAbs < 2 ^ F.Z)
    (hri' : ri < Y.BB) (hrj' : rj < Y.BB) (hrc' : rc < Y.BB) (hrd : rd < Y.BB) (hrd8 : Y.b + 8 ≤ rd) :
    RelV Y F Zb (cs.adv F [κ.ins i j c]) ((Y.callB κ ri rj rc rd).run s).val ∧
    Good F (cs.adv F [κ.ins i j c]) ∧
    ((Y.callB κ ri rj rc rd).run s).val.reg rd = cs.nv ∧
    (∀ r < Y.BB, r ≠ Y.b → r ≠ Y.b + 6 → r ≠ rd → ((Y.callB κ ri rj rc rd).run s).val.reg r = s.reg r) ∧
    (∀ A < Y.AA, A ≠ 1 → ((Y.callB κ ri rj rc rd).run s).val.arr A = s.arr A) ∧
    Win F.W cs.nv (cs.nv + 1) s ((Y.callB κ ri rj rc rd).run s).val ∧
    ((Y.callB κ ri rj rc rd).run s).val.out = s.out ++ tp F (cs.wc F [κ.ins i j c]).val.1 ∧
    ((Y.callB κ ri rj rc rd).run s).cost ≤ KB * D12.cstWH κ c F.Z Zb +
      (KB + 96) * ((cs.wc F [κ.ins i j c]).val.1.length + F.W + 1) * (F.v + cB F.Z) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := callB_specW H κ le_rfl H.Zb hrel hg hfit hri hrj hrc (reads_toD12 hR)
    hi hj hc hri' hrj' hrc' hrd hrd8
  refine ⟨a1, a2, a3, a4, a5, a6, a7, le_trans a8 ?_⟩
  have hX : cB F.Z ≤ ((cs.wc F [κ.ins i j c]).val.1.length + F.W + 1) * (F.v + cB F.Z) :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
  have e : (KB + 96) * ((cs.wc F [κ.ins i j c]).val.1.length + F.W + 1) * (F.v + cB F.Z) =
      (KB + 24) * ((cs.wc F [κ.ins i j c]).val.1.length + F.W + 1) * (F.v + cB F.Z) +
      72 * (((cs.wc F [κ.ins i j c]).val.1.length + F.W + 1) * (F.v + cB F.Z)) := by ring
  omega

/--  **The let-compile of a prefix of chunks is the sum over the chunks** (`cc_pre` for the let-compile). -/
theorem lc_pre (F : Fx) (ch : ℕ → List XE) (cs : CS) : ∀ n,
    (lcC cs (pre ch n)).cost = ∑ u ∈ Finset.range n, (lcC (cs.next F (pre ch u)) (ch u)).cost
  | 0 => by simp [lcC, GenX.xletsCompC]
  | n + 1 => by rw [pre_succ, lc_append F cs (pre ch n) (ch n), lc_pre F ch cs n, Finset.sum_range_succ]

theorem rdVM_specV {cs : CS} {s : St} {rd ri tmp u : ℕ} (hrel : RelV Y F Zb cs s) (hg : Good F cs) (hfit : Fit F cs)
    (hu : s.reg ri = u) (hut : u < cs.t) (hZ : 1 ≤ F.Z) (hri : ri < 2 ^ F.Z) (hrd : rd < 2 ^ F.Z)
    (htmp : tmp < 2 ^ F.Z) (hne : ri ≠ tmp) :
    KeepR Y (fun j => j = rd ∨ j = tmp) s ((Lay.rdVM rd ri tmp).run s).val ∧
      ((Lay.rdVM rd ri tmp).run s).val.reg rd = cs.vm u ∧
      ((Lay.rdVM rd ri tmp).run s).cost ≤ 16 * cB F.Z := by
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hv := hg.vm u hut
  obtain ⟨f1, f2⟩ := hfit
  have : cs.nv + 2 ≤ (cs.nv + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hu' : (s.reg ri).toNat = u := by rw [hu]; simp
  have ha : s.arr 2 u = (cs.vm u : ℤ) - u := hrel.vm u
  set s1 := ((rdA tmp 2 ri).run s).val with hs1
  have e1 : s1 = s.setReg tmp (s.arr 2 (s.reg ri).toNat) := rfl
  have t1 : s1.reg tmp = (cs.vm u : ℤ) - u := by rw [e1, sR_self, hu', ha]
  have i1 : s1.reg ri = u := by rw [e1, sR_ne _ _ hne, hu]
  have e2 : ((Lay.rdVM rd ri tmp).run s).val = s1.setReg rd (Op.add.app (s1.reg tmp) (s1.reg ri)) := rfl
  have c1 := rdA_cost_le (Z := F.Z) (s := s) (d := tmp) (A := 2) (r := ri) (by omega)
    (by have := Nat.one_lt_two_pow_iff.2 (show F.Z + 1 ≠ 0 by omega); omega) (by omega)
    (by rw [hu]; simp only [Int.natAbs_natCast]; omega) (by rw [hu', ha]; omega)
  have c2 := opr_cost_le (Z := F.Z) (s := s1) (o := .add) (d := rd) (x := tmp) (y := ri) hZ (by omega) (by omega)
    (by omega) (by rw [t1]; omega) (by rw [i1]; simp only [Int.natAbs_natCast]; omega)
    (by rw [t1, i1]; simp only [Op.app, sub_add_cancel, Int.natAbs_natCast]; omega)
  refine ⟨⟨fun j _ hj => ?_, by rw [e2, sR_arr, e1, sR_arr], by rw [e2, sR_out, e1, sR_out]⟩, ?_, ?_⟩
  · rw [e2, sR_ne _ _ (fun h => hj (Or.inl h)), e1, sR_ne _ _ (fun h => hj (Or.inr h))]
  · rw [e2, sR_self, t1, i1]; simp [Op.app]
  · have ec : ((Lay.rdVM rd ri tmp).run s).cost = ((rdA tmp 2 ri).run s).cost +
        ((opr .add rd tmp ri).run s1).cost := rfl
    omega

theorem setVM_specV (H : HypV Y F Zb KN KZ KB) {cs : CS} {s : St} {r tmp x : ℕ} (hrel : RelV Y F Zb cs s)
    (hx : s.reg r = x) (hxZ : x < 2 ^ F.Z) (ht : cs.t + 1 < 2 ^ F.Z) (hr : r < Y.BB) (htmp : tmp < Y.BB)
    (htmp8 : Y.b + 8 ≤ tmp) :
    RelV Y F Zb ⟨cs.k, cs.R, Function.update cs.vm cs.t x, cs.t + 1, cs.nv⟩ ((Y.setVM r tmp).run s).val ∧
      (∀ j < Y.BB, j ≠ tmp → j ≠ Y.b + 5 → ((Y.setVM r tmp).run s).val.reg j = s.reg j) ∧
      (∀ A, A ≠ 2 → ((Y.setVM r tmp).run s).val.arr A = s.arr A) ∧
      ((Y.setVM r tmp).run s).val.out = s.out ∧
      ((Y.setVM r tmp).run s).cost ≤ 24 * cB F.Z := by
  have hfr := H.fr
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hWZ : 1 ≤ F.Z := H.Z1
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  obtain ⟨ectx, env, rk, rW, rz0, rz1, rpW, rt, rnv, rsh, rows, vm, hh4, hh5⟩ := hrel
  set s1 := ((opr .sub tmp r (Y.b + 5)).run s).val with hs1
  set s2 := ((wrA 2 (Y.b + 5) tmp).run s1).val with hs2
  have e1 : s1 = s.setReg tmp ((x : ℤ) - cs.t) := by rw [hs1, opr_run, hx, rt]; rfl
  have e2 : s2 = s1.setArr 2 cs.t ((x : ℤ) - cs.t) := by
    rw [hs2, wrA_run]; simp only
    rw [e1, sR_ne _ _ (by omega), rt, sR_self]; simp
  have e3 : ((Y.setVM r tmp).run s).val = s2.setReg (Y.b + 5) (s2.reg (Y.b + 5) + 1) := rfl
  have r25 : s2.reg (Y.b + 5) = cs.t := by rw [e2, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, e1, sR_ne _ _ (by omega), rt]
  have kr : ∀ j, j ≠ tmp → j ≠ Y.b + 5 → ((Y.setVM r tmp).run s).val.reg j = s.reg j := fun j h1 h2 => by
    rw [e3, sR_ne _ _ h2, e2, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, e1, sR_ne _ _ h1]
  have ka : ∀ A, A ≠ 2 → ((Y.setVM r tmp).run s).val.arr A = s.arr A := fun A hA => by
    rw [e3, sR_arr, e2, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA, e1, sR_arr]
  have ko : ((Y.setVM r tmp).run s).val.out = s.out := by rw [e3, sR_out, e2, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, e1, sR_out]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j _ h1 h2 => kr j h1 h2, ka, ko, ?_⟩
  · exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame ectx (fun j hj => kr j (by omega) (by omega)) (ka 0 (by omega))
  · obtain ⟨e1, e2, e3, e4⟩ := env
    refine ⟨fun i => by rw [ka _ (by omega)]; exact e1 i, fun i => by rw [ka _ (by omega)]; exact e2 i,
      fun t ht i => ?_, e4⟩
    rw [ka _ (by omega), ka (Y.g + 3 + 2 * t) (by omega)]
    exact e3 t ht i
  · rw [kr _ (by omega) (by omega)]; exact rk
  · rw [kr _ (by omega) (by omega)]; exact rW
  · rw [kr _ (by omega) (by omega)]; exact rz0
  · rw [kr _ (by omega) (by omega)]; exact rz1
  · rw [kr _ (by omega) (by omega)]; exact rpW
  · rw [e3, sR_self, r25]; simp
  · rw [kr _ (by omega) (by omega)]; exact rnv
  · rw [kr _ (by omega) (by omega)]; exact rsh
  · intro l hl; refine ⟨(rows l hl).1, fun t ht => ?_⟩; rw [ka 1 (by omega)]; exact (rows l hl).2 t ht
  · intro i
    rw [e3, sR_arr, e2]
    by_cases hi : i = cs.t
    · subst hi; rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self]; dsimp only; rw [Function.update_self]
    · rw [_root_.LinearQuerySynthesis.IBC.CstW12a.sA_self_ne _ _ _ hi, e1, sR_arr, vm i]; dsimp only; rw [Function.update_of_ne hi]
  · rw [kr _ (by omega) (by omega)]; exact hh4
  · rw [kr _ (by omega) (by omega)]; exact hh5
  · have c1 := opr_cost_le (Z := F.Z) (s := s) (o := .sub) (d := tmp) (x := r) (y := Y.b + 5) (by omega)
      (by omega) (by omega) (by omega) (by rw [hx]; simp only [Int.natAbs_natCast]; omega)
      (by rw [rt]; simp only [Int.natAbs_natCast]; omega) (by rw [hx, rt]; simp only [Op.app]; omega)
    have c2 := wrA_cost_le (Z := F.Z) (s := s1) (A := 2) (r := Y.b + 5) (x := tmp)
      (by have := Nat.one_lt_two_pow_iff.2 (show F.Z + 1 ≠ 0 by omega); omega) (by omega) (by omega)
      (by rw [e1, sR_ne _ _ (by omega), rt]; simp only [Int.natAbs_natCast]; omega)
      (by rw [e1, sR_self]; omega)
    have c3 := opi_cost_le (Z := F.Z) (s := s2) (o := .add) (d := Y.b + 5) (x := Y.b + 5) (k := 1)
      (by omega) (by omega) (by omega) (by norm_num) (by rw [r25]; simp only [Int.natAbs_natCast]; omega)
      (by rw [r25]; show ((cs.t : ℤ) + 1).natAbs < _; omega)
    have ec : ((Y.setVM r tmp).run s).cost = ((opr .sub tmp r (Y.b + 5)).run s).cost +
        (((wrA 2 (Y.b + 5) tmp).run s1).cost + ((opi .add (Y.b + 5) (Y.b + 5) 1).run s2).cost) := rfl
    omega

theorem RelV.keep (H : HypV Y F Zb KN KZ KB) {cs : CS} {s s' : St} {Ch : ℕ → Prop} (h : RelV Y F Zb cs s)
    (hr : ∀ j < Y.BB, ¬ Ch j → s'.reg j = s.reg j) (ha : ∀ A < Y.a, s'.arr A = s.arr A)
    (hC : ∀ j, Ch j → Y.b + 8 ≤ j) : RelV Y F Zb cs s' :=
  RelV.of_frame h hr ha hC (by have := H.b8; omega) (by have := H.ga; have := H.g3; omega) H.ga

/--  **The loop** (`loopP_spec` at two widths; the counted let-compile in place of the compile). -/
theorem loopP_specV (H : HypV Y F Zb KN KZ KB) (Kx : ℕ) {L d : ℕ} (m : NE) (body : Prog) (ch : ℕ → List XE)
    (Cb Sb : ℕ → ℕ) {ctx : List ℕ} {cs : CS} {s : St}
    (hL : L < Y.D) (hd : d < Y.D) (hctx : ctx.length = L) (hm : m.Lt F.E ctx F.Z) (hsz : szNE m ≤ Y.D)
    (hbody : ∀ u < m.eval F.E ctx, ∀ (cs' : CS) (s' : St), RelV Y F Zb cs' s' → Good F cs' →
        CtxAt s' Y.CB (ctx ++ [u]) → XLetsOK (ch u) cs'.t → Fit F (cs'.next F (ch u)) →
        RelV Y F Zb (cs'.next F (ch u)) (body.run s').val ∧ Good F (cs'.next F (ch u)) ∧
        (body.run s').val.out = s'.out ++ tp F (cs'.cc F (ch u)).val.1.1 ∧
        Fr Y (L + 1) (d + 1) s' (body.run s').val ∧
        Win F.W cs'.nv (cs'.next F (ch u)).nv s' (body.run s').val ∧
        (body.run s').cost ≤ Cb u + (lcC cs' (ch u)).cost +
          Kx * (Sb u + (cs'.cc F (ch u)).val.1.1.length + (cs'.cc F (ch u)).val.2.1.length * (F.W + 1)) *
            (F.v + cB F.Z))
    (hok : XLetsOK (pre ch (m.eval F.E ctx)) cs.t) (hg : Good F cs)
    (hfit : Fit F (cs.next F (pre ch (m.eval F.E ctx)))) (hrel : RelV Y F Zb cs s) (hc : CtxAt s Y.CB ctx) :
    RelV Y F Zb (cs.next F (pre ch (m.eval F.E ctx))) ((Y.loopP L d m body).run s).val ∧
    Good F (cs.next F (pre ch (m.eval F.E ctx))) ∧
    ((Y.loopP L d m body).run s).val.out = s.out ++ tp F (cs.cc F (pre ch (m.eval F.E ctx))).val.1.1 ∧
    Fr Y L d s ((Y.loopP L d m body).run s).val ∧
    Win F.W cs.nv (cs.next F (pre ch (m.eval F.E ctx))).nv s ((Y.loopP L d m body).run s).val ∧
    ((Y.loopP L d m body).run s).cost ≤ (m.evalC F.E ctx).cost +
      ∑ u ∈ Finset.range (m.eval F.E ctx), Cb u + (lcC cs (pre ch (m.eval F.E ctx))).cost +
      Kx * (∑ u ∈ Finset.range (m.eval F.E ctx), Sb u + (cs.cc F (pre ch (m.eval F.E ctx))).val.1.1.length +
        (cs.cc F (pre ch (m.eval F.E ctx))).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z) +
      (2 * KN * szNE m + 18 + 9 * m.eval F.E ctx) * cB F.Z := by
  set M := m.eval F.E ctx with hM
  have hfr := H.fr
  have hb8 := H.b8
  have hWZ : 1 ≤ F.Z := H.Z1
  have hW1 := H.W1
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSCd : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hSC : Y.SC d < Y.BB := by omega
  have hCL : Y.CB + L < Y.BB := by omega
  have hne : Y.SC d ≠ Y.CB + L := by omega
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hMZ : M < 2 ^ F.Z := NE.lt_root hm
  have hZ1 : 1 ≤ F.Z := by omega
  have fSC : Free Y L d (Y.SC d) := free_SC Y (le_of_lt hL)
  have fCL : Free Y L d (Y.CB + L) := free_CB Y hL
  -- the count
  obtain ⟨k1, v1, c1⟩ := callN_specV H m (r := Y.SC d) (le_of_lt hL) hctx hm hsz hrel.env hc hSC
  set s1 := ((Y.callN L m (Y.SC d)).run s).val with hs1
  -- the loop variable
  set s2 := ((mvi (Y.CB + L) 0).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.CB + L) 0 := rfl
  have c2 := mvi_cost_le (Z := F.Z) (s := s1) (d := Y.CB + L) (k := 0) (by omega) (by simp)
  have k2 : KeepR Y (fun j => j = Y.SC d ∨ j = Y.CB + L) s s2 := by
    rw [e2]; exact KeepR.trans k1 (keepR_setReg s1 _ _)
  have fr2 : Fr Y L d s s2 := fr_of_keepR (le_of_lt hL) (le_of_lt hd) k2
    (fun j hj => by rcases hj with h | h <;> (subst h; assumption))
  have rel2 : RelV Y F Zb cs s2 := RelV.keep H hrel k2.1 (fun A _ => by rw [k2.2.1])
    (fun j hj => by rcases hj with h | h <;> (subst h; omega))
  have r2L : s2.reg (Y.CB + L) = 0 := by rw [e2, sR_self]
  have r2C : s2.reg (Y.SC d) = M := by rw [e2, sR_ne _ _ hne, v1]
  -- the invariant
  let I : ℕ → St → Prop := fun u s' =>
    RelV Y F Zb (cs.next F (pre ch u)) s' ∧ Good F (cs.next F (pre ch u)) ∧
      s'.out = s.out ++ tp F (cs.cc F (pre ch u)).val.1.1 ∧ Fr Y L d s s' ∧
      Win F.W cs.nv (cs.next F (pre ch u)).nv s s' ∧ s'.reg (Y.CB + L) = u ∧ s'.reg (Y.SC d) = M ∧
      CtxAt s' Y.CB ctx
  let C : ℕ → ℕ := fun u => Cb u + (lcC (cs.next F (pre ch u)) (ch u)).cost +
    Kx * (Sb u + ((cs.next F (pre ch u)).cc F (ch u)).val.1.1.length +
      ((cs.next F (pre ch u)).cc F (ch u)).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z) + 8 * cB F.Z
  have h0 : I 0 s2 := by
    obtain ⟨a, -, -, e⟩ := cc_nil F cs
    simp only [I, pre_zero, e, a, tp_nil, List.append_nil]
    exact ⟨rel2, hg, k2.2.2, fr2, Win.of_arr (by rw [k2.2.1]), r2L, r2C, CtxAt.of_fr hc hctx fr2⟩
  have hstep : ∀ u < M, ∀ s', I u s' →
      I (u + 1) ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').val ∧
        ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').cost ≤ C u := by
    intro u hu s' hI
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hI
    obtain ⟨a1, a2, a3, a4⟩ := cc_append F cs (pre ch u) (ch u)
    have hfit' : Fit F ((cs.next F (pre ch u)).next F (ch u)) := by
      rw [← a4, ← pre_succ]; exact fit_pre (by omega) hfit
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbody u hu (cs.next F (pre ch u)) s' i1 i2
      (ctxAt_snoc i8 (by rw [hctx]; exact i6)) (ok_chunk hu hok) hfit'
    set s'' := (body.run s').val with hs''
    have r''L : s''.reg (Y.CB + L) = u := by rw [b4.2.1 L (by omega)]; exact i6
    have r''C : s''.reg (Y.SC d) = M := by
      rw [show Y.SC d = Y.SB + (4 * d + 2) from rfl, b4.2.2.1 _ (by omega)]; exact i7
    set s3 := ((opi .add (Y.CB + L) (Y.CB + L) 1).run s'').val with hs3
    have e3 : s3 = s''.setReg (Y.CB + L) (s''.reg (Y.CB + L) + 1) := rfl
    have k3 : KeepR Y (· = Y.CB + L) s'' s3 := by rw [e3]; exact keepR_setReg s'' _ _
    have fr3 : Fr Y L d s'' s3 := fr_of_keepR (le_of_lt hL) (le_of_lt hd) k3 (fun j hj => by subst hj; exact fCL)
    have fr' : Fr Y L d s s3 := Fr.trans (Fr.trans i4 (Fr.mono b4 (by omega) (by omega))) fr3
    have hfitu := fit_pre (ch := ch) (cs := cs) (F := F) (u := u + 1) (by omega) hfit
    rw [pre_succ, a4] at hfitu
    have huZ : u + 1 < 2 ^ F.Z := by omega
    refine ⟨?_, ?_⟩
    swap
    · have c3 := opi_cost_le (Z := F.Z) (s := s'') (o := .add) (d := Y.CB + L) (x := Y.CB + L) (k := 1) hZ1
        (by omega) (by omega) (by norm_num) (by rw [r''L]; simp only [Int.natAbs_natCast]; omega)
        (by rw [r''L]; show ((u : ℤ) + 1).natAbs < _; omega)
      have ec : ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').cost =
          (body.run s').cost + ((opi .add (Y.CB + L) (Y.CB + L) 1).run s'').cost := rfl
      simp only [C]
      omega
    show I (u + 1) s3
    refine ⟨?_, ?_, ?_, fr', ?_, ?_, ?_, CtxAt.of_fr hc hctx fr'⟩
    · rw [pre_succ, a4]
      exact RelV.keep H b1 k3.1 (fun A _ => by rw [k3.2.1]) (fun j hj => by subst hj; omega)
    · rw [pre_succ, a4]; exact b2
    · rw [k3.2.2, b3, i3, pre_succ, a1, tp_append, List.append_assoc]
    · rw [pre_succ, a4]
      have m1 := (next_mono (F := F) cs (pre ch u)).2.1
      have m2 := (next_mono (F := F) (cs.next F (pre ch u)) (ch u)).2.1
      exact Win.trans (Win.trans i5 b5 m1 m2) (Win.of_arr (by rw [k3.2.1])) (by omega) le_rfl
    · show s3.reg (Y.CB + L) = ((u + 1 : ℕ) : ℤ)
      rw [e3, sR_self, r''L]; push_cast; ring
    · show s3.reg (Y.SC d) = M
      rw [e3, sR_ne _ _ hne, r''C]
  obtain ⟨iM, ic⟩ := rep_spec (Y.SC d) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)) I C s2 M r2C hstep h0
  obtain ⟨j1, j2, j3, j4, j5, -, -, -⟩ := iM
  have eval : ((Y.loopP L d m body).run s).val =
      ((Prog.rep (.reg (Y.SC d)) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1))).run s2).val := rfl
  rw [eval]
  refine ⟨j1, j2, j3, j4, j5, ?_⟩
  -- the cost
  have ecost : ((Y.loopP L d m body).run s).cost = ((Y.callN L m (Y.SC d)).run s).cost +
      (((mvi (Y.CB + L) 0).run s1).cost +
        ((Prog.rep (.reg (Y.SC d)) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1))).run s2).cost) := rfl
  rw [ecost]
  obtain ⟨-, p2, p3⟩ := cc_pre (F := F) ch cs M
  have p1 := lc_pre F ch cs M
  have hacc : acc (Y.SC d) M ≤ cB F.Z := acc_le (by omega) (by simp only [Int.natAbs_natCast]; omega)
  have hcN : cN M 1 ≤ cB F.Z := cN_le_cB hMZ (one_lt_two_pow hZ1)
  have hone := one_le_cB F.Z
  have hsum : ∑ u ∈ Finset.range M, (cN M 1 + C u) = M * cN M 1 + ∑ u ∈ Finset.range M, Cb u +
      ∑ u ∈ Finset.range M, (lcC (cs.next F (pre ch u)) (ch u)).cost +
      Kx * (∑ u ∈ Finset.range M, Sb u +
        ∑ u ∈ Finset.range M, ((cs.next F (pre ch u)).cc F (ch u)).val.1.1.length +
        (∑ u ∈ Finset.range M, ((cs.next F (pre ch u)).cc F (ch u)).val.2.1.length) * (F.W + 1)) *
        (F.v + cB F.Z) + M * (8 * cB F.Z) := by
    have hK : ∑ u ∈ Finset.range M, Kx * (Sb u + ((cs.next F (pre ch u)).cc F (ch u)).val.1.1.length +
        ((cs.next F (pre ch u)).cc F (ch u)).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z) =
        Kx * (∑ u ∈ Finset.range M, Sb u +
          ∑ u ∈ Finset.range M, ((cs.next F (pre ch u)).cc F (ch u)).val.1.1.length +
          (∑ u ∈ Finset.range M, ((cs.next F (pre ch u)).cc F (ch u)).val.2.1.length) * (F.W + 1)) *
          (F.v + cB F.Z) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [C, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hK]
    ring
  rw [← p1, ← p2, ← p3] at hsum
  have hM1 : M * cN M 1 ≤ M * cB F.Z := Nat.mul_le_mul_left _ hcN
  have e9 : (2 * KN * szNE m + 18 + 9 * M) * cB F.Z = (2 * KN * szNE m + 8) * cB F.Z + 8 * cB F.Z +
      2 * cB F.Z + M * cB F.Z + M * (8 * cB F.Z) := by ring
  rw [e9]
  omega

/-- `(Z + 1)² ≤ cB Z`. -/
theorem sq_le_cBH (Z : ℕ) : (Z + 1) ^ 2 ≤ cB Z := by
  unfold cB
  have : (Z + 1) ^ 2 ≤ (2 * Z + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- `(Z + 1)²` fits one instruction's traffic unit. -/
theorem sq_le_trafficH {Z G W v : ℕ} : (Z + 1) ^ 2 ≤ (G + W + 1) * (v + cB Z) :=
  le_trans (sq_le_cBH Z) (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega)))

/-- **The hinted constant charge** at hints `Zs`, `Zb`, against a width `Zc ≥ Zs` that is `Zs` itself for a
narrow constant or at least `Zb` for a wide one: `cstWH κ c Zs Zb ≤ cB Zc`. -/
theorem cstWH_le {κ : XK} {c : ℤ} {Zs Zb Zc : ℕ} (hZ : Zs ≤ Zc) (h : c.natAbs < 2 ^ Zs ∨ Zb ≤ Zc) :
    D12.cstWH κ c Zs Zb ≤ cB Zc := by
  cases κ <;> simp only [D12.cstWH] <;> try positivity
  unfold cB
  have a : (Zs + 1) ^ 2 ≤ (2 * Zc + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  split_ifs with hc
  · omega
  · rcases h with h | h
    · exact absurd h hc
    · have b : (Zb + 1) ^ 2 ≤ (2 * Zc + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega

/-- The hinted charge of the constant `0`: `(Zs + 1)²`. -/
theorem cstWH_zero (Zs Zb : ℕ) : D12.cstWH .cst ((0 : ℕ) : ℤ) Zs Zb = (Zs + 1) ^ 2 := by
  have h : ((0 : ℕ) : ℤ).natAbs < 2 ^ Zs := by
    simp only [Nat.cast_zero, Int.natAbs_zero]
    positivity
  simp only [D12.cstWH, h, ↓reduceIte, add_zero]

end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

