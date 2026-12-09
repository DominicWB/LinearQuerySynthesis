import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Pure
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

/-!
# The toolkit of the argument code and the node of one argument

* `callN_specA`, `callZ_specA`: `callN_spec`, `callZ_spec` under `HypA` (the F1a programs only), the
 counted evaluation bounded by the operation count (`NE.cost_le`, `ZE.cost_le`);
* the frame `KeepA` (refl, trans, mono, register and array writes), the transfer of `AtIn` and `CtxAt`;
* `WrA` (the empty list, appending);
* **`pair_spec`**: the node of one argument `(x, q)` writes the wire `R (vm x)[q]` (or `z0`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace F1bW1l

namespace ATY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i Refined.YGen

variable {Y : Lay} {F : Fx} {KN KZ : ℕ}

/-! ## The calls under `HypA` -/

theorem HypA.Z1 (H : HypA Y F KN KZ) : 1 ≤ F.Z := by
  by_contra h
  have h0 : F.Z = 0 := by omega
  have hf := H.fr
  have hb := H.b8
  rw [h0, pow_zero] at hf
  simp only [Lay.BB] at hf
  omega

theorem callN_specA (H : HypA Y F KN KZ) {L : ℕ} (e : NE) {r : ℕ} {ctx : List ℕ} {s : St}
    (hL : L ≤ Y.D) (hctx : ctx.length = L) (he : e.Lt F.E ctx F.Z) (hsz : szNE e ≤ Y.D)
    (henv : EnvAt s Y.g Y.T F.E) (hc : CtxAt s Y.CB ctx) (hr : r < Y.BB) :
    KeepR Y (· = r) s ((Y.callN L e r).run s).val ∧
      ((Y.callN L e r).run s).val.reg r = (e.eval F.E ctx : ℤ) ∧
      ((Y.callN L e r).run s).cost ≤ (e.ob + 2 * KN * szNE e + 8) * cB F.Z := by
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
  have hob := NE.cost_le F.E ctx e he
  have hx : (e.ob + 2 * KN * szNE e + 8) * cB F.Z =
      e.ob * cB F.Z + 2 * KN * szNE e * cB F.Z + 8 * cB F.Z := by ring
  refine ⟨⟨fun j hj hne => ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Lay.callN, run_seq_val, mv_run]; rw [sR_ne _ _ hne, h2 j hj]
  · simp only [Lay.callN, run_seq_val, mv_run, sR_arr]; exact h3
  · simp only [Lay.callN, run_seq_val, mv_run, sR_out]; exact h4
  · simp only [Lay.callN, run_seq_val, mv_run, sR_self]; exact h1
  · rw [Lay.callN, run_seq_cost]; simp only at hcost; omega

theorem callZ_specA (H : HypA Y F KN KZ) {L : ℕ} (e : ZE) {r : ℕ} {ctx : List ℕ} {s : St}
    (hL : L ≤ Y.D) (hctx : ctx.length = L) (he : e.Lt F.E ctx F.Z) (hsz : szZE e ≤ Y.D)
    (henv : EnvAt s Y.g Y.T F.E) (hc : CtxAt s Y.CB ctx) (hr : r < Y.BB) :
    KeepR Y (· = r) s ((Y.callZ L e r).run s).val ∧
      ((Y.callZ L e r).run s).val.reg r = e.eval F.E ctx ∧
      ((Y.callZ L e r).run s).cost ≤ (e.ob + 2 * KZ * szZE e + 8) * cB F.Z := by
  have hfr := H.fr
  have hBB' : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hBB : Y.CB + L ≤ Y.BB := by simp only [Lay.CB]; omega
  have hga : Y.g + 2 + 2 * Y.T ≤ Y.AA := by have := H.ga; simp only [Lay.AA]; omega
  obtain ⟨⟨h1, h2, h3, h4⟩, hcost⟩ := H.pz Y.g Y.T L e Y.CB Y.BB Y.AA hBB hga (by have := H.g3; omega)
    F.Z F.E ctx hctx hfr he s ⟨henv, hc⟩
  rw [ZE.evalC_val] at h1
  have hv : (e.eval F.E ctx).natAbs < 2 ^ F.Z := ZE.lt_root he
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hc2 := mv_cost_le (Z := F.Z) (s := ((Y.PZ Y.g Y.T L e Y.CB Y.BB Y.AA).run s).val) (d := r) (x := Y.BB)
    (by omega) (by omega) (by rw [h1]; omega)
  have hs : (zeSz e).size ≤ cB F.Z := size_le_cB (lt_succ_pow (by have := zeSz_le e; omega))
  have hm : KZ * zeSz e * (cB F.Z + (zeSz e).size) ≤ 2 * KZ * szZE e * cB F.Z := by
    have := zeSz_le e
    calc KZ * zeSz e * (cB F.Z + (zeSz e).size) ≤ KZ * szZE e * (cB F.Z + cB F.Z) := by gcongr
      _ = 2 * KZ * szZE e * cB F.Z := by ring
  have hob := ZE.cost_le F.E ctx e he
  have hx : (e.ob + 2 * KZ * szZE e + 8) * cB F.Z =
      e.ob * cB F.Z + 2 * KZ * szZE e * cB F.Z + 8 * cB F.Z := by ring
  refine ⟨⟨fun j hj hne => ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Lay.callZ, run_seq_val, mv_run]; rw [sR_ne _ _ hne, h2 j hj]
  · simp only [Lay.callZ, run_seq_val, mv_run, sR_arr]; exact h3
  · simp only [Lay.callZ, run_seq_val, mv_run, sR_out]; exact h4
  · simp only [Lay.callZ, run_seq_val, mv_run, sR_self]; exact h1
  · rw [Lay.callZ, run_seq_cost]; simp only at hcost; omega

/-! ## Frames -/

theorem env_of_arr {s s' : St} {g T : ℕ} {E : Env} (h : EnvAt s g T E) (ha : s'.arr = s.arr) :
    EnvAt s' g T E := by
  unfold EnvAt at *
  rw [ha]
  exact h

theorem KeepA.refl (A rp L d : ℕ) (s : St) : KeepA Y A rp L d s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem KeepA.trans {A rp L d : ℕ} {s s₁ s₂ : St} (h₁ : KeepA Y A rp L d s s₁) (h₂ : KeepA Y A rp L d s₁ s₂) :
    KeepA Y A rp L d s s₂ :=
  ⟨fun j hj h1 h2 => by rw [h₂.1 j hj h1 h2, h₁.1 j hj h1 h2], fun B hB => by rw [h₂.2.1 B hB, h₁.2.1 B hB],
    by rw [h₂.2.2, h₁.2.2]⟩

theorem KeepA.mono {A rp L L' d d' : ℕ} {s s' : St} (h : KeepA Y A rp L' d' s s') (hL : L ≤ L') (hd : d ≤ d') :
    KeepA Y A rp L d s s' :=
  ⟨fun j hj h1 h2 => h.1 j hj h1 (by omega), h.2.1, h.2.2⟩

/-- A register write outside the kept registers (or at the position register). -/
theorem keepA_setReg {A rp L d r : ℕ} (s : St) (x : ℤ)
    (hr : r = rp ∨ ¬ (r < Y.CB + L ∨ (Y.SB ≤ r ∧ r < Y.SB + 4 * d))) : KeepA Y A rp L d s (s.setReg r x) :=
  ⟨fun j _ h1 h2 => sR_ne s x (fun h => by subst h; rcases hr with hr | hr; exacts [h1 hr, hr h2]),
    fun _ _ => rfl, rfl⟩

theorem keepA_of_keepR {A rp L d : ℕ} {Ch : ℕ → Prop} {s s' : St} (h : KeepR Y Ch s s')
    (hC : ∀ j, Ch j → j = rp ∨ ¬ (j < Y.CB + L ∨ (Y.SB ≤ j ∧ j < Y.SB + 4 * d))) : KeepA Y A rp L d s s' :=
  ⟨fun j hj h1 h2 => h.1 j hj (fun hc => by rcases hC j hc with e | e; exacts [h1 e, e h2]),
    fun _ _ => by rw [h.2.1], h.2.2⟩


/-- **`AtIn` is kept** by the frame of an argument node. -/
theorem AtIn.keep {A rp L d : ℕ} {cs : CS} {s s' : St} (hA : ArrOK Y F A) (h : AtIn Y F cs s)
    (h1 : rp ≠ Y.b + 1) (h2 : rp ≠ Y.b + 2) (k : KeepA Y A rp L d s s') : AtIn Y F cs s' := by
  obtain ⟨hA1, hA2, hAg, -⟩ := hA
  have hBB : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hCB : Y.CB = Y.b + 8 := rfl
  obtain ⟨⟨e1, e2, e3, e4⟩, rW, rz0, rows, vm⟩ := h
  refine ⟨⟨fun i => ?_, fun i => ?_, fun t ht i => ?_, e4⟩, ?_, ?_, fun i hi => ?_, fun i => ?_⟩
  · rw [k.2.1 Y.g (by omega)]; exact e1 i
  · rw [k.2.1 (Y.g + 1) (by omega)]; exact e2 i
  · rw [k.2.1 (Y.g + 2 + 2 * t) (by omega), k.2.1 (Y.g + 3 + 2 * t) (by omega)]; exact e3 t ht i
  · rw [k.1 (Y.b + 1) (by omega) (Ne.symm h1) (Or.inl (by omega))]; exact rW
  · rw [k.1 (Y.b + 2) (by omega) (Ne.symm h2) (Or.inl (by omega))]; exact rz0
  · refine ⟨(rows i hi).1, fun j hj => ?_⟩
    rw [k.2.1 1 (Ne.symm hA1)]; exact (rows i hi).2 j hj
  · rw [k.2.1 2 (Ne.symm hA2)]; exact vm i

/-- **The context is kept** by the frame of an argument node. -/
theorem CtxAt.keepA {A rp L d : ℕ} {ctx : List ℕ} {s s' : St} (h : CtxAt s Y.CB ctx) (hl : ctx.length ≤ L)
    (hLD : L ≤ Y.D) (hrp : ∀ i < ctx.length, rp ≠ Y.CB + i) (k : KeepA Y A rp L d s s') : CtxAt s' Y.CB ctx := by
  have hBB : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hCB : Y.CB = Y.b + 8 := rfl
  intro i hi
  rw [k.1 (Y.CB + i) (by omega) (Ne.symm (hrp i hi)) (Or.inl (by omega))]
  exact h i hi

/-! ## The position register -/

theorem RpOK.unf {rp d : ℕ} (h : RpOK Y rp d) :
    (rp < Y.b + 8 ∧ rp ≠ Y.b + 1 ∧ rp ≠ Y.b + 2) ∨ (Y.b + 8 + Y.D ≤ rp ∧ rp < Y.b + 8 + Y.D + 4 * d) := h

theorem RpOK.succ {rp d : ℕ} (h : RpOK Y rp d) : RpOK Y rp (d + 1) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, by omega⟩

theorem RpOK.ne_ctx {rp d L : ℕ} (h : RpOK Y rp d) (hL : L ≤ Y.D) : ∀ i < L, rp ≠ Y.CB + i := by
  have hCB : Y.CB = Y.b + 8 := rfl
  intro i hi
  rcases h.unf with h | h <;> omega

/-! ## Writing a list into an array -/

theorem WrA.nil {A o : ℕ} {s s' : St} (h : s'.arr A = s.arr A) : WrA A o [] s s' :=
  ⟨fun i hi => by simp at hi, fun x _ => by rw [h]⟩

theorem WrA.congr {A o : ℕ} {ws : List ℕ} {s s₁ s₂ : St} (h : WrA A o ws s s₁) (e : s₂.arr A = s₁.arr A) :
    WrA A o ws s s₂ :=
  ⟨fun i hi => by rw [e]; exact h.1 i hi, fun x hx => by rw [e]; exact h.2 x hx⟩

theorem WrA.append {A o : ℕ} {ws₁ ws₂ : List ℕ} {s s₁ s₂ : St} (h₁ : WrA A o ws₁ s s₁)
    (h₂ : WrA A (o + ws₁.length) ws₂ s₁ s₂) : WrA A o (ws₁ ++ ws₂) s s₂ := by
  refine ⟨fun i hi => ?_, fun x hx => ?_⟩
  · simp only [List.length_append] at hi
    by_cases h : i < ws₁.length
    · rw [h₂.2 (o + i) (Or.inl (by omega)), h₁.1 i h, List.getD_append _ _ _ _ h]
    · have := h₂.1 (i - ws₁.length) (by omega)
      rw [show o + ws₁.length + (i - ws₁.length) = o + i by omega] at this
      rw [this, List.getD_append_right _ _ _ _ (by omega)]
  · simp only [List.length_append] at hx
    rw [h₂.2 x (by omega), h₁.2 x (by omega)]

/-! ## One argument -/

/-- **The node of one argument `(x, q)`**: the wire `R (vm x)[q]` (`z0` past the word) appended to array `A`,
within `(ob x + ob q + 2 KN (sz x + sz q) + 82) · cB Z`. -/
theorem pair_spec (H : HypA Y F KN KZ) {A rp : ℕ} (hA : ArrOK Y F A) {L d : ℕ} (x q : NE) {ctx : List ℕ}
    {cs : CS} (hL : L ≤ Y.D) (hd : d < Y.D) (hrp : RpOK Y rp d) (hctx : ctx.length = L)
    (hx : x.Lt F.E ctx F.Z) (hq : q.Lt F.E ctx F.Z) (hsx : szNE x ≤ Y.D) (hsq : szNE q ≤ Y.D)
    (hcs : CsOK F cs) (hv : cs.vm (x.eval F.E ctx) < cs.nv) :
    NodeA Y F cs A rp L d (pairP Y A rp L d x q) ctx
      [(cs.R (cs.vm (x.eval F.E ctx))).getD (q.eval F.E ctx) F.z0]
      ((x.ob + q.ob + 2 * KN * (szNE x + szNE q) + 82) * cB F.Z) := by
  intro s p hin hc hp hpz
  simp only [List.length_singleton] at hpz
  set xv := x.eval F.E ctx with hxv
  set qv := q.eval F.E ctx with hqv
  set vx := cs.vm xv with hvx
  set w := (cs.R vx).getD qv F.z0 with hw
  -- the numbers
  have hZ1 := H.Z1
  have hfr := H.fr
  have hb8 := H.b8
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hSBd : Y.SB = Y.b + 8 + Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSLd : Y.SL d = Y.SB + 4 * d + 1 := rfl
  have hSCd : Y.SC d = Y.SB + 4 * d + 2 := rfl
  have hSTd : Y.ST d = Y.SB + 4 * d + 3 := rfl
  have hBBZ : Y.BB < 2 ^ F.Z := by omega
  have hrpd := hrp.unf
  obtain ⟨-, -, -, hAZ⟩ := hA
  have hxZ : xv < 2 ^ F.Z := NE.lt_root hx
  have hqZ : qv < 2 ^ F.Z := NE.lt_root hq
  have hroom := hcs.room
  have hm1 : cs.nv + 1 ≤ (cs.nv + 1) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hm2 : F.W + 1 ≤ (cs.nv + 1) * (F.W + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hm3 : (vx + 1) * F.W ≤ cs.nv * F.W := Nat.mul_le_mul_right _ hv
  have hm4 : cs.nv * F.W ≤ (cs.nv + 1) * (F.W + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hvxW : (vx + 1) * F.W = vx * F.W + F.W := by ring
  have hz0 := hcs.z0
  obtain ⟨hRl, hRw⟩ := hin.rows vx hv
  have hwZ : w < 2 ^ F.Z := by
    by_cases hqW : qv < F.W
    · rw [hw, List.getD_eq_getElem _ _ (by omega)]
      exact hcs.wires vx hv _ (List.getElem_mem _)
    · rw [hw, List.getD_eq_default _ _ (by omega)]; exact hz0
  -- 1. `SL := x`
  obtain ⟨k1, v1, c1⟩ := callN_specA H x (r := Y.SL d) hL hctx hx hsx hin.env hc (by omega)
  set s1 := ((Y.callN L x (Y.SL d)).run s).val with hs1
  -- 2. `SC := vm x - x`
  set s2 := ((rdA (Y.SC d) 2 (Y.SL d)).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.SC d) (s1.arr 2 (s1.reg (Y.SL d)).toNat) := rfl
  have a1 : s1.arr = s.arr := k1.2.1
  have v2 : s2.reg (Y.SC d) = (vx : ℤ) - xv := by
    rw [e2, sR_self, v1, Int.toNat_natCast, a1, hin.vm]
  have c2 := rdA_cost_le (Z := F.Z) (s := s1) (d := Y.SC d) (A := 2) (r := Y.SL d) (by omega) (by omega)
    (by omega) (by rw [v1]; omega)
    (by rw [v1, Int.toNat_natCast, a1, hin.vm]; show ((vx : ℤ) - xv).natAbs < _; omega)
  -- 3. `SL := vm x`
  set s3 := ((opr .add (Y.SL d) (Y.SC d) (Y.SL d)).run s2).val with hs3
  have e3 : s3 = s2.setReg (Y.SL d) (Op.app .add (s2.reg (Y.SC d)) (s2.reg (Y.SL d))) := rfl
  have r2SL : s2.reg (Y.SL d) = xv := by rw [e2, sR_ne _ _ (by omega), v1]
  have v3 : s3.reg (Y.SL d) = vx := by
    rw [e3, sR_self, v2, r2SL]; show (vx : ℤ) - xv + xv = vx; ring
  have c3 := opr_cost_le (Z := F.Z) (s := s2) (o := .add) (d := Y.SL d) (x := Y.SC d) (y := Y.SL d) hZ1
    (by omega) (by omega) (by omega) (by rw [v2]; omega) (by rw [r2SL]; omega)
    (by rw [v2, r2SL]; show ((vx : ℤ) - xv + xv).natAbs < _; omega)
  have k3 : KeepR Y (fun j => (j = Y.SL d ∨ j = Y.SC d) ∨ j = Y.SL d) s s3 :=
    KeepR.trans (KeepR.trans k1 (show KeepR Y (· = Y.SC d) s1 s2 by rw [e2]; exact keepR_setReg s1 _ _))
      (show KeepR Y (· = Y.SL d) s2 s3 by rw [e3]; exact keepR_setReg s2 _ _)
  have env3 : EnvAt s3 Y.g Y.T F.E := env_of_arr hin.env k3.2.1
  have ctx3 : CtxAt s3 Y.CB ctx := fun i hi => by
    rw [k3.1 (Y.CB + i) (by omega) (by omega)]; exact hc i hi
  -- 4. `ST := q`
  obtain ⟨k4, v4, c4⟩ := callN_specA H q (r := Y.ST d) hL hctx hq hsq env3 ctx3 (by omega)
  set s4 := ((Y.callN L q (Y.ST d)).run s3).val with hs4
  have k4' : KeepR Y (fun j => ((j = Y.SL d ∨ j = Y.SC d) ∨ j = Y.SL d) ∨ j = Y.ST d) s s4 := KeepR.trans k3 k4
  have r4W : s4.reg (Y.b + 1) = F.W := by rw [k4'.1 _ (by omega) (by omega)]; exact hin.rW
  have r4SL : s4.reg (Y.SL d) = vx := by rw [k4.1 _ (by omega) (by omega)]; exact v3
  -- 5. `SC := [q < W]`
  set s5 := ((opr .lt (Y.SC d) (Y.ST d) (Y.b + 1)).run s4).val with hs5
  have e5 : s5 = s4.setReg (Y.SC d) (Op.app .lt (s4.reg (Y.ST d)) (s4.reg (Y.b + 1))) := rfl
  have v5 : s5.reg (Y.SC d) = if (qv : ℤ) < F.W then 1 else 0 := by rw [e5, sR_self, v4, r4W]; rfl
  have c5 := opr_cost_le (Z := F.Z) (s := s4) (o := .lt) (d := Y.SC d) (x := Y.ST d) (y := Y.b + 1) hZ1
    (by omega) (by omega) (by omega) (by rw [v4]; omega) (by rw [r4W]; omega)
    (by rw [v4, r4W]; show (if (qv : ℤ) < F.W then (1 : ℤ) else 0).natAbs < _; split <;> omega)
  have a5 : s5.arr = s.arr := by rw [e5]; exact k4'.2.1
  have o5 : s5.out = s.out := by rw [e5]; exact k4'.2.2
  have r5SL : s5.reg (Y.SL d) = vx := by rw [e5, sR_ne _ _ (by omega), r4SL]
  have r5ST : s5.reg (Y.ST d) = qv := by rw [e5, sR_ne _ _ (by omega), v4]
  have r5W : s5.reg (Y.b + 1) = F.W := by rw [e5, sR_ne _ _ (by omega), r4W]
  have r5z : s5.reg (Y.b + 2) = F.z0 := by
    rw [e5, sR_ne _ _ (by omega), k4'.1 _ (by omega) (by omega)]; exact hin.rz0
  have k5 : ∀ j < Y.BB, j ≠ Y.SL d → j ≠ Y.SC d → j ≠ Y.ST d → s5.reg j = s.reg j := by
    intro j hj h1 h2 h3
    rw [e5, sR_ne _ _ h2, k4'.1 j hj (by omega)]
  -- 6. `SL := w`
  set P6 : Prog := .ite (.reg (Y.SC d))
    (.seq (opr .mul (Y.SL d) (Y.SL d) (Y.b + 1)) (.seq (opr .add (Y.SL d) (Y.SL d) (Y.ST d))
      (rdA (Y.SL d) 1 (Y.SL d))))
    (mv (Y.SL d) (Y.b + 2)) with hP6
  have h6 : (∀ j, j ≠ Y.SL d → (P6.run s5).val.reg j = s5.reg j) ∧ (P6.run s5).val.reg (Y.SL d) = w ∧
      (P6.run s5).val.arr = s5.arr ∧ (P6.run s5).val.out = s5.out ∧ (P6.run s5).cost ≤ 26 * cB F.Z := by
    have hacc : acc (Y.SC d) (s5.reg (Y.SC d)) ≤ cB F.Z :=
      acc_le (by omega) (by rw [v5]; split <;> simp)
    have hone := one_le_cB F.Z
    by_cases hqW : qv < F.W
    · have hc5 : (Arg.reg (Y.SC d)).val s5 ≠ 0 := by
        show s5.reg (Y.SC d) ≠ 0
        rw [v5]; simp [hqW]
      rw [hP6, run_ite_pos _ _ _ _ hc5]
      set t1 := ((opr .mul (Y.SL d) (Y.SL d) (Y.b + 1)).run s5).val with ht1
      have f1 : t1 = s5.setReg (Y.SL d) (Op.app .mul (s5.reg (Y.SL d)) (s5.reg (Y.b + 1))) := rfl
      have u1 : t1.reg (Y.SL d) = ((vx * F.W : ℕ) : ℤ) := by
        rw [f1, sR_self, r5SL, r5W]; show (vx : ℤ) * F.W = _; push_cast; ring
      have d1 := opr_cost_le (Z := F.Z) (s := s5) (o := .mul) (d := Y.SL d) (x := Y.SL d) (y := Y.b + 1) hZ1
        (by omega) (by omega) (by omega) (by rw [r5SL]; omega) (by rw [r5W]; omega)
        (by rw [r5SL, r5W]; show ((vx : ℤ) * F.W).natAbs < _; rw [show ((vx : ℤ) * F.W) = ((vx * F.W : ℕ) : ℤ) by
          push_cast; ring, Int.natAbs_natCast]; omega)
      set t2 := ((opr .add (Y.SL d) (Y.SL d) (Y.ST d)).run t1).val with ht2
      have f2 : t2 = t1.setReg (Y.SL d) (Op.app .add (t1.reg (Y.SL d)) (t1.reg (Y.ST d))) := rfl
      have u1T : t1.reg (Y.ST d) = qv := by rw [f1, sR_ne _ _ (by omega), r5ST]
      have u2 : t2.reg (Y.SL d) = ((vx * F.W + qv : ℕ) : ℤ) := by
        rw [f2, sR_self, u1, u1T]; show ((vx * F.W : ℕ) : ℤ) + qv = _; push_cast; ring
      have d2 := opr_cost_le (Z := F.Z) (s := t1) (o := .add) (d := Y.SL d) (x := Y.SL d) (y := Y.ST d) hZ1
        (by omega) (by omega) (by omega) (by rw [u1, Int.natAbs_natCast]; omega) (by rw [u1T]; omega)
        (by rw [u1, u1T]; show (((vx * F.W : ℕ) : ℤ) + qv).natAbs < _;
            rw [show ((vx * F.W : ℕ) : ℤ) + qv = ((vx * F.W + qv : ℕ) : ℤ) by push_cast; ring,
              Int.natAbs_natCast]; omega)
      have a2 : t2.arr = s.arr := by rw [f2, f1]; exact a5
      have g3 : t2.arr 1 (vx * F.W + qv) = (w : ℤ) := by
        rw [a2, hRw qv (by omega), hw, List.getD_eq_getElem _ _ (by omega),
          List.getD_eq_getElem _ _ (by omega)]
      have d3 := rdA_cost_le (Z := F.Z) (s := t2) (d := Y.SL d) (A := 1) (r := Y.SL d) (by omega) (by omega)
        (by omega) (by rw [u2, Int.natAbs_natCast]; omega)
        (by rw [u2, Int.toNat_natCast, g3, Int.natAbs_natCast]; omega)
      have f3 : ((rdA (Y.SL d) 1 (Y.SL d)).run t2).val =
          t2.setReg (Y.SL d) (t2.arr 1 (t2.reg (Y.SL d)).toNat) := rfl
      have ev : ((Prog.seq (opr .mul (Y.SL d) (Y.SL d) (Y.b + 1)) (.seq (opr .add (Y.SL d) (Y.SL d) (Y.ST d))
          (rdA (Y.SL d) 1 (Y.SL d)))).run s5).val = ((rdA (Y.SL d) 1 (Y.SL d)).run t2).val := rfl
      have ec : ((Prog.seq (opr .mul (Y.SL d) (Y.SL d) (Y.b + 1)) (.seq (opr .add (Y.SL d) (Y.SL d) (Y.ST d))
          (rdA (Y.SL d) 1 (Y.SL d)))).run s5).cost = ((opr .mul (Y.SL d) (Y.SL d) (Y.b + 1)).run s5).cost +
            (((opr .add (Y.SL d) (Y.SL d) (Y.ST d)).run t1).cost + ((rdA (Y.SL d) 1 (Y.SL d)).run t2).cost) := rfl
      refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
      · rw [ev, f3, sR_ne _ _ hj, f2, sR_ne _ _ hj, f1, sR_ne _ _ hj]
      · rw [ev, f3, sR_self, u2, Int.toNat_natCast, g3]
      · rw [ev, f3]; exact (show t2.arr = s5.arr by rw [a2, a5])
      · rw [ev, f3]; rfl
      · show acc (Y.SC d) (s5.reg (Y.SC d)) + 1 + ((Prog.seq (opr .mul (Y.SL d) (Y.SL d) (Y.b + 1))
          (.seq (opr .add (Y.SL d) (Y.SL d) (Y.ST d)) (rdA (Y.SL d) 1 (Y.SL d)))).run s5).cost ≤ _
        rw [ec]; omega
    · have hc5 : ¬ (Arg.reg (Y.SC d)).val s5 ≠ 0 := by
        show ¬ s5.reg (Y.SC d) ≠ 0
        rw [v5]; simp [hqW]
      rw [hP6, run_ite_neg _ _ _ _ hc5]
      have f1 : ((mv (Y.SL d) (Y.b + 2)).run s5).val = s5.setReg (Y.SL d) (s5.reg (Y.b + 2)) := rfl
      have d1 := mv_cost_le (Z := F.Z) (s := s5) (d := Y.SL d) (x := Y.b + 2) (by omega) (by omega)
        (by rw [r5z]; omega)
      refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
      · rw [f1, sR_ne _ _ hj]
      · rw [f1, sR_self, r5z, hw, List.getD_eq_default _ _ (by omega)]
      · rw [f1]; rfl
      · rw [f1]; rfl
      · show acc (Y.SC d) (s5.reg (Y.SC d)) + 1 + ((mv (Y.SL d) (Y.b + 2)).run s5).cost ≤ _
        omega
  obtain ⟨k6, v6, a6, o6, c6⟩ := h6
  set s6 := (P6.run s5).val with hs6
  -- 7. `A[rp] := w`
  have r6rp : s6.reg rp = p := by rw [k6 rp (by omega), k5 rp (by omega) (by omega) (by omega) (by omega), hp]
  set s7 := ((wrA A rp (Y.SL d)).run s6).val with hs7
  have e7 : s7 = s6.setArr A (s6.reg rp).toNat (s6.reg (Y.SL d)) := rfl
  have c7 := wrA_cost_le (Z := F.Z) (s := s6) (A := A) (r := rp) (x := Y.SL d) (by omega) (by omega) (by omega)
    (by rw [r6rp]; omega) (by rw [v6]; omega)
  -- 8. `rp := rp + 1`
  set s8 := ((opi .add rp rp 1).run s7).val with hs8
  have e8 : s8 = s7.setReg rp (Op.app .add (s7.reg rp) 1) := rfl
  have r7rp : s7.reg rp = p := by rw [e7]; exact r6rp
  have c8 := opi_cost_le (Z := F.Z) (s := s7) (o := .add) (d := rp) (x := rp) (k := 1) hZ1 (by omega) (by omega)
    (by norm_num) (by rw [r7rp]; omega) (by rw [r7rp]; show ((p : ℤ) + 1).natAbs < _; omega)
  have ev : ((pairP Y A rp L d x q).run s).val = s8 := rfl
  have ec : ((pairP Y A rp L d x q).run s).cost = ((Y.callN L x (Y.SL d)).run s).cost +
      (((rdA (Y.SC d) 2 (Y.SL d)).run s1).cost + (((opr .add (Y.SL d) (Y.SC d) (Y.SL d)).run s2).cost +
        (((Y.callN L q (Y.ST d)).run s3).cost + (((opr .lt (Y.SC d) (Y.ST d) (Y.b + 1)).run s4).cost +
          ((P6.run s5).cost + (((wrA A rp (Y.SL d)).run s6).cost + ((opi .add rp rp 1).run s7).cost)))))) := rfl
  rw [ev, ec]
  refine ⟨⟨fun i hi => ?_, fun z hz => ?_⟩, ?_, ⟨fun j hj h1 h2 => ?_, fun B hB => ?_, ?_⟩, ?_⟩
  · simp only [List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [e8, sR_arr, e7, r6rp, Int.toNat_natCast, Nat.add_zero, sA_self, v6]
    rfl
  · simp only [List.length_singleton] at hz
    rw [e8, sR_arr, e7, r6rp, Int.toNat_natCast, _root_.LinearQuerySynthesis.IBC.CstW12a.sA_self_ne _ _ _ (by omega), a6, a5]
  · rw [e8, sR_self, r7rp]; show (p : ℤ) + 1 = _; simp only [List.length_singleton]; push_cast; ring
  · have hSL : j ≠ Y.SL d := by omega
    rw [e8, sR_ne _ _ h1, e7, sA_reg, k6 j hSL, k5 j hj hSL (by omega) (by omega)]
  · rw [e8, sR_arr, e7, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hB, a6, a5]
  · rw [e8, sR_out, e7, sA_out, o6, o5]
  · have e : (x.ob + q.ob + 2 * KN * (szNE x + szNE q) + 82) * cB F.Z =
        (x.ob + 2 * KN * szNE x + 8) * cB F.Z + (q.ob + 2 * KN * szNE q + 8) * cB F.Z + 66 * cB F.Z := by ring
    rw [e]
    omega

end ATY

end F1bW1l

end IBC

end LinearQuerySynthesis
