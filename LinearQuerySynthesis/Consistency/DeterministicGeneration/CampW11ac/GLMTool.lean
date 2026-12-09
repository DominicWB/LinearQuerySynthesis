import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# Frames, the parameter calls, wire expressions and tests

* `Only R A s s'`: `s'` differs from `s` only in the registers `R` and the arrays `A` (same tape);
* `GCtx`: the context part of `GInv` (environment, `c₀`, `ns`, `ls`), kept by every step that writes no kept
  register or array (`GCtx.of_only`);
* `callN_spec`, `callT_spec`: one parameter call and the move of its result;
* `codeE_spec` (wire expressions), `codeB_spec` (tests).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

/-! ## Frames -/

/-- `s'` differs from `s` only in the registers `R` and the arrays `A`; same tape. -/
def Only (R A : ℕ → Prop) (s s' : St) : Prop :=
  (∀ r, ¬ R r → s'.reg r = s.reg r) ∧ (∀ B, ¬ A B → s'.arr B = s.arr B) ∧ s'.out = s.out

theorem Only.refl (R A : ℕ → Prop) (s : St) : Only R A s s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem Only.trans {R₁ A₁ R₂ A₂ : ℕ → Prop} {s s₁ s₂ : St} (h₁ : Only R₁ A₁ s s₁) (h₂ : Only R₂ A₂ s₁ s₂) :
    Only (fun r => R₁ r ∨ R₂ r) (fun B => A₁ B ∨ A₂ B) s s₂ :=
  ⟨fun r hr => by rw [h₂.1 r (fun h => hr (Or.inr h)), h₁.1 r (fun h => hr (Or.inl h))],
    fun B hB => by rw [h₂.2.1 B (fun h => hB (Or.inr h)), h₁.2.1 B (fun h => hB (Or.inl h))],
    by rw [h₂.2.2, h₁.2.2]⟩

theorem Only.mono {R A R' A' : ℕ → Prop} {s s' : St} (h : Only R A s s') (hR : ∀ r, R r → R' r)
    (hA : ∀ B, A B → A' B) : Only R' A' s s' :=
  ⟨fun r hr => h.1 r (fun h' => hr (hR r h')), fun B hB => h.2.1 B (fun h' => hB (hA B h')), h.2.2⟩

theorem Only.setReg (s : St) (r : ℕ) (x : ℤ) : Only (· = r) (fun _ => False) s (s.setReg r x) :=
  ⟨fun _ h => sR_ne s x h, fun _ _ => rfl, rfl⟩

theorem Only.setArr (s : St) (A i : ℕ) (x : ℤ) : Only (fun _ => False) (· = A) s (s.setArr A i x) :=
  ⟨fun _ _ => rfl, fun _ h => sA_ne s i x h, rfl⟩

theorem Only.gfr {Y : GLay} {n j d : ℕ} {R A : ℕ → Prop} {s s' : St} (h : Only R A s s')
    (hR : ∀ r, KeptR Y n j d r → ¬ R r) (hA : ∀ B, KeptA Y j d B → ¬ A B) : GFr Y n j d s s' :=
  ⟨fun r hr => h.1 r (hR r hr), fun B hB => h.2.1 B (hA B hB), h.2.2⟩

theorem GFr.trans {Y : GLay} {n j d : ℕ} {s s₁ s₂ : St} (h₁ : GFr Y n j d s s₁) (h₂ : GFr Y n j d s₁ s₂) :
    GFr Y n j d s s₂ :=
  ⟨fun r hr => by rw [h₂.1 r hr, h₁.1 r hr], fun B hB => by rw [h₂.2.1 B hB, h₁.2.1 B hB], by rw [h₂.2.2, h₁.2.2]⟩

theorem GFr.mono {Y : GLay} {n j d n' j' d' : ℕ} {s s' : St} (h : GFr Y n j d s s') (hn : n' ≤ n) (hj : j' ≤ j)
    (hd : d' ≤ d) : GFr Y n' j' d' s s' := by
  refine ⟨fun r hr => h.1 r ?_, fun B hB => h.2.1 B ?_, h.2.2⟩
  · simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S] at hr ⊢; omega
  · simp only [KeptA, GLay.LA, GLay.OA, GLay.XA, GLay.YA] at hB ⊢; omega

/-- The frame as `Only`. -/
theorem GFr.only {Y : GLay} {n j d : ℕ} {s s' : St} (h : GFr Y n j d s s') :
    Only (fun r => ¬ KeptR Y n j d r) (fun B => ¬ KeptA Y j d B) s s' :=
  ⟨fun r hr => h.1 r (not_not.mp hr), fun B hB => h.2.1 B (not_not.mp hB), h.2.2⟩

/-! ## The context of a run -/

/-- **The context part of `GInv`**: the environment, `c₀`, `ns`, `ls`. -/
structure GCtx (Y : GLay) (G : GPar) (c₀ ns : List ℕ) (ls : List (List ℕ)) (s : St) : Prop where
  env : EnvAt s Y.g Y.T G.E
  c0 : CtxAt s (Y.tb 0) c₀
  nsC : CtxAt s (Y.ns 0) ns
  lsC : ∀ jj < ls.length, s.reg (Y.LL jj) = ((ls.getD jj []).length : ℤ) ∧ LStore s (Y.LA jj) 0 (ls.getD jj [])

theorem GInv.ctx {Y : GLay} {G : GPar} {c₀ ns : List ℕ} {ls : List (List ℕ)} {k0 : ℕ} {gs : List Gt} {s : St}
    (h : GInv Y G c₀ ns ls k0 gs s) : GCtx Y G c₀ ns ls s := ⟨h.env, h.c0, h.nsC, h.lsC⟩

theorem GInv.mk' {Y : GLay} {G : GPar} {c₀ ns : List ℕ} {ls : List (List ℕ)} {k0 : ℕ} {gs : List Gt} {s : St}
    (h : GCtx Y G c₀ ns ls s) (hs : GStore s Y.GA k0 gs) (hk : s.reg Y.RK = (k0 + gs.length : ℕ)) :
    GInv Y G c₀ ns ls k0 gs s := ⟨h.env, h.c0, h.nsC, h.lsC, hs, hk⟩

theorem envAt_of_arr {g T : ℕ} {E : Env} {s s' : St} (h : EnvAt s g T E)
    (ha : ∀ A < g + 2 + 2 * T, s'.arr A = s.arr A) : EnvAt s' g T E := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  refine ⟨fun i => by rw [ha g (by omega)]; exact e1 i, fun i => by rw [ha (g + 1) (by omega)]; exact e2 i,
    fun t ht i => ?_, e4⟩
  rw [ha (g + 2 + 2 * t) (by omega), ha (g + 3 + 2 * t) (by omega)]
  exact e3 t ht i

/-- **The context is kept** by a step writing no kept register or array (at `d = 0`). -/
theorem GCtx.of_only {Y : GLay} {G : GPar} {c₀ ns : List ℕ} {ls : List (List ℕ)} {s s' : St} {R A : ℕ → Prop}
    (h : GCtx Y G c₀ ns ls s) (ho : Only R A s s') (hga : Y.g + 2 + 2 * Y.T ≤ Y.a)
    (hc0 : c₀.length = Y.L0)
    (hR : ∀ r, KeptR Y ns.length ls.length 0 r → ¬ R r) (hA : ∀ B, KeptA Y ls.length 0 B → ¬ A B) :
    GCtx Y G c₀ ns ls s' := by
  have kr : ∀ r, KeptR Y ns.length ls.length 0 r → s'.reg r = s.reg r := fun r hr => ho.1 r (hR r hr)
  have ka : ∀ B, KeptA Y ls.length 0 B → s'.arr B = s.arr B := fun B hB => ho.2.1 B (hA B hB)
  refine ⟨envAt_of_arr h.env fun B hB => ka B (Or.inl (by omega)), fun i hi => ?_, fun i hi => ?_,
    fun jj hjj => ?_⟩
  · rw [kr _ (by simp only [KeptR, GLay.tb, GLay.ns]; omega)]; exact h.c0 i hi
  · rw [kr _ (by simp only [KeptR, GLay.ns]; omega)]; exact h.nsC i hi
  · obtain ⟨l1, l2⟩ := h.lsC jj hjj
    have hk : s'.arr (Y.LA jj) = s.arr (Y.LA jj) := ka _ (by simp only [KeptA, GLay.LA]; omega)
    refine ⟨by rw [kr _ (by simp only [KeptR, GLay.LL]; omega)]; exact l1, fun i hi => ?_⟩
    rw [hk]; exact l2 i hi

/-! ## Layout facts -/

section Lay

variable {Y : GLay}

theorem S_lt_BB {d i : ℕ} (hd : d ≤ Y.D) (hi : i < 16) : Y.S d i < Y.BB := by
  simp only [GLay.S, GLay.BB]; omega

theorem ns_lt_BB {i : ℕ} (hi : i ≤ Y.D) : Y.ns i < Y.BB := by simp only [GLay.ns, GLay.BB]; omega
theorem LL_lt_BB {i : ℕ} (hi : i ≤ Y.D) : Y.LL i < Y.BB := by simp only [GLay.LL, GLay.BB]; omega
theorem OL_lt_BB {i : ℕ} (hi : i ≤ Y.D) : Y.OL i < Y.BB := by simp only [GLay.OL, GLay.BB]; omega
theorem WR_lt_BB {i : ℕ} (hi : i ≤ Y.D) : Y.WR i < Y.BB := by simp only [GLay.WR, GLay.BB]; omega
theorem tb_lt_BB {i : ℕ} (hi : i ≤ Y.L0 + Y.D) : Y.tb i < Y.BB := by simp only [GLay.tb, GLay.BB]; omega

end Lay

/-! ## The parameter calls -/

section Calls

variable {Y : GLay} {G : GPar}

theorem lt_Z_of_BB (H : GHyp Y G) {r : ℕ} (hr : r ≤ Y.BB) : r < 2 ^ G.Z := by have := H.fit; omega

/-- **One NE call into the register `r`.** -/
theorem callN_spec (H : GHyp Y G) {L c r : ℕ} {e : NE} {ctx : List ℕ} {s : St}
    (hL : ctx.length = L) (hc : c + L ≤ Y.BB) (hok : G.okN e ctx) (henv : EnvAt s Y.g Y.T G.E)
    (hctx : CtxAt s c ctx) (hr : r < Y.BB) :
    ((Y.callN L e c r).run s).val.reg r = (e.eval G.E ctx : ℤ) ∧ e.eval G.E ctx < 2 ^ G.Z ∧
      Only (fun x => x = r ∨ Y.BB ≤ x) (fun _ => False) s ((Y.callN L e c r).run s).val ∧
      ((Y.callN L e c r).run s).cost ≤ G.cN e + 4 * cB G.Z := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := H.callN L c e ctx s hL hc hok henv hctx
  set s1 := ((Y.PN L e c).run s).val with hs1
  have hv : ((Y.callN L e c r).run s).val = s1.setReg r (e.eval G.E ctx : ℤ) := by
    simp only [GLay.callN, run_seq_val, mv_run]; rw [← hs1, v1]
  have hcost : ((Y.callN L e c r).run s).cost = ((Y.PN L e c).run s).cost + ((mv r Y.BB).run s1).cost := by
    simp only [GLay.callN, run_seq_cost, hs1]
  refine ⟨by rw [hv, sR_self], v2, ?_, ?_⟩
  · rw [hv]
    refine ⟨fun x hx => ?_, fun B _ => by rw [sR_arr, v4], by rw [sR_out, v5]⟩
    have h1 : x ≠ r := fun h => hx (Or.inl h)
    have h2 : x < Y.BB := by by_contra h; exact hx (Or.inr (by omega))
    rw [sR_ne _ _ h1, v3 x h2]
  · rw [hcost]
    have := mv_cost_le (Z := G.Z) (d := r) (x := Y.BB) (s := s1) (lt_Z_of_BB H hr.le) (lt_Z_of_BB H le_rfl)
      (by rw [v1]; simpa using v2)
    omega

/-- **One table test into the register `r`.** -/
theorem callT_spec (H : GHyp Y G) {L c r : ℕ} {z : ZE} {ctx : List ℕ} {s : St}
    (hL : ctx.length = L) (hc : c + L ≤ Y.BB) (hok : G.okT z ctx) (henv : EnvAt s Y.g Y.T G.E)
    (hctx : CtxAt s c ctx) (hr : r < Y.BB) :
    ((Y.callT L z c r).run s).val.reg r = (if z.eval G.E ctx = 1 then 1 else 0) ∧
      Only (fun x => x = r ∨ Y.BB ≤ x) (fun _ => False) s ((Y.callT L z c r).run s).val ∧
      ((Y.callT L z c r).run s).cost ≤ G.cT z + 4 * cB G.Z := by
  obtain ⟨v1, v3, v4, v5, v6⟩ := H.callT L c z ctx s hL hc hok henv hctx
  set s1 := ((Y.PT L z c).run s).val with hs1
  have hv : ((Y.callT L z c r).run s).val = s1.setReg r (if z.eval G.E ctx = 1 then 1 else 0) := by
    simp only [GLay.callT, run_seq_val, mv_run]; rw [← hs1, v1]
  have hcost : ((Y.callT L z c r).run s).cost = ((Y.PT L z c).run s).cost + ((mv r Y.BB).run s1).cost := by
    simp only [GLay.callT, run_seq_cost, hs1]
  refine ⟨by rw [hv, sR_self], ?_, ?_⟩
  · rw [hv]
    refine ⟨fun x hx => ?_, fun B _ => by rw [sR_arr, v4], by rw [sR_out, v5]⟩
    have h1 : x ≠ r := fun h => hx (Or.inl h)
    have h2 : x < Y.BB := by by_contra h; exact hx (Or.inr (by omega))
    rw [sR_ne _ _ h1, v3 x h2]
  · rw [hcost]
    have h2 : (2 : ℕ) ≤ 2 ^ G.Z := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ G.Z := Nat.pow_le_pow_right (by norm_num) (by have := H.Z3; omega)
    have := mv_cost_le (Z := G.Z) (d := r) (x := Y.BB) (s := s1) (lt_Z_of_BB H hr.le) (lt_Z_of_BB H le_rfl)
      (by rw [v1]; split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
    omega

end Calls

end GLM

end D11G

end IBC

end LinearQuerySynthesis
