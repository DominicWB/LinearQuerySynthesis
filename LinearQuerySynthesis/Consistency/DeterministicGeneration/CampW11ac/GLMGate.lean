import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTest
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The gate macro on the run invariant, gate templates, the nodes `gate` and `pw`

* `gm_spec`: one gate into the store (`GInv` with `gs ++ [g]`, its wire into `rd`);
* `codeG_spec`: one gate template (`GlG`), its wire into `WR d`;
* `spec_gate`, `spec_pw`: the specification `GSpec` of the nodes `Gl.gate`, `Gl.pw`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

/-- **The gate macro on the run invariant.** -/
theorem gm_spec (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)} {k0 : ℕ} {gs : List Gt} {s : St}
    {rd : ℕ} (g : Gt) {t x y : Arg} (hi : GInv Y G c₀ ns ls k0 gs s) (hc0 : c₀.length = Y.L0)
    (hrd : rd < Y.BB) (hrdk : ¬ KeptR Y ns.length ls.length 0 rd) (hrdRK : rd ≠ Y.RK)
    (ht : t.val s = (fT g : ℤ)) (hx : x.val s = (fX g : ℤ)) (hy : y.val s = (fY g : ℤ))
    (st : ASimple G.Z s t) (sx : ASimple G.Z s x) (sy : ASimple G.Z s y) (hk : k0 + gs.length + 1 < 2 ^ G.Z) :
    GInv Y G c₀ ns ls k0 (gs ++ [g]) ((Y.gm rd t x y).run s).val ∧
      ((Y.gm rd t x y).run s).val.reg rd = (k0 + gs.length : ℕ) ∧
      Only (fun r => r = Y.RK ∨ r = rd) (fun B => B = Y.GA ∨ B = Y.GA + 1 ∨ B = Y.GA + 2) s
        ((Y.gm rd t x y).run s).val ∧
      ((Y.gm rd t x y).run s).cost ≤ 20 * cB G.Z := by
  unfold GLay.gm
  have hfit := H.fit
  have hA : Y.GA + 2 < 2 ^ G.Z := by simp only [GLay.GA, GLay.AA, GLay.BB] at hfit ⊢; omega
  have hRK : Y.RK < 2 ^ G.Z := by simp only [GLay.RK, GLay.BB] at hfit ⊢; omega
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := gateM_spec (Z := G.Z) (A := Y.GA) (rk := Y.RK) (rd := rd) (k0 := k0)
    (gs := gs) (s := s) g H.Z3 hA hRK (lt_Z_of_BB H hrd.le) hrdRK ht hx hy st sx sy hi.store hi.rk hk
  have ho : Only (fun r => r = Y.RK ∨ r = rd) (fun B => B = Y.GA ∨ B = Y.GA + 1 ∨ B = Y.GA + 2) s
      ((Y.gm rd t x y).run s).val :=
    ⟨fun r hr => g4 r (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h)),
      fun B hB => g5 B (fun h => hB (Or.inl h)) (fun h => hB (Or.inr (Or.inl h))) (fun h => hB (Or.inr (Or.inr h))),
      g7⟩
  refine ⟨GInv.mk' (hi.ctx.of_only ho H.ga hc0 (fun r hr h => ?_) (fun B hB h => ?_)) g1 ?_, g3, ho, g8⟩
  · rcases h with h | h
    · subst h; simp only [KeptR, GLay.RK, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S] at hr; omega
    · subst h; exact hrdk hr
  · simp only [KeptA, GLay.GA, GLay.LA, GLay.OA, GLay.XA, GLay.YA] at hB h; omega
  · rw [g2, List.length_append, List.length_singleton, Nat.add_assoc]

/-- The frame of a step writing only scratch and the store, as a node frame. -/
theorem fr_of_only {n j d : ℕ} {R : ℕ → Prop} {s s' : St}
    (h : Only R (fun B => B = Y.GA ∨ B = Y.GA + 1 ∨ B = Y.GA + 2) s s')
    (hR : ∀ r, KeptR Y n j d r → ¬ R r) : GFr Y n j d s s' :=
  h.gfr hR (fun B hB h' => by simp only [KeptA, GLay.GA, GLay.LA, GLay.OA, GLay.XA, GLay.YA] at hB h'; omega)

theorem simple_reg {s : St} {r Z : ℕ} (hr : r < 2 ^ Z) (hv : (s.reg r).natAbs < 2 ^ Z) : ASimple Z s (.reg r) :=
  ⟨hr, hv⟩

theorem simple_imm {s : St} {k : ℤ} {Z : ℕ} (hk : k.natAbs < 2 ^ Z) : ASimple Z s (.imm k) := hk

theorem lit_lt (H : GHyp Y G) {k : ℤ} (hk : k.natAbs ≤ 4) : k.natAbs < 2 ^ G.Z := by
  have := one_le_two_pow_Z H; omega

/-- **What a gate template's code does** (the conclusion of `codeG_spec`). -/
def CodeGOk (Y : GLay) (G : GPar) (n j d : ℕ) (P : Prog) (g : GlG) : Prop :=
  ∀ (c₀ ns : List ℕ) (ls : List (List ℕ)) (k0 : ℕ) (gs : List Gt) (s : St), GInv Y G c₀ ns ls k0 gs s →
    c₀.length = Y.L0 → ns.length = n → ls.length = j → n ≤ Y.D → j ≤ Y.D → d ≤ Y.D → gOk G ns g →
    VB G.Z ns ls → k0 + gs.length + 1 < 2 ^ G.Z →
    GInv Y G c₀ ns ls k0 (gs ++ [g.eval G.E ns ls]) (P.run s).val ∧
      (P.run s).val.reg (Y.WR d) = (k0 + gs.length : ℕ) ∧
      Only (fun r => r = Y.RK ∨ r = Y.WR d ∨ r = Y.S d 0 ∨ r = Y.S d 1 ∨ r = Y.S d 6 ∨ r = Y.S d 7 ∨ Y.BB ≤ r)
        (fun B => B = Y.GA ∨ B = Y.GA + 1 ∨ B = Y.GA + 2) s (P.run s).val ∧
      (P.run s).cost ≤ gmc G g

theorem WR_nk {n j d : ℕ} (hnD : n ≤ Y.D) (hjD : j ≤ Y.D) (hdD : d ≤ Y.D) : ¬ KeptR Y n j 0 (Y.WR d) := by
  simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S]; omega

theorem WR_ne_RK (d : ℕ) : Y.WR d ≠ Y.RK := by simp only [GLay.WR, GLay.RK]; omega

theorem codeG_cst (H : GHyp Y G) (n j d : ℕ) (c : ZMod 2) : CodeGOk Y G n j d (Y.codeG n j d (.cst c)) (.cst c) := by
  intro c₀ ns ls k0 gs s hi hc0 hn hj hnD hjD hdD _ _ hk
  have hc2 := ZMod.val_lt c
  obtain ⟨a1, a2, a3, a4⟩ := gm_spec H (.const c) hi hc0 (WR_lt_BB hdD) (by rw [hn, hj]; exact WR_nk hnD hjD hdD)
    (WR_ne_RK d) (t := .imm (c.val : ℤ)) (x := .imm 0) (y := .imm 0)
    (by simp [Arg.val, fT, ProductSerial.fields]) (by simp [Arg.val, fX, ProductSerial.fields])
    (by simp [Arg.val, fY, ProductSerial.fields]) (simple_imm (by simp only [Int.natAbs_natCast]; have := one_le_two_pow_Z H; omega))
    (simple_imm (lit_lt H (by decide))) (simple_imm (lit_lt H (by decide))) hk
  exact ⟨a1, a2, a3.mono (fun r hr => by omega) (fun _ h => h), by simp only [gmc]; exact a4⟩

theorem codeG_cstN (H : GHyp Y G) (n j d : ℕ) (e : NE) : CodeGOk Y G n j d (Y.codeG n j d (.cstN e)) (.cstN e) := by
  intro c₀ ns ls k0 gs s hi hc0 hn hj hnD hjD hdD hok _ hk
  have h8 := one_le_two_pow_Z H
  have hS6 : Y.S d 6 < Y.BB := S_lt_BB hdD (by omega)
  have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
  obtain ⟨a1, a2, a3, a4⟩ := callN_spec H hn hnc hok hi.env hi.nsC hS6
  have hi1 : GInv Y G c₀ ns ls k0 gs ((Y.callN n e (Y.ns 0) (Y.S d 6)).run s).val := GInv.mk' (hi.ctx.of_only a3 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega)
      (fun _ _ h => h))
    (hi.store.of_eq fun i _ => by rw [a3.2.1 _ (fun h => h), a3.2.1 _ (fun h => h), a3.2.1 _ (fun h => h)]; simp)
    (by rw [a3.1 _ (by simp only [GLay.RK, GLay.S, GLay.BB]; omega)]; exact hi.rk)
  generalize hs1 : ((Y.callN n e (Y.ns 0) (Y.S d 6)).run s).val = s1 at a1 a3 hi1
  have hv2 : ((e.eval G.E ns : ℤ) % 2).natAbs < 2 := by omega
  have e2 : ((opi .mod (Y.S d 6) (Y.S d 6) 2).run s1).val = s1.setReg (Y.S d 6) ((e.eval G.E ns : ℤ) % 2) := by
    rw [opi_run]; simp only [a1, Op.app]
  have c2 : ((opi .mod (Y.S d 6) (Y.S d 6) 2).run s1).cost ≤ 4 * cB G.Z :=
    opi_cost_le (lt_Z_of_BB H hS6.le) (lt_Z_of_BB H hS6.le) (by simp; omega) (by rw [a1]; simpa using a2)
      (by rw [a1]; simp only [Op.app]; omega)
  have hi2 : GInv Y G c₀ ns ls k0 gs (s1.setReg (Y.S d 6) ((e.eval G.E ns : ℤ) % 2)) :=
    GInv.mk' (hi1.ctx.of_only (Only.setReg s1 _ _) H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S] at hr h; omega)
      (fun _ _ h => h)) hi1.store
    (by rw [sR_ne _ _ (by simp only [GLay.RK, GLay.S]; omega)]; exact hi1.rk)
  have ht : (Arg.reg (Y.S d 6)).val (s1.setReg (Y.S d 6) ((e.eval G.E ns : ℤ) % 2)) =
      (fT (.const ((e.eval G.E ns : ℕ) : ZMod 2)) : ℤ) := by
    simp only [Arg.val, sR_self, fT, ProductSerial.fields, ZMod.val_natCast]; push_cast; rfl
  obtain ⟨b1, b2, b3, b4⟩ := gm_spec H (.const ((e.eval G.E ns : ℕ) : ZMod 2)) hi2 hc0 (WR_lt_BB hdD)
    (by rw [hn, hj]; exact WR_nk hnD hjD hdD) (WR_ne_RK d) ht
    (x := .imm 0) (y := .imm 0) (by simp [Arg.val, fX, ProductSerial.fields])
    (by simp [Arg.val, fY, ProductSerial.fields])
    (simple_reg (lt_Z_of_BB H hS6.le) (by rw [sR_self]; omega)) (simple_imm (lit_lt H (by decide)))
    (simple_imm (lit_lt H (by decide))) hk
  have hrun : ((Y.codeG n j d (.cstN e)).run s).val =
      ((Y.gm (Y.WR d) (.reg (Y.S d 6)) (.imm 0) (.imm 0)).run (s1.setReg (Y.S d 6) ((e.eval G.E ns : ℤ) % 2))).val := by
    rw [← e2, ← hs1]; rfl
  have hcost : ((Y.codeG n j d (.cstN e)).run s).cost = ((Y.callN n e (Y.ns 0) (Y.S d 6)).run s).cost +
      (((opi .mod (Y.S d 6) (Y.S d 6) 2).run s1).cost +
        ((Y.gm (Y.WR d) (.reg (Y.S d 6)) (.imm 0) (.imm 0)).run (s1.setReg (Y.S d 6) ((e.eval G.E ns : ℤ) % 2))).cost) := by
    rw [← e2, ← hs1]; rfl
  refine ⟨by rw [hrun]; exact b1, by rw [hrun]; exact b2, ?_, ?_⟩
  · rw [hrun]
    exact ((a3.trans (Only.setReg s1 (Y.S d 6) ((e.eval G.E ns : ℤ) % 2))).trans b3).mono (fun r hr => by omega)
      (fun _ h => by revert h; simp)
  · rw [hcost]; simp only [gmc]; omega

theorem codeG_not (H : GHyp Y G) (n j d : ℕ) (a : GlE) : CodeGOk Y G n j d (Y.codeG n j d (.not a)) (.not a) := by
  intro c₀ ns ls k0 gs s hi hc0 hn hj hnD hjD hdD hok hvb hk
  have hS6 : Y.S d 6 < Y.BB := S_lt_BB hdD (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := codeE_spec H a hi.ctx hn hj hnD hjD hdD hok hvb hS6
  have hi1 : GInv Y G c₀ ns ls k0 gs ((Y.codeE n j d a (Y.S d 6)).run s).val := GInv.mk' (hi.ctx.of_only a3 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega)
      (fun _ _ h => h))
    (hi.store.of_eq fun i _ => by rw [a3.2.1 _ (fun h => h), a3.2.1 _ (fun h => h), a3.2.1 _ (fun h => h)]; simp)
    (by rw [a3.1 _ (by simp only [GLay.RK, GLay.S, GLay.BB]; omega)]; exact hi.rk)
  generalize hs1 : ((Y.codeE n j d a (Y.S d 6)).run s).val = s1 at a1 a3 hi1
  obtain ⟨b1, b2, b3, b4⟩ := gm_spec H (.not (a.eval G.E ns ls)) hi1 hc0 (WR_lt_BB hdD)
    (by rw [hn, hj]; exact WR_nk hnD hjD hdD) (WR_ne_RK d)
    (t := .imm 2) (x := .reg (Y.S d 6)) (y := .imm 0) (by simp [Arg.val, fT, ProductSerial.fields])
    (by simp [Arg.val, fX, ProductSerial.fields, a1]) (by simp [Arg.val, fY, ProductSerial.fields])
    (simple_imm (lit_lt H (by decide))) (simple_reg (lt_Z_of_BB H hS6.le) (by rw [a1]; simpa using a2))
    (simple_imm (lit_lt H (by decide))) hk
  have hrun : ((Y.codeG n j d (.not a)).run s).val = ((Y.gm (Y.WR d) (.imm 2) (.reg (Y.S d 6)) (.imm 0)).run s1).val := by
    rw [← hs1]; rfl
  have hcost : ((Y.codeG n j d (.not a)).run s).cost = ((Y.codeE n j d a (Y.S d 6)).run s).cost +
      ((Y.gm (Y.WR d) (.imm 2) (.reg (Y.S d 6)) (.imm 0)).run s1).cost := by
    rw [← hs1]; rfl
  refine ⟨by rw [hrun]; exact b1, by rw [hrun]; exact b2, ?_, ?_⟩
  · rw [hrun]
    exact (a3.trans b3).mono (fun r hr => by omega) (fun _ h => by revert h; simp)
  · rw [hcost]; simp only [gmc]; omega

/-- The two binary gates (`and`, `xor`): the operands into `S d 6`, `S d 7`, then the gate of tag `t`. -/
theorem codeG_bin (H : GHyp Y G) (n j d : ℕ) (a c : GlE) (t : ℤ) (mk : ℕ → ℕ → Gt) (g : GlG)
    (hmk : ∀ u v, fT (mk u v) = t ∧ fX (mk u v) = u ∧ fY (mk u v) = v) (ht4 : t.natAbs ≤ 4)
    (hg : ∀ ns ls, g.eval G.E ns ls = mk (a.eval G.E ns ls) (c.eval G.E ns ls))
    (hok : ∀ ns, gOk G ns g → eOk G ns a ∧ eOk G ns c) (hmc : gmc G g = emc G a + emc G c + 20 * cB G.Z) :
    CodeGOk Y G n j d (.seq (Y.codeE n j d a (Y.S d 6)) (.seq (Y.codeE n j d c (Y.S d 7))
      (Y.gm (Y.WR d) (.imm t) (.reg (Y.S d 6)) (.reg (Y.S d 7))))) g := by
  intro c₀ ns ls k0 gs s hi hc0 hn hj hnD hjD hdD hokg hvb hk
  have hS6 : Y.S d 6 < Y.BB := S_lt_BB hdD (by omega)
  have hS7 : Y.S d 7 < Y.BB := S_lt_BB hdD (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := codeE_spec H a hi.ctx hn hj hnD hjD hdD (hok ns hokg).1 hvb hS6
  have hc1 : GCtx Y G c₀ ns ls ((Y.codeE n j d a (Y.S d 6)).run s).val := hi.ctx.of_only a3 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega)
      (fun _ _ h => h)
  generalize hs1 : ((Y.codeE n j d a (Y.S d 6)).run s).val = s1 at a1 a3 hc1
  obtain ⟨b1, b2, b3, b4⟩ := codeE_spec H c hc1 hn hj hnD hjD hdD (hok ns hokg).2 hvb hS7
  generalize hs2 : ((Y.codeE n j d c (Y.S d 7)).run s1).val = s2 at b1 b3
  have ho12 := a3.trans b3
  have hi2 : GInv Y G c₀ ns ls k0 gs s2 := GInv.mk' (hi.ctx.of_only ho12 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega)
      (fun _ _ h => by revert h; simp))
    (hi.store.of_eq fun i _ => by
      rw [ho12.2.1 _ (fun h => by revert h; simp), ho12.2.1 _ (fun h => by revert h; simp), ho12.2.1 _ (fun h => by revert h; simp)]; simp)
    (by rw [ho12.1 _ (by simp only [GLay.RK, GLay.S, GLay.BB]; omega)]; exact hi.rk)
  have a1' : s2.reg (Y.S d 6) = (a.eval G.E ns ls : ℤ) := by
    rw [b3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact a1
  obtain ⟨m1, m2, m3⟩ := hmk (a.eval G.E ns ls) (c.eval G.E ns ls)
  obtain ⟨c1, c2, c3, c4⟩ := gm_spec H (mk (a.eval G.E ns ls) (c.eval G.E ns ls)) hi2 hc0 (WR_lt_BB hdD)
    (by rw [hn, hj]; exact WR_nk hnD hjD hdD) (WR_ne_RK d)
    (t := .imm t) (x := .reg (Y.S d 6)) (y := .reg (Y.S d 7)) (by simp [Arg.val, m1])
    (by simp [Arg.val, m2, a1']) (by simp [Arg.val, m3, b1])
    (simple_imm (lit_lt H ht4)) (simple_reg (lt_Z_of_BB H hS6.le) (by rw [a1']; simpa using a2))
    (simple_reg (lt_Z_of_BB H hS7.le) (by rw [b1]; simpa using b2)) hk
  have hrun : ((Prog.seq (Y.codeE n j d a (Y.S d 6)) (.seq (Y.codeE n j d c (Y.S d 7))
      (Y.gm (Y.WR d) (.imm t) (.reg (Y.S d 6)) (.reg (Y.S d 7))))).run s).val =
      ((Y.gm (Y.WR d) (.imm t) (.reg (Y.S d 6)) (.reg (Y.S d 7))).run s2).val := by
    rw [← hs2, ← hs1]; rfl
  have hcost : ((Prog.seq (Y.codeE n j d a (Y.S d 6)) (.seq (Y.codeE n j d c (Y.S d 7))
      (Y.gm (Y.WR d) (.imm t) (.reg (Y.S d 6)) (.reg (Y.S d 7))))).run s).cost =
      ((Y.codeE n j d a (Y.S d 6)).run s).cost + (((Y.codeE n j d c (Y.S d 7)).run s1).cost +
        ((Y.gm (Y.WR d) (.imm t) (.reg (Y.S d 6)) (.reg (Y.S d 7))).run s2).cost) := by
    rw [← hs2, ← hs1]; rfl
  rw [hg]
  refine ⟨by rw [hrun]; exact c1, by rw [hrun]; exact c2, ?_, ?_⟩
  · rw [hrun]
    exact (ho12.trans c3).mono (fun r hr => by omega) (fun _ h => by revert h; simp)
  · rw [hcost, hmc]; omega

/-- **A gate template**: the gate `g.eval` into the store, its wire into `WR d`. -/
theorem codeG_spec (H : GHyp Y G) (n j d : ℕ) : ∀ g : GlG, CodeGOk Y G n j d (Y.codeG n j d g) g
  | .cst c => codeG_cst H n j d c
  | .cstN e => codeG_cstN H n j d e
  | .not a => codeG_not H n j d a
  | .and a c => codeG_bin H n j d a c 3 .and (.and a c) (fun _ _ => by simp [fT, fX, fY, ProductSerial.fields])
      (by decide) (fun _ _ => rfl) (fun _ h => h) rfl
  | .xor a c => codeG_bin H n j d a c 4 .xor (.xor a c) (fun _ _ => by simp [fT, fX, fY, ProductSerial.fields])
      (by decide) (fun _ _ => rfl) (fun _ h => h) rfl

end GLM

end D11G

end IBC

end LinearQuerySynthesis
