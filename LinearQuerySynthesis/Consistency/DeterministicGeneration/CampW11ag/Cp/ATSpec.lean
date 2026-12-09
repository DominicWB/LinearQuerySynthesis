import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATArith
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.ToolB

set_option autoImplicit false

/-!
# The argument code meets its specification

* `seqA` (concatenation), `ifA_spec` (the `loopIf` condition), `loopA_spec` (`loopP` over chunks of wires);
* **`codeAT_spec`**: for every argument template `a` (all six constructors), context length `L` and depth `d`,
 `ATSpec Y F (KA KN KZ) A rp a L d (codeAT Y A rp a L d)`: the code appends the argument wires
 `awOf F cs (a.eval F.E ctx)` to array `A` within `KA KN KZ · szAT a · (AT.ob a + 1) · cB F.Z`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace F1bW1l

namespace ATY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i Refined.YGen

variable {Y : Lay} {F : Fx} {KN KZ : ℕ}

/-! ## Lists -/

theorem flatMap_range_succ {β : Type} (ch : ℕ → List β) (u : ℕ) :
    (List.range (u + 1)).flatMap ch = (List.range u).flatMap ch ++ ch u := by
  simp [List.range_succ, List.flatMap_append]

theorem len_flatMap_range_mono {β : Type} (ch : ℕ → List β) {u : ℕ} : ∀ M, u ≤ M →
    ((List.range u).flatMap ch).length ≤ ((List.range M).flatMap ch).length
  | 0, h => by rw [show u = 0 by omega]
  | M + 1, h => by
    rcases Nat.lt_or_ge u (M + 1) with h' | h'
    · have := len_flatMap_range_mono ch (u := u) M (by omega)
      rw [flatMap_range_succ, List.length_append]; omega
    · rw [show u = M + 1 by omega]

theorem filter_flatMap {α β : Type} (p : α → Bool) (g : α → List β) : ∀ l : List α,
    (l.filter p).flatMap g = l.flatMap fun u => if p u then g u else []
  | [] => rfl
  | a :: l => by cases h : p a <;> simp [h, filter_flatMap p g l]

theorem szNE_pos (e : NE) : 1 ≤ szNE e := by cases e <;> simp only [szNE] <;> omega

theorem szZE_pos (e : ZE) : 1 ≤ szZE e := by cases e <;> simp only [szZE] <;> omega

theorem szAT_pos (a : AT) : 1 ≤ szAT a := by cases a <;> simp only [szAT] <;> omega

/-! ## Nodes -/

theorem NodeA.mono {cs : CS} {A rp L d : ℕ} {P : Prog} {ctx ws : List ℕ} {C C' : ℕ}
    (h : NodeA Y F cs A rp L d P ctx ws C) (hC : C ≤ C') : NodeA Y F cs A rp L d P ctx ws C' :=
  fun s p a b c e => let ⟨h1, h2, h3, h4⟩ := h s p a b c e; ⟨h1, h2, h3, h4.trans hC⟩

theorem WrA.base {A o : ℕ} {ws : List ℕ} {s s₁ s₂ : St} (h : WrA A o ws s₁ s₂) (e : s₁.arr A = s.arr A) :
    WrA A o ws s s₂ :=
  ⟨h.1, fun x hx => by rw [h.2 x hx, e]⟩

/-- **Concatenation.** -/
theorem seqA {A rp L d : ℕ} {cs : CS} (hA : ArrOK Y F A) (hrp : RpOK Y rp d) (hLD : L ≤ Y.D) {ctx : List ℕ}
    (hctx : ctx.length = L) {P Q : Prog} {ws₁ ws₂ : List ℕ} {C₁ C₂ : ℕ}
    (h₁ : NodeA Y F cs A rp L d P ctx ws₁ C₁) (h₂ : NodeA Y F cs A rp L d Q ctx ws₂ C₂) :
    NodeA Y F cs A rp L d (.seq P Q) ctx (ws₁ ++ ws₂) (C₁ + C₂) := by
  intro s p hin hc hp hpz
  simp only [List.length_append] at hpz
  obtain ⟨a1, a2, a3, a4⟩ := h₁ s p hin hc hp (by omega)
  have hrpu := hrp.unf
  have hin1 : AtIn Y F cs (P.run s).val := AtIn.keep hA hin (by omega) (by omega) a3
  have hc1 : CtxAt (P.run s).val Y.CB ctx :=
    CtxAt.keepA hc (by omega) hLD (by rw [hctx]; exact hrp.ne_ctx hLD) a3
  obtain ⟨b1, b2, b3, b4⟩ := h₂ (P.run s).val (p + ws₁.length) hin1 hc1 a2 (by omega)
  refine ⟨WrA.append a1 b1, ?_, KeepA.trans a3 b3, ?_⟩
  · rw [run_seq_val, b2, List.length_append, Nat.add_assoc]
  · rw [run_seq_cost]; omega

/-- **A conditional body** (`loopIf`): the body's wires if the condition is `1`, nothing otherwise. -/
theorem ifA_spec (H : HypA Y F KN KZ) {A rp : ℕ} (hA : ArrOK Y F A) {L d : ℕ} (c : ZE) (body : Prog)
    {ctx : List ℕ} {cs : CS} (hL : L ≤ Y.D) (hd : d < Y.D) (hrp : RpOK Y rp d) (hctx : ctx.length = L)
    (hc : c.Lt F.E ctx F.Z) (hsz : szZE c ≤ Y.D) (ws : List ℕ) (Cb : ℕ)
    (hbody : c.eval F.E ctx = 1 → NodeA Y F cs A rp L d body ctx ws Cb) :
    NodeA Y F cs A rp L d (ifP Y L d c body) ctx (if c.eval F.E ctx = 1 then ws else [])
      ((c.ob + 2 * KZ * szZE c + 18) * cB F.Z + Cb) := by
  intro s p hin hcx hp hpz
  have hZ1 := H.Z1
  have hfr := H.fr
  have hb8 := H.b8
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hSBd : Y.SB = Y.b + 8 + Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSLd : Y.SL d = Y.SB + 4 * d + 1 := rfl
  have hSTd : Y.ST d = Y.SB + 4 * d + 3 := rfl
  have hrpd := hrp.unf
  have hcZ : (c.eval F.E ctx).natAbs < 2 ^ F.Z := ZE.lt_root hc
  have hone := one_le_cB F.Z
  obtain ⟨k1, v1, c1⟩ := callZ_specA H c (r := Y.SL d) hL hctx hc hsz hin.env hcx (by omega)
  set s1 := ((Y.callZ L c (Y.SL d)).run s).val with hs1
  set s2 := ((opi .eq (Y.ST d) (Y.SL d) 1).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.ST d) (Op.app .eq (s1.reg (Y.SL d)) 1) := rfl
  have v2 : s2.reg (Y.ST d) = if c.eval F.E ctx = 1 then 1 else 0 := by rw [e2, sR_self, v1]; rfl
  have c2 := opi_cost_le (Z := F.Z) (s := s1) (o := .eq) (d := Y.ST d) (x := Y.SL d) (k := 1) hZ1 (by omega)
    (by omega) (by norm_num) (by rw [v1]; omega)
    (by rw [v1]; show (if c.eval F.E ctx = 1 then (1 : ℤ) else 0).natAbs < _; split <;> omega)
  have k2r : KeepR Y (fun j => j = Y.SL d ∨ j = Y.ST d) s s2 :=
    KeepR.trans k1 (show KeepR Y (· = Y.ST d) s1 s2 by rw [e2]; exact keepR_setReg s1 _ _)
  have k2 : KeepA Y A rp L d s s2 := keepA_of_keepR k2r (fun j hj => Or.inr (by omega))
  have r2rp : s2.reg rp = p := by rw [k2r.1 rp (by omega) (by omega)]; exact hp
  have hin2 : AtIn Y F cs s2 := AtIn.keep hA hin (by omega) (by omega) k2
  have hc2 : CtxAt s2 Y.CB ctx := CtxAt.keepA hcx (by omega) hL (by rw [hctx]; exact hrp.ne_ctx hL) k2
  have hacc : acc (Y.ST d) (s2.reg (Y.ST d)) ≤ cB F.Z := acc_le (by omega) (by rw [v2]; split <;> omega)
  have ec : ((ifP Y L d c body).run s).cost = ((Y.callZ L c (Y.SL d)).run s).cost +
      (((opi .eq (Y.ST d) (Y.SL d) 1).run s1).cost + ((Prog.ite (.reg (Y.ST d)) body .skip).run s2).cost) := rfl
  have ev : ((ifP Y L d c body).run s).val = ((Prog.ite (.reg (Y.ST d)) body .skip).run s2).val := rfl
  have e18 : (c.ob + 2 * KZ * szZE c + 18) * cB F.Z = (c.ob + 2 * KZ * szZE c + 8) * cB F.Z + 10 * cB F.Z := by
    ring
  by_cases h1 : c.eval F.E ctx = 1
  · have hws : (if c.eval F.E ctx = 1 then ws else []) = ws := by simp [h1]
    rw [hws]
    rw [hws] at hpz
    have hcv : (Arg.reg (Y.ST d)).val s2 ≠ 0 := by show s2.reg (Y.ST d) ≠ 0; rw [v2]; simp [h1]
    have ev' : ((ifP Y L d c body).run s).val = (body.run s2).val := by rw [ev, run_ite_pos _ _ _ _ hcv]
    have ec' : ((ifP Y L d c body).run s).cost = ((Y.callZ L c (Y.SL d)).run s).cost +
        (((opi .eq (Y.ST d) (Y.SL d) 1).run s1).cost + (acc (Y.ST d) (s2.reg (Y.ST d)) + 1 + (body.run s2).cost)) := by
      rw [ec, run_ite_pos _ _ _ _ hcv]; rfl
    obtain ⟨b1, b2, b3, b4⟩ := hbody h1 s2 p hin2 hc2 r2rp hpz
    rw [ev', ec']
    refine ⟨WrA.base b1 (by rw [k2r.2.1]), b2, KeepA.trans k2 b3, ?_⟩
    omega
  · have hws : (if c.eval F.E ctx = 1 then ws else []) = [] := by simp [h1]
    rw [hws]
    have hcv : ¬ (Arg.reg (Y.ST d)).val s2 ≠ 0 := by show ¬ s2.reg (Y.ST d) ≠ 0; rw [v2]; simp [h1]
    have ev' : ((ifP Y L d c body).run s).val = s2 := by rw [ev, run_ite_neg _ _ _ _ hcv]; rfl
    have ec' : ((ifP Y L d c body).run s).cost = ((Y.callZ L c (Y.SL d)).run s).cost +
        (((opi .eq (Y.ST d) (Y.SL d) 1).run s1).cost + (acc (Y.ST d) (s2.reg (Y.ST d)) + 1 + 0)) := by
      rw [ec, run_ite_neg _ _ _ _ hcv]; rfl
    rw [ev', ec']
    refine ⟨WrA.nil (by rw [k2r.2.1]), by rw [r2rp]; rfl, k2, ?_⟩
    omega

/--  **The loop** (`loopP`): the chunks `ch u` of the iterations `u < k`, appended in order. -/
theorem loopA_spec (H : HypA Y F KN KZ) {A rp : ℕ} (hA : ArrOK Y F A) {L d : ℕ} (k : NE) (body : Prog)
    (ch : ℕ → List ℕ) (Cb : ℕ → ℕ) {ctx : List ℕ} {cs : CS} (hL : L < Y.D) (hd : d < Y.D) (hrp : RpOK Y rp d)
    (hctx : ctx.length = L) (hk : k.Lt F.E ctx F.Z) (hsz : szNE k ≤ Y.D)
    (hbody : ∀ u < k.eval F.E ctx, NodeA Y F cs A rp (L + 1) (d + 1) body (ctx ++ [u]) (ch u) (Cb u)) :
    NodeA Y F cs A rp L d (Y.loopP L d k body) ctx ((List.range (k.eval F.E ctx)).flatMap ch)
      ((k.ob + 2 * KN * szNE k + 18 + 9 * k.eval F.E ctx) * cB F.Z +
        ∑ u ∈ Finset.range (k.eval F.E ctx), Cb u) := by
  intro s p hin hc hp hpz
  set M := k.eval F.E ctx with hM
  have hZ1 := H.Z1
  have hfr := H.fr
  have hb8 := H.b8
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hSBd : Y.SB = Y.b + 8 + Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSCd : Y.SC d = Y.SB + 4 * d + 2 := rfl
  have hrpd := hrp.unf
  have hMZ : M < 2 ^ F.Z := NE.lt_root hk
  have hone := one_le_cB F.Z
  -- the count and the loop variable
  obtain ⟨k1, v1, c1⟩ := callN_specA H k (r := Y.SC d) (le_of_lt hL) hctx hk hsz hin.env hc (by omega)
  set s1 := ((Y.callN L k (Y.SC d)).run s).val with hs1
  set s2 := ((mvi (Y.CB + L) 0).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.CB + L) 0 := rfl
  have c2 := mvi_cost_le (Z := F.Z) (s := s1) (d := Y.CB + L) (k := 0) (by omega) (by simp)
  have k2r : KeepR Y (fun j => j = Y.SC d ∨ j = Y.CB + L) s s2 :=
    KeepR.trans k1 (show KeepR Y (· = Y.CB + L) s1 s2 by rw [e2]; exact keepR_setReg s1 _ _)
  have k2 : KeepA Y A rp L d s s2 := keepA_of_keepR k2r (fun j hj => Or.inr (by omega))
  have r2rp : s2.reg rp = p := by rw [k2r.1 rp (by omega) (by omega)]; exact hp
  have r2L : s2.reg (Y.CB + L) = ((0 : ℕ) : ℤ) := by rw [e2, sR_self]; rfl
  have r2C : s2.reg (Y.SC d) = M := by rw [e2, sR_ne _ _ (by omega), v1]
  -- the invariant
  let I : ℕ → St → Prop := fun u s' =>
    WrA A p ((List.range u).flatMap ch) s s' ∧
      s'.reg rp = ((p + ((List.range u).flatMap ch).length : ℕ) : ℤ) ∧ KeepA Y A rp L d s s' ∧
      s'.reg (Y.CB + L) = u ∧ s'.reg (Y.SC d) = M
  have h0 : I 0 s2 :=
    ⟨by show WrA A p [] s s2; exact WrA.nil (by rw [k2r.2.1]), by rw [r2rp]; rfl, k2, r2L, r2C⟩
  have hstep : ∀ u < M, ∀ s', I u s' →
      I (u + 1) ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').val ∧
        ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').cost ≤ Cb u + 8 * cB F.Z := by
    intro u hu s' hI
    obtain ⟨i1, i2, i3, i4, i5⟩ := hI
    have hin' : AtIn Y F cs s' := AtIn.keep hA hin (by omega) (by omega) i3
    have hc' : CtxAt s' Y.CB (ctx ++ [u]) :=
      ctxAt_snoc (CtxAt.keepA hc (by omega) (le_of_lt hL) (by rw [hctx]; exact hrp.ne_ctx (le_of_lt hL)) i3)
        (by rw [hctx]; exact i4)
    have hlen : p + ((List.range u).flatMap ch).length + (ch u).length < 2 ^ F.Z := by
      have := len_flatMap_range_mono ch (u := u + 1) M (by omega)
      rw [flatMap_range_succ, List.length_append] at this
      omega
    obtain ⟨b1, b2, b3, b4⟩ := hbody u hu s' _ hin' hc' i2 hlen
    set s'' := (body.run s').val with hs''
    have r''L : s''.reg (Y.CB + L) = u := by
      rw [b3.1 _ (by omega) (by omega) (Or.inl (by omega))]; exact i4
    have r''C : s''.reg (Y.SC d) = M := by
      rw [b3.1 _ (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)]; exact i5
    set s3 := ((opi .add (Y.CB + L) (Y.CB + L) 1).run s'').val with hs3
    have e3 : s3 = s''.setReg (Y.CB + L) (Op.app .add (s''.reg (Y.CB + L)) 1) := rfl
    have c3 := opi_cost_le (Z := F.Z) (s := s'') (o := .add) (d := Y.CB + L) (x := Y.CB + L) (k := 1) hZ1
      (by omega) (by omega) (by norm_num) (by rw [r''L]; omega)
      (by rw [r''L]; show ((u : ℤ) + 1).natAbs < _; omega)
    have ev : ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').val = s3 := rfl
    have ec : ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').cost =
        (body.run s').cost + ((opi .add (Y.CB + L) (Y.CB + L) 1).run s'').cost := rfl
    rw [ev, ec]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · rw [flatMap_range_succ]
      exact WrA.congr (WrA.append i1 b1) (by rw [e3]; rfl)
    · rw [e3, sR_ne _ _ (by omega), b2, flatMap_range_succ, List.length_append]; push_cast; ring
    · exact KeepA.trans (KeepA.trans i3 (KeepA.mono b3 (by omega) (by omega)))
        (show KeepA Y A rp L d s'' s3 by rw [e3]; exact keepA_setReg s'' _ (Or.inr (by omega)))
    · rw [e3, sR_self, r''L]; show (u : ℤ) + 1 = ((u + 1 : ℕ) : ℤ); push_cast; ring
    · rw [e3, sR_ne _ _ (by omega), r''C]
  obtain ⟨⟨j1, j2, j3, -, -⟩, jc⟩ :=
    rep_spec (Y.SC d) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)) I (fun u => Cb u + 8 * cB F.Z) s2 M r2C
      hstep h0
  have ev : ((Y.loopP L d k body).run s).val =
      ((Prog.rep (.reg (Y.SC d)) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1))).run s2).val := rfl
  have ec : ((Y.loopP L d k body).run s).cost = ((Y.callN L k (Y.SC d)).run s).cost +
      (((mvi (Y.CB + L) 0).run s1).cost +
        ((Prog.rep (.reg (Y.SC d)) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1))).run s2).cost) := rfl
  rw [ev, ec]
  refine ⟨j1, j2, j3, ?_⟩
  have hacc : acc (Y.SC d) (M : ℤ) ≤ cB F.Z := acc_le (by omega) (by rw [Int.natAbs_natCast]; omega)
  have hcN : cN M 1 ≤ cB F.Z := cN_le_cB hMZ (one_lt_two_pow hZ1)
  have hM1 : M * cN M 1 ≤ M * cB F.Z := Nat.mul_le_mul_left _ hcN
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at jc
  have e9 : (k.ob + 2 * KN * szNE k + 18 + 9 * M) * cB F.Z = (k.ob + 2 * KN * szNE k + 8) * cB F.Z +
      8 * cB F.Z + 2 * cB F.Z + M * cB F.Z + M * (8 * cB F.Z) := by ring
  rw [e9]
  omega

/-! ## The argument code -/

theorem awOf_append (cs : CS) (l₁ l₂ : List (ℕ × ℕ)) : awOf F cs (l₁ ++ l₂) = awOf F cs l₁ ++ awOf F cs l₂ :=
  List.map_append

theorem awOf_flatMap (cs : CS) (l : List ℕ) (g : ℕ → List (ℕ × ℕ)) :
    awOf F cs (l.flatMap g) = l.flatMap fun u => awOf F cs (g u) := by
  simp only [awOf, List.map_flatMap]

/-- **The argument code meets its specification** (all six constructors of `AT`). -/
theorem codeAT_spec (H : HypA Y F KN KZ) {A rp : ℕ} (hA : ArrOK Y F A) :
    ∀ (a : AT) (L d : ℕ), ATSpec Y F (KA KN KZ) A rp a L d (codeAT Y A rp a L d)
  | .nil, L, d => by
    intro _ _ ctx bctx cs _ _ _ _ _ s p _ _ hp _
    show WrA A p [] s s ∧ s.reg rp = ((p + 0 : ℕ) : ℤ) ∧ KeepA Y A rp L d s s ∧ 0 ≤ _
    exact ⟨WrA.nil rfl, by rw [hp]; rfl, KeepA.refl _ _ _ _ _, Nat.zero_le _⟩
  | .one x q, L, d => by
    intro hD hrp ctx bctx cs hctx _ hlt hcs hv
    have hsz : szAT (.one x q) = szNE x + szNE q + 1 := rfl
    have h := pair_spec H hA x q (L := L) (d := d) (by omega) (by omega) hrp hctx hlt.1 hlt.2 (by omega)
      (by omega) hcs (hv _ List.mem_cons_self)
    exact NodeA.mono h (arith_one (K := KA KN KZ) (KN := KN) (ox := x.ob) (oq := q.ob) (sx := szNE x)
      (sq := szNE q) (cB F.Z) (by unfold KA; omega))
  | .app a c, L, d => by
    intro hD hrp ctx bctx cs hctx hb hlt hcs hv
    have hsz : szAT (.app a c) = szAT a + szAT c + 1 := rfl
    have ha := codeAT_spec H hA a L d (by omega) hrp ctx bctx cs hctx hb hlt.1 hcs
      (fun pr hpr => hv pr (List.mem_append_left _ hpr))
    have hc := codeAT_spec H hA c L d (by omega) hrp ctx bctx cs hctx hb hlt.2 hcs
      (fun pr hpr => hv pr (List.mem_append_right _ hpr))
    show NodeA Y F cs A rp L d (.seq (codeAT Y A rp a L d) (codeAT Y A rp c L d)) ctx
      (awOf F cs (a.eval F.E ctx ++ c.eval F.E ctx)) _
    rw [awOf_append]
    exact NodeA.mono (seqA hA hrp (by omega) hctx ha hc)
      (arith_app (K := KA KN KZ) (sa := szAT a) (sc := szAT c) (oa := a.ob F.E bctx) (oc := c.ob F.E bctx) (cB F.Z))
  | .ofFn k x q, L, d => by
    intro hD hrp ctx bctx cs hctx hb hlt hcs hv
    have hsz : szAT (.ofFn k x q) = szNE k + szNE x + szNE q + 1 := rfl
    have p1 := szNE_pos k
    have p2 := szNE_pos x
    have p3 := szNE_pos q
    have hMV : k.eval F.E ctx ≤ k.vb F.E bctx := NE.eval_le_vb H.tabOK hb k
    have e : awOf F cs ((AT.ofFn k x q).eval F.E ctx) = (List.range (k.eval F.E ctx)).flatMap fun u =>
        [(cs.R (cs.vm (x.eval F.E (ctx ++ [u])))).getD (q.eval F.E (ctx ++ [u])) F.z0] := by
      simp only [awOf, AT.eval, List.map_map]
      rw [List.map_eq_flatMap]
      rfl
    rw [e]
    have hbody : ∀ u < k.eval F.E ctx, NodeA Y F cs A rp (L + 1) (d + 1) (pairP Y A rp (L + 1) (d + 1) x q)
        (ctx ++ [u]) [(cs.R (cs.vm (x.eval F.E (ctx ++ [u])))).getD (q.eval F.E (ctx ++ [u])) F.z0]
        ((x.ob + q.ob + 2 * KN * (szNE x + szNE q) + 82) * cB F.Z) := fun u hu =>
      pair_spec H hA x q (by omega) (by omega) hrp.succ (by simp [hctx]) (hlt.2 u hu).1 (hlt.2 u hu).2
        (by omega) (by omega) hcs (hv _ (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩))
    have hl := loopA_spec H hA k _ _ (fun _ => (x.ob + q.ob + 2 * KN * (szNE x + szNE q) + 82) * cB F.Z)
      (by omega) (by omega) hrp hctx hlt.1 (by omega) hbody
    refine NodeA.mono hl ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact loop_cost (cB F.Z) (K := KA KN KZ) (KN := KN) (Sb := szNE x + szNE q + 1) (Ob := x.ob + q.ob + 1)
      (B := x.ob + q.ob + 2 * KN * (szNE x + szNE q) + 82) (by unfold KA; omega) (by omega) hMV
      (body_ofFn (by unfold KA; omega)) le_rfl (by rw [hsz]; ring) rfl
  | .loop k a, L, d => by
    intro hD hrp ctx bctx cs hctx hb hlt hcs hv
    have hsz : szAT (.loop k a) = szNE k + szAT a + 1 := rfl
    have p1 := szNE_pos k
    have p2 := szAT_pos a
    have hMV : k.eval F.E ctx ≤ k.vb F.E bctx := NE.eval_le_vb H.tabOK hb k
    have e : awOf F cs ((AT.loop k a).eval F.E ctx) =
        (List.range (k.eval F.E ctx)).flatMap fun u => awOf F cs (a.eval F.E (ctx ++ [u])) := by
      simp only [AT.eval]; exact awOf_flatMap cs _ _
    rw [e]
    have hbody : ∀ u < k.eval F.E ctx, NodeA Y F cs A rp (L + 1) (d + 1) (codeAT Y A rp a (L + 1) (d + 1))
        (ctx ++ [u]) (awOf F cs (a.eval F.E (ctx ++ [u])))
        (KA KN KZ * szAT a * (a.ob F.E (bctx ++ [k.vb F.E bctx]) + 1) * cB F.Z) := fun u hu =>
      codeAT_spec H hA a (L + 1) (d + 1) (by omega) hrp.succ (ctx ++ [u]) (bctx ++ [k.vb F.E bctx]) cs
        (by simp [hctx]) (Bnd.snoc hb (by omega)) (hlt.2 u hu) hcs
        (fun pr hpr => hv pr (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, hpr⟩))
    have hl := loopA_spec H hA k _ _ (fun _ => KA KN KZ * szAT a * (a.ob F.E (bctx ++ [k.vb F.E bctx]) + 1) * cB F.Z)
      (by omega) (by omega) hrp hctx hlt.1 (by omega) hbody
    refine NodeA.mono hl ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact loop_cost (cB F.Z) (K := KA KN KZ) (KN := KN) (Sb := szAT a + 1)
      (Ob := a.ob F.E (bctx ++ [k.vb F.E bctx]) + 1)
      (B := KA KN KZ * szAT a * (a.ob F.E (bctx ++ [k.vb F.E bctx]) + 1)) (by unfold KA; omega) (by omega) hMV
      (body_loop (by unfold KA; omega)) le_rfl (by rw [hsz]; ring) rfl
  | .loopIf k c a, L, d => by
    intro hD hrp ctx bctx cs hctx hb hlt hcs hv
    have hsz : szAT (.loopIf k c a) = szNE k + szZE c + szAT a + 1 := rfl
    have p1 := szNE_pos k
    have p2 := szZE_pos c
    have p3 := szAT_pos a
    have hMV : k.eval F.E ctx ≤ k.vb F.E bctx := NE.eval_le_vb H.tabOK hb k
    have e : awOf F cs ((AT.loopIf k c a).eval F.E ctx) = (List.range (k.eval F.E ctx)).flatMap fun u =>
        if c.eval F.E (ctx ++ [u]) = 1 then awOf F cs (a.eval F.E (ctx ++ [u])) else [] := by
      simp only [AT.eval]
      rw [filter_flatMap, awOf_flatMap]
      congr 1
      funext u
      by_cases h : c.eval F.E (ctx ++ [u]) = 1 <;> simp [h, awOf]
    rw [e]
    have hbody : ∀ u < k.eval F.E ctx, NodeA Y F cs A rp (L + 1) (d + 1)
        (ifP Y (L + 1) (d + 1) c (codeAT Y A rp a (L + 1) (d + 1))) (ctx ++ [u])
        (if c.eval F.E (ctx ++ [u]) = 1 then awOf F cs (a.eval F.E (ctx ++ [u])) else [])
        ((c.ob + 2 * KZ * szZE c + 18) * cB F.Z +
          KA KN KZ * szAT a * (a.ob F.E (bctx ++ [k.vb F.E bctx]) + 1) * cB F.Z) := fun u hu =>
      ifA_spec H hA c _ (by omega) (by omega) hrp.succ (by simp [hctx]) (hlt.2 u hu).1 (by omega) _ _
        (fun h1 => codeAT_spec H hA a (L + 1) (d + 1) (by omega) hrp.succ (ctx ++ [u]) (bctx ++ [k.vb F.E bctx]) cs
          (by simp [hctx]) (Bnd.snoc hb (by omega)) (hlt.2 u hu).2 hcs
          (fun pr hpr => hv pr (by
            simp only [AT.eval]
            exact List.mem_flatMap.2 ⟨u, List.mem_filter.2 ⟨List.mem_range.2 hu, by simpa using h1⟩, hpr⟩)))
    have hl := loopA_spec H hA k _ _ (fun _ => (c.ob + 2 * KZ * szZE c + 18) * cB F.Z +
        KA KN KZ * szAT a * (a.ob F.E (bctx ++ [k.vb F.E bctx]) + 1) * cB F.Z)
      (by omega) (by omega) hrp hctx hlt.1 (by omega) hbody
    refine NodeA.mono hl ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact loop_cost (cB F.Z) (K := KA KN KZ) (KN := KN) (Sb := szZE c + szAT a + 1)
      (Ob := c.ob + a.ob F.E (bctx ++ [k.vb F.E bctx]) + 1 + 1)
      (B := c.ob + 2 * KZ * szZE c + 18 + KA KN KZ * szAT a * (a.ob F.E (bctx ++ [k.vb F.E bctx]) + 1))
      (by unfold KA; omega) (by omega) hMV (body_loopIf (by unfold KA; omega)) (le_of_eq (by ring))
      (by rw [hsz]; ring) rfl

end ATY

end F1bW1l

end IBC

end LinearQuerySynthesis
