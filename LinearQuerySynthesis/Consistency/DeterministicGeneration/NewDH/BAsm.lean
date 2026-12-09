import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.AsmY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.WordY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ah.StmtYwH
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BLeaf
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BNodes
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.KillAddW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.StmtH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Hinted

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

theorem f1bVYw_of {lc : LeafC} {CR : Lay → Fx → CRep} {Kx Ki KN KZ KB : ℕ}
    {PN : ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog} {PZ : ℕ → ℕ → ℕ → ZE → ℕ → ℕ → ℕ → Prog}
    {PB : XK → ℕ → ℕ → Prog} (hN : F1aNE PN KN) (hZ : F1aZE PZ KZ) (hB : D12.B2VH PB KB)
    (hK : KX KN KZ KB ≤ Kx) (hL : LeafOK lc CR Kx KN KZ KB) (hI : ClrOK lc CR Ki KN KZ KB) : F1bVYwH := by
  refine ⟨fun g T q b a => progY lc PN PZ PB g T q b a, Kx + Ki + 16, ?_⟩
  intro g T q b a hb hga hg3 Zs Zb v W z0 z1 k t nv E R vm hW1 hBc hZb hfr hLt hTab hok hvm htq hz0 hz1 hrows
    hfit e kr B tab s hs
  obtain ⟨h1, hh4, hh5, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hs
  by_cases hq : szYP q ≤ 2
  · -- the empty template: nothing to do
    have hq0 := eq_nil_of_szYP_le hq
    subst hq0
    have hP : progY lc PN PZ PB g T .nil b a = .skip := by simp only [progY, hq, ↓reduceIte]
    have hst : stepVY E .nil W z0 z1 k R vm t nv = (([], R), ([], vm)) := rfl
    simp only [hP, hst, val_pure, cost_pure]
    have hr : (Prog.skip.run s) = pure s := rfl
    rw [hr, val_pure, cost_pure]
    refine ⟨⟨by simp [tapeOf], by simpa using h3, by simpa [YP.eval] using h7, by simpa using h8, by simpa using h9, h10,
      fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, h4, h5, h6⟩, Nat.zero_le _⟩
  have hq3 : 3 ≤ szYP q := by omega
  have hP : progY lc PN PZ PB g T q b a = .seq (mvi (b + 4) 0) (.seq (mvi (b + 7) 0)
      (.seq (lc.clr ⟨g, T, b, a + 6, szYP q, PN, PZ, PB⟩) (codeYP lc ⟨g, T, b, a + 6, szYP q, PN, PZ, PB⟩ q 0 0))) := by
    simp only [progY, hq, ↓reduceIte]
  set Y : Lay := ⟨g, T, b, a + 6, szYP q, PN, PZ, PB⟩ with hY
  set F : Fx := ⟨Zs, v, kr, B, tab, e, E, W, z0, z1, 0⟩ with hF
  have hsz : ycm.szY q = szYP q := rfl
  rw [hsz] at hfr
  have H : HV.HypV Y F Zb KN KZ KB :=
    ⟨hN, hZ, hB, hW1, hZb, by show b + 8 + 5 * szYP q + (a + 6 + szYP q) < 2 ^ Zs; omega,
      Nat.two_pow_pos Zs, hTab, by show g + 2 + 2 * T ≤ a + 6; omega, hg3, by show 8 ≤ b; omega⟩
  have hroom : CacheRoom Y := by show g + 2 + 2 * T + 6 ≤ a + 6; omega
  obtain ⟨L1, L2, L3, L4, L5⟩ := hL Y F Zb H rfl hroom
  have hLA : LeafAt lc (CR Y F) Y F Zb Kx := ⟨L1, L2, L3, L4, L5⟩
  set xs := q.eval E [] with hxs
  set y0 : CSY := ⟨k, R, vm, t, nv, none⟩ with hy0
  have hst : (stepVY E q W z0 z1 k R vm t nv).1.1 = y0.gs F xs ∧
      (stepVY E q W z0 z1 k R vm t nv).1.2 = (y0.next F xs).R ∧
      (stepVY E q W z0 z1 k R vm t nv).2.1 = y0.ins xs ∧
      (stepVY E q W z0 z1 k R vm t nv).2.2 = (y0.next F xs).vm := by
    rw [stepVY_fst]; exact ⟨rfl, rfl, rfl, rfl⟩
  -- the set-up `b + 4 := 0`, `b + 7 := 0`
  set s2 := (s.setReg (b + 4) 0).setReg (b + 7) 0 with hs2
  have rs2 : ∀ j, j ≠ b + 4 → j ≠ b + 7 → s2.reg j = s.reg j := fun j h4' h7' => by
    rw [hs2, sR_ne _ _ h7', sR_ne _ _ h4']
  have r1 : HV.RelV Y F Zb y0.cs s2 :=
    ⟨_root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame h1 (fun j hj => rs2 j (by omega) (by omega)) rfl, h2,
      by show s2.reg b = (k : ℤ); rw [rs2 b (by omega) (by omega)]; exact h3,
      by show s2.reg (b + 1) = (W : ℤ); rw [rs2 _ (by omega) (by omega)]; exact h4,
      by show s2.reg (b + 2) = (z0 : ℤ); rw [rs2 _ (by omega) (by omega)]; exact h5,
      by show s2.reg (b + 3) = (z1 : ℤ); rw [rs2 _ (by omega) (by omega)]; exact h6,
      by show s2.reg (b + 4) = 0; rw [hs2, sR_ne _ _ (by omega), sR_self],
      by show s2.reg (b + 5) = (t : ℤ); rw [rs2 _ (by omega) (by omega)]; exact h7,
      by show s2.reg (b + 6) = (nv : ℤ); rw [rs2 _ (by omega) (by omega)]; exact h8,
      by show s2.reg (b + 7) = ((0 : ℕ) : ℤ); rw [hs2, sR_self]; rfl,
      h9, h10, by rw [rs2 4 (by omega) (by omega)]; exact hh4, by rw [rs2 5 (by omega) (by omega)]; exact hh5⟩
  -- the empty cache
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI Y F Zb H rfl hroom s2
  set s3 := ((lc.clr Y).run s2).val with hs3
  have rel3 : RelY Y F Zb (CR Y F) y0 s3 :=
    ⟨relV_of_low r1 i2 (fun A hA => i3 A (Or.inl (by show A + 6 < a + 6; simp only [Y] at hA; omega)))
      H.g3 H.b8, i1⟩
  -- the template code
  have hfit' : FitY F (y0.next F xs) := by
    rw [hst.1, hst.2.2.1] at hfit
    refine ⟨?_, ?_⟩
    · show k + (y0.gs F xs).length + (nv + (y0.ins xs).length + 2) * (W + 1) < 2 ^ Zs
      omega
    · show t + xs.length < 2 ^ Zs
      exact htq
  obtain ⟨o1, -, o3, o4, o5, o6⟩ := yp_specY H hK hLA q 0 0 (by show 0 + 0 + szYP q ≤ szYP q; omega) [] []
    y0 s3 rfl Bnd.nil hLt hBc hok ⟨⟨hvm, hrows, hz0, hz1⟩, fun _ _ _ h => by simp [y0] at h⟩ hfit' rel3
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  have ev : ((progY lc PN PZ PB g T q b a).run s).val = ((codeYP lc Y q 0 0).run s3).val := by rw [hP]; rfl
  have ec : ((progY lc PN PZ PB g T q b a).run s).cost = ((mvi (b + 4) 0).run s).cost +
      (((mvi (b + 7) 0).run (s.setReg (b + 4) 0)).cost + (((lc.clr Y).run s2).cost +
        ((codeYP lc Y q 0 0).run s3).cost)) := by rw [hP]; rfl
  have h2Z : 2 ^ (Zs + 1) = 2 * 2 ^ Zs := by rw [pow_succ]; ring
  have c1 := mvi_cost_le (Z := Zs) (s := s) (d := b + 4) (k := 0) (by omega) (by simp)
  have c2 := mvi_cost_le (Z := Zs) (s := s.setReg (b + 4) 0) (d := b + 7) (k := 0) (by omega) (by simp)
  have hout3 : s3.out = s.out := by rw [hs3, i4]; rfl
  have harr3 : ∀ A < a, s3.arr A = s.arr A := fun A hA => by
    rw [hs3, i3 A (Or.inl (by show A + 6 < a + 6; omega))]; rfl
  have hob : ycm.obY E q = YP.ob E [] q := rfl
  have hbg : ycm.bgY E Zs q = ypBg E Zs [] q := rfl
  refine ⟨?_, ?_⟩
  · simp only [val_pure]
    rw [ev, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2]
    have rk := o1.rel.rk
    have rt := o1.rel.rt
    have rnv := o1.rel.rnv
    simp only [CSY.next, CSY.cs] at rk rt rnv
    refine ⟨by rw [o3, hout3]; rfl, by exact_mod_cast rk, by exact_mod_cast rt, by exact_mod_cast rnv,
      o1.rel.rows, o1.rel.vm, fun j hj => ?_, fun A hA hA1 hA2 => ?_, fun x hx => ?_, o1.rel.rW, o1.rel.rz0,
      o1.rel.rz1⟩
    · rw [o4.1 j hj, hs3, i2 j (by show j < b + 8 + 5 * szYP q; omega), rs2 j (by omega) (by omega)]
    · rw [o4.2.2.2 A (by simp only [Y]; omega) hA1 hA2 (Or.inl (by simp only [Y]; omega)), harr3 A hA]
    · rw [o5 x hx, harr3 1 (by omega)]
  · simp only [cost_pure, zero_add]
    rw [ec, hst.1, hst.2.2.1, hsz, hob, hbg]
    have hP : cB Zs ≤ v + cB Zs := Nat.le_add_left _ _
    have o6' : ((codeYP lc Y q 0 0).run s3).cost ≤ Kx * szYP q * ypBg E Zs [] q * cB Zb +
        Kx * (szYP q * (YP.ob E [] q + 1) + (y0.gs F xs).length + (y0.ins xs).length * (W + 1)) *
          (v + cB Zs) := o6
    have m1 : Kx * szYP q * ypBg E Zs [] q * cB Zb ≤ (Kx + Ki + 16) * szYP q * ypBg E Zs [] q * cB Zb := by
      gcongr; omega
    have m2 : Kx * (szYP q * (YP.ob E [] q + 1) + (y0.gs F xs).length + (y0.ins xs).length * (W + 1)) *
        (v + cB Zs) ≤ (Kx + Ki + 16) * (szYP q * (YP.ob E [] q + 1) + (y0.gs F xs).length +
          (y0.ins xs).length * (W + 1)) * (v + cB Zs) := by
      gcongr; omega
    have i5' : ((lc.clr Y).run s2).cost ≤ Ki * cB Zs := i5
    have := le_succ_shareY (K := Kx + Ki + 16) (Ki := Ki) (A := szYP q * (YP.ob E [] q + 1))
      (G := (y0.gs F xs).length) (I := (y0.ins xs).length) (W := W) (P := v + cB Zs)
      (B := (Kx + Ki + 16) * szYP q * ypBg E Zs [] q * cB Zb) (c := cB Zs)
      (X := ((codeYP lc Y q 0 0).run s3).cost) hP (by omega) (by omega)
    omega

theorem YTSpecY.mono {Y : Lay} {F : Fx} {Zb Kx Kx' : ℕ} {CR : CRep} {x : YT} {L d : ℕ} {P : Prog}
    (hK : Kx ≤ Kx') (h : YTSpecY Y F Zb Kx CR x L d P) : YTSpecY Y F Zb Kx' CR x L d P := by
  intro hD ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  obtain ⟨r, g, o, f, w, k⟩ := h hD ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  refine ⟨r, g, o, f, w, le_trans k ?_⟩
  gcongr

def BlockAt (bc : Lay → YT → ℕ → ℕ → Prog) (CR : CRep) (Y : Lay) (F : Fx) (Zb Kx : ℕ) : Prop :=
  (∀ (a : AT) (g : G1) (L d : ℕ), YTSpecY Y F Zb Kx CR (.bc1 a g) L d (bc Y (.bc1 a g) L d)) ∧
    (∀ (a : AT) (g : GC) (L d : ℕ), YTSpecY Y F Zb Kx CR (.bcE a g) L d (bc Y (.bcE a g) L d)) ∧
    (∀ (a : AT) (g : GC) (h : NE) (L d : ℕ), YTSpecY Y F Zb Kx CR (.bcH a g h) L d (bc Y (.bcH a g h) L d)) ∧
    (∀ (a : AT) (k : NE) (L d : ℕ), YTSpecY Y F Zb Kx CR (.raw a k) L d (bc Y (.raw a k) L d))

def BlocksOK (bc : Lay → YT → ℕ → ℕ → Prog) (clr : Lay → Prog) (CR : Lay → Fx → CRep) (Kb Ki KN KZ KB : ℕ) :
    Prop :=
  ∀ (Y : Lay) (F : Fx) (Zb : ℕ), HV.HypV Y F Zb KN KZ KB → F.sh = 0 → CacheRoom Y →
    BlockAt bc (CR Y F) Y F Zb Kb ∧ ClrAt (clr Y) (CR Y F) Y F Ki

theorem leafOK_of_blocks {bc : Lay → YT → ℕ → ℕ → Prog} {clr : Lay → Prog} {CR : Lay → Fx → CRep}
    {Kb Ki KN KZ KB : ℕ} (h : BlocksOK bc clr CR Kb Ki KN KZ KB) :
    LeafOK ⟨wdY clr, bc, clr⟩ CR (KX KN KZ KB + Kb + Ki + 20) KN KZ KB ∧
      ClrOK ⟨wdY clr, bc, clr⟩ CR Ki KN KZ KB := by
  refine ⟨fun Y F Zb H hsh hroom => ?_, fun Y F Zb H hsh hroom => (h Y F Zb H hsh hroom).2⟩
  obtain ⟨⟨b1, b2, b3, b4⟩, hc⟩ := h Y F Zb H hsh hroom
  have hK : Kb ≤ KX KN KZ KB + Kb + Ki + 20 := by omega
  exact ⟨fun t L d => wd_leafY H hsh hroom hc (by omega) t L d,
    fun a g L d => YTSpecY.mono hK (b1 a g L d), fun a g L d => YTSpecY.mono hK (b2 a g L d),
    fun a g hh L d => YTSpecY.mono hK (b3 a g hh L d), fun a k L d => YTSpecY.mono hK (b4 a k L d)⟩

end LinearQuerySynthesis.IBC.D11G.GY.Hinted
