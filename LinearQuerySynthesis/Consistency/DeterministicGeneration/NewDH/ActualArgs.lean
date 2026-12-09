import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATBridge
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATSpec
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATTool
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.ToolV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.F1bW1l.ATY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i Refined.YGen
variable {Y : Lay} {F : Fx}

theorem RelV.of_keep_block {KN KZ A rp L d : ℕ} (H : TwoW.HypB Y F KN KZ) {cs : CS} {s s' : St}
    (h : TwoW.RelV Y F cs s) (k : KeepA Y A rp L d s s') (hrp8 : Y.b + 8 ≤ rp) (hAa : Y.a ≤ A) :
    TwoW.RelV Y F cs s' := by
  have hCB : Y.CB = Y.b + 8 := rfl
  have hSB : Y.SB = Y.b + 8 + Y.D := rfl
  refine TwoW.RelV.of_frame h (Ch := fun j => j = rp ∨ ¬ (j < Y.CB + L ∨ (Y.SB ≤ j ∧ j < Y.SB + 4 * d)))
    (fun j hj hn => ?_) (fun A' hA' => k.2.1 A' (by omega)) (fun j hj => ?_) (by have := H.b8; omega)
    (by have := H.ga; have := H.g3; omega) H.ga
  · obtain ⟨h1, h2⟩ := not_ch hn
    exact k.1 j hj h1 h2
  · rcases hj with hj | hj
    · omega
    · omega

/--
 **The argument code in the two-width compiler**: from a state holding the compile state `cs` (`RelV`,
`Good`, `Fit`) with every argument variable compiled (`< t`), the code appends the argument wires to array `A`
from `p`, advances `rp`, keeps `RelV`, the context and the frame, within `KA · szAT a · (AT.ob a + 1) · cB Z`.
-/
theorem codeAT_rel_block {KN KZ : ℕ} (H : TwoW.HypB Y F KN KZ) {A rp : ℕ} (hA : ArrOK Y F A)
    (hAa : Y.a ≤ A) (a : AT) {L d : ℕ} (hD : L + d + szAT a ≤ Y.D) (hrp : RpOK Y rp d) (hrp8 : Y.b + 8 ≤ rp)
    {ctx bctx : List ℕ} {cs : CS} {s : St} {p : ℕ} (hctx : ctx.length = L) (hb : Bnd ctx bctx)
    (hlt : atLtV F.E F.Z ctx a) (hg : Good F cs) (hfit : Fit F cs) (hvars : ∀ pr ∈ a.eval F.E ctx, pr.1 < cs.t)
    (hrel : TwoW.RelV Y F cs s) (hc : CtxAt s Y.CB ctx) (hp : s.reg rp = (p : ℤ))
    (hpz : p + (a.eval F.E ctx).length < 2 ^ F.Z) :
    WrA A p (awOf F cs (a.eval F.E ctx)) s ((codeAT Y A rp a L d).run s).val ∧
      ((codeAT Y A rp a L d).run s).val.reg rp = ((p + (a.eval F.E ctx).length : ℕ) : ℤ) ∧
      KeepA Y A rp L d s ((codeAT Y A rp a L d).run s).val ∧
      TwoW.RelV Y F cs ((codeAT Y A rp a L d).run s).val ∧ CtxAt ((codeAT Y A rp a L d).run s).val Y.CB ctx ∧
      ((codeAT Y A rp a L d).run s).cost ≤ KA KN KZ * szAT a * (a.ob F.E bctx + 1) * cB F.Z := by
  have hl : (awOf F cs (a.eval F.E ctx)).length = (a.eval F.E ctx).length := List.length_map _
  obtain ⟨h1, h2, h3, h4⟩ := codeAT_spec (TwoW.HypA.of_hypB H) hA a L d hD hrp ctx bctx cs hctx hb hlt
    (CsOK.of_good hg hfit) (vars_of_good hg hvars) s p (AtIn.of_relV hrel) hc hp (by rw [hl]; exact hpz)
  rw [hl] at h2
  have hLD : L ≤ Y.D := by omega
  exact ⟨h1, h2, h3, RelV.of_keep_block H hrel h3 hrp8 hAa,
    CtxAt.keepA hc (by omega) hLD (by rw [hctx]; exact hrp.ne_ctx hLD) h3, h4⟩

theorem args_for_entry {KN KZ : ℕ} (H : TwoW.HypB Y F KN KZ) {A rp L d : ℕ} {ctx bctx : List ℕ}
    {y : D11G.GY.CSY} {s : St} {p : ℕ} (a : AT)
    (hA : ArrOK Y F A) (hAa : Y.a ≤ A) (room : D11G.GY.CacheRoom Y)
    (hD : L + d + szAT a ≤ Y.D) (hrp : RpOK Y rp d) (hrp8 : Y.b + 8 ≤ rp)
    (hctx : ctx.length = L) (hb : Bnd ctx bctx) (hlt : atLtV F.E F.Z ctx a)
    (hg : D11G.GY.GoodY F y) (hfit : D11G.GY.FitY F y) (hvars : ∀ pr ∈ a.eval F.E ctx, pr.1 < y.t)
    (hr : D11G.GY.RelY Y F (D11G.BCYc.crY Y F) y s) (hc : CtxAt s Y.CB ctx) (hp : s.reg rp = (p : ℤ))
    (hpz : p + (a.eval F.E ctx).length < 2 ^ F.Z) :
    let s' := ((codeAT Y A rp a L d).run s).val
    WrA A p (awOf F y.cs (a.eval F.E ctx)) s s' ∧
      s'.reg rp = ((p + (a.eval F.E ctx).length : ℕ) : ℤ) ∧ KeepA Y A rp L d s s' ∧
      D11G.GY.RelY Y F (D11G.BCYc.crY Y F) y s' ∧ CtxAt s' Y.CB ctx ∧
      ((codeAT Y A rp a L d).run s).cost ≤ KA KN KZ * szAT a * (a.ob F.E bctx + 1) * cB F.Z := by
  obtain ⟨data, pos, frame, rel, ctx', cost⟩ :=
    codeAT_rel_block H hA hAa a hD hrp hrp8 hctx hb hlt hg.good hfit hvars hr.rel hc hp hpz
  refine ⟨data, pos, frame, ⟨rel, ?_⟩, ctx', cost⟩
  have eq : D11G.GY.cArr Y ((codeAT Y A rp a L d).run s).val = D11G.GY.cArr Y s := by
    funext i j
    unfold D11G.GY.cArr
    have hi : i.val < 6 := i.isLt
    unfold D11G.GY.CacheRoom at room
    rw [frame.2.1 _ (by omega)]
  rw [eq]
  exact hr.cache

end LinearQuerySynthesis.IBC.F1bW1l.ATY
