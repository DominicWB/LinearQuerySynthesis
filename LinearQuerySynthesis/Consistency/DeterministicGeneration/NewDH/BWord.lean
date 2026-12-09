import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.W11yCopy.Bridge
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.W11yCopy.Cost
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.W11yCopy.Word
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.Assemble
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.W11y.Hinted

open Exec Gen SLC Refined Refined.XC Refined.YC Refined.YGen F1bW1i F1bW1l F1bW1l.TwoW D12

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

theorem wd_specYC (H : HV.HypV Y F Zb KN KZ KB) (hsh : F.sh = 0) (x : RT.XT) (L d : ℕ)
    (hD : L + d + szXT x ≤ Y.D) (ctx bctx : List ℕ) (cs : CS) (c : Cache) (s : St) (hL : ctx.length = L)
    (hB : Bnd ctx bctx) (hLt : ytLtV F.E F.Z Zb ctx (.wd x)) (hok : YLetsOK [(YT.wd x).eval F.E ctx] cs.t)
    (hG : F1bW1l.Good F cs) (hfit : F1bW1l.Fit F (ynext F cs c [(YT.wd x).eval F.E ctx]).1) (hR : HV.RelV Y F Zb cs s)
    (hC : CtxAt s Y.CB ctx) :
    HV.RelV Y F Zb (ynext F cs c [(YT.wd x).eval F.E ctx]).1 ((codeXT Y x L d).run s).val ∧
      F1bW1l.Good F (ynext F cs c [(YT.wd x).eval F.E ctx]).1 ∧
      ((codeXT Y x L d).run s).val.out = s.out ++ tp F (ycc F cs c [(YT.wd x).eval F.E ctx]).1.1 ∧
      F1bW1l.Fr Y L d s ((codeXT Y x L d).run s).val ∧
      F1bW1l.Win F.W cs.nv (ynext F cs c [(YT.wd x).eval F.E ctx]).1.nv s ((codeXT Y x L d).run s).val ∧
      ((codeXT Y x L d).run s).cost ≤ (ytEvalC F.E ctx (.wd x)).cost +
        (yletsCompC [(YT.wd x).eval F.E ctx] cs.vm cs.t cs.nv).cost +
        KX KN KZ KB * szYT (.wd x) * ytBg F.E F.Z ctx (.wd x) * cB Zb +
        KX KN KZ KB * (szYT (.wd x) * ((YT.wd x).ob F.E bctx + 1) +
          (ycc F cs c [(YT.wd x).eval F.E ctx]).1.1.length +
          (ycc F cs c [(YT.wd x).eval F.E ctx]).2.1.length * (F.W + 1)) * (F.v + cB F.Z) := by
  obtain ⟨g1, g2, g3⟩ := wd_step hsh cs c x ctx
  have hx : xent F x ctx = x.eval F.E ctx := xent_sh0 hsh x ctx
  have hok' : XLetsOK [xent F x ctx] cs.t := by
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    have := hok 0 (by simp)
    rw [hx]
    exact this
  rw [g3] at hfit
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := HV.xt_specV H x L d hD ctx bctx cs s hL hB hLt hok' hG hfit hR hC
  rw [g1, g2, g3]
  refine ⟨o1, o2, o3, o4, o5, ?_⟩
  have c1 : (ytEvalC F.E ctx (.wd x)).cost = (x.evalC F.E F.sh ctx).cost := by
    simp only [ytEvalC, cost_bind, cost_pure, add_zero, hsh]
  have c2 : (yletsCompC [(YT.wd x).eval F.E ctx] cs.vm cs.t cs.nv).cost = (HV.lcC cs [xent F x ctx]).cost := by
    rw [hx, ytEval_wd, show [YE.x (x.eval F.E ctx)] = [x.eval F.E ctx].map YE.x from rfl, yletsCompC_map_x]
    rfl
  rw [c1, c2]
  have s1 : szXT x ≤ szYT (.wd x) := by simp only [szYT]; omega
  have b1 : KX KN KZ KB * szXT x * xtBg F.E F.Z ctx x * cB Zb ≤
      KX KN KZ KB * szYT (.wd x) * ytBg F.E F.Z ctx (.wd x) * cB Zb := by
    simp only [ytBg]
    gcongr
  have b2 : KX KN KZ KB * (szXT x * (x.ob F.E bctx + 1) + (cs.cc F [xent F x ctx]).val.1.1.length +
        (cs.cc F [xent F x ctx]).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z) ≤
      KX KN KZ KB * (szYT (.wd x) * ((YT.wd x).ob F.E bctx + 1) + (cs.cc F [xent F x ctx]).val.1.1.length +
        (cs.cc F [xent F x ctx]).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z) := by
    simp only [YT.ob]
    gcongr
  omega

theorem wd_specY (H : HV.HypV Y F Zb KN KZ KB) (hsh : F.sh = 0) (x : RT.XT) (L d : ℕ)
    (hD : L + d + szXT x ≤ Y.D) (ctx bctx : List ℕ) (cs : CS) (c : Cache) (s : St) (hL : ctx.length = L)
    (hB : Bnd ctx bctx) (hLt : ytLtV F.E F.Z Zb ctx (.wd x)) (hok : YLetsOK [(YT.wd x).eval F.E ctx] cs.t)
    (hG : F1bW1l.Good F cs) (hfit : F1bW1l.Fit F (ynext F cs c [(YT.wd x).eval F.E ctx]).1) (hR : HV.RelV Y F Zb cs s)
    (hC : CtxAt s Y.CB ctx) :
    HV.RelV Y F Zb (ynext F cs c [(YT.wd x).eval F.E ctx]).1 ((codeXT Y x L d).run s).val ∧
      F1bW1l.Good F (ynext F cs c [(YT.wd x).eval F.E ctx]).1 ∧
      ((codeXT Y x L d).run s).val.out = s.out ++ tp F (ycc F cs c [(YT.wd x).eval F.E ctx]).1.1 ∧
      F1bW1l.Fr Y L d s ((codeXT Y x L d).run s).val ∧
      F1bW1l.Win F.W cs.nv (ynext F cs c [(YT.wd x).eval F.E ctx]).1.nv s ((codeXT Y x L d).run s).val ∧
      ((codeXT Y x L d).run s).cost ≤
        (KX KN KZ KB + 2) * (szYT (.wd x) * ((YT.wd x).ob F.E bctx + 1) +
          (ycc F cs c [(YT.wd x).eval F.E ctx]).1.1.length +
          (ycc F cs c [(YT.wd x).eval F.E ctx]).2.1.length * (F.W + 1)) * (F.v + cB F.Z) +
        (KX KN KZ KB + 2) * szYT (.wd x) * ytBg F.E F.Z ctx (.wd x) * cB Zb := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ :=
    wd_specYC H hsh x L d hD ctx bctx cs c s hL hB hLt hok hG hfit hR hC
  refine ⟨o1, o2, o3, o4, o5, ?_⟩
  have hev := yt_cost F.E H.tabOK (.wd x) ctx bctx (szYT (.wd x)) hB hLt le_rfl
  -- the let-compile bound from the room of the state after the entry
  have hI : (ycc F cs c [(YT.wd x).eval F.E ctx]).2.1.length = ylSize [(YT.wd x).eval F.E ctx] := by
    simp only [ycc]; exact yletsComp_length _ _ _ _
  have hf1 := hfit.1
  have hf2 := hfit.2
  simp only [ynext, List.length_singleton] at hf1 hf2
  have hn : cs.nv + ylSize [(YT.wd x).eval F.E ctx] < 2 ^ F.Z := by
    rw [← hI]
    have : cs.nv + (ycc F cs c [(YT.wd x).eval F.E ctx]).2.1.length + 2 ≤
        (cs.nv + (ycc F cs c [(YT.wd x).eval F.E ctx]).2.1.length + 2) * (F.W + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hlc := yletsCompC_cost_le (Z := F.Z) [(YT.wd x).eval F.E ctx] cs.vm cs.t cs.nv hn (by simpa using hf2)
  rw [← hI, List.length_singleton] at hlc
  have := wd_arith (K := KX KN KZ KB) (G := (ycc F cs c [(YT.wd x).eval F.E ctx]).1.1.length) (W := F.W)
    (v := F.v) (szYT_pos (.wd x)) hev hlc
  omega

end LinearQuerySynthesis.IBC.D11G.W11y.Hinted
