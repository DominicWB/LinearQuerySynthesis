import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.AsmY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.WordY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ah.StmtYwH
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BAsm
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.B2VHHolds
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.StmtH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Code
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1bVHolds
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Hinted

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

theorem lift_entry {Y : Lay} {F : Fx} {Zb K : ℕ} {CR : CRep} {x : YT} {L d : ℕ} {P : Prog}
    (hb : 8 ≤ Y.b) (h : GY.YTSpecY Y F Zb K CR x L d P) : YTSpecY Y F Zb K CR x L d P := by
  intro hd ctx bctx y s hl hB hlt hbc hok hg hfit hr hc
  obtain ⟨⟨ectx, env, rk, rW, rz0, rz1, r4, rt, nv, rsh, row, vm, hs4, hs5⟩, cache⟩ := hr
  obtain ⟨⟨⟨e, en, k, w, z0, z1, r, t, n, sh, ro, v⟩, c⟩, good, tape, fr, win, cost⟩ :=
    h hd ctx bctx y s hl hB hlt hbc hok hg hfit
      ⟨⟨ectx, env, rk, rW, rz0, rz1, r4, rt, nv, rsh, row, vm⟩, cache⟩ hc
  exact ⟨⟨⟨e, en, k, w, z0, z1, r, t, n, sh, ro, v, (fr.1 4 (by omega)).trans hs4,
    (fr.1 5 (by omega)).trans hs5⟩, c⟩, good, tape, fr, win, cost⟩

/-- Four Boolean cases suffice at the fixed evaluator cost. Word entries, control flow, initialization,
and both stored widths are supplied by checked implementations. -/
theorem f1bVYwH_of_four
    (bc : Lay → YT → ℕ → ℕ → Prog) (K : ℕ)
    (leaves : ∀ (Y : Lay) (F : Fx) (Zb : ℕ), HypB Y F 12 12 → F.Z ≤ Zb → F.sh = 0 →
        CacheRoom Y → GY.BlockAt bc (BCYc.crY Y F) Y F Zb K) : F1bVYwH := by
  obtain ⟨PB, KB, hB⟩ := D12.b2VH_exists
  have hb : BlocksOK bc BCYc.clrY BCYc.crY K 2 12 12 KB := by
    intro Y F Zb H hz hroom
    have hyp : HypB Y F 12 12 := ⟨H.pn, H.pz, H.W1, H.fr, H.sh, H.tabOK, H.ga, H.g3, H.b8⟩
    obtain ⟨b1, bE, bH, raw⟩ := leaves Y F Zb hyp H.Zb hz hroom
    exact ⟨⟨fun a g l d => lift_entry H.b8 (b1 a g l d), fun a g l d => lift_entry H.b8 (bE a g l d),
      fun a g h l d => lift_entry H.b8 (bH a g h l d), fun a k l d => lift_entry H.b8 (raw a k l d)⟩,
      BCYc.clrY_at H.fr (by unfold CacheRoom at hroom; omega)⟩
  obtain ⟨hL, hC⟩ := leafOK_of_blocks hb
  exact f1bVYw_of f1aNE_D f1aZE_D hB (by omega) hL hC

end LinearQuerySynthesis.IBC.D11G.GY.Hinted
