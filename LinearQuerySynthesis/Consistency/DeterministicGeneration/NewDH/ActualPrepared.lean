import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Core
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualCore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualFinish
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

/-- The register and array data to be prepared by each of the four block constructors. -/
structure Prepared (Y : Lay) (F : Fx) (y : CSY) (s : St)
    (args : List (ℕ × ℕ)) (gs : List Gt) (os : List ℕ) : Prop where
  k : s.reg Y.BB = y.k
  w : s.reg (Y.BB+1) = F.W
  z0 : s.reg (Y.BB+2) = F.z0
  m : s.reg (Y.BB+5) = y.nv
  na : s.reg (Y.BB+9) = args.length
  ng : s.reg (Y.BB+10) = gs.length
  no : s.reg (Y.BB+11) = os.length
  argData : BCY.LSt s Y.AA 0 (ATY.awOf F y.cs args)
  gates : BCY.GSt s (Y.AA+1) args.length gs
  outputs : BCY.LSt s (Y.AA+4) 0 os

def emit (Y : Lay) (d : ℕ) : Prog :=
  .seq (BCYc.coreP Y.BB Y.AA (Y.a-6)) (commit Y Y.BB (Y.SL d))

theorem emit_prepared {Y : Lay} {F : Fx} {K₁ K₂ L d : ℕ} {y : CSY} {s : St} {args : List (ℕ × ℕ)}
    {gs : List Gt} {os : List ℕ} (H : HypB Y F K₁ K₂) (room : CacheRoom Y) (hLd : L ≤ Y.D) (hd : d < Y.D)
    (hy : GoodY F y) (hfit : FitY F (y.next F [.bc args gs os])) (hr : RelY Y F (BCYc.crY Y F) y s)
    (hok : YC.YLetsOK [.bc args gs os] y.t) (hosW : os.length ≤ F.W) (hng : args.length + gs.length < 2^F.Z)
    (ready : Prepared Y F y s args gs os) :
    let s' := ((emit Y d).run s).val
    let out := y.next F [.bc args gs os]
    RelY Y F (BCYc.crY Y F) out s' ∧ GoodY F out ∧ s'.out = s.out ++ tp F (y.gs F [.bc args gs os]) ∧
      FrY Y L d s s' ∧ Win F.W y.nv out.nv s s' ∧
      ((emit Y d).run s).cost ≤ 208 * (args.length + gs.length + F.W + 1) * W11aeT.U (F.Z+2) F.v + 40*cB F.Z := by
  have frame := H.fr
  have hB : Y.BB = Y.b+8+5*Y.D := rfl
  have hA : Y.AA = Y.a+Y.D := rfl
  have hp : 2^(F.Z+1) = 2^F.Z * 2 := pow_succ _ _
  have hb8 := H.b8
  have hg3 := H.g3
  have hroom : Y.g+2+2*Y.T+6 ≤ Y.a := room
  obtain ⟨mk, mn, mt⟩ := y.next_mono F [YC.YE.bc args gs os]
  obtain ⟨s₂, ⟨eq₂, time₂⟩, tape, k, word, len, good, cache, win, arr, reg⟩ :=
    core_for_entry (Y := Y) (a := Y.AA) (b := Y.BB) (by omega) room hg3 (by omega) (by omega) (by omega)
      hy (FitY.mono hfit mk mn mt) hr hok hosW hng ready.k ready.w ready.z0 ready.m ready.na ready.ng
      ready.no ready.argData ready.gates ready.outputs
  have rel₂ := rel_after_write (cs := y.cs) (s' := s₂) (b := Y.BB) (c := Y.a-6) (a := Y.AA)
    le_rfl (by omega) (by omega) hg3 hb8 hr.rel win arr reg
  let t := result F y args gs os
  have f : y.k+t.1.length+(y.nv+1+2)*(F.W+1) < 2^F.Z ∧ y.t+1 < 2^F.Z := by
    rw [next_block] at hfit
    exact hfit
  have hn : y.nv+1+2 ≤ (y.nv+1+2)*(F.W+1) := Nat.le_mul_of_pos_right _ (by omega)
  have cb : Y.CB = Y.b+8 := rfl
  have sb : Y.SB = Y.b+8+Y.D := rfl
  have sl : Y.SL d = Y.SB+4*d+1 := rfl
  obtain ⟨r₃, rreg, rarr, out₃, time₃⟩ := commit_spec H (r := Y.BB) (tmp := Y.SL d) (k := y.k+t.1.length)
    rel₂ k (by omega) (by omega) (by omega) (by omega) f.2 (by change y.nv+1 < _; omega) len word
  let s₃ := ((commit Y Y.BB (Y.SL d)).run s₂).val
  have e : ((emit Y d).run s).val = s₃ := by simp only [emit, run_seq_val, eq₂]; rfl
  have er : ∀ i < Y.BB, s₂.reg i = s.reg i := fun i hi => reg i (by omega) (Or.inl (by omega))
  have car : cArr Y s₃ = cArr Y s₂ := by
    funext i j; unfold cArr; rw [rarr _ (by omega)]
  dsimp only
  rw [e]
  refine ⟨?_, good, ?_, ?_, ?_, ?_⟩
  · rw [next_block]; exact ⟨r₃, car ▸ cache⟩
  · rw [out₃, tape]
    simp [CSY.gs, CSY.gc, CSY.lc, YC.yletsComp, YC.YE.comp, ycompC, result, argsOf]
  · refine ⟨fun j hj => (rreg j (by omega) (by omega) (by omega) (by omega) (by omega)).trans (er j (by omega)),
      fun j hj => ?_, fun j hj => ?_, fun A ha hn hm hb => ?_⟩
    · exact (rreg _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (er _ (by omega))
    · exact (rreg _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (er _ (by omega))
    · exact (rarr A hm).trans (arr A hn (by omega) (Or.inl (by omega)))
  · intro i hi
    have hnew : (y.next F [.bc args gs os]).nv = y.nv+1 := by rw [next_block]
    rw [hnew, Nat.add_mul, one_mul] at hi
    change s₃.arr 1 i = s.arr 1 i
    rw [rarr 1 (by decide)]
    exact win i hi
  · rw [emit, run_seq_cost, eq₂]
    omega

end LinearQuerySynthesis.IBC.D11G.GY.Block
