import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.GLFits
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLComplete
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.OuterLayout
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Relocate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.RunBlock
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Windows
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.RegReloc
open Exec Gen SLC Refined Refined.YGen D11G.GLM F1bW1i F1bW1l F1bW1l.TwoW

/-- Concrete list gadget on the generator's physical input frame.
    All code, address widths and the decoder are fixed independently of the input values. -/
theorem run_physical {Y : Lay} {F : Fx} {K₁ K₂ L size bump : ℕ}
    (H : HypB Y F K₁ K₂) (p : Gl .l) (ctx : List ℕ) (k : ℕ) (s : St)
    (hL : L ≤ Y.D) (depth : p.sz ≤ 161*size) (hs : size < 2^F.Z) (bits : 12 ≤ bump)
    (len : ctx.length = L) (env : EnvAt s Y.g Y.T F.E) (context : CtxAt s Y.CB ctx)
    (count : s.reg (Y.BB+12) = k)
    (ok : glOk (gparF F.E (F.Z+bump)) ctx [] [] p k)
    (bound : k+((Gl.den F.E ctx [] [] p).run k).1.length < 2^(F.Z+bump)) :
    let A := blockLayout Y p.sz L
    let val := (Gl.den F.E ctx [] [] p).run k
    let res := (prog (swapWindows Y.CB (A.tb 0) L) (code A p 0 0 0)).run s
    GStore res.val (Y.AA+1) k val.1 ∧
      res.val.reg (Y.BB+12) = (k+val.1.length : ℕ) ∧
      res.val.reg (A.OL 0) = (val.2.length : ℤ) ∧ LStore res.val (A.OA 0) 0 val.2 ∧
      RB (F.Z+bump) .l val.2 ∧ (∀ r < Y.BB+12, res.val.reg r = s.reg r) ∧
      (∀ i < Y.AA+1, res.val.arr i = s.arr i) ∧ res.val.out = s.out ∧
      res.cost ≤ glmc (gparF F.E (F.Z+bump)) ctx [] [] p k := by
  have gh := block_hyp H hL depth hs bits
  have sep := block_context p.sz hL
  exact run_block (code_spec gh p 0 0 0) sep le_rfl
    (code_fit _ _ _ _ _ _ _ sep p 0 0 0) ctx k s len env context count ok bound

end LinearQuerySynthesis.IBC.RegReloc
