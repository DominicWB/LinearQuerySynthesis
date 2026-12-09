import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAdd
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLBindList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCount
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFold
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMaterialize
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLNot
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRed

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem code_spec {Y : GLay} {G : GPar} (H : GHyp Y G) :
    {τ : GlTy} → (p : Gl τ) → (n j d : ℕ) → GSpec Y G p n j d
  | _, .gate g, n,j,d => spec_gate H g n j d
  | _, .pw e, n,j,d => spec_pw H e n j d
  | _, .pl w, n,j,d => spec_pl H w n j d
  | _, .bw p q, n,j,d => spec_bw H p q n j d (code_spec H p _ _ _) (code_spec H q _ _ _)
  | _, .bl p q, n,j,d => spec_bl H p q n j d (code_spec H p _ _ _) (code_spec H q _ _ _)
  | _, .imp e p, n,j,d => spec_imp H e p n j d (code_spec H p _ _ _)
  | _, .cnt m c p, n,j,d => spec_cnt H m c p n j d (code_spec H p _ _ _)
  | _, .ite c p q, n,j,d => spec_ite H c p q n j d (code_spec H p _ _ _) (code_spec H q _ _ _)
  | _, .mapM m p, n,j,d => spec_mapM H m p n j d (code_spec H p _ _ _)
  | _, .mapB m x p, n,j,d => spec_mapB H m x p n j d (code_spec H p _ _ _)
  | _, .foldM m w p, n,j,d => spec_foldM H m w p n j d (code_spec H p _ _ _)
  | _, .red op w, n,j,d => spec_red H op w n j d
  | _, .addC x y c, n,j,d => spec_addC H x y c n j d
  | _, .notL w, n,j,d => spec_notL H w n j d

end LinearQuerySynthesis.IBC.D11G.GLM
