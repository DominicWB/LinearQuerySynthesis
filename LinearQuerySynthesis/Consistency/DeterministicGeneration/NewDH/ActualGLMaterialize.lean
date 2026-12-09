import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAppend
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMat
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLPure

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem matP_spec {Y : GLay} {G : GPar} (H : GHyp Y G) (n j d A Lr Q : ℕ) :
    ∀ w, MatOk Y G n j d A Lr Q w
  | .var i => matP_var H n j d A Lr Q i
  | .rng m => matP_rng H n j d A Lr Q m
  | .rng' s m => matP_rng' H n j d A Lr Q s m
  | .rep m e => matP_rep H n j d A Lr Q m e
  | .app a b => matP_app H a b (matP_spec H n j d A Lr Q a) (matP_spec H n j d A Lr Q b)
  | .fmap m c e => matP_fmap H n j d A Lr Q m c e

theorem spec_pl {Y : GLay} {G : GPar} (H : GHyp Y G) (w : GlW) (n j d : ℕ) :
    GSpec Y G (.pl w) n j d := spec_pl_of_mat H w n j d (matP_spec H _ _ _ _ _ _ w)

end LinearQuerySynthesis.IBC.D11G.GLM
