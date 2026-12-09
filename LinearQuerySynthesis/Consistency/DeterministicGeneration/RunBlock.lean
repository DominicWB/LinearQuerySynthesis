import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Relocate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Windows
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.RegReloc
open Exec Gen SLC Refined Refined.YGen D11G.GLM

/-- Run a list-producing block directly on its caller's context and gate store. -/
theorem run_block {Y : GLay} {G : GPar} {p : Gl .l} (spec : GSpec Y G p 0 0 0)
    {lo : ℕ} (sep : lo+Y.L0 ≤ Y.b) (hD : p.sz ≤ Y.D)
    (foot : fits (swapWindows lo (Y.tb 0) Y.L0) (code Y p 0 0 0))
    (ctx : List ℕ) (k : ℕ) (s : St) (len : ctx.length = Y.L0)
    (env : EnvAt s Y.g Y.T G.E) (context : CtxAt s lo ctx) (rk : s.reg Y.RK = k)
    (ok : glOk G ctx [] [] p k)
    (bound : k+((Gl.den G.E ctx [] [] p).run k).1.length < 2^G.Z) :
    let val := (Gl.den G.E ctx [] [] p).run k
    let res := (prog (swapWindows lo (Y.tb 0) Y.L0) (code Y p 0 0 0)).run s
    GStore res.val Y.GA k val.1 ∧
      res.val.reg Y.RK = (k+val.1.length : ℕ) ∧
      res.val.reg (Y.OL 0) = (val.2.length : ℤ) ∧ LStore res.val (Y.OA 0) 0 val.2 ∧
      RB G.Z .l val.2 ∧
      (∀ r < Y.b, res.val.reg r = s.reg r) ∧
      (∀ A < Y.a, res.val.arr A = s.arr A) ∧ res.val.out = s.out ∧
      res.cost ≤ glmc G ctx [] [] p k := by
  let f := swapWindows lo (Y.tb 0) Y.L0
  have high : Y.tb 0 = Y.b+5+4*Y.D := by simp [GLay.tb]
  have sd : lo + Y.L0 ≤ Y.tb 0 := by omega
  have sid {r : ℕ} (h₁ : Y.b ≤ r) (h₂ : r < Y.tb 0) : f r = r := by
    simp [f,swapWindows,show ¬(lo ≤ r ∧ r < lo+Y.L0) by omega,show ¬(Y.tb 0 ≤ r ∧ r < Y.tb 0+Y.L0) by omega]
  have sr : f Y.RK = Y.RK := sid le_rfl (by unfold GLay.RK; omega)
  have so : f (Y.OL 0) = Y.OL 0 := sid (by unfold GLay.OL; omega) (by unfold GLay.OL; omega)
  have context' : CtxAt (view f s) (Y.tb 0) ctx := by
    intro i hi
    change s.reg (swapWindows lo (Y.tb 0) Y.L0 (Y.tb 0+i)) = _
    rw [swap_hi _ _ _ _ sd (by omega)]
    exact context i hi
  have iv : GInv Y G ctx [] [] k [] (view f s) := by
    refine ⟨env,context',?_,?_,?_,?_⟩
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · change s.reg (f Y.RK) = _
      simpa only [sr,List.length_nil,Nat.add_zero] using rk
  have data := spec (by simpa) (by simpa) (by simpa) ctx [] [] k [] (view f s) len rfl rfl
    (by simpa using ok) (by simp [VB]) (by simpa using bound) iv
  simp only [List.length_nil,Nat.add_zero,List.nil_append] at data
  obtain ⟨iv',v,rb,frame,cost⟩ := data
  have eqv := run f (swap_involutive _ _ _ sd).injective _ foot s
  rw [←eqv.1] at iv' v frame
  obtain ⟨outlen,store⟩ := v
  dsimp only
  refine ⟨iv'.store,?_,?_,store,rb,?_,fun A h => frame.2.1 A (Or.inl h),frame.2.2,eqv.2.trans cost⟩
  · have q := iv'.rk
    change ((prog f _).run s).val.reg (f Y.RK) = _ at q
    simpa only [sr] using q
  · change ((prog f _).run s).val.reg (f (Y.OL 0)) = _ at outlen
    simpa only [so] using outlen
  · intro r hr
    have kept : KeptR Y 0 0 0 (f r) := by
      by_cases h : lo ≤ r ∧ r < lo+Y.L0
      · have he : f r = Y.tb 0 + (r-lo) := by
          unfold f swapWindows
          split <;> rfl
        rw [he]
        right; right; right; right; right; left
        unfold GLay.tb; omega
      · apply Or.inl
        simp [f,swapWindows,h,show ¬(Y.tb 0 ≤ r ∧ r < Y.tb 0+Y.L0) by omega,hr]
    exact (reg_at sd _ r).symm.trans ((frame.1 (f r) kept).trans (reg_at sd s r))
end LinearQuerySynthesis.IBC.RegReloc
