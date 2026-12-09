import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.BldNF
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddLoop
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddPrep
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddZip
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLPure
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

set_option maxHeartbeats 1800000 in
theorem spec_addC {Y : GLay} {G : GPar} (H : GHyp Y G) (x y : GlW) (c : GlE) (n j d : ℕ) :
    GSpec Y G (.addC x y c) n j d := by
  intro nd jd dd ctx ns ls k gs s hc hn hj ok vb hk iv
  simp only [Gl.sz] at nd jd dd
  let xs := x.eval G.E ctx ns ls
  let ys := y.eval G.E ctx ns ls
  let carry := c.eval G.E ns ls
  let m := min xs.length ys.length
  let K := k+gs.length
  let prep := addPrep Y n j d x y c
  let s₁ := (prep.run s).val
  have z₁ := ok.2.2.2.1
  have z₂ := ok.2.2.2.2
  obtain ⟨i₁,stx,sty,m₁,e₁,ze,fr₁,c₁⟩ := add_prep H (d:=d) iv hc hn hj (by omega) (by omega) (by omega)
    x y c ok.1 ok.2.1 ok.2.2.1 (by omega) (by omega) vb z₁ z₂
  obtain ⟨xr,yr⟩ := add_zip stx sty (value_bounded H iv.env (by simp only [GLay.BB]; omega) vb x ok.1)
    (value_bounded H iv.env (by simp only [GLay.BB]; omega) vb y ok.2.1)
  have run := YC.run_foldlM_addStep xs ys [] carry K
  simp only [List.nil_append] at run
  have room : K+((xs.zip ys).foldlM YC.addStep ([],carry) |>.run K).1.length<2^G.Z := by
    rw [run]; exact hk
  have len : (xs.zip ys).length=m := List.length_zip
  have hlen : s₁.reg (Y.S d 11)=(xs.zip ys).length := by rw [len]; exact m₁
  have zm : (xs.zip ys).length<2^G.Z := by rw [len]; exact (Nat.min_le_left ..).trans_lt z₁
  obtain ⟨i₂,o,z,fr₂,c₂⟩ := add_loop H i₁ hc hn hj (by omega) (by omega) (by omega) xr yr hlen e₁ ze zm room
  change GInv Y G ctx ns ls k (gs++(((xs.zip ys).foldlM YC.addStep ([],carry)).run K).1) _ at i₂
  change GRes Y d .l (((xs.zip ys).foldlM YC.addStep ([],carry)).run K).2.1 _ at o
  change RB G.Z .l (((xs.zip ys).foldlM YC.addStep ([],carry)).run K).2.1 at z
  rw [run] at i₂ o z
  dsimp only [code]; rw [addCP_groups]
  refine ⟨i₂,o,z,fr₁.trans fr₂,?_⟩
  change (prep.run s).cost+((Y.addP d).run s₁).cost≤wmcL G ns x+wmcL G ns y+wmcP G ctx ns ls x m+
    wmcP G ctx ns ls y m+emc G c+160*cB G.Z*(m+1)
  change (prep.run s).cost≤28*cB G.Z+wmcL G ns x+wmcL G ns y+wmcP G ctx ns ls x m+wmcP G ctx ns ls y m+emc G c at c₁
  change ((Y.addP d).run s₁).cost≤10*cB G.Z+(xs.zip ys).length*(125*cB G.Z) at c₂
  rw [len] at c₂
  have bound := Nat.mul_le_mul_left m (show 125*cB G.Z ≤ 160*cB G.Z by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (160*cB G.Z) m]
  omega

end LinearQuerySynthesis.IBC.D11G.GLM
