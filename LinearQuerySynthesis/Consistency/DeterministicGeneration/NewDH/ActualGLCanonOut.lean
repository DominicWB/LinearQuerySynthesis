import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.OuterLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined F1bW1i F1bW1l RegReloc GLM

def copyOut (Y : Lay) (d depth L : ℕ) : Prog :=
  let B := blockLayout Y depth L
  GLay.copyP (B.S 0 2) (B.S 0 3) (B.OA 0) (B.OL 0) (Y.AA+4) (Y.SL d)

theorem copy_out {Y : Lay} {G : GPar} {depth L d : ℕ} {s : St} {os : List ℕ}
    (H : GHyp (blockLayout Y depth L) G) (hd : d<Y.D)
    (o : GRes (blockLayout Y depth L) 0 .l os s) (rb : RB G.Z .l os) :
    let t:=((copyOut Y d depth L).run s).val
    BCY.LSt t (Y.AA+4) 0 os ∧ t.reg (Y.SL d)=os.length ∧
    (∀ r, r<Y.BB → r≠Y.SL d → t.reg r=s.reg r) ∧ t.reg (Y.BB+12)=s.reg (Y.BB+12) ∧
    (∀ A, A≠Y.AA+4 → t.arr A=s.arr A) ∧ t.out=s.out ∧
    ((copyOut Y d depth L).run s).cost≤24*cB G.Z*(os.length+1) := by
  let B:=blockLayout Y depth L
  have b : B.b=Y.BB+12 := rfl
  have a : B.a=Y.AA+1 := rfl
  have sld : Y.SL d<Y.BB := by simp only [Lay.SL,Lay.SB,Lay.BB]; omega
  have r := S_lt_BB (Y:=B) (d:=0) (i:=2) (by omega) (by decide)
  have t := S_lt_BB (Y:=B) (d:=0) (i:=3) (by omega) (by decide)
  have v := OL_lt_BB (Y:=B) (i:=0) (by omega)
  obtain ⟨w,n,f,c⟩:=copyP_spec (Y:=B) H (r:=B.S 0 2) (t:=B.S 0 3) (A:=B.OA 0) (Ar:=B.OL 0)
    (B:=Y.AA+4) (Br:=Y.SL d) r.le t.le v.le (by simp only [GLay.BB];omega)
    (by simp only [GLay.OA,GLay.AA];omega) (by simp only [GLay.AA];omega)
    (by simp only [GLay.OA];omega) (by simp only [GLay.S];omega) (by simp only [GLay.S,GLay.OL];omega)
    (by simp only [GLay.S];omega) (by simp only [GLay.S];omega) (by simp only [GLay.OL];omega)
    o.1 o.2 rb.1 rb.2
  exact ⟨w,n,fun j hj neq=>f.1 _ (by simp only [GLay.S];omega),f.1 _ (by simp only [GLay.S];omega),f.2.1,f.2.2,c⟩

end LinearQuerySynthesis.IBC.D11G.GY.Block
