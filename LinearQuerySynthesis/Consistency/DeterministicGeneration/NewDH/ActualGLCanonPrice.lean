import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YGatesE
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.GLEqB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonWords
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCostOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic F1bW1i

private theorem terminal_cost {E : Env} {Z : ℕ} (ctx ns : List ℕ) (ls : List (List ℕ)) (g : GlE)
    (hg : emc (gparF E Z) g≤50*cB Z) :
    wmcF (gparF E Z) ctx ns ls (.rep (.lit 1) g)≤300*cB Z := by
  simp only [wmcF,wmcL,wmcP,GlW.eval,List.length_replicate,NE.eval,min_self]
  change 25*szNE (.lit 1)*cB Z+8*cB Z+
    (25*szNE (.lit 1)*cB Z+emc (gparF E Z) g+32*cB Z*(1+1))+8*cB Z≤300*cB Z
  norm_num [szNE];omega

private theorem extra_budget {S O x y u : ℕ} (spos : 0<S) (xS : x≤S) (yO : y≤O) :
    329728*S*(O+1)*u+(25*x*u+4*u+300*u)+24*u*(y+1)≤400000*S*(O+1)*u := by
  let A:=S*(O+1)
  have s : S≤A := Nat.le_mul_of_pos_right _ (by omega)
  have o : O+1≤A := Nat.le_mul_of_pos_left _ spos
  calc
    _=(329728*A+25*x+304+24*(y+1))*u := by dsimp only [A];ring
    _≤(400000*A)*u := Nat.mul_le_mul_right _ (by omega)
    _=_ := by dsimp only [A];ring

theorem one_cost {E : Env} {Z : ℕ} {ctx b : List ℕ} (a : AT) (g : G1) (k : ℕ) (tab : E.TabOK) (bd : Bnd ctx b) :
    glmc (gparF E Z) ctx [] [] (oneWord g) k≤400000*szYT (.bc1 a g)*(YT.ob E b (.bc1 a g)+1)*cB Z := by
  have core:=YT.glmc_le_bc1 (G:=gparF E Z) (fun _=>le_rfl) (fun _=>le_rfl) tab bd a g k
  change _≤329728*szYT (.bc1 a g)*(YT.ob E b (.bc1 a g)+1)*cB Z at core
  have charge:=terminal_cost (E:=E) (Z:=Z) ctx [((Gl.den E ctx [] [] (G1.gl g)).run k).2] [] (.num (.lv 0))
    (by change 25*szNE (.lv 0)*cB Z+4*cB Z≤_;norm_num [szNE];omega)
  have bound:=extra_budget (S:=szYT (.bc1 a g)) (O:=YT.ob E b (.bc1 a g)) (x:=0) (y:=0) (u:=cB Z)
    (by simp [szYT]) (by omega) (by omega)
  change glmc (gparF E Z) ctx [] [] (G1.gl g) k+wmcF (gparF E Z) ctx [((Gl.den E ctx [] [] (G1.gl g)).run k).2] [] _+4*cB Z≤_
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.mul_one] at bound
  exact (Nat.add_le_add_right (Nat.add_le_add core charge) _).trans (le_trans (by omega) bound)

theorem pick_cost {E : Env} {Z : ℕ} {ctx b : List ℕ} (a : AT) (g : GC) (h : NE) (k : ℕ) (tab : E.TabOK) (bd : Bnd ctx b) :
    glmc (gparF E Z) ctx [] [] (pickWord g h) k≤400000*szYT (.bcH a g h)*(YT.ob E b (.bcH a g h)+1)*cB Z := by
  have core:=YT.glmc_le_bcH (G:=gparF E Z) (fun _=>le_rfl) (fun _=>le_rfl) tab bd a g h k
  let os := ((Gl.den E ctx [] [] (GC.gl g)).run k).2
  have charge:=terminal_cost (E:=E) (Z:=Z) ctx [h.eval E ctx] [os] (.get 0 (.lv 0))
    (by change 25*szNE (.lv 0)*cB Z+16*cB Z≤_;norm_num [szNE];omega)
  have og := YGen.GC.gates_le tab bd g k
  have oo : os.length≤YT.ob E b (.bcH a g h) := by dsimp only [os]; rw [YGen.GC.den_gl]; simp only [YT.ob];omega
  have bound:=extra_budget (S:=szYT (.bcH a g h)) (O:=YT.ob E b (.bcH a g h)) (x:=szNE h) (y:=os.length) (u:=cB Z)
    (by simp [szYT]) (by simp [szYT];omega) oo
  change glmc (gparF E Z) ctx [] [] (GC.gl g) k+(25*szNE h*cB Z+4*cB Z+wmcF (gparF E Z) ctx [h.eval E ctx] [os] _)+
    24*cB Z*(os.length+1)≤_
  exact (Nat.add_le_add_right (Nat.add_le_add core (Nat.add_le_add_left charge _)) _).trans bound

end LinearQuerySynthesis.IBC.D11G.GLM
