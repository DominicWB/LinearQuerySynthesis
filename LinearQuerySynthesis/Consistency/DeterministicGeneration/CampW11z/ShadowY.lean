import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD4
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB

set_option autoImplicit false

/-!
# The word-stage shadow of a `TStageY`

The blocks of the composition (`BlocksHoldV`: setup B1V, first stage B2V, tables B3V) are stated for four
word stages `W1k.TStage` with data meeting `SOKV`. They read a later stage only through its numbers `W`, `n_in`,
`uo`, its source map and its environments (`Base`, the table `tabW … src`). For the Boolean-block third stage
`S: TStageY` (template `q`, environment `E`) the **shadow** `shadowS S q E` is the word stage with `S`'s numbers
and source map whose program is the template `lowY q` (every entry of `q` replaced by the constant word entry
`x0 =.e (.cst 0)`, same layout): same length, every entry reads no variable, the same environment. It meets
`SOKV` from `D11G.TStageInVY4`'s fields (`shadow_sokv`), and its size is at most twice the stage's
(`shadow_sz_le`). The shadow's circuit is never emitted: the third stage's own block (`StageYW.lean`) runs it.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11z

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 D11G

/-- The constant word entry. -/
def x0 : XE := .e (.cst 0)

/-- Its template. -/
def lowT : RT.XT := .e (.cst (.ofN (.lit 0)))

theorem lowT_eval (E : Env) (ctx : List ℕ) : lowT.eval E ctx = x0 := rfl

/-- **The lowered template**: every entry template of `q` replaced by `lowT`, the layout kept. -/
def lowY : YGen.YP → RT.XP
  | .nil => .nil
  | .one _ => .one lowT
  | .app p q => .app (lowY p) (lowY q)
  | .ofFn m _ => .ofFn m lowT
  | .loop m q => .loop m (lowY q)
  | .letN a q => .letN a (lowY q)

theorem lowY_eval (E : Env) : ∀ (q : YGen.YP) (ctx : List ℕ),
    (lowY q).eval E ctx = (q.eval E ctx).map fun _ => x0
  | .nil, _ => rfl
  | .one t, ctx => by simp only [lowY, YGen.YP.eval, RT.XP.eval, lowT_eval, List.map_cons, List.map_nil]
  | .app p q, ctx => by
    simp only [lowY, YGen.YP.eval, RT.XP.eval, lowY_eval E p, lowY_eval E q, List.map_append]
  | .ofFn m t, ctx => by simp only [lowY, YGen.YP.eval, RT.XP.eval, lowT_eval, List.map_map, Function.comp_def]
  | .loop m q, ctx => by
    simp only [lowY, YGen.YP.eval, RT.XP.eval, List.map_flatten, List.map_map, Function.comp_def, lowY_eval E q]
  | .letN a q, ctx => by simp only [lowY, YGen.YP.eval, RT.XP.eval, lowY_eval E q]

theorem lowY_length (E : Env) (q : YGen.YP) (ctx : List ℕ) :
    ((lowY q).eval E ctx).length = (q.eval E ctx).length := by
  rw [lowY_eval, List.length_map]

theorem lowY_mem (E : Env) (q : YGen.YP) (ctx : List ℕ) : ∀ x ∈ (lowY q).eval E ctx, x = x0 := by
  intro x hx
  rw [lowY_eval, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

/-- A list of constant entries reads no variable. -/
theorem xLetsOK_x0 {xs : List XE} (h : ∀ x ∈ xs, x = x0) (t : ℕ) : XLetsOK xs t := by
  intro j hj
  rw [h _ (List.getElem_mem hj)]
  trivial

/-- A list of constant entries compiles to one instruction each. -/
theorem xletsComp_x0 : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ), (∀ x ∈ xs, x = x0) →
    (xletsComp xs env t n).1.length = xs.length
  | [], _, _, _, _ => rfl
  | x :: xs, env, t, n, h => by
    have hx : x = x0 := h x (List.mem_cons_self ..)
    have ih := xletsComp_x0 xs (Function.update env t (x.comp env n).2) (t + 1) (n + (x.comp env n).1.length)
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [xletsComp, List.length_append, List.length_cons]
    rw [ih, XE.comp_length, hx]
    simp [x0, XE.size, WExp.size]
    omega

/-- **The word-stage shadow** of a `TStageY` with template `q` in the environment `E`. -/
def shadowS (S : TStageY) (q : YGen.YP) (E : (n p : ℕ) → UM n p → Env) : TStage :=
  ⟨fun n p Uin => (lowY q).eval (E n p Uin) [], S.src, S.W, S.nIn, S.uo⟩

/--  **The shadow meets `SOKV`** (the data hypotheses of a later word stage) with the stage's environments. -/
theorem shadow_sokv {Bd : ℕ → ℕ → ℕ} {T : ℕ} {S : TStageY} {q : YGen.YP} {E : (n p : ℕ) → UM n p → Env}
    {tS : NE} {ES : (n p : ℕ) → UM n p → Env} {tN : ℕ → NE} {EN : (n p : ℕ) → UM n p → Env}
    (heval : ∀ n p Uin, AddrP.AdmW n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) (hokE : W1jB.EnvOKA E T)
    (hse : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin, tS.eval (ES n p Uin) [k] = S.src n p Uin k)
    (hsg : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd ES g T) (hso : W1jB.EnvOKA ES T)
    (hne : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < 3,
      (tN j).eval (EN n p Uin) [] = [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0)
    (hng : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd EN g T) (hno : W1jB.EnvOKA EN T)
    (hsrcLt : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
      S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length)
    (huo : ∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length)
    (hW : ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin) :
    W12l.SOKV Bd (shadowS S q E) T ⟨lowY q, E, tS, ES, tN, EN⟩ where
  eval := fun _ _ _ _ => rfl
  gen := hgen
  okE := hokE
  srcEval := hse
  genS := hsg
  okS := hso
  numEval := hne
  genN := hng
  okN := hno
  ok := fun n p Uin _ => xLetsOK_x0 (lowY_mem _ _ _) _
  srcLt := hsrcLt
  uoLt := fun n p Uin hA => by
    show S.uo n p Uin < S.nIn n p Uin + ((lowY q).eval (E n p Uin) []).length
    rw [lowY_length, heval n p Uin hA]; exact huo n p Uin hA
  W := hW

/-- The stage's numbers below its size. -/
theorem TStageY_nIn_prog_le (S : TStageY) (n p : ℕ) (Uin : UM n p) :
    S.nIn n p Uin + (S.prog n p Uin).length ≤ S.sz n p Uin := by
  show _ ≤ (S.nIn n p Uin + (YC.yletsProg (S.nIn n p Uin) (S.prog n p Uin)).length + (S.prog n p Uin).length + 1) *
    (S.W n p Uin + 1)
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))


/-- **The shadow's size is at most twice the stage's.** -/
theorem shadow_sz_le {S : TStageY} {q : YGen.YP} {E : (n p : ℕ) → UM n p → Env} {n p : ℕ} {Uin : UM n p}
    (heval : q.eval (E n p Uin) [] = S.prog n p Uin) :
    (shadowS S q E).sz n p Uin ≤ 2 * S.sz n p Uin := by
  have hl : ((lowY q).eval (E n p Uin) []).length = (S.prog n p Uin).length := by rw [lowY_length, heval]
  have hc : (xletsProg (S.nIn n p Uin) ((lowY q).eval (E n p Uin) [])).length = (S.prog n p Uin).length := by
    unfold xletsProg; rw [xletsComp_x0 _ _ _ _ (lowY_mem _ _ _), hl]
  show (S.nIn n p Uin + (xletsProg (S.nIn n p Uin) ((lowY q).eval (E n p Uin) [])).length +
      ((lowY q).eval (E n p Uin) []).length + 1) * (S.W n p Uin + 1) ≤
    2 * ((S.nIn n p Uin + (YC.yletsProg (S.nIn n p Uin) (S.prog n p Uin)).length + (S.prog n p Uin).length + 1) *
      (S.W n p Uin + 1))
  rw [hc, hl, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end W11z

end IBC

end LinearQuerySynthesis
