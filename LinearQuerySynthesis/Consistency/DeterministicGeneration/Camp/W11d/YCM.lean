import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDOb
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

/-!
# The template cost model of the templates with Boolean blocks

The four measures of a template `q: YGen.YP` that `IBC.D11G.YCM` (`CampD11/StatementsGD.lean`) leaves
to the counted layer, in the forms (`IBC.D12.xpLtV`, `xpBg`, `szXP`) extended by the Boolean blocks:

* **`szYP`** (`szY`): the size (`IBC.F1bW1i.szNE`, `szZE`, `szXT`: nodes, literals by their bit size) of
 every node, argument list and gadget call;
* **`YP.ob E []`** (`obY`, `YOb`): the operation count, the gadget calls by their work bounds;
* **`ypLtV E Zs Zb []`** (`LtY`): `xpLtV` for the word entries; for a block, every number of its
 argument list and of its gadget call below `2^Zs`, every table its gadget reads below `2^Zs` at every index
 it reads, and **its virtual wires**: `|args| + 16 (pv + 2)² < 2^Zs`, `pv` the sum of the values of the gadget's
 numbers (`G1.pv`, `GC.pv`), which bounds its gates, its wires and the indices of its loops;
* **`ypBg E Zs []`** (`bgY`): `xpBg` of the word entries (the tables of a gadget are below `2^Zs` by
 `LtY`, so a block has no wide constant).

Exported facts include **`ypBg_ofXP`** (wide-constant bound for embedded word templates) and **`szYP_progRDY`**.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open Gen RT IBC.F1bW1i

/-! ### Sizes -/

/--  the size of an argument list. -/
def szAT : AT → ℕ
  | .nil => 1
  | .one x q => szNE x + szNE q + 1
  | .app a c => szAT a + szAT c + 1
  | .ofFn k x q => szNE k + szNE x + szNE q + 1
  | .loop k a => szNE k + szAT a + 1
  | .loopIf k c a => szNE k + szZE c + szAT a + 1

/--  the size of a gadget call with one output. -/
def szG1 : G1 → ℕ
  | .eqC B x => szNE B + szNE x + 1
  | .xorR k => szNE k + 1
  | .cand m => szNE m + 1
  | .selS t => szNE t + 1
  | .fsq m rt h => szNE m + szZE rt + szNE h + 1
  | .subsF B idx k c => szNE B + szNE idx + szNE k + szZE c + 1
  | .lin c K cond => szZE c + szNE K + szZE cond + 1
  | .norR m => szNE m + 1
  | .addsF e k c => szNE e + szNE k + szZE c + 1
  | .leC B x => szNE B + szNE x + 1
  | .addNor e => szNE e + 1
  | .andR k => szNE k + 1
  | .orR k => szNE k + 1
  | _ => 1

/--  the size of a gadget call with an output word. -/
def szGC : GC → ℕ
  | .nil => 1
  | .fmul m rd => szNE m + szZE rd + 1
  | .faddMul m rd => szNE m + szZE rd + 1
  | .incR B => szNE B + 1
  | .negR e => szNE e + 1
  | .sumExt B s l => szNE B + szNE s + szNE l + 1

/--  the size of an entry. -/
def szYT : YT → ℕ
  | .wd t => szXT t + 1
  | .bc1 a g => szAT a + szG1 g + 1
  | .bcE a g => szAT a + szGC g + 1
  | .bcH a g h => szAT a + szGC g + szNE h + 1
  | .raw a k => szAT a + szNE k + 1
  | .ite _ x y a c => szNE x + szNE y + szYT a + szYT c + 1

/--  **the size of a program template** (`szY`). -/
def szYP : YP → ℕ
  | .nil => 1
  | .one t => szYT t + 1
  | .app p q => szYP p + szYP q + 1
  | .ofFn m t => szNE m + szYT t + 1
  | .loop m q => szNE m + szYP q + 1
  | .letN a q => szNE a + szYP q + 1

/-! ### The numbers of a gadget call -/

/-- The sum of the values of the numbers of a gadget call with one output. -/
def G1.pv (E : Env) (ctx : List ℕ) : G1 → ℕ
  | .eqC B x => B.eval E ctx + x.eval E ctx
  | .xorR k => k.eval E ctx
  | .cand m => m.eval E ctx
  | .selS t => t.eval E ctx
  | .fsq m _ h => m.eval E ctx + h.eval E ctx
  | .subsF B idx k _ => B.eval E ctx + idx.eval E ctx + k.eval E ctx
  | .lin _ K _ => K.eval E ctx
  | .norR m => m.eval E ctx
  | .addsF e k _ => e.eval E ctx + k.eval E ctx
  | .leC B x => B.eval E ctx + x.eval E ctx
  | .addNor e => e.eval E ctx
  | .andR k => k.eval E ctx
  | .orR k => k.eval E ctx
  | _ => 0

/-- The sum of the values of the numbers of a gadget call with an output word. -/
def GC.pv (E : Env) (ctx : List ℕ) : GC → ℕ
  | .nil => 0
  | .fmul m _ => m.eval E ctx
  | .faddMul m _ => m.eval E ctx
  | .incR B => B.eval E ctx
  | .negR e => e.eval E ctx
  | .sumExt B s l => B.eval E ctx + s.eval E ctx + l.eval E ctx

/-! ### The two-width bound -/

/-- Every number of an argument list below `2^Zs`. -/
def atLtV (E : Env) (Zs : ℕ) : List ℕ → AT → Prop
  | _, .nil => True
  | ctx, .one x q => x.Lt E ctx Zs ∧ q.Lt E ctx Zs
  | ctx, .app a c => atLtV E Zs ctx a ∧ atLtV E Zs ctx c
  | ctx, .ofFn k x q => k.Lt E ctx Zs ∧ ∀ u < k.eval E ctx, x.Lt E (ctx ++ [u]) Zs ∧ q.Lt E (ctx ++ [u]) Zs
  | ctx, .loop k a => k.Lt E ctx Zs ∧ ∀ u < k.eval E ctx, atLtV E Zs (ctx ++ [u]) a
  | ctx, .loopIf k c a => k.Lt E ctx Zs ∧ ∀ u < k.eval E ctx, c.Lt E (ctx ++ [u]) Zs ∧ atLtV E Zs (ctx ++ [u]) a

/-- Every number of a gadget call, and every table entry it reads, below `2^Zs`. -/
def g1LtV (E : Env) (Zs : ℕ) (ctx : List ℕ) : G1 → Prop
  | .eqC B x => B.Lt E ctx Zs ∧ x.Lt E ctx Zs
  | .xorR k => k.Lt E ctx Zs
  | .cand m => m.Lt E ctx Zs
  | .selS t => t.Lt E ctx Zs
  | .fsq m rt h => m.Lt E ctx Zs ∧ h.Lt E ctx Zs ∧ ∀ u < m.eval E ctx, rt.Lt E (ctx ++ [u, u, h.eval E ctx]) Zs
  | .subsF B idx k c => B.Lt E ctx Zs ∧ idx.Lt E ctx Zs ∧ k.Lt E ctx Zs ∧
      ∀ u < k.eval E ctx, c.Lt E (ctx ++ [u]) Zs
  | .lin c K cond => c.Lt E ctx Zs ∧ K.Lt E ctx Zs ∧ ∀ q < K.eval E ctx, cond.Lt E (ctx ++ [q]) Zs
  | .norR m => m.Lt E ctx Zs
  | .addsF e k c => e.Lt E ctx Zs ∧ k.Lt E ctx Zs ∧ ∀ u < k.eval E ctx, c.Lt E (ctx ++ [u]) Zs
  | .leC B x => B.Lt E ctx Zs ∧ x.Lt E ctx Zs
  | .addNor e => e.Lt E ctx Zs
  | .andR k => k.Lt E ctx Zs
  | .orR k => k.Lt E ctx Zs
  | _ => True

/-- Every number of a gadget call with an output word, and every table entry it reads, below `2^Zs`. -/
def gcLtV (E : Env) (Zs : ℕ) (ctx : List ℕ) : GC → Prop
  | .nil => True
  | .fmul m rd => m.Lt E ctx Zs ∧ ∀ d < 2 * m.eval E ctx - 1, ∀ h < m.eval E ctx, rd.Lt E (ctx ++ [d, h]) Zs
  | .faddMul m rd => m.Lt E ctx Zs ∧ ∀ d < 2 * m.eval E ctx - 1, ∀ h < m.eval E ctx, rd.Lt E (ctx ++ [d, h]) Zs
  | .incR B => B.Lt E ctx Zs
  | .negR e => e.Lt E ctx Zs
  | .sumExt B s l => B.Lt E ctx Zs ∧ s.Lt E ctx Zs ∧ l.Lt E ctx Zs

/--
 The two-width bound of an entry: `xtLtV` for a word entry; for a block, its numbers, its tables and
its virtual wires.
-/
def ytLtV (E : Env) (Zs Zb : ℕ) : List ℕ → YT → Prop
  | ctx, .wd t => IBC.D12.xtLtV E Zs Zb ctx t
  | ctx, .bc1 a g => atLtV E Zs ctx a ∧ g1LtV E Zs ctx g ∧
      (a.eval E ctx).length + 16 * (g.pv E ctx + 2) ^ 2 < 2 ^ Zs
  | ctx, .bcE a g => atLtV E Zs ctx a ∧ gcLtV E Zs ctx g ∧
      (a.eval E ctx).length + 16 * (g.pv E ctx + 2) ^ 2 < 2 ^ Zs
  | ctx, .bcH a g h => atLtV E Zs ctx a ∧ gcLtV E Zs ctx g ∧ h.Lt E ctx Zs ∧
      (a.eval E ctx).length + 16 * (g.pv E ctx + 2) ^ 2 < 2 ^ Zs
  | ctx, .raw a k => atLtV E Zs ctx a ∧ k.Lt E ctx Zs ∧ (a.eval E ctx).length + k.eval E ctx < 2 ^ Zs
  | ctx, .ite _ x y a c => x.Lt E ctx Zs ∧ y.Lt E ctx Zs ∧ ytLtV E Zs Zb ctx a ∧ ytLtV E Zs Zb ctx c

/--  **The two-width bound of a program template** (`LtY`; `xpLtV` with `ytLtV`). -/
def ypLtV (E : Env) (Zs Zb : ℕ) : List ℕ → YP → Prop
  | _, .nil => True
  | ctx, .one t => ytLtV E Zs Zb ctx t
  | ctx, .app p q => ypLtV E Zs Zb ctx p ∧ ypLtV E Zs Zb ctx q
  | ctx, .ofFn m t => m.Lt E ctx Zs ∧ ∀ u < m.eval E ctx, ytLtV E Zs Zb (ctx ++ [u]) t
  | ctx, .loop m q => m.Lt E ctx Zs ∧ ∀ u < m.eval E ctx, ypLtV E Zs Zb (ctx ++ [u]) q
  | ctx, .letN a q => a.Lt E ctx Zs ∧ ypLtV E Zs Zb (ctx ++ [a.eval E ctx]) q

/-! ### The wide constants -/

open Classical in
/--  The wide constants of an entry: `xtBg` for a word entry, none for a block. -/
noncomputable def ytBg (E : Env) (Zs : ℕ) : List ℕ → YT → ℕ
  | ctx, .wd t => IBC.D12.xtBg E Zs ctx t
  | ctx, .ite c x y a b => if c.test (x.eval E ctx) (y.eval E ctx) then ytBg E Zs ctx a else ytBg E Zs ctx b
  | _, _ => 0

/--  **The wide constants of a program template** (`bgY`; `xpBg` with `ytBg`). -/
noncomputable def ypBg (E : Env) (Zs : ℕ) : List ℕ → YP → ℕ
  | _, .nil => 0
  | ctx, .one t => ytBg E Zs ctx t
  | ctx, .app p q => ypBg E Zs ctx p + ypBg E Zs ctx q
  | ctx, .ofFn m t => ((List.range (m.eval E ctx)).map fun u => ytBg E Zs (ctx ++ [u]) t).sum
  | ctx, .loop m q => ((List.range (m.eval E ctx)).map fun u => ypBg E Zs (ctx ++ [u]) q).sum
  | ctx, .letN a q => ypBg E Zs (ctx ++ [a.eval E ctx]) q

/-!  ### Word templates keep the measures -/


/--  **A word template embedded by `YP.ofXP` has the wide constants.** -/
theorem ypBg_ofXP (E : Env) (Zs : ℕ) : ∀ (q : XP) (ctx : List ℕ),
    ypBg E Zs ctx (YP.ofXP q) = IBC.D12.xpBg E Zs ctx q
  | .nil, _ => rfl
  | .one _, _ => rfl
  | .app p q, ctx => by
    simp only [YP.ofXP, ypBg, IBC.D12.xpBg, ypBg_ofXP E Zs p ctx, ypBg_ofXP E Zs q ctx]
  | .ofFn _ _, _ => rfl
  | .loop m q, ctx => by
    simp only [YP.ofXP, ypBg, IBC.D12.xpBg, ypBg_ofXP E Zs q]
  | .letN a q, ctx => by
    simp only [YP.ofXP, ypBg, IBC.D12.xpBg, ypBg_ofXP E Zs q]


/-! ### The sizes -/

/-- **The size of the row-stage template** (`szY progRDY`). -/
theorem szYP_progRDY : szYP RowDY.progRDY = 24358 := by decide +kernel


end YGen

end Refined

end LinearQuerySynthesis
