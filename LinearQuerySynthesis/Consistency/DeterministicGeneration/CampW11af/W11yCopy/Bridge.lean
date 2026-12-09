import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Pure

/-!
# The bridge between the compiler `YC` and the word compiler `XC`

* `ycompF`: `ycomp` retaining its final cache;
* **`ycompF_map_x`**: on word instructions `ycompF` agrees with `XC.xcomp`, resetting the cache to `none`
 unless the list is empty;
* **`yletsComp_map_x`**: the let-compile of `YE.x` entries agrees with `XC.xletsComp`;
* the Y compile state: `ycc F cs c ys` and `ynext F cs c ys` (a compile state `CS` and a cache, with
 value correspondence `cc_val`, `ycc_x`, `ynext_x`, and `ynext_x_cache`);
* **`ycc_x`, `ynext_x`**: on word entries the Y step is `cs.cc F xs` / `cs.next F xs` (the compile of
`F1bV` nodes), the cache becoming `none` exactly when an instruction was emitted (`ynext_x_cache`: when the
 register counter moved);
* `xent_sh0`: at shift `0` (`stepVY` has no variable shift) the entry of a template is its evaluation.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11y

open Exec Gen SLC Refined Refined.XC Refined.YC F1bW1i F1bW1l

/-! ## `ycomp` with its final cache -/

/-- **`YC.ycomp` with its final cache**: the gates, the final register words and the final cache. -/
def ycompF (W z0 z1 : ℕ) : ℕ → (ℕ → List ℕ) → ℕ → Cache → List YIns → List Gt × (ℕ → List ℕ) × Cache
  | _, R, _, c, [] => ([], R, c)
  | k, R, n, c, ins :: is =>
    let p := ycompIns W z0 z1 k R c ins
    let q := ycompF W z0 z1 (k + p.1.length) (Function.update R n p.2.1) (n + 1) p.2.2 is
    (p.1 ++ q.1, q.2)


/-- A word instruction is compiled by `XC.xcompIns` and resets the cache (`rfl`). -/
theorem ycompIns_x (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (c : Cache) (ins : XIns) :
    ycompIns W z0 z1 k R c (.x ins) = ((xcompIns W z0 z1 k R ins).1, (xcompIns W z0 z1 k R ins).2, none) :=
  rfl

/-- **On word instructions `ycompF` is the word compiler `XC.xcomp`**; the cache after them is `none`, unless the
list is empty. -/
theorem ycompF_map_x (W z0 z1 : ℕ) : ∀ (is : List XIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (c : Cache),
    ycompF W z0 z1 k R n c (is.map YIns.x) =
      ((xcomp W z0 z1 k R n is).1, (xcomp W z0 z1 k R n is).2, if is = [] then c else none)
  | [], _, _, _, _ => by simp [ycompF, xcomp]
  | ins :: is, k, R, n, c => by
    simp only [List.map_cons, ycompF, ycompIns_x, xcomp]
    rw [ycompF_map_x W z0 z1 is]
    simp only [reduceCtorEq, ite_false, ite_self]


/-! ## The let-compile -/

/-- A word entry let-compiles to the word entry's instructions (`rfl`). -/
theorem yeComp_x (env : ℕ → ℕ) (e : XE) (n : ℕ) :
    (YE.x e).comp env n = ((e.comp env n).1.map YIns.x, (e.comp env n).2) := rfl


/-- **The let-compile of word entries is `XC.xletsComp`**, its instructions as `YIns.x`. -/
theorem yletsComp_map_x : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ),
    yletsComp (xs.map YE.x) env t n = ((xletsComp xs env t n).1.map YIns.x, (xletsComp xs env t n).2)
  | [], _, _, _ => rfl
  | x :: xs, env, t, n => by
    simp only [List.map_cons, yletsComp, yeComp_x, xletsComp, List.length_map]
    rw [yletsComp_map_x xs]
    simp only [List.map_append]

/-! ## The compile state of a step with Boolean blocks -/

/--
 **The Y compile of the entries `ys`** from the compile state `cs` and the cache `c`: the let-compile, then
`ycompF` (gates, register words, final cache), and the let-compile's instructions and variable map.
-/
def ycc (F : Fx) (cs : CS) (c : Cache) (ys : List YE) :
    (List Gt × (ℕ → List ℕ) × Cache) × (List YIns × (ℕ → ℕ)) :=
  (ycompF F.W F.z0 F.z1 cs.k cs.R cs.nv c (yletsComp ys cs.vm cs.t cs.nv).1, yletsComp ys cs.vm cs.t cs.nv)

/-- **The compile state and the cache after the entries `ys`.** -/
def ynext (F : Fx) (cs : CS) (c : Cache) (ys : List YE) : CS × Cache :=
  (⟨cs.k + (ycc F cs c ys).1.1.length, (ycc F cs c ys).1.2.1, (ycc F cs c ys).2.2, cs.t + ys.length,
    cs.nv + (ycc F cs c ys).2.1.length⟩, (ycc F cs c ys).1.2.2)


/-!  ## Word entries: the Y step is the compile -/

/--  The value of the counted compile of an entry list: `XC.xcomp` after `XC.xletsComp`. -/
theorem cc_val (F : Fx) (cs : CS) (xs : List XE) :
    (cs.cc F xs).val = ((xcomp F.W F.z0 F.z1 cs.k cs.R cs.nv (xletsComp xs cs.vm cs.t cs.nv).1),
      xletsComp xs cs.vm cs.t cs.nv) := by
  simp only [CS.cc, compC, val_bind, val_pure, GenX.xletsCompC_val, GenX.xcompWC_val]

/--
 **On word entries the Y compile is the compile** (`cs.cc F xs`, the compile of `F1bV` nodes): same
gates, register words, variable map, instructions (as `YIns.x`); the cache is `none` after an instruction.
-/
theorem ycc_x (F : Fx) (cs : CS) (c : Cache) (xs : List XE) :
    (ycc F cs c (xs.map YE.x)).1.1 = (cs.cc F xs).val.1.1 ∧
      (ycc F cs c (xs.map YE.x)).1.2.1 = (cs.cc F xs).val.1.2 ∧
      (ycc F cs c (xs.map YE.x)).1.2.2 = (if (cs.cc F xs).val.2.1 = [] then c else none) ∧
      (ycc F cs c (xs.map YE.x)).2.1 = (cs.cc F xs).val.2.1.map YIns.x ∧
      (ycc F cs c (xs.map YE.x)).2.2 = (cs.cc F xs).val.2.2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ycc, cc_val, yletsComp_map_x, ycompF_map_x]

/--
 **On word entries the state after the Y step is `cs.next F xs`**; the cache is reset to `none` exactly
when an instruction was emitted.
-/
theorem ynext_x (F : Fx) (cs : CS) (c : Cache) (xs : List XE) :
    ynext F cs c (xs.map YE.x) = (cs.next F xs, if (cs.cc F xs).val.2.1 = [] then c else none) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ycc_x F cs c xs
  simp only [ynext, CS.next, h1, h2, h3, h4, h5, List.length_map]

/-- The cache rule read off the register counter: after word entries the cache is kept iff the register counter
did not move. -/
theorem ynext_x_cache (F : Fx) (cs : CS) (c : Cache) (xs : List XE) :
    (ynext F cs c (xs.map YE.x)).2 = if (ynext F cs c (xs.map YE.x)).1.nv = cs.nv then c else none := by
  rw [ynext_x]
  simp only [CS.next]
  by_cases h : (cs.cc F xs).val.2.1 = []
  · simp [h]
  · have h1 : (cs.cc F xs).val.2.1.length ≠ 0 := by simpa using h
    have h2 : ¬ cs.nv + (cs.cc F xs).val.2.1.length = cs.nv := by omega
    simp only [h, h2, ite_false]

/-! ## Shift `0` -/

/--  At shift `0` the entry of an entry template is its evaluation. -/
theorem xent_sh0 {F : Fx} (h : F.sh = 0) (x : RT.XT) (ctx : List ℕ) : xent F x ctx = x.eval F.E ctx := by
  simp only [xent, h, GenS.xshift_zero]


/-- A word entry template emits the word entry (`rfl`). -/
theorem ytEval_wd (E : Env) (ctx : List ℕ) (x : RT.XT) :
    (YGen.YT.wd x).eval E ctx = YE.x (x.eval E ctx) := rfl


end W11y

end D11G

end IBC

end LinearQuerySynthesis
