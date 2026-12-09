import LinearQuerySynthesis.Gen.RowT
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

set_option autoImplicit false

/-!
# The template of the row-word block with one product per floor

* word `15` of the register fields is `Σ_{j < L} [m = j + 1] ⌈2^{tD} / (j + 1)⌉`, the constants read
 from the package's natural-number table `0` (`RowT.mgL`, the same constants); words `16, …` are `0`
 (`aEST`, against `aET`);
* the floors are one product and one shift, `⌊Q C_x M / 2^{tD}⌋` (`FgEST`, against the `L`-term sum
 `FgET`); the prefix counts and the word list as before (`bEST`, `preEST`, `preSP`).

The gate-field blocks and the parities are the package's templates (`gate1P`, `gate2P`, `parP`),
in the package's environment `RowT.env` (same numbers, same tables).

* **`RowT.rowST_eval`**: `rowST.eval (RowT.env R pq pm pu pok o tabs) [] = R.RowS pq pm pu pok o`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC RwC HelpT

namespace RowT

/-- `aES pq pm pu pok o u` (word `15`: the multiplier of the floors), the loop variable at depth `kk`. -/
def aEST (kk : ℕ) (u : NE) : TE :=
  .ite .lt u (l 15) (aET kk u) <|
  .ite .eq u (l 15)
    (.sum (.prm 3) (.mul (eqWT (.var (.add (.prm 32) (l 5))) (.cst (.ofN (.add (.lv kk) (l 1)))))
      (.cst (.ofN (.tab 0 (.lv kk))))))
    (.cst (zl 0))

/-- `FgES o x`: one product of `Q C_x` by the multiplier (word `15`), one shift by `tD`. -/
def FgEST (x : NE) : TE :=
  .sar (.mul (.mul (.cst (.ofN (.prm 14))) (.var (pCcT x))) (.var (.add (.prm 32) (l 15)))) (.prm 13)

/-- `bES pu o v`. -/
def bEST (v : NE) : TE :=
  .ite .eq (.mod v (l 2)) (l 0)
    (.ite .eq (.div v (l 2)) (l 0) (.cst (zl 0))
      (.add (.var (pCcT (.sub (.div v (l 2)) (l 1)))) (selET (.sub (.div v (l 2)) (l 1)))))
    (.add (.mul (.var (.add (.prm 32) (l 13))) (FgEST (.div v (l 2))))
      (.mul (.sub (.cst (zl 1)) (.var (.add (.prm 32) (l 13)))) (FbET (.div v (l 2)))))

/-- `preES pq pm pu pok o u`, the loop variable at depth `kk`. -/
def preEST (kk : ℕ) (u : NE) : TE :=
  .ite .lt u (.prm 16) (aEST kk u) <|
  .ite .lt u (.prm 18) (bEST (.sub u (.prm 17))) <|
  .ite .lt u (.prm 19) (cET (.sub u (.prm 18))) <|
  dET kk (.sub u (.prm 19))

/-- The words before the gate blocks (`RowS`). -/
def preSP : PE := .ofFn (.prm 20) (preEST 1 (.lv 0))

/-- **The template of the row-word block with one product per floor** (`RwC.RPar.RowS`). -/
def rowST : PE := .app (.app (.app preSP gate1P) gate2P) parP

/-! ### The template interprets to the block -/

section Val

variable (R : RPar) (pq pm pu pok o : ℕ) (tabs : ℕ → ℕ → ℤ)

local notation "𝔼" => env R pq pm pu pok o tabs

/-- Below word `15`, `aES` is `aE`. -/
theorem aES_of_lt {u : ℕ} (hu : u < 15) : R.aES pq pm pu pok o u = R.aE pq pm pu pok o u := by
  interval_cases u <;> rfl

theorem aEST_eval (ctx : List ℕ) (u : NE) :
    (aEST ctx.length u).eval 𝔼 ctx = R.aES pq pm pu pok o (u.eval 𝔼 ctx) := by
  simp only [aEST, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq,
    aET_eval R pq pm pu pok o tabs ctx u]
  generalize u.eval 𝔼 ctx = x
  rcases lt_trichotomy x 15 with h | rfl | h
  · rw [ite_eq_left h, aES_of_lt R pq pm pu pok o h]
  · simp only [lt_irrefl, ite_false, ite_true, RPar.aES, en3]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    simp only [TE.eval, NE.eval, ZE.eval, eqWT_eval, SelT.getD_snoc_self, en32,
      tn_eq R pq pm pu pok o tabs 0 (List.mem_range.1 hj), mg]
  · obtain ⟨k, rfl⟩ : ∃ k, x = k + 16 := ⟨x - 16, by omega⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

theorem FgEST_eval (ctx : List ℕ) (x : NE) :
    (FgEST x).eval 𝔼 ctx = R.FgES o (x.eval 𝔼 ctx) := by
  simp only [FgEST, TE.eval, NE.eval, ZE.eval, RPar.FgES, pCcT_eval, en13, en14, en32]

theorem bEST_eval (ctx : List ℕ) (v : NE) :
    (bEST v).eval 𝔼 ctx = R.bES pu o (v.eval 𝔼 ctx) := by
  simp only [bEST, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, RPar.bES, selET_eval, FbET_eval, pCcT_eval,
    FgEST_eval, en32]
  split_ifs <;> simp

theorem preEST_eval (ctx : List ℕ) (u : NE) :
    (preEST ctx.length u).eval 𝔼 ctx = R.preES pq pm pu pok o (u.eval 𝔼 ctx) := by
  simp only [preEST, TE.eval, NE.eval, Cmp.sel_lt, RPar.preES, aEST_eval, bEST_eval, cET_eval, dET_eval,
    en16, en17, en18, en19]

theorem preSP_eval :
    preSP.eval 𝔼 [] = List.ofFn (fun u : Fin R.nPre => R.preES pq pm pu pok o u) := by
  rw [ofFn_eq_range (f := R.preES pq pm pu pok o)]
  simp only [preSP, PE.eval, NE.eval, en20]
  refine List.map_congr_left fun u _ => ?_
  have := preEST_eval R pq pm pu pok o tabs [u] (.lv 0)
  simpa [NE.eval] using this

/-- **The template interprets to the row-word block with one product per floor.** -/
theorem rowST_eval (hT : Tabs R tabs) : rowST.eval 𝔼 [] = R.RowS pq pm pu pok o := by
  simp only [rowST, PE.eval, RPar.RowS, preSP_eval, gate1P_eval R pq pm pu pok o tabs hT,
    gate2P_eval R pq pm pu pok o tabs hT, parP_eval]

end Val

end RowT

end Gen

end LinearQuerySynthesis

