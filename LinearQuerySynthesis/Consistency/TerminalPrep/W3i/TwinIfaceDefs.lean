import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinIfaceDefs
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinMat
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
set_option autoImplicit false

/-!
* `matEnv`, `matMem`: what `matP` (copy to heap, then continue) binds and leaves.
* `outHP`: a heap slice to the output.
* `adjTag`, `adjRow`, `rowP`, `revRowsP`: rows of a fixed stride, read backwards, the first cell of
  each row mapped `1 ↔ 2` (`T ↔ T†`); `adjCP` (stride 3: `encC`) and `adjNLP` (stride `K + 3`: `encNL`).
* `nopAdj`, `nopAdjL`: the adjoint of numbered entries, and the value lemmas `encC_adj`, `encNL_adjL`,
  `num_adj`, `adj_map`.
* `readTop`, `iterP`, `foldSP`: a fold whose state (a list) lives on the heap top.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem





/-! ### Rows read backwards (adjoints) -/

/-- `T ↔ T†`: `1 ↦ 2`, `2 ↦ 1`, other tags unchanged (as the program computes it). -/
def adjTag (t : ℤ) : ℤ := t + (if t = 1 then 1 else 0) - (if t = 2 then 1 else 0)

/-- A row with its first cell mapped by `adjTag`. -/
def adjRow : List ℤ → List ℤ
  | [] => []
  | t :: r => adjTag t :: r

/-- Parameters `[a, L, s, j]`: row `j` of stride `s` at `a`, first cell by `adjTag`. -/
def rowP : LProg :=
  .bind .mul (.var 3) (.var 2)
    (.bind .add (.var 0) (.var 4)
      (.hget (.var 5)
        (.bind .eq (.var 6) (.lit 1)
          (.bind .eq (.var 6) (.lit 2)
            (.bind .add (.var 6) (.var 7)
              (.bind .sub (.var 9) (.var 8)
                (.seq (.out (.var 10))
                  (.bind .sub (.var 2) (.lit 1)
                    (.loop (.var 11)
                      (.bind .add (.var 5) (.var 12)
                        (.bind .add (.var 13) (.lit 1)
                          (.hget (.var 14) (.out (.var 15))))))))))))))

/-- Parameters `[a, L, s]`: the `L` rows of stride `s` at `a`, last row first, each by `adjRow`. -/
def revRowsP : LProg := revLoopP (.var 1) 3 rowP

/-- Parameters `[a, len]`: `encC (ECirc.adj c)` from `encC c` at `a` (`len = c.length`). -/
def adjCP : LProg := revRowsP.call 3 2 [.var 0, .var 1, .lit 3]


/-- The adjoint of a numbered entry: the adjoint gate; a lookup is its own inverse. -/
def nopAdj {T : Type} : NOp T → NOp T
  | .g e => .g e.adj
  | .look t tgt => .look t tgt


theorem encG_adj (g : EG ℕ) : encG g.adj = adjRow (encG g) := by
  cases g <;> simp [encG, EG.adj, adjRow, adjTag]

theorem length_encG (g : EG ℕ) : (encG g).length = 3 := by cases g <;> rfl

theorem encC_eq (c : List (EG ℕ)) : encC c = (c.map encG).flatten := by
  simp [encC, List.flatMap]

/-- **The value of `adjCP`.** -/
theorem encC_adj (c : List (EG ℕ)) : encC (ECirc.adj c) = ((c.map encG).reverse.map adjRow).flatten := by
  rw [encC_eq, ECirc.adj, List.map_reverse, List.map_map, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left (fun g _ => encG_adj g)


theorem eg_map_adj {W : Type*} (f : W → ℕ) (e : EG W) : (e.adj).map f = (e.map f).adj := by
  cases e <;> rfl


/-- **Numbering commutes with the adjoint** (circuits). -/
theorem adj_map {W : Type*} (f : W → ℕ) (c : List (EG W)) :
    List.map (EG.map f) (ECirc.adj c) = ECirc.adj (List.map (EG.map f) c) := by
  simp only [ECirc.adj, List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left (fun e _ => eg_map_adj f e)

/-! ### Unpadded entries (the twin encoding of numbered entry lists) -/

/-- **An entry, unpadded**: a gate as `encG`; a lookup of tag `t` into `tgt` as
`[4, tg t, |tgt|] ++ tgt`. At most `3/2` cells per written number (`two_length_encNU_le`). -/
def encNU {T : Type} (tg : T → ℤ) : NOp T → List ℤ
  | .g e => encG e
  | .look t tgt => [4, tg t, (tgt.length : ℤ)] ++ tgt.map (fun x : ℕ => (x : ℤ))

/-- **A list of entries, unpadded.** -/
def encNLU {T : Type} (tg : T → ℤ) (l : List (NOp T)) : List ℤ := l.flatMap (encNU tg)




end LP

end IBC

end LinearQuerySynthesis
