import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinComb
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinMat
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinIfaceDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinIfaceDefs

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






/-- Parameters `[a, len, K]`: `encNL tg K (nopAdjL os)` from `encNL tg K os` at `a` (`len = os.length`). -/
def adjNLP : LProg := .bind .add (.var 2) (.lit 3) (revRowsP.call 3 4 [.var 0, .var 1, .var 3])


/-- The adjoint of a list of numbered entries. -/
def nopAdjL {T : Type} (os : List (NOp T)) : List (NOp T) := (os.map nopAdj).reverse

/-- The target count of an entry (`0` for a gate). -/
def nopTlen {T : Type} : NOp T → ℕ
  | .g _ => 0
  | .look _ tgt => tgt.length





theorem adjRow_append {l : List ℤ} (h : l ≠ []) (r : List ℤ) : adjRow (l ++ r) = adjRow l ++ r := by
  cases l with
  | nil => exact absurd rfl h
  | cons t l => rfl

theorem encN_adj {T : Type} (tg : T → ℤ) (K : ℕ) (o : NOp T) : encN tg K (nopAdj o) = adjRow (encN tg K o) := by
  cases o with
  | g e =>
    simp only [nopAdj, encN]
    rw [adjRow_append (by cases e <;> simp [encG]), encG_adj]
  | look t tgt => simp [nopAdj, encN, adjRow, adjTag]

theorem length_encN {T : Type} (tg : T → ℤ) (K : ℕ) (o : NOp T) (h : nopTlen o ≤ K) :
    (encN tg K o).length = K + 3 := by
  cases o with
  | g e => simp [encN, length_encG]; omega
  | look t tgt => simp only [nopTlen] at h; simp [encN]; omega

theorem encNL_eq {T : Type} (tg : T → ℤ) (K : ℕ) (os : List (NOp T)) :
    encNL tg K os = (os.map (encN tg K)).flatten := by
  simp [encNL, List.flatMap]

/-- **The value of `adjNLP`.** -/
theorem encNL_adjL {T : Type} (tg : T → ℤ) (K : ℕ) (os : List (NOp T)) :
    encNL tg K (nopAdjL os) = ((os.map (encN tg K)).reverse.map adjRow).flatten := by
  rw [encNL_eq, nopAdjL, List.map_reverse, List.map_map, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left (fun o _ => encN_adj tg K o)


/-- **Numbering commutes with the adjoint** (operations). -/
theorem num_adj {T : Type} {K : ℕ} {W : Type*} (f : W → ℕ) (os : List (EOp T K W)) :
    (EOps.adj os).map (EOp.num f) = nopAdjL (os.map (EOp.num f)) := by
  simp only [EOps.adj, nopAdjL, List.map_reverse, List.map_map]
  congr 2
  funext o
  cases o with
  | g e => simp [EOp.adj, EOp.num, nopAdj, eg_map_adj]
  | look t tgt => rfl


/-! ### Unpadded entries (the twin encoding of numbered entry lists) -/



/--
 The written numbers of an entry (a gate `3`, a lookup `|tgt| + 2`); the same body as
`NOp.sz`.
-/
def nopSz {T : Type} : NOp T → ℕ
  | .g _ => 3
  | .look _ tgt => tgt.length + 2

/--  The written numbers of a list of entries; the same body as `wsz`. -/
def wszT {T : Type} (l : List (NOp T)) : ℕ := (l.map nopSz).sum

theorem two_length_encNU_le {T : Type} (tg : T → ℤ) (o : NOp T) : 2 * (encNU tg o).length ≤ 3 * nopSz o := by
  cases o with
  | g e => cases e <;> simp [encNU, encG, nopSz]
  | look t tgt => simp [encNU, nopSz]; omega

theorem two_length_encNLU_le {T : Type} (tg : T → ℤ) (l : List (NOp T)) :
    2 * (encNLU tg l).length ≤ 3 * wszT l := by
  induction l with
  | nil => simp [encNLU, wszT]
  | cons o l ih =>
    have := two_length_encNU_le tg o
    simp only [encNLU, wszT, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem encNU_adj {T : Type} (tg : T → ℤ) (o : NOp T) : encNU tg (nopAdj o) = adjRow (encNU tg o) := by
  cases o with
  | g e => simp only [nopAdj, encNU]; exact encG_adj e
  | look t tgt => simp [nopAdj, encNU, adjRow, adjTag]

/-! ### Folds with the state on the heap -/

/-- At depth `d`: bind the heap length (`d`), the address of its last two cells (`d + 1`), the
next-to-last cell (`d + 2`), the address of the last cell (`d + 3`) and the last cell (`d + 4`), then
run `body` at depth `d + 5`. -/
def readTop (d : ℕ) (body : LProg) : LProg :=
  .hlen (.bind .sub (.var d) (.lit 2) (.hget (.var (d + 1))
    (.bind .add (.var (d + 1)) (.lit 1) (.hget (.var (d + 3)) body))))

/-- One iteration of `foldSP` at depth `k + 4` (index `i` at level `k + 3`): read the address and the
length of the state from the heap top, run `step` on `xs, i, address, length`, copy its output (the new
state) to the heap and push its address and length. -/
def iterP (k : ℕ) (step : LProg) : LProg :=
  readTop (k + 4)
    (matP (k + 9) (shiftP (step.call (k + 3) (k + 9) (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)])) (k + 9) 1)
      (.seq (.push (.var (k + 11))) (.push (.var (k + 9)))))

/-- **A fold with the state on the heap**: `init` writes the state `s₀`; `c` times, `step` (on
`xs, i, address, length` of the current state) writes the next one; the last state is output. -/
def foldSP (k : ℕ) (c : Atom) (init step : LProg) : LProg :=
  matP k (shiftP init k 1)
    (.seq (.push (.var (k + 2)))
      (.seq (.push (.var k))
        (.seq (.loop c (iterP k step))
          (readTop (k + 3) (outHP.call 2 (k + 8) [.var (k + 5), .var (k + 7)])))))

end LP

end IBC

end LinearQuerySynthesis
