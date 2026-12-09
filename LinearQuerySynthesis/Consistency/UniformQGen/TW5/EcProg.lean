import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcSpec

set_option autoImplicit false

/-!
`ecCore` over the parameters `[a, Lin, K, cW, cWK, resp, aI]`: the entries `encNLU tg nos` (length
`Lin`) at `a`, read with a pointer kept on the heap (one push per step, `Lin` steps, a step past the
last entry pushes the pointer unchanged); the compressed address table at `aI`: for the tag code `c`
the start `st c` and the length of its row, the row `[a₀, s₀, a₁, s₁, …]` at `st c`. It writes
`encNL (fun _ => 0) 1 (ecompN (fun t => convR cWK (rows (tg t))) [cW, …, cW + K - 1] resp nos)`.
Levels: `7` the step, `8` the heap length, `10` the pointer, `13` the kind, `15` the third number of
the entry, `19` the next pointer; in a lookup `22` the tag, `25` the row start, `27` the row length,
`28` the address of the targets.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen Refined.RS.GenA2 Elem NumL

/-- Variable atom. -/
abbrev v (i : ℕ) : Atom := .var i

/-- A literal. -/
abbrev c (z : ℤ) : Atom := .lit z

/-- The three CNOTs of an exchange of `x` and `y`, each padded. -/
def swT (x y : Atom) : List Atom := [c 3, x, y, c 0, c 3, y, x, c 0, c 3, x, y, c 0]

/-- `xW w`, padded. -/
def xT (w : Atom) : List Atom :=
  [c 0, w, c 0, c 0, c 1, w, c 0, c 0, c 1, w, c 0, c 0, c 1, w, c 0, c 0, c 1, w, c 0, c 0, c 0, w, c 0, c 0]

/-- **One exchange** of the buffer wire `cW + k` with the target `k` (`k` at level `ki`, depth `d`). -/
def swB (ki d : ℕ) : LProg :=
  .bind .add (v 28) (v ki) (.hget (v d) (.bind .add (v 3) (v ki) (outs (swT (v (d + 2)) (v (d + 1))))))

/-- **One address bit**: the pair `j` of the row (`j` at level `ji`, depth `d`); nothing for the code `0`. -/
def cvB (ji d : ℕ) : LProg :=
  .bind .mul (v ji) (c 2) (.bind .add (v 25) (v d) (.hget (v (d + 1)) (.bind .add (v (d + 1)) (c 1)
    (.hget (v (d + 3)) (.bind .add (v 4) (v (d + 2)) (.ite (v (d + 4)) (.bind .sub (v (d + 4)) (c 1)
      (.ite (v (d + 6)) (.bind .sub (v (d + 6)) (c 1) (outs [c 3, v (d + 7), v (d + 5), c 0]))
        (outs (xT (v (d + 5)))))) .skip))))))

/-- A Hadamard on the buffer wire `cW + k` (`k` at level `29`). -/
def hlB : LProg := .bind .add (v 3) (v 29) (outs [c 0, v 30, c 0, c 0])

/-- The index `n - 1 - j` (`j` at level `29`, `n` at level `ni`) at level `31`. -/
def revIdx (ni : ℕ) (body : LProg) : LProg := .bind .sub (v ni) (v 29) (.bind .sub (v 30) (c 1) body)

/-- **The output of a lookup** (depth `29`). -/
def lookB : LProg :=
  .seq (.loop (v 2) (swB 29 30))
  (.seq (.loop (v 27) (cvB 29 30))
  (.seq (outs (xT (v 5) ++ [c 0, v 5, c 0, c 0]))
  (.seq (.loop (v 2) hlB)
  (.seq (outs [c 4, c 0, c 1, v 5])
  (.seq (.loop (v 2) hlB)
  (.seq (outs ([c 0, v 5, c 0, c 0] ++ xT (v 5)))
  (.seq (.loop (v 27) (revIdx 27 (cvB 31 32)))
    (.loop (v 2) (revIdx 2 (swB 31 32))))))))))

/-- **A lookup entry** (depth `21`): its tag, its row, the address of its targets. -/
def lookP : LProg :=
  .bind .add (v 10) (c 1) (.hget (v 21) (.bind .mul (v 22) (c 2) (.bind .add (v 6) (v 23)
    (.hget (v 24) (.bind .add (v 24) (c 1) (.hget (v 26) (.bind .add (v 10) (c 3) lookB)))))))

/-- **A gate entry** (depth `21`): its three numbers and a zero. -/
def gateP : LProg := .bind .add (v 10) (c 1) (.hget (v 21) (outs [v 13, v 22, v 15, c 0]))

/-- **One entry** (depth `13`, the pointer at level `10`): its kind, the next pointer (pushed), then
the gate or the lookup. -/
def recP : LProg :=
  .hget (v 10) (.bind .add (v 10) (c 2) (.hget (v 14) (.bind .eq (v 13) (c 4) (.bind .mul (v 16) (v 15)
    (.bind .add (v 10) (c 3) (.bind .add (v 18) (v 17)
      (.seq (.push (v 19)) (.bind .sub (v 13) (c 4) (.ite (v 20) gateP lookP)))))))))

/-- **One step** (depth `8`, the step at level `7`): read the pointer from the heap top; an entry if
the pointer is below the end of the entries, otherwise push the pointer again. -/
def bodyP : LProg :=
  .hlen (.bind .sub (v 8) (c 1) (.hget (v 9) (.bind .add (v 0) (v 1) (.bind .lt (v 10) (v 11)
    (.ite (v 12) recP (.push (v 10)))))))

/-- **The compilation program** over `[a, Lin, K, cW, cWK, resp, aI]`. -/
def ecCore : LProg := .seq (.push (v 0)) (.loop (v 1) bodyP)

/-! ### The data -/

/-- The value of the program. -/
def ecV {T : Type} (tg : T → ℕ) (K cW resp : ℕ) (rows : ℕ → List (ℕ × ℕ)) (nos : List (NOp T)) :
    List ℤ :=
  encNL (fun _ => 0) 1
    (ecompN (fun t => convR (cW + K) (rows (tg t))) ((List.range K).map (cW + ·)) resp nos)

/-- A compressed row on the heap: `[a₀, s₀, a₁, s₁, …]`. -/
def encRow (row : List (ℕ × ℕ)) : List ℤ := row.flatMap fun q => [(q.1 : ℤ), (q.2 : ℤ)]

/-- The index of the table: for each tag code below `nT`, the start and the length of its row. -/
def encIdx (nT : ℕ) (st : ℕ → ℕ) (rows : ℕ → List (ℕ × ℕ)) : List ℤ :=
  (List.range nT).flatMap fun c => [(st c : ℤ), ((rows c).length : ℤ)]

/-- The parameters. -/
def ecArgs (a Lin K cW resp aI : ℕ) : List ℤ :=
  [(a : ℤ), (Lin : ℤ), (K : ℤ), (cW : ℤ), ((cW + K : ℕ) : ℤ), (resp : ℤ), (aI : ℤ)]

/-! ### Known answer -/

section KA

private def kaNos : List (NOp ℕ) :=
  [.g (.H 1), .look 1 [4, 6], .g (.CNOT 2 3), .look 0 [8, 9], .g (.T 0), .g (.Tdg 7), .look 1 [2, 3]]

private def kaRows : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 1), (1, 0), (2, 7)]
  | 1 => [(0, 0), (1, 1), (2, 5)]
  | _ => []

private def kaIn : List ℤ := encNLU (fun t : ℕ => (t : ℤ)) kaNos

private def kaHeap : List ℤ :=
  [7, 7] ++ kaIn ++ encIdx 2 (fun c => kaIn.length + 2 + 4 + 6 * c) kaRows ++ encRow (kaRows 0) ++
    encRow (kaRows 1)



end KA

end TW5

end LP

end IBC

end LinearQuerySynthesis

