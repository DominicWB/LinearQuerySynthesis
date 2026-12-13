import LinearQuerySynthesis

/-!
# The one-pass row choice on a small matrix

`Exec.onePassRows` is executable. For `d = k + s = 256` and `s = 2`, the orthogonal matrix
`exampleV` rotates the pairs of coordinates `(inl 0, inr 0)` and `(inl 1, inr 1)` by the angle with
cosine `4/5` and is the identity elsewhere. In the last two columns the rows `inl 0` and `inl 1`
carry `3/5`; the scan rejects them and accepts the next two rows, which vanish there. The greedy
choice `Exec.execRows` of the equal-register construction is shown for comparison.
-/

open LinearQuerySynthesis.Exec

/-- A rational rotation on `Fin 254 ⊕ Fin 2`. -/
def exampleV : Matrix (Fin 254 ⊕ Fin 2) (Fin 254 ⊕ Fin 2) QC := fun i j =>
  match i, j with
  | Sum.inl a, Sum.inl b =>
    if a = b then (if a.val < 2 then QC.ofQ (4 / 5) else 1) else 0
  | Sum.inl a, Sum.inr b => if a.val = b.val then QC.ofQ (3 / 5) else 0
  | Sum.inr a, Sum.inl b => if a.val = b.val then QC.ofQ (-3 / 5) else 0
  | Sum.inr a, Sum.inr b => if a = b then QC.ofQ (4 / 5) else 0

#eval onePassRows exampleV
#eval execRows exampleV (Sum.inl 0)
