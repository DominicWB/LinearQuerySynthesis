import LinearQuerySynthesis

/-!
# The binary-grid decoder on small cases

For `n = 2` the field is `𝔽₄` (`m = 2` bits) and the `s = 3` labels are the binary expansions of
`1, 2, 3`. Every multiset of at most `L = 4` labels (35 of them) is recovered from its frequency.
A multiset of five labels and a malformed address get the default `none`, and the erasure labels
of a repeated visit contain one valid label and dummies.
-/

open LinearQuerySynthesis.Refined

/-- All multisets of at most four labels from `Fin 3`. -/
def smallMultisets : List (Multiset (Fin 3)) :=
  (List.range 5).flatMap fun a => (List.range 5).flatMap fun b => (List.range 5).filterMap fun c =>
    if a + b + c ≤ 4 then
      some (Multiset.replicate a 0 + Multiset.replicate b 1 + Multiset.replicate c 2)
    else none

#guard smallMultisets.length == 35
#guard smallMultisets.all fun μ => gridDecode 2 3 4 (gridFreq 2 3 4 μ) == some μ
#guard gridDecode 2 3 4 (gridFreq 2 3 4 {0, 1, 1, 2, 2}) == none
#guard (gridDecode 2 3 4 (0, fun _ _ => 1) : Option (Multiset (Fin 3))) == none
-- input encoder convention: decode the negated frequency
#guard erasureAt 2 3 4 5 9 true (-gridFreq 2 3 4 {1, 1, 2}) == some [6, 7, 9]
#eval erasureAt 2 3 4 5 9 true (-gridFreq 2 3 4 {1, 1, 2})
