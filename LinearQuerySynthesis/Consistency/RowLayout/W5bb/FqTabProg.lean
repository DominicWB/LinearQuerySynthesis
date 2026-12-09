import LinearQuerySynthesis.Consistency.RowLayout.W5af.RowLets
set_option autoImplicit false

/-!
Parameters `[s, L, P]` (levels `0, 1, 2`). The program writes `(fqTab ⟨0, s, L, P, 0, 0⟩).flatten`:

* `fqA`: the points `(a + 1) % P`, `a < s`;
* `fqB`: the coordinates `(a + 1)^(l + 1) % P` at `a · L + l`, by a running product on the heap
  (the heap top holds the current power);
* `fqC`: the inverses `j⁻¹ mod P`, `j ≤ L`, as a heap table from `base` (the heap length at its start),
  by the recurrence `inv r = (P - (P / r) · inv (P % r) % P) % P` for `r = j % P ≥ 2` (with
  `P % r < r ≤ j` already in the table), and `inv r = r` for `r ≤ 1`. This needs `P` prime and
  `O(1)` work per inverse (no exponentiation, so no loop of length `log P` is needed: the language's
  loops have counts read once from atoms, and no atom holds `log P`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace FqTabTw

/-- Body of the points loop (level 3 = `a`): `a + 1` (4), `(a + 1) % P` (5), out. -/
def bodyA : LProg :=
  .bind .add (.var 3) (.lit 1) (.bind .mod (.var 4) (.var 2) (.out (.var 5)))

/-- The points. -/
def fqA : LProg := .loop (.var 0) bodyA

/-- Body of the inner coordinates loop (levels 3 = `a`, 4 = `a + 1`, 5 = `y = (a + 1) % P`,
6 = `l`): heap length (7), its predecessor (8), the heap top `r` (9), out `r`, `r · y` (10),
`r · y % P` (11), push it. -/
def bodyB2 : LProg :=
  .hlen (.bind .sub (.var 7) (.lit 1) (.hget (.var 8)
    (.seq (.out (.var 9)) (.bind .mul (.var 9) (.var 5) (.bind .mod (.var 10) (.var 2) (.push (.var 11)))))))

/-- Body of the outer coordinates loop (level 3 = `a`). -/
def bodyB : LProg :=
  .bind .add (.var 3) (.lit 1) (.bind .mod (.var 4) (.var 2) (.seq (.push (.var 5)) (.loop (.var 1) bodyB2)))

/-- The coordinates. -/
def fqB : LProg := .loop (.var 0) bodyB

/-- The general case `r ≥ 2` of an inverse (levels 3 = `base`, 4 = `i`, 5 = `j = i + 1`, 6 = `r`,
7 = `[1 < r]`): `q = P / r` (8), `t = P % r` (9), `base + t` (10), `inv t` (11), `q · inv t` (12),
`% P` (13), `P - ·` (14), `% P` (15), out and push. -/
def bodyCG : LProg :=
  .bind .div (.var 2) (.var 6) (.bind .mod (.var 2) (.var 6) (.bind .add (.var 3) (.var 9) (.hget (.var 10)
    (.bind .mul (.var 8) (.var 11) (.bind .mod (.var 12) (.var 2) (.bind .sub (.var 2) (.var 13)
      (.bind .mod (.var 14) (.var 2) (.seq (.out (.var 15)) (.push (.var 15))))))))))

/-- The case `r ≤ 1`: out and push `r`. -/
def bodyCS : LProg := .seq (.out (.var 6)) (.push (.var 6))

/-- The inverse of `j` (level 5): `r = j % P` (6), `[1 < r]` (7), the two cases. -/
def bodyCJ : LProg :=
  .bind .mod (.var 5) (.var 2) (.bind .lt (.lit 1) (.var 6) (.ite (.var 7) bodyCG bodyCS))

/-- Body of the inverses loop (level 4 = `i`): `j = i + 1` (5), then `bodyCJ`. -/
def bodyC : LProg := .bind .add (.var 4) (.lit 1) bodyCJ

/-- The inverses: `base` (3), the inverse `0` of `0` (out and push), the loop over `j = 1, …, L`. -/
def fqC : LProg := .hlen (.seq (.seq (.out (.lit 0)) (.push (.lit 0))) (.loop (.var 1) bodyC))

/-- **The program of the tables.** -/
def fqTabP : LProg := .seq fqA (.seq fqB fqC)

end FqTabTw

end LP

end IBC

end LinearQuerySynthesis
