import LinearQuerySynthesis.Consistency.Candidates.W5ao.Progs
import LinearQuerySynthesis.Consistency.Candidates.W5ao.SemBlk
set_option autoImplicit false

/-!
Every value a program here computes is at most a bound `N` given by the caller; the fit width is
`(N + 64).size` (so the literals, at most `6`, fit too).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5

/-! ## Helpers -/

theorem six_lt_size (N : ℕ) : 6 < (N + 64).size := Nat.lt_size.mpr (by omega)

theorem pt_bindB {L : List ℤ} {Q : Mem → Prop} (o : Op) (a b : Atom) (ha : a.WS L.length)
    (hb : b.WS L.length) {body : LProg} {x : ℤ} {ob : List ℤ} {Wb N : ℕ} (hx : o.app (a.ev L) (b.ev L) = x)
    (hN : x.natAbs ≤ N) (hT : PT body (L ++ [x]) Q ob Wb (N + 64).size) :
    PT (.bind o a b body) L Q ob (1 + Wb) (N + 64).size :=
  pt_bind o a b ha hb hx hT (fun Z m hB _ _ _ _ => by have := lt_pow_of_size hB; omega)

theorem pt_outsB {L : List ℤ} {Q : Mem → Prop} (as : List Atom) (has : ∀ a ∈ as, a.WS L.length)
    {o : List ℤ} (ho : as.map (Atom.ev L) = o) (N : ℕ) (hl : argsLmax as ≤ 6) :
    PT (outs as) L Q o (2 * as.length) (N + 64).size :=
  pt_mono (pt_eq (pt_outs as has) ho) le_rfl (hl.trans (six_lt_size N).le)


/-! ## The dispatch -/

/-- The environment of `emT`. -/
def envE (d4 o d t x y s j : ℕ) : List ℤ :=
  [(d4 : ℤ), (o : ℤ), (d : ℤ), (t : ℤ), (x : ℤ), (y : ℤ), (s : ℤ), (j : ℤ), ((4 * j : ℕ) : ℤ),
    ((d4 * x : ℕ) : ℤ), ((4 * j + d4 * x : ℕ) : ℤ), ps o d4 x j 0, ps o d4 x j 1, ps o d4 x j 2, ps o d4 x j 3,
    ((d4 * y : ℕ) : ℤ), ((4 * j + d4 * y : ℕ) : ℤ), ps o d4 y j 0, ps o d4 y j 1, ps o d4 y j 2, ps o d4 y j 3,
    2 + (s : ℤ), 3 - (s : ℤ)]

theorem emT_pt (d4 o d t x y s j N : ℕ) {Q : Mem → Prop} (ht : t ≤ 2) (hN : 3 ≤ N) :
    PT emT (envE d4 o d t x y s j) Q (tmpl (t, x, y, s) o d4 j) 100 (N + 64).size := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · refine pt_mono (pt_iteF (.var 3) (by simp [Atom.WS, envE]) (by simp [Atom.ev, envE])
      (pt_outsB _ (by simp [Atom.WS, envE, a8]) ?_ N (by simp [argsLmax, a8, Atom.lmax]))
      (by simp [LProg.WS, Atom.WS, envE, phO, btO, outs, a8, a16])) (by simp [a8]) le_rfl
    simp [Atom.ev, envE, a8, tmpl, rec8]
  · refine pt_mono (pt_iteT (.var 3) (by simp [Atom.WS, envE]) (by simp [Atom.ev, envE]) ?_
      (by simp [LProg.WS, Atom.WS, envE, cpO, outs, a8])) (W := 1 + (1 + (1 + 2 * 48))) (by norm_num) le_rfl
    refine pt_bindB .eq (.var 3) (.lit 1) (by simp [Atom.WS, envE]) trivial (x := 1) (N := N)
      (by simp [Atom.ev, envE, Op.app]) (by simp; omega) ?_
    refine pt_iteT (.var 23) (by simp [Atom.WS, envE]) (by simp [Atom.ev, envE]) ?_
      (by simp [LProg.WS, Atom.WS, envE, btO, outs, a8, a16])
    refine pt_outsB _ (by simp [Atom.WS, envE, a8, a16]) ?_ N (by simp [argsLmax, a8, a16, Atom.lmax])
    simp [Atom.ev, envE, a8, a16, tmpl, rec8, rec16]
  · refine pt_mono (pt_iteT (.var 3) (by simp [Atom.WS, envE]) (by simp [Atom.ev, envE]) ?_
      (by simp [LProg.WS, Atom.WS, envE, cpO, outs, a8])) (W := 1 + (1 + (1 + 2 * 48))) (by norm_num) le_rfl
    refine pt_bindB .eq (.var 3) (.lit 1) (by simp [Atom.WS, envE]) trivial (x := 0) (N := N)
      (by simp [Atom.ev, envE, Op.app]) (by simp) ?_
    refine pt_iteF (.var 23) (by simp [Atom.WS, envE]) (by simp [Atom.ev, envE]) ?_
      (by simp [LProg.WS, Atom.WS, envE, phO, outs, a8, a16])
    refine pt_outsB _ (by simp [Atom.WS, envE, a8, a16]) ?_ N (by simp [argsLmax, a8, a16, Atom.lmax])
    simp [Atom.ev, envE, a8, a16, tmpl, rec8, rec16]


/-! ## One column, all columns -/

theorem emB_pt (d4 o d t x y s j N : ℕ) {Q : Mem → Prop} (ht : t ≤ 2) (hs : s ≤ 1) (hj : j < d)
    (hN : o + 4 * d + d4 * (x + y) + 3 ≤ N) :
    PT emB [(d4 : ℤ), (o : ℤ), (d : ℤ), (t : ℤ), (x : ℤ), (y : ℤ), (s : ℤ), (j : ℤ)] Q
      (tmpl (t, x, y, s) o d4 j) 115 (N + 64).size := by
  have e1 : d4 * (x + y) = d4 * x + d4 * y := by ring
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 100))))))))))))))) ?_
    (by norm_num) le_rfl
  refine pt_bindB .mul (.lit 4) (.var 7) trivial (by simp [Atom.WS]) (x := ((4 * j : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app]) (by simp; omega) ?_
  refine pt_bindB .mul (.var 0) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d4 * x : ℕ) : ℤ))
    (N := N) (by simp [Atom.ev, Op.app]) (by simp; omega) ?_
  refine pt_bindB .add (.var 8) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((4 * j + d4 * x : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app]) (by simp; omega) ?_
  refine pt_bindB .add (.var 1) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ps o d4 x j 0)
    (N := N) (by simp [Atom.ev, Op.app, ps]) (by simp [ps]; omega) ?_
  refine pt_bindB .add (.var 11) (.lit 1) (by simp [Atom.WS]) trivial (x := ps o d4 x j 1)
    (N := N) (by simp [Atom.ev, Op.app, ps]; ring) (by simp [ps]; omega) ?_
  refine pt_bindB .add (.var 11) (.lit 2) (by simp [Atom.WS]) trivial (x := ps o d4 x j 2)
    (N := N) (by simp [Atom.ev, Op.app, ps]; ring) (by simp [ps]; omega) ?_
  refine pt_bindB .add (.var 11) (.lit 3) (by simp [Atom.WS]) trivial (x := ps o d4 x j 3)
    (N := N) (by simp [Atom.ev, Op.app, ps]; ring) (by simp [ps]; omega) ?_
  refine pt_bindB .mul (.var 0) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d4 * y : ℕ) : ℤ))
    (N := N) (by simp [Atom.ev, Op.app]) (by simp; omega) ?_
  refine pt_bindB .add (.var 8) (.var 15) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((4 * j + d4 * y : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app]) (by simp; omega) ?_
  refine pt_bindB .add (.var 1) (.var 16) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ps o d4 y j 0)
    (N := N) (by simp [Atom.ev, Op.app, ps]) (by simp [ps]; omega) ?_
  refine pt_bindB .add (.var 17) (.lit 1) (by simp [Atom.WS]) trivial (x := ps o d4 y j 1)
    (N := N) (by simp [Atom.ev, Op.app, ps]; ring) (by simp [ps]; omega) ?_
  refine pt_bindB .add (.var 17) (.lit 2) (by simp [Atom.WS]) trivial (x := ps o d4 y j 2)
    (N := N) (by simp [Atom.ev, Op.app, ps]; ring) (by simp [ps]; omega) ?_
  refine pt_bindB .add (.var 17) (.lit 3) (by simp [Atom.WS]) trivial (x := ps o d4 y j 3)
    (N := N) (by simp [Atom.ev, Op.app, ps]; ring) (by simp [ps]; omega) ?_
  refine pt_bindB .add (.lit 2) (.var 6) trivial (by simp [Atom.WS]) (x := 2 + (s : ℤ))
    (N := N) (by simp [Atom.ev, Op.app]) (by omega) ?_
  refine pt_bindB .sub (.lit 3) (.var 6) trivial (by simp [Atom.WS]) (x := 3 - (s : ℤ))
    (N := N) (by simp [Atom.ev, Op.app]) (by omega) ?_
  have h := emT_pt (Q := Q) d4 o d t x y s j N ht (by omega)
  simp only [envE] at h
  simpa only [List.cons_append, List.nil_append] using h

theorem emB_ws : emB.WS 8 := by
  simp [emB, emT, phO, btO, cpO, outs, a8, a16, LProg.WS, Atom.WS]

/-- **The entries of one row**, all columns. -/
theorem emP_pt (d4 o d t x y s N : ℕ) {Q : Mem → Prop} (hQ : HMono Q) (ht : t ≤ 2) (hs : s ≤ 1)
    (hN : o + 4 * d + d4 * (x + y) + 3 ≤ N) :
    PT emP [(d4 : ℤ), (o : ℤ), (d : ℤ), (t : ℤ), (x : ℤ), (y : ℤ), (s : ℤ)] Q
      ((List.range d).flatMap fun j => tmpl (t, x, y, s) o d4 j) (2 + d * 117) (N + 64).size := by
  refine pt_mono (pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := d) (by simp [Atom.ev])
    (stableM_of_hmono hQ) (by simpa using emB_ws) _ (fun _ => 115) _ (fun j hj => emB_pt d4 o d t x y s j N ht hs hj hN))
    (by rw [sum_const_range]) le_rfl

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
