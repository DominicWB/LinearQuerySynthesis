import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib3
set_option autoImplicit false

/-!
Long chains keep the parameter list as `R.reverse` with `R` a cons list (newest value first), so the
list never becomes a deep nest of appends.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC

section Rev

variable {R : List ℤ} {H : Mem → Prop} {k : ℕ}

theorem bindR (o : Op) (a b : Atom) (ha : a.WS k) (hb' : b.WS k) (hk : R.reverse.length = k) {s : ℤ}
    (hval : o.app (a.ev R.reverse) (b.ev R.reverse) = s) {bV : ℕ}
    (hfit : ∀ Z (m : Mem), H m → bV ≤ Z → EnvB Z R.reverse → MemB Z m → s.natAbs < 2 ^ Z)
    {body : LProg} {out : List ℤ} {wB bB : ℕ}
    (hb : IsTwin body (k + 1) (Pin (s :: R).reverse H) (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (.bind o a b body) k (Pin R.reverse H) (fun _ _ => out) (fun _ => wB + 1) (fun _ => max bB bV) :=
  bindP o a b ha hb' hk hval hfit (rePin (List.reverse_cons (a := s) (as := R)) hb)

theorem hgetR (a : Atom) (ha : a.WS k) (hk : R.reverse.length = k) {s : ℤ}
    (hval : ∀ m, H m → (a.ev R.reverse).toNat < m.heap.length ∧ m.heap.getD (a.ev R.reverse).toNat 0 = s)
    {body : LProg} {out : List ℤ} {wB bB : ℕ}
    (hb : IsTwin body (k + 1) (Pin (s :: R).reverse H) (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (.hget a body) k (Pin R.reverse H) (fun _ _ => out) (fun _ => wB + 2) (fun _ => bB) :=
  hgetP a ha hk hval (rePin (List.reverse_cons (a := s) (as := R)) hb)

theorem letR {T body : LProg} (hH : HM H) {v o : List ℤ} {wT bT wB bB : ℕ}
    (hT : IsTwin T k (Pin R.reverse H) (fun _ _ => v) (fun _ => wT) (fun _ => bT))
    (hb : ∀ a : ℕ, IsTwin body (k + 3) (Pin ((a : ℤ) :: ((a + v.length : ℕ) : ℤ) :: (v.length : ℤ) :: R).reverse
      (fun m => H m ∧ HeapAt m a v)) (fun _ _ => o) (fun _ => wB) (fun _ => bB)) :
    IsTwin (matP k (shiftP T k 1) body) k (Pin R.reverse H) (fun _ _ => o) (fun _ => wT + 7 * v.length + wB + 10)
      (fun _ => max bT bB) :=
  letP hH hT (fun a => rePin (by simp) (hb a))

theorem loopR (hH : HM H) {body : LProg} (n : ℕ) (c : Atom) (hc : c.WS k) (hc0 : c.lmax = 0)
    (hk : R.reverse.length = k) (hn : (c.ev R.reverse).toNat = n) (f : ℕ → List ℤ) (wb bB : ℕ)
    (hws : body.WS (k + 1))
    (hb : ∀ i < n, IsTwin body (k + 1) (Pin ((i : ℤ) :: R).reverse H) (fun _ _ => f i) (fun _ => wb)
      (fun _ => bB)) :
    IsTwin (.loop c body) k (Pin R.reverse H) (fun _ _ => (List.range n).flatMap f) (fun _ => 2 + n * (wb + 2))
      (fun _ => bB) :=
  loopP hH n c hc hc0 hk hn f wb bB hws (fun i hi => rePin (List.reverse_cons (as := R)) (hb i hi))

end Rev

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
