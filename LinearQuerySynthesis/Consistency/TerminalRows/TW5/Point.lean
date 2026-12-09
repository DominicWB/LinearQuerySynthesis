import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
set_option autoImplicit false

/-!
`PT P L Q o W B`: the twin of `P` at the arguments `L` (the precondition `xs = L ∧ Q m`), writing
the constant `o`. For data-dependent programs: the data are fixed outside, the heap facts are `Q`.
Combinators following the program: `pt_outs`, `pt_skip`, `pt_seq`, `pt_bind`, `pt_hget`,
`pt_iteT`, `pt_iteF`, `pt_loop`, `pt_mono`. `getD_snoc`: reading the bound variables.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- **A twin at the argument list `L`.** -/
def PT (P : LProg) (L : List ℤ) (Q : Mem → Prop) (o : List ℤ) (W B : ℕ) : Prop :=
  IsTwin P L.length (fun xs m => xs = L ∧ Q m) (fun _ _ => o) (fun _ => W) (fun _ => B)

/-- **A memory fact kept by every run** (facts about the heap, which only grows). -/
def StableM (Q : Mem → Prop) : Prop := ∀ m (P : LProg) (env : List ℤ), Q m → Q (P.run env m)


section PT

variable {L : List ℤ} {Q : Mem → Prop}

theorem pt_mono {P : LProg} {o : List ℤ} {W B W' B' : ℕ} (h : PT P L Q o W B) (hW : W ≤ W')
    (hB : B ≤ B') : PT P L Q o W' B' :=
  weaken h (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => hW) (fun _ _ _ _ => hB)

theorem pt_eq {P : LProg} {o o' : List ℤ} {W B : ℕ} (h : PT P L Q o W B) (ho : o = o') :
    PT P L Q o' W B := ho ▸ h

theorem pt_outs (as : List Atom) (has : ∀ a ∈ as, a.WS L.length) :
    PT (outs as) L Q (as.map (Atom.ev L)) (2 * as.length) (argsLmax as) :=
  ofFits (outs_ws as has)
    (fun xs m _ hp => by rw [outs_run, hp.1])
    (fun xs m _ _ => (outs_work xs as m).le)
    (fun Z xs m _ _ _ _ _ h1 _ => outs_fits xs as m (by omega))
    (fun _ => (outs_lmax as).le)

theorem pt_skip : PT .skip L Q [] 0 0 := skip _

theorem pt_seq {P P' : LProg} {o₁ o₂ : List ℤ} {W₁ W₂ B₁ B₂ : ℕ} (hS : StableM Q)
    (h₁ : PT P L Q o₁ W₁ B₁) (h₂ : PT P' L Q o₂ W₂ B₂) :
    PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) :=
  seq h₁ h₂ (fun xs m _ hp => ⟨hp, hp.1, hS m P xs hp.2⟩) (fun _ _ _ _ => rfl)

theorem pt_bind (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = x)
    (hT : PT body (L ++ [x]) Q ob Wb Bb)
    (hv : ∀ Z m, Bb ≤ Z → EnvB Z L → MemB Z m → Q m → m.heap.length + (1 + Wb) < 2 ^ Z →
      x.natAbs < 2 ^ Z) :
    PT (.bind o a b body) L Q ob (1 + Wb) Bb := by
  unfold PT at hT
  rw [List.length_append, List.length_singleton] at hT
  refine bind o a b ha hb hT (fun xs m _ hp => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _) (fun Z xs m _ hp hB hE hM _ h2 => ?_)
  · rw [hp.1, hx]; exact ⟨rfl, hp.2⟩
  · rw [hp.1, hx]; rw [hp.1] at hE; exact hv Z m hB hE hM hp.2 h2

theorem pt_hget (a : Atom) (ha : a.WS L.length) {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ}
    (hx : ∀ m, Q m → m.heap.getD (a.ev L).toNat 0 = x)
    (hadr : ∀ m, Q m → (a.ev L).toNat < m.heap.length)
    (hT : PT body (L ++ [x]) Q ob Wb Bb) :
    PT (.hget a body) L Q ob (2 + Wb) Bb := by
  unfold PT at hT
  rw [List.length_append, List.length_singleton] at hT
  refine hget a ha hT (fun xs m _ hp => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _) (fun xs m _ hp => ?_)
  · rw [hp.1, hx m hp.2]; exact ⟨rfl, hp.2⟩
  · rw [hp.1]; exact hadr m hp.2

/-- A twin with a false precondition (the branch not taken). -/
theorem vac {P : LProg} {k : ℕ} {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : P.WS k) :
    IsTwin P k (fun _ _ => False) out W B where
  ws := h
  run _ _ _ hp := hp.elim
  work _ _ _ hp := hp.elim
  fits _ _ _ _ hp := hp.elim

theorem pt_iteT (cA : Atom) (hc : cA.WS L.length) {p q : LProg} {o : List ℤ} {W B : ℕ}
    (h0 : cA.ev L ≠ 0) (hp : PT p L Q o W B) (hq : q.WS L.length) :
    PT (.ite cA p q) L Q o (1 + W) B :=
  ite cA hc hp (vac (out := fun _ _ => o) (W := fun _ => W) (B := fun _ => B) hq)
    (fun _ _ _ h _ => ⟨h, rfl, le_refl _, le_refl _⟩)
    (fun _ _ _ h he => absurd (h.1 ▸ he) h0)

theorem pt_iteF (cA : Atom) (hc : cA.WS L.length) {p q : LProg} {o : List ℤ} {W B : ℕ}
    (h0 : cA.ev L = 0) (hq : PT q L Q o W B) (hp : p.WS L.length) :
    PT (.ite cA p q) L Q o (1 + W) B :=
  ite cA hc (vac (out := fun _ _ => o) (W := fun _ => W) (B := fun _ => B) hp) hq
    (fun _ _ _ h he => absurd (h.1 ▸ he) (not_not.2 h0))
    (fun _ _ _ h _ => ⟨h, rfl, le_refl _, le_refl _⟩)

theorem pt_loop (cA : Atom) (hc : cA.WS L.length) (hcB : cA.lmax = 0) {C : ℕ}
    (hC : (cA.ev L).toNat = C) (hS : StableM Q) {body : LProg} (hws : body.WS (L.length + 1))
    (g : ℕ → List ℤ) (Wi : ℕ → ℕ) (Bb : ℕ)
    (hT : ∀ i < C, PT body (L ++ [(i : ℤ)]) Q (g i) (Wi i) Bb) :
    PT (.loop cA body) L Q ((List.range C).flatMap g) (2 + ∑ i ∈ Finset.range C, (Wi i + 2)) Bb := by
  have ev : ∀ i : ℕ, ((L ++ [(i : ℤ)]).getD L.length 0).toNat = i := fun i => by
    rw [getD_snoc_eq, Int.toNat_natCast]
  have hT' : IsTwin body (L.length + 1) (fun ys m => ∃ i < C, ys = L ++ [(i : ℤ)] ∧ Q m)
      (fun ys _ => g (ys.getD L.length 0).toNat) (fun ys => Wi (ys.getD L.length 0).toNat)
      (fun _ => Bb) :=
    { ws := hws
      run := fun ys m _ => by
        rintro ⟨i, hi, rfl, hq⟩
        rw [ev]; exact (hT i hi).run _ m (by simp) ⟨rfl, hq⟩
      work := fun ys m _ => by
        rintro ⟨i, hi, rfl, hq⟩
        rw [ev]; exact (hT i hi).work _ m (by simp) ⟨rfl, hq⟩
      fits := fun Z ys m _ => by
        rintro ⟨i, hi, rfl, hq⟩ hB hE hM h1 h2
        rw [ev] at h1 h2
        exact (hT i hi).fits Z _ m (by simp) ⟨rfl, hq⟩ hB hE hM h1 h2 }
  refine loop cA hc hT' (fun _ _ _ m' => Q m') (fun _ i => g i) (fun _ _ _ hp => hp.2)
    (fun xs m i m' _ hp hi hq => ⟨⟨i, by rw [hp.1, hC] at hi; exact hi, by rw [hp.1], hq⟩, by rw [hp.1, ev],
      hS m' body _ hq⟩)
    (fun xs m _ hp => by rw [hp.1, hC]) (fun xs m _ hp => ?_) (fun _ _ _ _ _ _ => le_refl _) hcB
  rw [hp.1, hC]
  simp only [ev, le_refl]

end PT

end TW5

end LP

end IBC

end LinearQuerySynthesis

