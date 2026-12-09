import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcLoop

set_option autoImplicit false

/-!
`PH P L Q o W B hs`: `P` at `L` is a point twin (`PT`) writing `o` and appends exactly `hs` to the
heap (`HE`). Combinators: `ph_push`, `ph_bindN` (a value below `2^B`), `ph_bindP` (a value below the
heap length plus the remaining work), `ph_seq` (with a post-condition), `ph_iteT/F`, `ph_hget`,
`ph_hlen`, `ph_loopS` (a loop with an invariant), `ph_exists`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- **A point twin with its heap effect.** -/
def PH (P : LProg) (L : List ℤ) (Q : Mem → Prop) (o : List ℤ) (W B : ℕ) (hs : List ℤ) : Prop :=
  PT P L Q o W B ∧ HE P L Q hs

theorem heap_iterM_inv (f : ℕ → Mem → Mem) (Inv : ℕ → Mem → Prop) (hsf : ℕ → List ℤ) (C : ℕ)
    (hf : ∀ i < C, ∀ m, Inv i m → (f i m).heap = m.heap ++ hsf i)
    (hp : ∀ i < C, ∀ m, Inv i m → Inv (i + 1) (f i m)) :
    ∀ k i m, i + k ≤ C → Inv i m → (iterM f i k m).heap = m.heap ++ (List.range' i k).flatMap hsf
  | 0, i, m, _, _ => by simp [iterM]
  | k + 1, i, m, hk, hm => by
    rw [iterM, heap_iterM_inv f Inv hsf C hf hp k (i + 1) (f i m) (by omega) (hp i (by omega) m hm),
      hf i (by omega) m hm, List.range'_succ, List.flatMap_cons, List.append_assoc]

section PH

variable {L : List ℤ} {Q : Mem → Prop}

theorem ph_mono {P : LProg} {o : List ℤ} {W B W' B' : ℕ} {hs : List ℤ} (h : PH P L Q o W B hs)
    (hW : W ≤ W') (hB : B ≤ B') : PH P L Q o W' B' hs :=
  ⟨pt_mono h.1 hW hB, h.2⟩

theorem ph_eq {P : LProg} {o o' : List ℤ} {W B : ℕ} {hs hs' : List ℤ} (h : PH P L Q o W B hs)
    (eo : o = o') (e : hs = hs') : PH P L Q o' W B hs' := eo ▸ e ▸ h

theorem ph_weak {P : LProg} {Q' : Mem → Prop} {o : List ℤ} {W B : ℕ} {hs : List ℤ}
    (h : PH P L Q o W B hs) (hq : ∀ m, Q' m → Q m) : PH P L Q' o W B hs :=
  ⟨pt_weak h.1 hq, he_weak h.2 hq⟩

theorem ph_push (a : Atom) (ha : a.WS L.length) {x : ℤ} (hx : a.ev L = x) :
    PH (.push a) L Q [] 2 a.lmax [x] :=
  ⟨pt_push a ha, hx ▸ he_push a⟩

theorem ph_bindN (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x : ℕ} {ob : List ℤ} {Wb Bb : ℕ} {hs : List ℤ} (hx : o.app (a.ev L) (b.ev L) = (x : ℤ))
    (hxB : x < 2 ^ Bb) (h : PH body (L ++ [(x : ℤ)]) Q ob Wb Bb hs) :
    PH (.bind o a b body) L Q ob (1 + Wb) Bb hs :=
  ⟨pt_bind o a b ha hb hx h.1 (fun _ _ hB _ _ _ _ => by
      rw [Int.natAbs_natCast]; exact lt_of_lt_of_le hxB (Nat.pow_le_pow_right (by norm_num) hB)),
   he_bind o a b hx h.2⟩

theorem ph_bindP (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x : ℕ} {ob : List ℤ} {Wb Bb : ℕ} {hs : List ℤ} (hx : o.app (a.ev L) (b.ev L) = (x : ℤ))
    (hxP : ∀ m, Q m → x ≤ m.heap.length + Wb) (h : PH body (L ++ [(x : ℤ)]) Q ob Wb Bb hs) :
    PH (.bind o a b body) L Q ob (1 + Wb) Bb hs :=
  ⟨pt_bind o a b ha hb hx h.1 (fun _ m _ _ _ hq h2 => by
      rw [Int.natAbs_natCast]; have := hxP m hq; omega),
   he_bind o a b hx h.2⟩

theorem ph_seq {P P' : LProg} {Q' : Mem → Prop} {o₁ o₂ : List ℤ} {W₁ W₂ B₁ B₂ : ℕ} {h₁ h₂ : List ℤ}
    (e₁ : PH P L Q o₁ W₁ B₁ h₁) (hpost : ∀ m, Q m → Q' (P.run L m)) (e₂ : PH P' L Q' o₂ W₂ B₂ h₂) :
    PH (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) (h₁ ++ h₂) :=
  ⟨pt_seqP e₁.1 hpost e₂.1, fun m hm => by
    show (P'.run L (P.run L m)).heap = _
    rw [e₂.2 _ (hpost m hm), e₁.2 m hm, List.append_assoc]⟩

theorem ph_iteT (cA : Atom) (hc : cA.WS L.length) {p q : LProg} {o : List ℤ} {W B : ℕ} {hs : List ℤ}
    (h0 : cA.ev L ≠ 0) (hp : PH p L Q o W B hs) (hq : q.WS L.length) :
    PH (.ite cA p q) L Q o (1 + W) B hs :=
  ⟨pt_iteT cA hc h0 hp.1 hq, he_iteT cA h0 hp.2⟩

theorem ph_iteF (cA : Atom) (hc : cA.WS L.length) {p q : LProg} {o : List ℤ} {W B : ℕ} {hs : List ℤ}
    (h0 : cA.ev L = 0) (hq : PH q L Q o W B hs) (hp : p.WS L.length) :
    PH (.ite cA p q) L Q o (1 + W) B hs :=
  ⟨pt_iteF cA hc h0 hq.1 hp, he_iteF cA h0 hq.2⟩

theorem ph_hget (a : Atom) (ha : a.WS L.length) {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ}
    {hs : List ℤ} (hx : ∀ m, Q m → m.heap.getD (a.ev L).toNat 0 = x)
    (hadr : ∀ m, Q m → (a.ev L).toNat < m.heap.length) (h : PH body (L ++ [x]) Q ob Wb Bb hs) :
    PH (.hget a body) L Q ob (2 + Wb) Bb hs :=
  ⟨pt_hget a ha hx hadr h.1, he_hget a hx h.2⟩

theorem ph_hlen {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ} {hs : List ℤ}
    (hx : ∀ m, Q m → (m.heap.length : ℤ) = x) (h : PH body (L ++ [x]) Q ob Wb Bb hs) :
    PH (.hlen body) L Q ob (1 + Wb) Bb hs :=
  ⟨pt_hlen hx h.1, he_hlen hx h.2⟩

theorem ph_exists {P : LProg} {ι : Type} {R : ι → Mem → Prop} {o : List ℤ} {W B : ℕ} {hs : List ℤ}
    (j₀ : ι) (h : ∀ j, PH P L (fun m => Q m ∧ R j m) o W B hs) (hR : ∀ m, Q m → ∃ j, R j m) :
    PH P L Q o W B hs :=
  ⟨pt_exists j₀ (fun j => (h j).1) hR, fun m hm => by
    obtain ⟨j, hj⟩ := hR m hm
    exact (h j).2 m ⟨hm, hj⟩⟩

theorem ph_loopS (cA : Atom) (hc : cA.WS L.length) (hcB : cA.lmax = 0) {C : ℕ}
    (hC : (cA.ev L).toNat = C) {body : LProg} (hws : body.WS (L.length + 1))
    (Inv : ℕ → Mem → Prop) (g : ℕ → List ℤ) (Wi : ℕ → ℕ) (Bb : ℕ) (hsf : ℕ → List ℤ)
    (hT : ∀ i < C, PH body (L ++ [(i : ℤ)]) (Inv i) (g i) (Wi i) Bb (hsf i))
    (hpost : ∀ i < C, ∀ m, Inv i m → Inv (i + 1) (body.run (L ++ [(i : ℤ)]) m)) :
    PH (.loop cA body) L (Inv 0) ((List.range C).flatMap g) (2 + ∑ i ∈ Finset.range C, (Wi i + 2)) Bb
      ((List.range C).flatMap hsf) :=
  ⟨pt_loopS cA hc hcB hC hws Inv g Wi Bb (fun i hi => (hT i hi).1) hpost, fun m hm => by
    show (iterM (fun i m' => body.run (L ++ [(i : ℤ)]) m') 0 (cA.ev L).toNat m).heap = _
    rw [hC, heap_iterM_inv _ Inv hsf C (fun i hi m' hm' => (hT i hi).2 m' hm') hpost C 0 m (by omega) hm,
      List.range_eq_range']⟩

/-- A loop whose body keeps a stable fact, with a constant work per step. -/
theorem ph_loopC (cA : Atom) (hc : cA.WS L.length) (hcB : cA.lmax = 0) {C : ℕ}
    (hC : (cA.ev L).toNat = C) (hS : StableM Q) {body : LProg} (hws : body.WS (L.length + 1))
    (g : ℕ → List ℤ) (w Bb : ℕ) (hsf : ℕ → List ℤ)
    (hT : ∀ i < C, PH body (L ++ [(i : ℤ)]) Q (g i) w Bb (hsf i)) :
    PH (.loop cA body) L Q ((List.range C).flatMap g) (2 + C * (w + 2)) Bb ((List.range C).flatMap hsf) :=
  ph_mono (ph_loopS cA hc hcB hC hws (fun _ => Q) g (fun _ => w) Bb hsf hT
    (fun _ _ m hm => hS m _ _ hm)) (le_of_eq (by simp [Finset.sum_const])) le_rfl

end PH

end TW5

end LP

end IBC

end LinearQuerySynthesis

