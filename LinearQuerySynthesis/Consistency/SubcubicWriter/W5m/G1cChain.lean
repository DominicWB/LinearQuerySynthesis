import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cProg

set_option autoImplicit false

/-! Supporting definitions and lemmas (`bindsP`, `chain`, `ChainWS`, `chain_prefix`, `chain_length`, `envB_of_prefix`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5

/-- A chain of bindings. -/
def bindsP : List (Op × Atom × Atom) → LProg → LProg
  | [], body => body
  | (o, a, b) :: ops, body => .bind o a b (bindsP ops body)

/-- The parameters after a chain of bindings. -/
def chain : List ℤ → List (Op × Atom × Atom) → List ℤ
  | xs, [] => xs
  | xs, (o, a, b) :: ops => chain (xs ++ [o.app (a.ev xs) (b.ev xs)]) ops

/-- Every operand of the chain is bound. -/
def ChainWS : ℕ → List (Op × Atom × Atom) → Prop
  | _, [] => True
  | k, (_, a, b) :: ops => a.WS k ∧ b.WS k ∧ ChainWS (k + 1) ops

theorem chain_prefix : ∀ (xs : List ℤ) (ops : List (Op × Atom × Atom)), ∃ t, chain xs ops = xs ++ t
  | xs, [] => ⟨[], by simp [chain]⟩
  | xs, (o, a, b) :: ops => by
    obtain ⟨t, ht⟩ := chain_prefix (xs ++ [o.app (a.ev xs) (b.ev xs)]) ops
    exact ⟨o.app (a.ev xs) (b.ev xs) :: t, by simp [chain, ht]⟩

theorem chain_length : ∀ (xs : List ℤ) (ops : List (Op × Atom × Atom)),
    (chain xs ops).length = xs.length + ops.length
  | xs, [] => by simp [chain]
  | xs, (o, a, b) :: ops => by
    rw [chain, chain_length]; simp; omega

theorem envB_of_prefix {Z : ℕ} {xs t : List ℤ} (h : EnvB Z (xs ++ t)) : EnvB Z xs :=
  fun x hx => h x (List.mem_append_left _ hx)

/-- **A chain of bindings is a twin** when its body is one on the extended parameters. -/
theorem binds_twin : ∀ (ops : List (Op × Atom × Atom)) {k : ℕ} {body : LProg} {preB pre : List ℤ → Mem → Prop}
    {outB out : List ℤ → Mem → List ℤ} {WB BB W B : List ℤ → ℕ},
    ChainWS k ops → IsTwin body (k + ops.length) preB outB WB BB →
    (∀ xs m, xs.length = k → pre xs m → preB (chain xs ops) m ∧ out xs m = outB (chain xs ops) m ∧
      ops.length + WB (chain xs ops) ≤ W xs ∧ BB (chain xs ops) ≤ B xs) →
    (∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m → EnvB Z (chain xs ops)) →
    IsTwin (bindsP ops body) k pre out W B
  | [], k, body, preB, pre, outB, out, WB, BB, W, B, _, hT, hs, _ =>
    weaken hT (fun xs m hk hp => (hs xs m hk hp).1) (fun xs m hk hp => ((hs xs m hk hp).2.1).symm)
      (fun xs m hk hp => by have := (hs xs m hk hp).2.2.1; simp only [List.length_nil] at this; simpa [chain] using this)
      (fun xs m hk hp => (hs xs m hk hp).2.2.2)
  | (o, a, b) :: ops, k, body, preB, pre, outB, out, WB, BB, W, B, hws, hT, hs, hE => by
    obtain ⟨ha, hb, hws'⟩ := hws
    have hT' : IsTwin body (k + 1 + ops.length) preB outB WB BB := by
      have e : k + ((o, a, b) :: ops).length = k + 1 + ops.length := by simp; omega
      rw [e] at hT; exact hT
    let v : List ℤ → ℤ := fun xs => o.app (a.ev xs) (b.ev xs)
    have IH := binds_twin ops (k := k + 1) (body := body) (preB := preB)
      (pre := fun ys m => ys.length = k + 1 ∧ ys = ys.take k ++ [v (ys.take k)] ∧ pre (ys.take k) m)
      (out := fun ys m => out (ys.take k) m) (W := fun ys => W (ys.take k) - 1) (B := fun ys => B (ys.take k))
      hws' hT' ?_ ?_
    · refine bind o a b ha hb IH ?_ ?_ ?_ ?_ ?_
      · intro xs m hk hp
        have e : (xs ++ [v xs]).take k = xs := by simp [hk]
        refine ⟨by simp [hk], ?_, ?_⟩ <;> rw [e]
        · exact hp
      · intro xs m hk _
        show out xs m = out ((xs ++ [v xs]).take k) m
        simp [hk]
      · intro xs m hk hp
        have := (hs xs m hk hp).2.2.1
        show 1 + (W ((xs ++ [v xs]).take k) - 1) ≤ W xs
        simp only [List.take_left' hk, List.length_cons] at this ⊢
        omega
      · intro xs m hk _
        show B ((xs ++ [v xs]).take k) ≤ B xs
        simp [hk]
      · intro Z xs m hk hp hB hEx hM _ _
        have hc := hE Z xs m hk hp hB hEx hM
        obtain ⟨t, ht⟩ := chain_prefix (xs ++ [v xs]) ops
        have hc' : EnvB Z (chain (xs ++ [v xs]) ops) := hc
        rw [ht] at hc'
        exact hc' (v xs) (by simp)
    · intro ys m hk hp
      obtain ⟨_, hy, hp⟩ := hp
      have := hs (ys.take k) m (by simp [hk]) hp
      have hc : chain (ys.take k) ((o, a, b) :: ops) = chain ys ops := by
        show chain (ys.take k ++ [v (ys.take k)]) ops = chain ys ops
        rw [← hy]
      rw [hc] at this
      refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
      have := this.2.2.1
      simp only [List.length_cons] at this
      omega
    · intro Z ys m hk hp hB hEy hM
      obtain ⟨_, hy, hp⟩ := hp
      have hEx : EnvB Z (ys.take k) := by
        rw [hy] at hEy; exact envB_of_prefix hEy
      have := hE Z (ys.take k) m (by simp [hk]) hp hB hEx hM
      have hc : chain (ys.take k) ((o, a, b) :: ops) = chain ys ops := by
        show chain (ys.take k ++ [v (ys.take k)]) ops = chain ys ops
        rw [← hy]
      rwa [hc] at this

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
