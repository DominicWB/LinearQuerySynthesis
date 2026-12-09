import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgE

set_option autoImplicit false

/-!
* `chain ops body`: the bindings `ops` (one machine operation each), then `body`; `chain_twin` turns a
  twin of `body` into a twin of the chain, its bound values `chainVals ops xs`.
* `litT l`: the literal template `l`; `litT_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP

/-- Bindings, then a body. -/
def chain : List (IBC.Op × Atom × Atom) → LProg → LProg
  | [], body => body
  | (o, a, b) :: rest, body => .bind o a b (chain rest body)

/-- The values bound by the bindings. -/
def chainVals : List (IBC.Op × Atom × Atom) → List ℤ → List ℤ
  | [], _ => []
  | (o, a, b) :: rest, env => o.app (a.ev env) (b.ev env) :: chainVals rest (env ++ [o.app (a.ev env) (b.ev env)])

/-- The bindings are well scoped from depth `k`. -/
def ChainWS : ℕ → List (IBC.Op × Atom × Atom) → Prop
  | _, [] => True
  | k, (_, a, b) :: rest => a.WS k ∧ b.WS k ∧ ChainWS (k + 1) rest

theorem chainVals_length : ∀ (ops : List (IBC.Op × Atom × Atom)) (env : List ℤ), (chainVals ops env).length = ops.length
  | [], _ => rfl
  | (o, a, b) :: rest, env => by simp [chainVals, chainVals_length rest]

theorem take_append_k {xs ys : List ℤ} {k : ℕ} (h : xs.length = k) : (xs ++ ys).take k = xs := by
  subst h; simp

/-- **A chain of bindings.** -/
theorem chain_twin : ∀ (ops : List (IBC.Op × Atom × Atom)) {k : ℕ} {body : LProg} {pre preB : List ℤ → Mem → Prop}
    {outB : List ℤ → Mem → List ℤ} {WB : List ℤ → ℕ} {B : List ℤ → ℕ} {BB : List ℤ → ℕ},
    ChainWS k ops →
    IsTwin body (k + ops.length) preB outB WB BB →
    (∀ xs m, xs.length = k → pre xs m → preB (xs ++ chainVals ops xs) m) →
    (∀ xs m, xs.length = k → pre xs m → BB (xs ++ chainVals ops xs) ≤ B xs) →
    (∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → MemB Z m → ∀ v ∈ chainVals ops xs, v.natAbs < 2 ^ Z) →
    IsTwin (chain ops body) k pre (fun xs m => outB (xs ++ chainVals ops xs) m)
      (fun xs => ops.length + WB (xs ++ chainVals ops xs)) B
  | [], k, body, pre, preB, outB, WB, B, BB, _, hT, hpre, hB, _ => by
    simp only [chain, chainVals, List.append_nil, List.length_nil, Nat.add_zero, Nat.zero_add] at hT hpre hB ⊢
    exact TW5.weaken hT hpre (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _) hB
  | (o, a, b) :: rest, k, body, pre, preB, outB, WB, B, BB, hws, hT, hpre, hB, hv => by
    obtain ⟨ha, hb, hws'⟩ := hws
    have hT' : IsTwin body (k + 1 + rest.length) preB outB WB BB := by
      have e : k + 1 + rest.length = k + ((o, a, b) :: rest).length := by simp; ring
      rw [e]; exact hT
    have ih := chain_twin rest (k := k + 1) (body := body)
      (pre := fun ys m => ∃ xs, ys = xs ++ [o.app (a.ev xs) (b.ev xs)] ∧ xs.length = k ∧ pre xs m)
      (preB := preB) (outB := outB) (WB := WB) (B := fun ys => B (ys.take k)) (BB := BB) hws' hT'
      (by
        rintro ys m - ⟨xs, rfl, hxl, hp⟩
        have := hpre xs m hxl hp
        simpa [chainVals] using this)
      (by
        rintro ys m - ⟨xs, rfl, hxl, hp⟩
        have := hB xs m hxl hp
        simpa [chainVals, take_append_k hxl] using this)
      (by
        rintro Z ys m - ⟨xs, rfl, hxl, hp⟩ hBZ hM v hvm
        rw [take_append_k hxl] at hBZ
        exact hv Z xs m hxl hp hBZ hM v (by simp [chainVals, hvm]))
    refine TW5.bind o a b ha hb ih (pre := pre)
      (out := fun xs m => outB (xs ++ chainVals ((o, a, b) :: rest) xs) m)
      (W := fun xs => ((o, a, b) :: rest).length + WB (xs ++ chainVals ((o, a, b) :: rest) xs)) (B := B)
      (fun xs m hxl hp => ⟨xs, rfl, hxl, hp⟩) (fun xs m hxl hp => by simp [chainVals])
      (fun xs m hxl hp => by simp [chainVals]; omega)
      (fun xs m hxl hp => by simp [take_append_k hxl])
      (fun Z xs m hxl hp hBZ _ hM _ _ => hv Z xs m hxl hp hBZ hM _ (by simp [chainVals]))

/-- The literal template `l`. -/
def litT (l : List ℤ) : LProg := outsP (l.map Atom.lit)

theorem litT_twin {k : ℕ} {pre : List ℤ → Mem → Prop} {B : List ℤ → ℕ} (l : List ℤ)
    (hB : ∀ xs, ∀ v ∈ l, v.natAbs ≤ B xs) :
    IsTwin (litT l) k pre (fun _ _ => l) (fun _ => 2 * l.length) B := by
  have h := isTwin_outs (k := k) (pre := pre) (B := B) (l.map Atom.lit) (by simp [Atom.WS])
    (by
      intro xs Z hZ a ha
      simp only [List.mem_map] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      simp only [Atom.Lit]
      exact lt_of_le_of_lt ((hB xs v hv).trans hZ) Nat.lt_two_pow_self)
  have e : ∀ xs : List ℤ, (l.map Atom.lit).map (Atom.ev xs) = l := fun xs => by
    rw [List.map_map]; exact List.map_id'' (fun _ => rfl) l
  refine h.mono (fun _ _ _ hp => hp) (fun xs _ _ _ => e xs) (fun _ => by simp) (fun _ => le_refl _)

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
