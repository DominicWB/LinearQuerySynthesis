import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Defs
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
set_option autoImplicit false

/-! Supporting definitions and lemmas (`getD_snoc_k`, `loopF`, `lt_of_size_le`, `heap_lt`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC


/-! ## A loop with a fixed count and a per-step bound -/

theorem getD_snoc_k {xs : List ℤ} {k : ℕ} (hk : xs.length = k) (x : ℤ) : (xs ++ [x]).getD k 0 = x := by
  subst hk; exact getD_snoc_eq xs x

/-- **A loop of `n` steps**: step `i` writes `f i`, costs at most `wb` and fits at `bB`. -/
theorem loopF {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : TW5.Stable pre) {body : LProg} (n : ℕ) (c : Atom)
    (hc : c.WS k) (hc0 : c.lmax = 0) (hn : ∀ xs m, xs.length = k → pre xs m → (c.ev xs).toNat = n)
    (f : ℕ → List ℤ) (wb bB : ℕ)
    (hb : IsTwin body (k + 1) (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = k ∧ i < n ∧ pre xs m)
      (fun ys _ => f (ys.getD k 0).toNat) (fun _ => wb) (fun _ => bB)) :
    IsTwin (.loop c body) k pre (fun _ _ => (List.range n).flatMap f) (fun _ => 2 + n * (wb + 2))
      (fun _ => bB) := by
  have h := TW5.loopS (B := fun _ => bB) c hc hc0 hS hb
    (fun xs m i hk hp hi => ⟨xs, i, rfl, hk, by rw [hn xs m hk hp] at hi; exact hi, hp⟩)
    (fun _ _ _ _ _ _ => le_refl _)
  refine TW5.weaken h (fun _ _ _ hp => hp) (fun xs m hk hp => ?_) (fun xs m hk hp => ?_)
    (fun _ _ _ _ => le_refl _)
  · simp only [hn xs m hk hp, getD_snoc_k hk, Int.toNat_natCast]
  · simp [hn xs m hk hp]

/-! ## Bounds -/

theorem lt_of_size_le {x Z C : ℕ} (h : x.size + C ≤ Z) : x < 2 ^ Z :=
  lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) (by omega))


theorem heap_lt {m : Mem} {Z : ℕ} (hM : MemB Z m) {a : ℕ} (ha : a < m.heap.length) :
    (m.heap.getD a 0).natAbs < 2 ^ Z :=
  hM.2.1 _ (getD_mem ha)

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
