import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Frame

set_option autoImplicit false

/-!
`tab3`: `loop A (loop B (loop C leaf))` over a stable precondition, the leaf writing one value
`g xs i j t`; `tab2` with two loops.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

theorem px_take {ws : List ℤ} {n i : ℕ} (h : i < n) : TW5.px (ws.take n) i = TW5.px ws i := by
  simp [TW5.px, List.getD_eq_getElem?_getD, h]

theorem take_take_le {ws : List ℤ} {k n : ℕ} (h : k ≤ n) : (ws.take n).take k = ws.take k := by
  rw [List.take_take, min_eq_left h]

/-- Precondition of the second level. -/
abbrev LP2 (k : ℕ) (pre : List ℤ → Mem → Prop) (A B : List ℤ → ℕ) : List ℤ → Mem → Prop :=
  LP1 (k + 1) (LP1 k pre A) (fun ys => B (ys.take k))

/-- Precondition of the third level. -/
abbrev LP3 (k : ℕ) (pre : List ℤ → Mem → Prop) (A B C : List ℤ → ℕ) : List ℤ → Mem → Prop :=
  LP1 (k + 2) (LP2 k pre A B) (fun zs => C (zs.take k))

theorem LP2_take {k : ℕ} {pre : List ℤ → Mem → Prop} {A B : List ℤ → ℕ} {ys : List ℤ} {m : Mem}
    (h : LP2 k pre A B ys m) : ys.length = k + 2 := by
  obtain ⟨ws, j, hl, rfl, -, -⟩ := h
  simp [hl]

theorem LP3_len {k : ℕ} {pre : List ℤ → Mem → Prop} {A B C : List ℤ → ℕ} {ys : List ℤ} {m : Mem}
    (h : LP3 k pre A B C ys m) : ys.length = k + 3 := by
  obtain ⟨ws, j, hl, rfl, -, -⟩ := h
  simp [hl]

/-- **Two nested loops, a one-entry leaf.** -/
theorem tab2 {L : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : TW5.Stable pre) (cA cB : Atom)
    (hA : cA.WS k) (hB : cB.WS (k + 1)) (A B : List ℤ → ℕ)
    (eA : ∀ xs m, xs.length = k → pre xs m → (cA.ev xs).toNat = A xs)
    (eB : ∀ ys m, ys.length = k + 1 → LP1 k pre A ys m → (cB.ev ys).toNat = B (ys.take k))
    (g : List ℤ → ℕ → ℕ → ℤ) (c0 : ℕ) (Bl : List ℤ → ℕ)
    (hL : IsTwin L (k + 2) (LP2 k pre A B)
      (fun ws _ => [g (ws.take k) (TW5.px ws k) (TW5.px ws (k + 1))]) (fun _ => c0) (fun ws => Bl (ws.take k))) :
    IsTwin (.loop cA (.loop cB L)) k pre
      (fun xs _ => (List.range (A xs)).flatMap fun i => (List.range (B xs)).flatMap fun j => [g xs i j])
      (fun xs => (c0 + 8) * ((A xs + 1) * (B xs + 1))) Bl := by
  have S1 : TW5.Stable (LP1 k pre A) := LP1_stable hS
  have hL' : IsTwin L (k + 2) (LP1 (k + 1) (LP1 k pre A) (fun ys => B (ys.take k)))
      (fun ws _ => (fun ys j => [g (ys.take k) (TW5.px ys k) j]) (ws.take (k + 1)) (TW5.px ws (k + 1)))
      (fun ws => (fun _ => c0) (ws.take (k + 1))) (fun ws => (fun ys => Bl (ys.take k)) (ws.take (k + 1))) := by
    refine TW5.weaken hL (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_refl _) ?_
    · intro ws m _ _; simp only [take_take_le (Nat.le_succ k), px_take (Nat.lt_succ_self k)]
    · intro ws m _ _; simp only [take_take_le (Nat.le_succ k), le_refl]
  have h1 := loopU (k := k + 1) (f := fun ys j => [g (ys.take k) (TW5.px ys k) j]) (Wu := fun _ => c0)
    (Bu := fun ys => Bl (ys.take k)) S1 cB hB (fun ys => B (ys.take k)) eB hL'
  have h1' : IsTwin (.loop cB L) (k + 1) (LP1 k pre A)
      (fun ys _ => (fun xs i => (List.range (B xs)).flatMap fun j => [g xs i j]) (ys.take k) (TW5.px ys k))
      (fun ys => (fun xs => (c0 + 4) * (B xs + 1)) (ys.take k)) (fun ys => Bl (ys.take k)) := by
    refine TW5.weaken h1 (fun _ _ _ h => h) (fun _ _ _ _ => rfl) ?_ (fun _ _ _ _ => le_refl _)
    intro ys m _ _
    have := wl (a := c0) (X := 1) (K := B (ys.take k)) (Wu := c0) le_rfl (by omega)
    simpa using this
  have h2 := loopU (k := k) (f := fun xs i => (List.range (B xs)).flatMap fun j => [g xs i j])
    (Wu := fun xs => (c0 + 4) * (B xs + 1)) (Bu := Bl) hS cA hA A eA h1'
  refine TW5.weaken h2 (fun _ _ _ h => h) (fun _ _ _ _ => rfl) ?_ (fun _ _ _ _ => le_refl _)
  intro xs m _ _
  have := wl (a := c0 + 4) (X := B xs + 1) (K := A xs) (Wu := (c0 + 4) * (B xs + 1)) (by omega) le_rfl
  calc _ ≤ (c0 + 4 + 4) * ((A xs + 1) * (B xs + 1)) := this
    _ = _ := by ring

/-- **Three nested loops, a one-entry leaf.** -/
theorem tab3 {L : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : TW5.Stable pre) (cA cB cC : Atom)
    (hA : cA.WS k) (hB : cB.WS (k + 1)) (hC : cC.WS (k + 2)) (A B C : List ℤ → ℕ)
    (eA : ∀ xs m, xs.length = k → pre xs m → (cA.ev xs).toNat = A xs)
    (eB : ∀ ys m, ys.length = k + 1 → LP1 k pre A ys m → (cB.ev ys).toNat = B (ys.take k))
    (eC : ∀ zs m, zs.length = k + 2 → LP2 k pre A B zs m → (cC.ev zs).toNat = C (zs.take k))
    (g : List ℤ → ℕ → ℕ → ℕ → ℤ) (c0 : ℕ) (Bl : List ℤ → ℕ)
    (hL : IsTwin L (k + 3) (LP3 k pre A B C)
      (fun ws _ => [g (ws.take k) (TW5.px ws k) (TW5.px ws (k + 1)) (TW5.px ws (k + 2))]) (fun _ => c0)
      (fun ws => Bl (ws.take k))) :
    IsTwin (.loop cA (.loop cB (.loop cC L))) k pre
      (fun xs _ => (List.range (A xs)).flatMap fun i => (List.range (B xs)).flatMap fun j =>
        (List.range (C xs)).flatMap fun t => [g xs i j t])
      (fun xs => (c0 + 12) * ((A xs + 1) * (B xs + 1) * (C xs + 1))) Bl := by
  have S1 : TW5.Stable (LP1 k pre A) := LP1_stable hS
  have S2 : TW5.Stable (LP2 k pre A B) := LP1_stable S1
  have hL' : IsTwin L (k + 2 + 1) (LP1 (k + 2) (LP2 k pre A B) (fun zs => C (zs.take k)))
      (fun ws _ => (fun zs t => [g (zs.take k) (TW5.px zs k) (TW5.px zs (k + 1)) t]) (ws.take (k + 2))
        (TW5.px ws (k + 2)))
      (fun ws => (fun _ => c0) (ws.take (k + 2))) (fun ws => (fun zs => Bl (zs.take k)) (ws.take (k + 2))) := by
    refine TW5.weaken hL (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_refl _) ?_
    · intro ws m _ _
      simp only [take_take_le (by omega : k ≤ k + 2), px_take (by omega : k < k + 2),
        px_take (by omega : k + 1 < k + 2)]
    · intro ws m _ _; simp only [take_take_le (by omega : k ≤ k + 2), le_refl]
  have h1 := loopU (k := k + 2) (f := fun zs t => [g (zs.take k) (TW5.px zs k) (TW5.px zs (k + 1)) t])
    (Wu := fun _ => c0) (Bu := fun zs => Bl (zs.take k)) S2 cC hC (fun zs => C (zs.take k)) eC hL'
  have h1' : IsTwin (.loop cC L) (k + 1 + 1) (LP1 (k + 1) (LP1 k pre A) (fun ys => B (ys.take k)))
      (fun zs _ => (fun ys j => (List.range (C (ys.take k))).flatMap fun t =>
          [g (ys.take k) (TW5.px ys k) j t]) (zs.take (k + 1)) (TW5.px zs (k + 1)))
      (fun zs => (fun ys => (c0 + 4) * (C (ys.take k) + 1)) (zs.take (k + 1)))
      (fun zs => (fun ys => Bl (ys.take k)) (zs.take (k + 1))) := by
    refine TW5.weaken h1 (fun _ _ _ h => h) ?_ ?_ ?_
    · intro zs m _ _
      simp only [take_take_le (Nat.le_succ k), px_take (Nat.lt_succ_self k)]
    · intro zs m _ _
      have := wl (a := c0) (X := 1) (K := C (zs.take k)) (Wu := c0) le_rfl (by omega)
      simpa [take_take_le (Nat.le_succ k)] using this
    · intro zs m _ _; simp only [take_take_le (Nat.le_succ k), le_refl]
  have h2 := loopU (k := k + 1) (f := fun ys j => (List.range (C (ys.take k))).flatMap fun t =>
          [g (ys.take k) (TW5.px ys k) j t]) (Wu := fun ys => (c0 + 4) * (C (ys.take k) + 1))
    (Bu := fun ys => Bl (ys.take k)) S1 cB hB (fun ys => B (ys.take k)) eB h1'
  have h2' : IsTwin (.loop cB (.loop cC L)) (k + 1) (LP1 k pre A)
      (fun ys _ => (fun xs i => (List.range (B xs)).flatMap fun j => (List.range (C xs)).flatMap fun t =>
          [g xs i j t]) (ys.take k) (TW5.px ys k))
      (fun ys => (fun xs => (c0 + 8) * ((B xs + 1) * (C xs + 1))) (ys.take k)) (fun ys => Bl (ys.take k)) := by
    refine TW5.weaken h2 (fun _ _ _ h => h) (fun _ _ _ _ => rfl) ?_ (fun _ _ _ _ => le_refl _)
    intro ys m _ _
    have := wl (a := c0 + 4) (X := C (ys.take k) + 1) (K := B (ys.take k))
      (Wu := (c0 + 4) * (C (ys.take k) + 1)) (by omega) le_rfl
    calc _ ≤ (c0 + 4 + 4) * ((B (ys.take k) + 1) * (C (ys.take k) + 1)) := this
      _ = _ := by ring
  have h3 := loopU (k := k) (f := fun xs i => (List.range (B xs)).flatMap fun j =>
      (List.range (C xs)).flatMap fun t => [g xs i j t]) (Wu := fun xs => (c0 + 8) * ((B xs + 1) * (C xs + 1)))
    (Bu := Bl) hS cA hA A eA h2'
  refine TW5.weaken h3 (fun _ _ _ h => h) (fun _ _ _ _ => rfl) ?_ (fun _ _ _ _ => le_refl _)
  intro xs m _ _
  have := wl (a := c0 + 8) (X := (B xs + 1) * (C xs + 1)) (K := A xs)
    (Wu := (c0 + 8) * ((B xs + 1) * (C xs + 1))) (Nat.one_le_iff_ne_zero.2 (by positivity)) le_rfl
  calc _ ≤ (c0 + 8 + 4) * ((A xs + 1) * ((B xs + 1) * (C xs + 1))) := this
    _ = _ := by ring

theorem flatMap_singleton_map {α : Type*} (l : List α) (f : α → ℤ) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The value bounds of a table read at `aA + ((i b + j) W + t)`. -/
theorem idx_bounds {a b W i j t aA L Z : ℕ} (hi : i < a) (hj : j < b) (ht : t < W) (hL : aA + a * b * W ≤ L)
    (hZ : L < 2 ^ Z) :
    i * b < 2 ^ Z ∧ i * b + j < 2 ^ Z ∧ (i * b + j) * W < 2 ^ Z ∧ (i * b + j) * W + t < 2 ^ Z ∧
      aA + ((i * b + j) * W + t) < 2 ^ Z := by
  have h := idx3_lt hi hj ht
  have : i * b + j ≤ (i * b + j) * W := Nat.le_mul_of_pos_right _ (by omega)
  omega

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
