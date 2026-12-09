import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinDefs
set_option autoImplicit false

/-!
* `IsTwin.mono`: weaker bounds, stronger precondition.
* `IsTwin.seq`: two twins one after the other (the precondition kept by the first).
* `shiftP T k e`: `T` (over `k` parameters) run below `e` more bound variables (`run_shiftP`).
* `IsTwin.loop`: a twin over the parameters and an index, run for every index below a parameter.
* `matP`: run a program, copy what it wrote to the heap, discard it from the output, and run a body
  with its length and heap address bound (`run_matP`, `work_matP`, `fits_matP`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

section Glue

variable {T T₁ T₂ : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out out₁ out₂ : List ℤ → Mem → List ℤ}
  {W W₁ W₂ B : List ℤ → ℕ}

/-- **Weaker bounds, a stronger precondition, the same output.** -/
theorem IsTwin.mono {pre' : List ℤ → Mem → Prop} {out' : List ℤ → Mem → List ℤ} {W' B' : List ℤ → ℕ}
    (h : IsTwin T k pre out W B) (hpre : ∀ xs m, xs.length = k → pre' xs m → pre xs m)
    (hout : ∀ xs m, xs.length = k → pre' xs m → out xs m = out' xs m)
    (hW : ∀ xs, W xs ≤ W' xs) (hB : ∀ xs, B xs ≤ B' xs) : IsTwin T k pre' out' W' B' where
  ws := h.ws
  run xs m hl hp := by rw [h.run xs m hl (hpre xs m hl hp), hout xs m hl hp]
  work xs m hl hp := (h.work xs m hl (hpre xs m hl hp)).trans (hW xs)
  fits Z xs m hl hp hB' hE hM h1 h2 := by
    have := hW xs
    exact h.fits Z xs m hl (hpre xs m hl hp) ((hB xs).trans hB') hE hM (by omega) (by omega)

/-- **Two twins one after the other.** -/
theorem IsTwin.seq (h₁ : IsTwin T₁ k pre out₁ W₁ B) (h₂ : IsTwin T₂ k pre out₂ W₂ B)
    (hpre : ∀ xs m, xs.length = k → pre xs m → pre xs (T₁.run xs m)) :
    IsTwin (.seq T₁ T₂) k pre (fun xs m => out₁ xs m ++ out₂ xs (T₁.run xs m)) (fun xs => W₁ xs + W₂ xs) B where
  ws := ⟨h₁.ws, h₂.ws⟩
  run xs m hl hp := by
    show (T₂.run xs (T₁.run xs m)).buf = _
    rw [h₂.run xs _ hl (hpre xs m hl hp), h₁.run xs m hl hp, List.append_assoc]
  work xs m hl hp := by
    show T₁.work xs m + T₂.work xs (T₁.run xs m) ≤ _
    have := h₁.work xs m hl hp
    have := h₂.work xs _ hl (hpre xs m hl hp)
    omega
  fits Z xs m hl hp hB hE hM h1 h2 := by
    have w1 := h₁.work xs m hl hp
    obtain ⟨F1, M1⟩ := h₁.fits Z xs m hl hp hB hE hM (by omega) (by omega)
    have l1 := run_len_work T₁ xs m
    have l2 := run_hlen_work T₁ xs m
    obtain ⟨F2, M2⟩ := h₂.fits Z xs _ hl (hpre xs m hl hp) hB hE M1 (by omega) (by omega)
    exact ⟨⟨F1, F2⟩, M2⟩

end Glue

/-! ### Running below more variables -/

/-- The variables `0, …, k - 1`. -/
def idArgs (k : ℕ) : List Atom := (List.range k).map Atom.var

theorem idArgs_length (k : ℕ) : (idArgs k).length = k := by simp [idArgs]

theorem idArgs_ws {k e : ℕ} : ∀ a ∈ idArgs k, a.WS (k + e) := by
  intro a ha
  simp only [idArgs, List.mem_map, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  show i < k + e
  omega

theorem argVals_idArgs {k : ℕ} {xs ys : List ℤ} (hx : xs.length = k) : argVals (xs ++ ys) (idArgs k) = xs := by
  apply List.ext_getElem
  · simp [argVals, idArgs, hx]
  · intro i h1 h2
    simp only [argVals, idArgs, List.getElem_map, List.getElem_range, Atom.ev]
    rw [getD_append_lt (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **`T` (over `k` parameters) run below `e` more bound variables.** -/
def shiftP (T : LProg) (k e : ℕ) : LProg := T.call k (k + e) (idArgs k)

section Shift

variable {k e : ℕ} {xs ys : List ℤ}

theorem run_shiftP (T : LProg) (hx : xs.length = k) (hy : ys.length = e) (m : Mem) :
    (shiftP T k e).run (xs ++ ys) m = T.run xs m := by
  rw [shiftP, run_call (by simp [hx, hy]) (idArgs_length k) idArgs_ws, argVals_idArgs hx]

theorem work_shiftP (T : LProg) (hx : xs.length = k) (hy : ys.length = e) (m : Mem) :
    (shiftP T k e).work (xs ++ ys) m = T.work xs m := by
  rw [shiftP, work_call (by simp [hx, hy]) (idArgs_length k) idArgs_ws, argVals_idArgs hx]

theorem fits_shiftP (T : LProg) (hx : xs.length = k) (hy : ys.length = e) (Z : ℕ) (m : Mem) :
    (shiftP T k e).Fits Z (xs ++ ys) m = T.Fits Z xs m := by
  rw [shiftP, fits_call (by simp [hx, hy]) (idArgs_length k) idArgs_ws, argVals_idArgs hx]

theorem ws_shiftP {T : LProg} (h : T.WS k) : (shiftP T k e).WS (k + e) := by
  have := ws_call (idArgs_length k) (idArgs_ws (k := k) (e := e)) T 0 (by simpa using h)
  simpa [shiftP] using this

end Shift

/-! ### Loops of twins -/

section Loop

variable {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {preB : List ℤ → Mem → Prop}
  {outB : List ℤ → List ℤ} {WB B : List ℤ → ℕ}

theorem loop_run_aux (h : IsTwin T (k + 1) preB (fun ys _ => outB ys) WB B) {xs : List ℤ} (hl : xs.length = k)
    {K : ℕ} (hpre : ∀ m i, pre xs m → i < K → preB (xs ++ [(i : ℤ)]) m)
    (hkeep : ∀ m i, pre xs m → i < K → pre xs (T.run (xs ++ [(i : ℤ)]) m)) :
    ∀ (r i : ℕ) (m : Mem), i + r = K → pre xs m →
      (iterM (fun i m' => T.run (xs ++ [(i : ℤ)]) m') i r m).buf =
        m.buf ++ ((List.range r).flatMap fun j => outB (xs ++ [((i + j : ℕ) : ℤ)])) ∧
      pre xs (iterM (fun i m' => T.run (xs ++ [(i : ℤ)]) m') i r m)
  | 0, _, m, _, hp => ⟨by simp [iterM], hp⟩
  | r + 1, i, m, hir, hp => by
    have hi : i < K := by omega
    obtain ⟨e1, p1⟩ := loop_run_aux h hl hpre hkeep r (i + 1) _ (by omega) (hkeep m i hp hi)
    refine ⟨?_, p1⟩
    rw [iterM, e1, h.run _ m (by simp [hl]) (hpre m i hp hi), List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.append_assoc]
    simp only [Nat.add_zero]
    congr 2
    apply List.flatMap_congr
    intro j _
    congr 3
    omega

theorem loop_work_aux (h : IsTwin T (k + 1) preB (fun ys _ => outB ys) WB B) {xs : List ℤ} (hl : xs.length = k)
    {K Wu : ℕ} (hpre : ∀ m i, pre xs m → i < K → preB (xs ++ [(i : ℤ)]) m)
    (hkeep : ∀ m i, pre xs m → i < K → pre xs (T.run (xs ++ [(i : ℤ)]) m))
    (hWu : ∀ i < K, WB (xs ++ [(i : ℤ)]) ≤ Wu) :
    ∀ (r i : ℕ) (m : Mem), i + r = K → pre xs m →
      iterW (fun i m' => T.run (xs ++ [(i : ℤ)]) m') (fun i m' => T.work (xs ++ [(i : ℤ)]) m') i r m ≤
        r * (Wu + 2)
  | 0, _, _, _, _ => by simp [iterW]
  | r + 1, i, m, hir, hp => by
    have hi : i < K := by omega
    have h1 := loop_work_aux h hl hpre hkeep hWu r (i + 1) _ (by omega) (hkeep m i hp hi)
    have h2 := h.work _ m (by simp [hl]) (hpre m i hp hi)
    have h3 := hWu i hi
    simp only [iterW]
    rw [Nat.succ_mul]
    omega

theorem loop_fits_aux (h : IsTwin T (k + 1) preB (fun ys _ => outB ys) WB B) {xs : List ℤ} (hl : xs.length = k)
    {K Wu Z : ℕ} (hpre : ∀ m i, pre xs m → i < K → preB (xs ++ [(i : ℤ)]) m)
    (hkeep : ∀ m i, pre xs m → i < K → pre xs (T.run (xs ++ [(i : ℤ)]) m))
    (hWu : ∀ i < K, WB (xs ++ [(i : ℤ)]) ≤ Wu) (hBu : ∀ i < K, B (xs ++ [(i : ℤ)]) ≤ Z)
    (hE : EnvB Z xs) (hK : K < 2 ^ Z) :
    ∀ (r i : ℕ) (m : Mem), i + r = K → pre xs m → MemB Z m →
      m.buf.length + r * (Wu + 2) < 2 ^ Z → m.heap.length + r * (Wu + 2) < 2 ^ Z →
      iterF (fun i m' => T.run (xs ++ [(i : ℤ)]) m') (fun i m' => T.Fits Z (xs ++ [(i : ℤ)]) m') i r m ∧
        MemB Z (iterM (fun i m' => T.run (xs ++ [(i : ℤ)]) m') i r m)
  | 0, _, m, _, _, hM, _, _ => ⟨trivial, hM⟩
  | r + 1, i, m, hir, hp, hM, h1, h2 => by
    have hi : i < K := by omega
    have hw := h.work _ m (by simp [hl]) (hpre m i hp hi)
    have hwu := hWu i hi
    rw [Nat.succ_mul] at h1 h2
    obtain ⟨F, M1⟩ := h.fits Z _ m (by simp [hl]) (hpre m i hp hi) (hBu i hi)
      (envB_snoc hE (by omega)) hM (by omega) (by omega)
    have l1 := run_len_work T (xs ++ [(i : ℤ)]) m
    have l2 := run_hlen_work T (xs ++ [(i : ℤ)]) m
    obtain ⟨F', M'⟩ := loop_fits_aux h hl hpre hkeep hWu hBu hE hK r (i + 1) _ (by omega) (hkeep m i hp hi)
      M1 (by omega) (by omega)
    exact ⟨⟨F, F'⟩, M'⟩

/-- **A loop of a twin** over the indices below the parameter `c` (an atom read once): the outputs of
the body at the indices `0, 1, …`, in order. -/
theorem IsTwin.loop (h : IsTwin T (k + 1) preB (fun ys _ => outB ys) WB B) (c : Atom) (hc : c.WS k)
    (K Wu : List ℤ → ℕ) (hK : ∀ xs m, xs.length = k → pre xs m → (c.ev xs).toNat = K xs)
    (hpre : ∀ xs m i, xs.length = k → pre xs m → i < K xs → preB (xs ++ [(i : ℤ)]) m)
    (hkeep : ∀ xs m i, xs.length = k → pre xs m → i < K xs → pre xs (T.run (xs ++ [(i : ℤ)]) m))
    (hWu : ∀ xs m i, xs.length = k → pre xs m → i < K xs → WB (xs ++ [(i : ℤ)]) ≤ Wu xs)
    (Bl : List ℤ → ℕ) (hBl : ∀ xs m i, xs.length = k → pre xs m → i < K xs → B (xs ++ [(i : ℤ)]) ≤ Bl xs) :
    IsTwin (.loop c T) k pre (fun xs _ => (List.range (K xs)).flatMap fun i : ℕ => outB (xs ++ [(i : ℤ)]))
      (fun xs => 2 + K xs * (Wu xs + 2)) Bl where
  ws := ⟨hc, h.ws⟩
  run xs m hl hp := by
    show (iterM (fun i m' => T.run (xs ++ [(i : ℤ)]) m') 0 (c.ev xs).toNat m).buf = _
    rw [hK xs m hl hp]
    have := (loop_run_aux h hl (pre := pre) (K := K xs) (fun m i hp hi => hpre xs m i hl hp hi)
      (fun m i hp hi => hkeep xs m i hl hp hi) (K xs) 0 m (by omega) hp).1
    simpa using this
  work xs m hl hp := by
    show 2 + iterW _ _ 0 (c.ev xs).toNat m ≤ _
    rw [hK xs m hl hp]
    have := loop_work_aux h hl (pre := pre) (K := K xs) (fun m i hp hi => hpre xs m i hl hp hi)
      (fun m i hp hi => hkeep xs m i hl hp hi) (fun i hi => hWu xs m i hl hp hi) (K xs) 0 m (by omega) hp
    omega
  fits Z xs m hl hp hB hE hM h1 h2 := by
    have hKZ : K xs < 2 ^ Z := by
      have : K xs ≤ K xs * (Wu xs + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hpre' := hpre xs m
    obtain ⟨F, M⟩ := loop_fits_aux h hl (pre := pre) (K := K xs) (Wu := Wu xs) (Z := Z)
      (fun m i hp hi => hpre xs m i hl hp hi) (fun m i hp hi => hkeep xs m i hl hp hi)
      (fun i hi => hWu xs m i hl hp hi) (fun i hi => (hBl xs m i hl hp hi).trans hB) hE hKZ (K xs) 0 m
      (by omega) hp hM (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · show iterF _ _ 0 (c.ev xs).toNat m
      rw [hK xs m hl hp]; exact F
    · show MemB Z (iterM _ 0 (c.ev xs).toNat m)
      rw [hK xs m hl hp]; exact M

end Loop

end LP

end IBC

end LinearQuerySynthesis

