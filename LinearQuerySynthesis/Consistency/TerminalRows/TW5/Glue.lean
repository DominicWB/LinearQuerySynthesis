import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinDefs
set_option autoImplicit false

/-! Supporting definitions and lemmas (`heapAt_run`, `heapAt_read`, `heapAt_lt`, `heapAt_drop`, `heapAt_take`, `weaken`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

theorem heapAt_run {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (P : LProg) (env : List ℤ) :
    HeapAt (P.run env m) a l := by
  obtain ⟨t, ht⟩ := run_hprefix P env m
  refine ⟨?_, fun j hj => ?_⟩
  · rw [ht, List.length_append]; have := h.1; omega
  · rw [ht, getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem heapAt_read {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length) :
    m.heap.getD (a + j) 0 = l.getD j 0 := h.2 j hj

theorem heapAt_lt {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length) :
    a + j < m.heap.length := by have := h.1; omega

theorem heapAt_drop {m : Mem} {a : ℕ} {l₁ l₂ : List ℤ} (h : HeapAt m a (l₁ ++ l₂)) :
    HeapAt m (a + l₁.length) l₂ := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h.1; simp only [List.length_append] at this; omega
  · have := h.2 (l₁.length + j) (by simp; omega)
    rw [← Nat.add_assoc] at this
    rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    congr 2; omega

theorem heapAt_take {m : Mem} {a : ℕ} {l₁ l₂ : List ℤ} (h : HeapAt m a (l₁ ++ l₂)) :
    HeapAt m a l₁ := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h.1; simp only [List.length_append] at this; omega
  · rw [h.2 j (by simp; omega), getD_append_lt hj]

/-! ### Weakening and leaves -/

section Comb

variable {k : ℕ}

theorem weaken {T : LProg} {pre pre' : List ℤ → Mem → Prop}
    {out out' : List ℤ → Mem → List ℤ} {W W' B B' : List ℤ → ℕ} (h : IsTwin T k pre out W B)
    (hpre : ∀ xs m, xs.length = k → pre' xs m → pre xs m)
    (hout : ∀ xs m, xs.length = k → pre' xs m → out xs m = out' xs m)
    (hW : ∀ xs m, xs.length = k → pre' xs m → W xs ≤ W' xs)
    (hB : ∀ xs m, xs.length = k → pre' xs m → B xs ≤ B' xs) :
    IsTwin T k pre' out' W' B' where
  ws := h.ws
  run xs m hk hp := by rw [← hout xs m hk hp]; exact h.run xs m hk (hpre xs m hk hp)
  work xs m hk hp := (h.work xs m hk (hpre xs m hk hp)).trans (hW xs m hk hp)
  fits Z xs m hk hp hB' hE hM h1 h2 := by
    have := hW xs m hk hp
    exact h.fits Z xs m hk (hpre xs m hk hp) ((hB xs m hk hp).trans hB') hE hM (by omega) (by omega)

theorem skip (pre : List ℤ → Mem → Prop) :
    IsTwin .skip k pre (fun _ _ => []) (fun _ => 0) (fun _ => 0) where
  ws := trivial
  run xs m _ _ := by simp [LProg.run]
  work xs m _ _ := le_refl _
  fits _ _ _ _ _ _ _ hM _ _ := ⟨trivial, hM⟩

theorem lit_lt_of_le {Z : ℕ} {a : Atom} (h : a.lmax ≤ Z) : a.Lit Z :=
  atom_lit_of a (lt_of_le_of_lt h Nat.lt_two_pow_self)

theorem out (a : Atom) (ha : a.WS k) (pre : List ℤ → Mem → Prop) :
    IsTwin (.out a) k pre (fun xs _ => [a.ev xs]) (fun _ => 2) (fun _ => a.lmax) where
  ws := ha
  run _ _ _ _ := rfl
  work _ _ _ _ := le_refl _
  fits Z xs m _ _ hB hE hM h1 _ := by
    have hF : (LProg.out a).Fits Z xs m := by show m.buf.length + 1 < 2 ^ Z; omega
    exact ⟨hF, memB_run _ xs m (lit_lt_of_le hB) hE hM hF⟩

theorem push (a : Atom) (ha : a.WS k) (pre : List ℤ → Mem → Prop) :
    IsTwin (.push a) k pre (fun _ _ => []) (fun _ => 2) (fun _ => a.lmax) where
  ws := ha
  run _ _ _ _ := by simp [LProg.run]
  work _ _ _ _ := le_refl _
  fits Z xs m _ _ hB hE hM _ h2 := by
    have hF : (LProg.push a).Fits Z xs m := by show m.heap.length + 1 < 2 ^ Z; omega
    exact ⟨hF, memB_run _ xs m (lit_lt_of_le hB) hE hM hF⟩

/-! ### Sequencing and binders -/

theorem seq {P Q : LProg} {preP preQ pre : List ℤ → Mem → Prop}
    {outP outQ out : List ℤ → Mem → List ℤ} {WP WQ BP BQ : List ℤ → ℕ}
    (hP : IsTwin P k preP outP WP BP) (hQ : IsTwin Q k preQ outQ WQ BQ)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preP xs m ∧ preQ xs (P.run xs m))
    (hout : ∀ xs m, xs.length = k → pre xs m → out xs m = outP xs m ++ outQ xs (P.run xs m)) :
    IsTwin (.seq P Q) k pre out (fun xs => WP xs + WQ xs) (fun xs => max (BP xs) (BQ xs)) where
  ws := ⟨hP.ws, hQ.ws⟩
  run xs m hk hp := by
    obtain ⟨h1, h2⟩ := hpre xs m hk hp
    show (Q.run xs (P.run xs m)).buf = _
    rw [hQ.run xs _ hk h2, hP.run xs m hk h1, hout xs m hk hp, List.append_assoc]
  work xs m hk hp := by
    obtain ⟨h1, h2⟩ := hpre xs m hk hp
    exact Nat.add_le_add (hP.work xs m hk h1) (hQ.work xs _ hk h2)
  fits Z xs m hk hp hB hE hM hb hh := by
    obtain ⟨h1, h2⟩ := hpre xs m hk hp
    have hw := hP.work xs m hk h1
    have l1 := run_len_work P xs m
    have l2 := run_hlen_work P xs m
    obtain ⟨f1, m1⟩ := hP.fits Z xs m hk h1 (le_of_max_le_left hB) hE hM (by omega) (by omega)
    obtain ⟨f2, m2⟩ := hQ.fits Z xs _ hk h2 (le_of_max_le_right hB) hE m1 (by omega) (by omega)
    exact ⟨⟨f1, f2⟩, m2⟩

theorem bind (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k) {body : LProg}
    {preB pre : List ℤ → Mem → Prop} {outB out : List ℤ → Mem → List ℤ} {WB BB W B : List ℤ → ℕ}
    (hT : IsTwin body (k + 1) preB outB WB BB)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ [o.app (a.ev xs) (b.ev xs)]) m)
    (hout : ∀ xs m, xs.length = k → pre xs m → out xs m = outB (xs ++ [o.app (a.ev xs) (b.ev xs)]) m)
    (hW : ∀ xs m, xs.length = k → pre xs m → 1 + WB (xs ++ [o.app (a.ev xs) (b.ev xs)]) ≤ W xs)
    (hB : ∀ xs m, xs.length = k → pre xs m → BB (xs ++ [o.app (a.ev xs) (b.ev xs)]) ≤ B xs)
    (hv : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z →
      (o.app (a.ev xs) (b.ev xs)).natAbs < 2 ^ Z) :
    IsTwin (.bind o a b body) k pre out W B where
  ws := ⟨ha, hb, hT.ws⟩
  run xs m hk hp := by
    show (body.run (xs ++ [_]) m).buf = _
    rw [hT.run _ m (by simp [hk]) (hpre xs m hk hp), hout xs m hk hp]
  work xs m hk hp := by
    show 1 + body.work (xs ++ [_]) m ≤ _
    have := hT.work _ m (by simp [hk]) (hpre xs m hk hp)
    have := hW xs m hk hp
    omega
  fits Z xs m hk hp hBZ hE hM h1 h2 := by
    have hval := hv Z xs m hk hp hBZ hE hM h1 h2
    have hw := hW xs m hk hp
    obtain ⟨f, mm⟩ := hT.fits Z _ m (by simp [hk]) (hpre xs m hk hp) ((hB xs m hk hp).trans hBZ)
      (envB_snoc hE hval) hM (by omega) (by omega)
    exact ⟨⟨hval, f⟩, mm⟩

theorem hget (a : Atom) (ha : a.WS k) {body : LProg}
    {preB pre : List ℤ → Mem → Prop} {outB out : List ℤ → Mem → List ℤ} {WB BB W B : List ℤ → ℕ}
    (hT : IsTwin body (k + 1) preB outB WB BB)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ [m.heap.getD (a.ev xs).toNat 0]) m)
    (hout : ∀ xs m, xs.length = k → pre xs m → out xs m = outB (xs ++ [m.heap.getD (a.ev xs).toNat 0]) m)
    (hW : ∀ xs m, xs.length = k → pre xs m → 2 + WB (xs ++ [m.heap.getD (a.ev xs).toNat 0]) ≤ W xs)
    (hB : ∀ xs m, xs.length = k → pre xs m → BB (xs ++ [m.heap.getD (a.ev xs).toNat 0]) ≤ B xs)
    (hadr : ∀ xs m, xs.length = k → pre xs m → (a.ev xs).toNat < m.heap.length) :
    IsTwin (.hget a body) k pre out W B where
  ws := ⟨ha, hT.ws⟩
  run xs m hk hp := by
    show (body.run (xs ++ [_]) m).buf = _
    rw [hT.run _ m (by simp [hk]) (hpre xs m hk hp), hout xs m hk hp]
  work xs m hk hp := by
    show 2 + body.work (xs ++ [_]) m ≤ _
    have := hT.work _ m (by simp [hk]) (hpre xs m hk hp)
    have := hW xs m hk hp
    omega
  fits Z xs m hk hp hBZ hE hM h1 h2 := by
    have hw := hW xs m hk hp
    obtain ⟨f, mm⟩ := hT.fits Z _ m (by simp [hk]) (hpre xs m hk hp) ((hB xs m hk hp).trans hBZ)
      (envB_snoc hE (getD_lt_of hM.2.1 _)) hM (by omega) (by omega)
    exact ⟨⟨hadr xs m hk hp, f⟩, mm⟩

theorem hlen {body : LProg}
    {preB pre : List ℤ → Mem → Prop} {outB out : List ℤ → Mem → List ℤ} {WB BB W B : List ℤ → ℕ}
    (hT : IsTwin body (k + 1) preB outB WB BB)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ [(m.heap.length : ℤ)]) m)
    (hout : ∀ xs m, xs.length = k → pre xs m → out xs m = outB (xs ++ [(m.heap.length : ℤ)]) m)
    (hW : ∀ xs m, xs.length = k → pre xs m → 1 + WB (xs ++ [(m.heap.length : ℤ)]) ≤ W xs)
    (hB : ∀ xs m, xs.length = k → pre xs m → BB (xs ++ [(m.heap.length : ℤ)]) ≤ B xs) :
    IsTwin (.hlen body) k pre out W B where
  ws := hT.ws
  run xs m hk hp := by
    show (body.run (xs ++ [_]) m).buf = _
    rw [hT.run _ m (by simp [hk]) (hpre xs m hk hp), hout xs m hk hp]
  work xs m hk hp := by
    show 1 + body.work (xs ++ [_]) m ≤ _
    have := hT.work _ m (by simp [hk]) (hpre xs m hk hp)
    have := hW xs m hk hp
    omega
  fits Z xs m hk hp hBZ hE hM h1 h2 := by
    have hw := hW xs m hk hp
    exact hT.fits Z _ m (by simp [hk]) (hpre xs m hk hp) ((hB xs m hk hp).trans hBZ)
      (envB_snoc hE (by simpa using hM.2.2.2)) hM (by omega) (by omega)

theorem ite (c : Atom) (hc : c.WS k) {p q : LProg}
    {preP preQ pre : List ℤ → Mem → Prop} {outP outQ out : List ℤ → Mem → List ℤ}
    {WP WQ BP BQ W B : List ℤ → ℕ}
    (hP : IsTwin p k preP outP WP BP) (hQ : IsTwin q k preQ outQ WQ BQ)
    (h1 : ∀ xs m, xs.length = k → pre xs m → c.ev xs ≠ 0 →
      preP xs m ∧ out xs m = outP xs m ∧ 1 + WP xs ≤ W xs ∧ BP xs ≤ B xs)
    (h2 : ∀ xs m, xs.length = k → pre xs m → c.ev xs = 0 →
      preQ xs m ∧ out xs m = outQ xs m ∧ 1 + WQ xs ≤ W xs ∧ BQ xs ≤ B xs) :
    IsTwin (.ite c p q) k pre out W B where
  ws := ⟨hc, hP.ws, hQ.ws⟩
  run xs m hk hp := by
    show (if c.ev xs ≠ 0 then p.run xs m else q.run xs m).buf = _
    by_cases h : c.ev xs ≠ 0
    · obtain ⟨a1, a2, -, -⟩ := h1 xs m hk hp h
      rw [ite_eq_left h, hP.run xs m hk a1, a2]
    · obtain ⟨a1, a2, -, -⟩ := h2 xs m hk hp (not_not.1 h)
      rw [ite_eq_right h, hQ.run xs m hk a1, a2]
  work xs m hk hp := by
    show 1 + (if c.ev xs ≠ 0 then p.work xs m else q.work xs m) ≤ _
    by_cases h : c.ev xs ≠ 0
    · obtain ⟨a1, -, a3, -⟩ := h1 xs m hk hp h
      rw [ite_eq_left h]; have := hP.work xs m hk a1; omega
    · obtain ⟨a1, -, a3, -⟩ := h2 xs m hk hp (not_not.1 h)
      rw [ite_eq_right h]; have := hQ.work xs m hk a1; omega
  fits Z xs m hk hp hBZ hE hM hb hh := by
    show (if c.ev xs ≠ 0 then p.Fits Z xs m else q.Fits Z xs m) ∧
      MemB Z (if c.ev xs ≠ 0 then p.run xs m else q.run xs m)
    by_cases h : c.ev xs ≠ 0
    · obtain ⟨a1, -, a3, a4⟩ := h1 xs m hk hp h
      rw [ite_eq_left h, ite_eq_left h]
      exact hP.fits Z xs m hk a1 (a4.trans hBZ) hE hM (by omega) (by omega)
    · obtain ⟨a1, -, a3, a4⟩ := h2 xs m hk hp (not_not.1 h)
      rw [ite_eq_right h, ite_eq_right h]
      exact hQ.fits Z xs m hk a1 (a4.trans hBZ) hE hM (by omega) (by omega)

/-! ### Loops -/

section Loop

variable {body : LProg} {preB : List ℤ → Mem → Prop} {outB : List ℤ → Mem → List ℤ}
  {WB BB : List ℤ → ℕ}

theorem loop_aux (hT : IsTwin body (k + 1) preB outB WB BB) (xs : List ℤ) (hk : xs.length = k)
    (C : ℕ) (Inv : ℕ → Mem → Prop) (g : ℕ → List ℤ)
    (hstep : ∀ i m', i < C → Inv i m' →
      preB (xs ++ [(i : ℤ)]) m' ∧ outB (xs ++ [(i : ℤ)]) m' = g i ∧
      Inv (i + 1) (body.run (xs ++ [(i : ℤ)]) m')) :
    ∀ r i m', i + r = C → Inv i m' →
      (iterM (fun i m' => body.run (xs ++ [(i : ℤ)]) m') i r m').buf =
          m'.buf ++ (List.range' i r).flatMap g ∧
        iterW (fun i m' => body.run (xs ++ [(i : ℤ)]) m') (fun i m' => body.work (xs ++ [(i : ℤ)]) m')
            i r m' ≤ ∑ j ∈ Finset.range r, (WB (xs ++ [((i + j : ℕ) : ℤ)]) + 2)
  | 0, i, m', _, _ => by simp [iterM, iterW]
  | r + 1, i, m', hr, hI => by
    obtain ⟨a1, a2, a3⟩ := hstep i m' (by omega) hI
    obtain ⟨b1, b2⟩ := loop_aux hT xs hk C Inv g hstep r (i + 1) _ (by omega) a3
    have hw := hT.work _ m' (by simp [hk]) a1
    refine ⟨?_, ?_⟩
    · rw [iterM, b1, hT.run _ m' (by simp [hk]) a1, a2, List.range'_succ, List.flatMap_cons,
        List.append_assoc]
    · rw [iterW, Finset.sum_range_succ']
      have e : ∀ j, ((i + (j + 1) : ℕ) : ℤ) = ((i + 1 + j : ℕ) : ℤ) := fun j => by
        congr 1; omega
      simp only [e, Nat.add_zero]
      omega

theorem loop_fits (hT : IsTwin body (k + 1) preB outB WB BB) (xs : List ℤ) (hk : xs.length = k)
    (C : ℕ) (Inv : ℕ → Mem → Prop) (g : ℕ → List ℤ)
    (hstep : ∀ i m', i < C → Inv i m' →
      preB (xs ++ [(i : ℤ)]) m' ∧ outB (xs ++ [(i : ℤ)]) m' = g i ∧
      Inv (i + 1) (body.run (xs ++ [(i : ℤ)]) m'))
    (Z : ℕ) (hE : EnvB Z xs) (hC : C < 2 ^ Z) (hBB : ∀ i < C, BB (xs ++ [(i : ℤ)]) ≤ Z) :
    ∀ r i m', i + r = C → Inv i m' → MemB Z m' →
      m'.buf.length + ∑ j ∈ Finset.range r, (WB (xs ++ [((i + j : ℕ) : ℤ)]) + 2) < 2 ^ Z →
      m'.heap.length + ∑ j ∈ Finset.range r, (WB (xs ++ [((i + j : ℕ) : ℤ)]) + 2) < 2 ^ Z →
      iterF (fun i m' => body.run (xs ++ [(i : ℤ)]) m') (fun i m' => body.Fits Z (xs ++ [(i : ℤ)]) m')
          i r m' ∧ MemB Z (iterM (fun i m' => body.run (xs ++ [(i : ℤ)]) m') i r m')
  | 0, i, m', _, _, hM, _, _ => ⟨trivial, hM⟩
  | r + 1, i, m', hr, hI, hM, hb, hh => by
    obtain ⟨a1, -, a3⟩ := hstep i m' (by omega) hI
    rw [Finset.sum_range_succ'] at hb hh
    have e : ∀ j, ((i + (j + 1) : ℕ) : ℤ) = ((i + 1 + j : ℕ) : ℤ) := fun j => by congr 1; omega
    simp only [e, Nat.add_zero] at hb hh
    have hw := hT.work _ m' (by simp [hk]) a1
    have l1 := run_len_work body (xs ++ [(i : ℤ)]) m'
    have l2 := run_hlen_work body (xs ++ [(i : ℤ)]) m'
    have hiZ : ((i : ℤ)).natAbs < 2 ^ Z := by simp; omega
    obtain ⟨f1, m1⟩ := hT.fits Z _ m' (by simp [hk]) a1 (hBB i (by omega)) (envB_snoc hE hiZ) hM
      (by omega) (by omega)
    obtain ⟨f2, m2⟩ := loop_fits hT xs hk C Inv g hstep Z hE hC hBB r (i + 1) _ (by omega) a3 m1
      (by omega) (by omega)
    exact ⟨⟨f1, f2⟩, m2⟩

end Loop

theorem loop (c : Atom) (hc : c.WS k) {body : LProg} {preB pre : List ℤ → Mem → Prop}
    {outB out : List ℤ → Mem → List ℤ} {WB BB W B : List ℤ → ℕ}
    (hT : IsTwin body (k + 1) preB outB WB BB)
    (Inv : List ℤ → Mem → ℕ → Mem → Prop) (g : List ℤ → ℕ → List ℤ)
    (h0 : ∀ xs m, xs.length = k → pre xs m → Inv xs m 0 m)
    (hstep : ∀ xs m i m', xs.length = k → pre xs m → i < (c.ev xs).toNat → Inv xs m i m' →
      preB (xs ++ [(i : ℤ)]) m' ∧ outB (xs ++ [(i : ℤ)]) m' = g xs i ∧
      Inv xs m (i + 1) (body.run (xs ++ [(i : ℤ)]) m'))
    (hout : ∀ xs m, xs.length = k → pre xs m →
      out xs m = (List.range (c.ev xs).toNat).flatMap (g xs))
    (hW : ∀ xs m, xs.length = k → pre xs m →
      2 + ∑ j ∈ Finset.range (c.ev xs).toNat, (WB (xs ++ [(j : ℤ)]) + 2) ≤ W xs)
    (hB : ∀ xs m i, xs.length = k → pre xs m → i < (c.ev xs).toNat → BB (xs ++ [(i : ℤ)]) ≤ B xs)
    (hcB : c.lmax = 0) :
    IsTwin (.loop c body) k pre out W B where
  ws := ⟨hc, hT.ws⟩
  run xs m hk hp := by
    show (iterM _ 0 (c.ev xs).toNat m).buf = _
    have := (loop_aux hT xs hk _ (Inv xs m) (g xs) (fun i m' hi hI => hstep xs m i m' hk hp hi hI)
      (c.ev xs).toNat 0 m (by omega) (h0 xs m hk hp)).1
    rw [this, hout xs m hk hp, List.range_eq_range']
  work xs m hk hp := by
    show 2 + iterW _ _ 0 (c.ev xs).toNat m ≤ _
    have := (loop_aux hT xs hk _ (Inv xs m) (g xs) (fun i m' hi hI => hstep xs m i m' hk hp hi hI)
      (c.ev xs).toNat 0 m (by omega) (h0 xs m hk hp)).2
    simp only [Nat.zero_add] at this
    have := hW xs m hk hp
    omega
  fits Z xs m hk hp hBZ hE hM hb hh := by
    have hW' := hW xs m hk hp
    have hcl : c.Lit Z := by
      cases c with
      | lit v => exact lit_lt_of_le (by rw [hcB]; omega)
      | var _ => trivial
    have hC := atom_ev_lt' hE hcl
    have hC' : (c.ev xs).toNat < 2 ^ Z := lt_of_le_of_lt (L0.toNat_le_natAbs _) hC
    have := loop_fits hT xs hk _ (Inv xs m) (g xs) (fun i m' hi hI => hstep xs m i m' hk hp hi hI) Z hE
      hC' (fun i hi => (hB xs m i hk hp hi).trans hBZ) (c.ev xs).toNat 0 m (by omega) (h0 xs m hk hp) hM
      (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
    exact this

/-! ### Calls -/

/-- The largest literal among the arguments of a call. -/
def argsLmax (args : List Atom) : ℕ := (args.map Atom.lmax).foldr max 0

theorem le_argsLmax {args : List Atom} {a : Atom} (h : a ∈ args) : a.lmax ≤ argsLmax args := by
  induction args with
  | nil => simp at h
  | cons b l ih =>
    simp only [argsLmax, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with h | h
    · subst h; exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem call {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} (h : IsTwin T k' preT outT WT BT) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS k) (pre : List ℤ → Mem → Prop)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preT (argVals xs args) m) :
    IsTwin (T.call k' k args) k pre (fun xs m => outT (argVals xs args) m)
      (fun xs => WT (argVals xs args)) (fun xs => max (BT (argVals xs args)) (argsLmax args)) where
  ws := by simpa using ws_call hk hargs T 0 (by simpa using h.ws)
  run xs m hk' hp := (h.call hk' hk hargs m (hpre xs m hk' hp)).1
  work xs m hk' hp := (h.call hk' hk hargs m (hpre xs m hk' hp)).2.1
  fits Z xs m hk' hp hB hE hM h1 h2 := by
    refine (h.call hk' hk hargs m (hpre xs m hk' hp)).2.2.2 Z (le_of_max_le_left hB) ?_ hM h1 h2
    intro x hx
    simp only [argVals, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact atom_ev_lt' hE (lit_lt_of_le ((le_argsLmax ha).trans (le_of_max_le_right hB)))

end Comb

end TW5

end LP

end IBC

end LinearQuerySynthesis
