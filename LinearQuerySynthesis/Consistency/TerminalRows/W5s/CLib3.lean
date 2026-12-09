import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib2
set_option autoImplicit false

/-!
Inside one instance the parameters of a twin are a known list `E` (heap addresses enter as
universally quantified numbers, `letP`), so a precondition is `Pin E H`: the parameters are `E` and
the memory satisfies the heap condition `H`. Binds, reads, lets and loops extend `E` by the value
they bind; each step is then a statement about explicit lists.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC

/-- A heap condition kept when the heap grows. -/
def HM (H : Mem → Prop) : Prop := ∀ m m' : Mem, (∃ t, m'.heap = m.heap ++ t) → H m → H m'

/-- The parameters are `E` and the memory satisfies `H`. -/
def Pin (E : List ℤ) (H : Mem → Prop) : List ℤ → Mem → Prop := fun ys m => ys = E ∧ H m

theorem HM.pin {H : Mem → Prop} (h : HM H) (E : List ℤ) : Mono (Pin E H) := by
  rintro xs m m' ht ⟨rfl, hH⟩; exact ⟨rfl, h m m' ht hH⟩

theorem HM.and {H : Mem → Prop} (h : HM H) (a : ℕ) (v : List ℤ) : HM (fun m => H m ∧ HeapAt m a v) := by
  rintro m m' ht ⟨h1, h2⟩; exact ⟨h m m' ht h1, heapAt_mono ht h2⟩

theorem hm_heapAt (a : ℕ) (v : List ℤ) : HM (fun m => HeapAt m a v) := fun _ _ ht h => heapAt_mono ht h


section Pinned

variable {E : List ℤ} {H : Mem → Prop} {k : ℕ}

/-- **A heap let** with a pinned body (one body per address). -/
theorem letP {T body : LProg} (hH : HM H) {v o : List ℤ} {wT bT wB bB : ℕ}
    (hT : IsTwin T k (Pin E H) (fun _ _ => v) (fun _ => wT) (fun _ => bT))
    (hb : ∀ a : ℕ, IsTwin body (k + 3) (Pin (E ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => H m ∧ HeapAt m a v)) (fun _ _ => o) (fun _ => wB) (fun _ => bB)) :
    IsTwin (matP k (shiftP T k 1) body) k (Pin E H) (fun _ _ => o) (fun _ => wT + 7 * v.length + wB + 10)
      (fun _ => max bT bB) := by
  have hb' : IsTwin body (k + 3) (ExtL (Pin E H) k v) (fun _ _ => o) (fun _ => wB) (fun _ => bB) := by
    refine TW5.weaken (exPre (pre := fun a ys m => Pin (E ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => H m ∧ HeapAt m a v) ys m) hb) ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
      (fun _ _ _ _ => le_refl _)
    rintro ys m - ⟨xs, a, rfl, -, ⟨rfl, hH'⟩, hA⟩
    exact ⟨a, rfl, hH', hA⟩
  exact letL (hH.pin E) hT hb'

/-- **A scalar bind** with a pinned body (the fit bound may use the memory). -/
theorem bindP (o : Op) (a b : Atom) (ha : a.WS k) (hb' : b.WS k) (hk : E.length = k) {s : ℤ}
    (hval : o.app (a.ev E) (b.ev E) = s) {bV : ℕ}
    (hfit : ∀ Z (m : Mem), H m → bV ≤ Z → EnvB Z E → MemB Z m → s.natAbs < 2 ^ Z)
    {body : LProg} {out : List ℤ} {wB bB : ℕ}
    (hb : IsTwin body (k + 1) (Pin (E ++ [s]) H) (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (.bind o a b body) k (Pin E H) (fun _ _ => out) (fun _ => wB + 1) (fun _ => max bB bV) := by
  refine TW5.bind o a b ha hb' hb (fun xs m _ hp => by rw [hp.1, hval]; exact ⟨rfl, hp.2⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_max_left _ _) ?_
  intro Z xs m _ hp hB hE hM _ _
  obtain ⟨rfl, hH'⟩ := hp
  rw [hval]
  exact hfit Z m hH' (le_of_max_le_right hB) hE hM

/-- A bind whose value is at most a parameter (in absolute value). -/
theorem fit_of_le {s x : ℤ} (hx : x ∈ E) (h : s.natAbs ≤ x.natAbs) :
    ∀ Z (m : Mem), H m → 0 ≤ Z → EnvB Z E → MemB Z m → s.natAbs < 2 ^ Z :=
  fun _ _ _ _ hE _ => lt_of_le_of_lt h (hE x hx)

/-- A bind whose value is bounded by a number of known size. -/
theorem fit_of_size {s : ℤ} {y c : ℕ} (h : s.natAbs ≤ y) :
    ∀ Z (m : Mem), H m → y.size + c ≤ Z → EnvB Z E → MemB Z m → s.natAbs < 2 ^ Z :=
  fun _ _ _ hZ _ _ => lt_pow_of_size h hZ

/-- A bind whose value is a heap address (below the heap length). -/
theorem fit_of_heap {s : ℤ} (h : ∀ m : Mem, H m → s.natAbs < m.heap.length) :
    ∀ Z (m : Mem), H m → 0 ≤ Z → EnvB Z E → MemB Z m → s.natAbs < 2 ^ Z :=
  fun _ m hH _ _ hM => lt_trans (h m hH) hM.2.2.2

/-- **A heap read** with a pinned body. -/
theorem hgetP (a : Atom) (ha : a.WS k) (hk : E.length = k) {s : ℤ}
    (hval : ∀ m, H m → (a.ev E).toNat < m.heap.length ∧ m.heap.getD (a.ev E).toNat 0 = s)
    {body : LProg} {out : List ℤ} {wB bB : ℕ}
    (hb : IsTwin body (k + 1) (Pin (E ++ [s]) H) (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (.hget a body) k (Pin E H) (fun _ _ => out) (fun _ => wB + 2) (fun _ => bB) := by
  refine hgetS a ha (s := s) (fun xs m _ hp => by rw [hp.1]; exact hval m hp.2) ?_
  refine TW5.weaken hb ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)
  rintro ys m - ⟨xs, rfl, -, rfl, hH'⟩
  exact ⟨rfl, hH'⟩

/-- **A loop** with one pinned body per index. -/
theorem loopP (hH : HM H) {body : LProg} (n : ℕ) (c : Atom) (hc : c.WS k) (hc0 : c.lmax = 0) (hk : E.length = k)
    (hn : (c.ev E).toNat = n) (f : ℕ → List ℤ) (wb bB : ℕ) (hws : body.WS (k + 1))
    (hb : ∀ i < n, IsTwin body (k + 1) (Pin (E ++ [(i : ℤ)]) H) (fun _ _ => f i) (fun _ => wb) (fun _ => bB)) :
    IsTwin (.loop c body) k (Pin E H) (fun _ _ => (List.range n).flatMap f) (fun _ => 2 + n * (wb + 2))
      (fun _ => bB) := by
  refine loopC (hH.pin E) n c hc hc0 (fun xs m _ hp => by rw [hp.1]; exact hn) f wb bB ?_
  refine ⟨hws, ?_, ?_, ?_⟩
  · rintro ys m hl ⟨xs, i, rfl, -, hi, rfl, hH'⟩
    rw [getD_snoc_k hk, Int.toNat_natCast]
    exact (hb i hi).run _ m hl ⟨rfl, hH'⟩
  · rintro ys m hl ⟨xs, i, rfl, -, hi, rfl, hH'⟩
    exact (hb i hi).work _ m hl ⟨rfl, hH'⟩
  · rintro Z ys m hl ⟨xs, i, rfl, -, hi, rfl, hH'⟩
    exact (hb i hi).fits Z _ m hl ⟨rfl, hH'⟩

/-- **A call** from a pinned caller. -/
theorem callP {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {v : List ℤ} {wT bT : ℕ}
    (h : IsTwin T k' preT (fun _ _ => v) (fun _ => wT) (fun _ => bT)) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS k) (hpre : ∀ m, H m → preT (argVals E args) m) :
    IsTwin (T.call k' k args) k (Pin E H) (fun _ _ => v) (fun _ => wT) (fun _ => max bT (TW5.argsLmax args)) :=
  callC h args hk hargs (fun xs m _ hp => by rw [hp.1]; exact hpre m hp.2)

/-- **Writes** of atoms from a pinned caller. -/
theorem outsP (as : List Atom) (has : ∀ a ∈ as, a.WS k) :
    IsTwin (TW5.outs as) k (Pin E H) (fun _ _ => as.map (Atom.ev E)) (fun _ => 2 * as.length)
      (fun _ => TW5.argsLmax as) :=
  outsC as has (fun xs m _ hp => by rw [hp.1])

/-- **A branch** on a known value. -/
theorem iteP (c : Atom) (hc : c.WS k) {p q : LProg} {u v : List ℤ} {wp bp wq bq : ℕ}
    (hp : c.ev E ≠ 0 → IsTwin p k (Pin E H) (fun _ _ => u) (fun _ => wp) (fun _ => bp))
    (hq : c.ev E = 0 → IsTwin q k (Pin E H) (fun _ _ => v) (fun _ => wq) (fun _ => bq))
    (hpws : p.WS k) (hqws : q.WS k) :
    IsTwin (.ite c p q) k (Pin E H) (fun _ _ => if c.ev E ≠ 0 then u else v)
      (fun _ => 1 + max wp wq) (fun _ => max bp bq) where
  ws := ⟨hc, hpws, hqws⟩
  run xs m hl hpre := by
    obtain ⟨rfl, hH'⟩ := hpre
    show (if c.ev xs ≠ 0 then p.run xs m else q.run xs m).buf = _
    by_cases h : c.ev xs ≠ 0
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      exact (hp h).run _ m hl ⟨rfl, hH'⟩
    · simp only [h, ↓reduceIte]
      exact (hq (not_not.1 h)).run _ m hl ⟨rfl, hH'⟩
  work xs m hl hpre := by
    obtain ⟨rfl, hH'⟩ := hpre
    show 1 + (if c.ev xs ≠ 0 then p.work xs m else q.work xs m) ≤ _
    by_cases h : c.ev xs ≠ 0
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      have := (hp h).work _ m hl ⟨rfl, hH'⟩
      exact Nat.add_le_add_left (le_trans this (le_max_left _ _)) 1
    · simp only [h, ↓reduceIte]
      have := (hq (not_not.1 h)).work _ m hl ⟨rfl, hH'⟩
      exact Nat.add_le_add_left (le_trans this (le_max_right _ _)) 1
  fits Z xs m hl hpre hB hE hM h1 h2 := by
    obtain ⟨rfl, hH'⟩ := hpre
    show (if c.ev xs ≠ 0 then p.Fits Z xs m else q.Fits Z xs m) ∧
      MemB Z (if c.ev xs ≠ 0 then p.run xs m else q.run xs m)
    by_cases h : c.ev xs ≠ 0
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      have hw : wp ≤ 1 + max wp wq := by have := le_max_left wp wq; omega
      exact (hp h).fits Z _ m hl ⟨rfl, hH'⟩ (le_trans (le_max_left _ _) hB) hE hM
        (by omega) (by omega)
    · simp only [h, ↓reduceIte]
      have hw : wq ≤ 1 + max wp wq := by have := le_max_right wp wq; omega
      exact (hq (not_not.1 h)).fits Z _ m hl ⟨rfl, hH'⟩ (le_trans (le_max_right _ _) hB) hE hM
        (by omega) (by omega)

end Pinned

/-- **Pinning a G0-style twin**: a twin with precondition `xs = v ∧ H m` is one on `Pin v H`. -/
theorem pin_of {T : LProg} {k : ℕ} {v : List ℤ} {H : Mem → Prop} {out : List ℤ} {w b : ℕ}
    (h : IsTwin T k (fun xs m => xs = v ∧ H m) (fun _ _ => out) (fun _ => w) (fun _ => b)) :
    IsTwin T k (Pin v H) (fun _ _ => out) (fun _ => w) (fun _ => b) := h

/-! ## Operation values on natural numbers -/

theorem op_add (x y : ℕ) : Op.app .add (x : ℤ) (y : ℤ) = ((x + y : ℕ) : ℤ) := by simp [Op.app]
theorem op_mul (x y : ℕ) : Op.app .mul (x : ℤ) (y : ℤ) = ((x * y : ℕ) : ℤ) := by simp [Op.app]
theorem op_sub {x y : ℕ} (h : y ≤ x) : Op.app .sub (x : ℤ) (y : ℤ) = ((x - y : ℕ) : ℤ) := by
  simp only [Op.app]; omega
theorem op_monus (x y : ℕ) : Op.app .monus (x : ℤ) (y : ℤ) = ((x - y : ℕ) : ℤ) := by
  simp only [Op.app]; omega
theorem op_min (x y : ℕ) : Op.app .sub (x : ℤ) ((x - y : ℕ) : ℤ) = ((min x y : ℕ) : ℤ) := by
  simp only [Op.app]
  rcases le_total x y with h | h
  · rw [Nat.min_eq_left h]; omega
  · rw [Nat.min_eq_right h]; omega
theorem op_lt (x y : ℕ) : Op.app .lt (x : ℤ) (y : ℤ) = ((if x < y then 1 else 0 : ℕ) : ℤ) := by
  simp only [Op.app]
  by_cases h : x < y
  · simp [h]
  · simp [h]
theorem op_div (x y : ℕ) : Op.app .div (x : ℤ) (y : ℤ) = ((x / y : ℕ) : ℤ) := by
  simp only [Op.app]; rw [Int.natCast_div]
theorem op_mod (x y : ℕ) : Op.app .mod (x : ℤ) (y : ℤ) = ((x % y : ℕ) : ℤ) := by
  simp only [Op.app]; rw [Int.natCast_mod]

/-- A heap cell of an encoded word, at a natural address. -/
theorem hget_encL {m : Mem} {a : ℕ} {X : List ℕ} (h : HeapAt m a (encL X)) {j : ℕ} (hj : j < X.length) :
    (((a + j : ℕ) : ℤ)).toNat < m.heap.length ∧
      m.heap.getD (((a + j : ℕ) : ℤ)).toNat 0 = ((X.getD j 0 : ℕ) : ℤ) := by
  rw [Int.toNat_natCast]; exact ⟨TW5.heapAt_encL_lt h hj, TW5.heapAt_encL h hj⟩

/-- A natural value at most a natural parameter fits. -/
theorem fit_nat {E : List ℤ} {H : Mem → Prop} {x y : ℕ} (hy : (y : ℤ) ∈ E) (h : x ≤ y) :
    ∀ Z (m : Mem), H m → 0 ≤ Z → EnvB Z E → MemB Z m → ((x : ℕ) : ℤ).natAbs < 2 ^ Z :=
  fit_of_le hy (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact h)

/-- A natural address below the heap length fits. -/
theorem fit_addr {E : List ℤ} {H : Mem → Prop} {x : ℕ} (h : ∀ m : Mem, H m → x < m.heap.length) :
    ∀ Z (m : Mem), H m → 0 ≤ Z → EnvB Z E → MemB Z m → ((x : ℕ) : ℤ).natAbs < 2 ^ Z :=
  fit_of_heap (fun m hm => by rw [Int.natAbs_natCast]; exact h m hm)

/-- A natural value below a bound of known size fits. -/
theorem fit_sz {E : List ℤ} {H : Mem → Prop} {x y c : ℕ} (h : x ≤ y) :
    ∀ Z (m : Mem), H m → y.size + c ≤ Z → EnvB Z E → MemB Z m → ((x : ℕ) : ℤ).natAbs < 2 ^ Z :=
  fit_of_size (by rw [Int.natAbs_natCast]; exact h)

/-- **Renaming the parameter list** (to keep it a flat literal). -/
theorem rePin {E E' : List ℤ} {H : Mem → Prop} {T : LProg} {k : ℕ} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (hE : E' = E) (h : IsTwin T k (Pin E' H) out W B) : IsTwin T k (Pin E H) out W B :=
  hE ▸ h

theorem op_mul_int (x y : ℤ) : Op.app .mul x y = x * y := rfl
theorem op_add_int (x y : ℤ) : Op.app .add x y = x + y := rfl
theorem op_sub_int (x y : ℤ) : Op.app .sub x y = x - y := rfl

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

