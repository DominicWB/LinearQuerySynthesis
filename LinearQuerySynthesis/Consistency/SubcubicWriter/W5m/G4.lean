import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G4Word

set_option autoImplicit false

/-! Supporting definitions and lemmas (`rootIn_length`, `pow_bound`, `PL`, `PL_stable`, `L7`, `loop7_twin`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RootTwin

open IBC IBC.LP IBC.LP.TW5

theorem rootIn_length {d : ℕ} (e : ℕ) (X : Exec.QArr d d) : (rootIn e X).length = d * d + d * d := by
  simp [rootIn, List.length_flatMap]
  ring

theorem pow_bound (n C Z : ℕ) (hC : 3 ≤ C) (h : n.size + C ≤ Z) : 8 * n + 8 ≤ 2 ^ Z := by
  have h1 : n < 2 ^ n.size := Nat.lt_size_self n
  have h2 : 2 ^ (n.size + 3) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h2
  omega

/-- Fixed parameters and the words on the heap. -/
def PL (L : List ℤ) (aX : ℕ) (ws : List ℤ) (xs : List ℤ) (m : Mem) : Prop := xs = L ∧ HeapAt m aX ws

theorem PL_stable (L : List ℤ) (aX : ℕ) (ws : List ℤ) : Stable (PL L aX ws) :=
  fun _ _ P env hp => ⟨hp.1, heapAt_run hp.2 P env⟩

section Core

variable (W e d aX : ℕ) (ws : List ℤ) (hws : ws.length = d * d + d * d) (Bc : ℕ) (hBc : 4 ≤ Bc)
  (hv : ∀ Z, Bc ≤ Z → 8 * (2 * d * d + W + e) + 8 ≤ 2 ^ Z)

/-- The parameters after the three bindings of `wordsP`. -/
def L7 : List ℤ := [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ), ((e + 4 : ℕ) : ℤ), ((d * d : ℕ) : ℤ),
  ((d * d + d * d : ℕ) : ℤ)]

include hws hBc in
theorem loop7_twin : IsTwin (.loop (av 6) wordP) 7 (PL (L7 W e d aX) aX ws)
    (fun _ _ => ws.flatMap (bitsOf (e + 4))) (fun _ => 2 + ws.length * (9 + 14 * (e + 4))) (fun _ => Bc) := by
  refine weaken (words_twin ws Bc (by omega)) ?_ ?_ ?_ (fun _ _ _ _ => le_refl _)
  · intro xs m _ hp
    obtain ⟨rfl, hA⟩ := hp
    refine ⟨by simpa [px, L7] using hA, by simp [L7], ?_⟩
    simp [L7, hws]
  · intro xs m _ hp
    obtain ⟨rfl, -⟩ := hp
    have e4 : ((e : ℤ) + 4).toNat = e + 4 := by omega
    simp [px, L7, e4]
  · intro xs m _ hp
    obtain ⟨rfl, -⟩ := hp
    have e4 : ((e : ℤ) + 4).toNat = e + 4 := by omega
    simp [px, L7, e4]

include hws hBc hv in
theorem words4_twin : IsTwin wordsP 4 (PL [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] aX ws)
    (fun _ _ => ws.flatMap (bitsOf (e + 4))) (fun _ => 3 + (2 + ws.length * (9 + 14 * (e + 4))))
    (fun _ => Bc) := by
  have h7 := loop7_twin W e d aX ws hws Bc hBc
  have h6 : IsTwin (.bind .add (av 5) (av 5) (.loop (av 6) wordP)) 6
      (PL [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ), ((e + 4 : ℕ) : ℤ), ((d * d : ℕ) : ℤ)] aX ws)
      (fun _ _ => ws.flatMap (bitsOf (e + 4))) (fun _ => 1 + (2 + ws.length * (9 + 14 * (e + 4))))
      (fun _ => Bc) := by
    refine bind .add (av 5) (av 5) (by show 5 < 6; omega) (by show 5 < 6; omega) h7 ?_ ?_ ?_ ?_ ?_
    · intro xs m _ hp
      obtain ⟨rfl, hA⟩ := hp
      exact ⟨by simp [L7, Op.app, Atom.ev], hA⟩
    · intro _ _ _ _; rfl
    · intro _ _ _ _; exact le_refl _
    · intro _ _ _ _; exact le_refl _
    · intro Z xs m _ hp hBZ _ _ _ _
      obtain ⟨rfl, -⟩ := hp
      have := hv Z hBZ
      have e1 : Op.app .add ((av 5).ev [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ), ((e + 4 : ℕ) : ℤ),
          ((d * d : ℕ) : ℤ)]) ((av 5).ev [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ), ((e + 4 : ℕ) : ℤ),
          ((d * d : ℕ) : ℤ)]) = ((d * d + d * d : ℕ) : ℤ) := by
        simp [Op.app, Atom.ev]
      rw [e1, Int.natAbs_natCast]
      have : d * d ≤ d * d * 1 := by omega
      nlinarith
  have h5 : IsTwin (.bind .mul (av 2) (av 2) (.bind .add (av 5) (av 5) (.loop (av 6) wordP))) 5
      (PL [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ), ((e + 4 : ℕ) : ℤ)] aX ws)
      (fun _ _ => ws.flatMap (bitsOf (e + 4))) (fun _ => 2 + (2 + ws.length * (9 + 14 * (e + 4))))
      (fun _ => Bc) := by
    refine bind .mul (av 2) (av 2) (by show 2 < 5; omega) (by show 2 < 5; omega) h6 ?_ ?_ ?_ ?_ ?_
    · intro xs m _ hp
      obtain ⟨rfl, hA⟩ := hp
      exact ⟨by simp [Op.app, Atom.ev], hA⟩
    · intro _ _ _ _; rfl
    · intro _ _ _ _; omega
    · intro _ _ _ _; exact le_refl _
    · intro Z xs m _ hp hBZ _ _ _ _
      obtain ⟨rfl, -⟩ := hp
      have := hv Z hBZ
      have e1 : Op.app .mul ((av 2).ev [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ), ((e + 4 : ℕ) : ℤ)])
          ((av 2).ev [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ), ((e + 4 : ℕ) : ℤ)]) = ((d * d : ℕ) : ℤ) := by
        simp [Op.app, Atom.ev]
      rw [e1, Int.natAbs_natCast]
      nlinarith
  refine bind .add (av 1) (al 4) (by show 1 < 4; omega) trivial h5 ?_ ?_ ?_ ?_ ?_
  · intro xs m _ hp
    obtain ⟨rfl, hA⟩ := hp
    exact ⟨by simp [Op.app, Atom.ev], hA⟩
  · intro _ _ _ _; rfl
  · intro _ _ _ _; omega
  · intro _ _ _ _; exact le_refl _
  · intro Z xs m _ hp hBZ _ _ _ _
    obtain ⟨rfl, -⟩ := hp
    have := hv Z hBZ
    have e1 : Op.app .add ((av 1).ev [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)]) ((al 4).ev [(W : ℤ), (e : ℤ),
        (d : ℤ), (aX : ℤ)]) = ((e + 4 : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev]
    rw [e1, Int.natAbs_natCast]
    omega

theorem tagLoop_twin (t : ℤ) (ht : t.natAbs ≤ 3) (L : List ℤ) (B : ℕ) (hB : 3 ≤ B) :
    IsTwin (.loop (av 0) (outsP [al t, av 4])) 4 (PL L aX ws)
      (fun xs _ => (List.range ((av 0).ev xs).toNat).flatMap fun i : ℕ =>
        [al t, av 4].map (Atom.ev (xs ++ [(i : ℤ)])))
      (fun xs => 2 + ∑ _j ∈ Finset.range ((av 0).ev xs).toNat, (2 * [al t, av 4].length + 2)) (fun _ => B) := by
  refine loopS (B := fun _ => B) (av 0) (by show 0 < 4; omega) rfl (PL_stable L aX ws)
    (isTwin_outs (pre := fun _ _ => True) (B := fun _ => 3) [al t, av 4] ?_ ?_) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => hB)
  · intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · show 4 < 5; omega
  · intro xs Z hZ a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact lit_lt_of_le (by show t.natAbs ≤ Z; omega)
    · trivial

include hws hBc hv in
/-- **The root core**: `rootP` writes `rootVal W e ws` from the words `ws` on the heap. -/
theorem root_core : IsTwin rootP 4 (PL [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] aX ws)
    (fun _ _ => rootVal W e ws) (fun _ => 17 + 12 * W + ws.length * (9 + 14 * (e + 4))) (fun _ => Bc) := by
  have hS := PL_stable [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] aX ws
  have hA := isTwin_outs (k := 4) (pre := PL [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] aX ws) (B := fun _ => Bc)
    [al 0, al 0, al 1, al 0]
    (by intro a ha
        rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> trivial)
    (by intro xs Z hZ
        have h0 : (al 0).Lit Z := lit_lt_of_le (by show (0 : ℤ).natAbs ≤ Z; simp)
        have h1 : (al 1).Lit Z := lit_lt_of_le (by show (1 : ℤ).natAbs ≤ Z; simp; omega)
        intro a ha
        rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> assumption)
  have h2 := tagLoop_twin aX ws 2 (by norm_num) [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] Bc (by omega)
  have h3 := tagLoop_twin aX ws 3 (by norm_num) [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] Bc (by omega)
  have h4 := words4_twin W e d aX ws hws Bc hBc hv
  refine weaken (seqS hS hA (seqS hS h2 (seqS hS h3 h4))) (fun _ _ _ h => h) ?_ ?_ ?_
  · intro xs m _ hp
    obtain ⟨rfl, -⟩ := hp
    simp [rootVal, Atom.ev, List.getD_eq_getElem?_getD]
  · intro xs m _ hp
    obtain ⟨rfl, -⟩ := hp
    simp [Atom.ev, Finset.sum_const]
    omega
  · intro _ _ _ _
    simp

end Core

/-- **G4, explicit twin (stronger than `rootPorts_twin`).** The program `rootP` writes the encoded
root pins with work `17 + 12 W + 2 d d (9 + 14 (e + 4))` under the width bound `(2dd + W + e).size + 4`. -/
theorem rootPorts_twin_explicit (d W e : ℕ) (X : Exec.QArr d d) (aX : ℕ) :
    IsTwin rootP 4 (fun xs m => xs = [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] ∧ HeapAt m aX (rootIn e X))
      (fun _ _ => encPins (RecordRoot.rootPorts W e X))
      (fun _ => 17 + 12 * W + (d * d + d * d) * (9 + 14 * (e + 4)))
      (fun _ => (2 * d * d + W + e).size + 4) := by
  refine weaken (root_core W e d aX (rootIn e X) (rootIn_length e X) ((2 * d * d + W + e).size + 4) (by omega)
    (fun Z hZ => pow_bound _ 4 Z (by norm_num) hZ)) (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_refl _)
  · intro _ _ _ _
    rw [encPins_rootPorts]
  · intro _ _ _ _
    rw [rootIn_length]

theorem work_le (d W e : ℕ) :
    17 + 12 * W + (d * d + d * d) * (9 + 14 * (e + 4)) ≤ 20 * (RecordRoot.cap d W e + 1) := by
  rw [RecordRoot.length_formula]
  nlinarith [Nat.zero_le (d * d * e), Nat.zero_le (d * d)]

theorem rootP_lmax : rootP.lmax = 4 := rfl

theorem rootP_depth : rootP.depth = 12 := rfl

end RootTwin

end RandomSubcubic

end LinearQuerySynthesis

/-! ## Root-twin target theorems -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RootTwin

open IBC IBC.LP

/--  **G4, twin form**. -/
theorem rootPorts_twin : ∃ (T : LProg) (C : ℕ), ∀ (d W e : ℕ) (X : Exec.QArr d d) (aX : ℕ),
    IsTwin T 4 (fun xs m => xs = [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] ∧ HeapAt m aX (rootIn e X))
      (fun _ _ => encPins (RecordRoot.rootPorts W e X))
      (fun _ => C * (RecordRoot.cap d W e + 1))
      (fun _ => (2 * d * d + W + e).size + C) :=
  ⟨rootP, 20, fun d W e X aX => TW5.weaken (rootPorts_twin_explicit d W e X aX) (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => work_le d W e) (fun _ _ _ _ => by omega)⟩

/--  **G4, machine form**. -/
theorem rootC_machine : ∃ (T : LProg) (c : ℕ), ∀ (d W e : ℕ) (X : Exec.QArr d d) (aX Z : ℕ) (m : Mem)
    (s : St), HeapAt m aX (rootIn e X) → (2 * d * d + W + e).size + c ≤ Z →
    EnvB Z [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] → MemB Z m →
    m.buf.length + c * (RecordRoot.cap d W e + 1) < 2 ^ Z →
    m.heap.length + c * (RecordRoot.cap d W e + 1) < 2 ^ Z →
    Inv [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m s →
    (rootC c Z W e X).val = RecordRoot.rootPorts W e X ∧
      (T.run [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m).buf = m.buf ++ encPins (rootC c Z W e X).val ∧
      Inv [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] (T.run [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m)
        ((LP.comp 4 T).run s).val ∧
      ((LP.comp 4 T).run s).val.out = s.out ∧
      ((LP.comp 4 T).run s).cost ≤ (rootC c Z W e X).cost := by
  refine ⟨rootP, 20, ?_⟩
  intro d W e X aX Z m s hH hZ hE hM h1 h2 hI
  have hTw : IsTwin rootP 4 (fun xs m => xs = [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] ∧ HeapAt m aX (rootIn e X))
      (fun _ _ => encPins (RecordRoot.rootPorts W e X)) (fun _ => 20 * (RecordRoot.cap d W e + 1))
      (fun _ => (2 * d * d + W + e).size + 20) :=
    TW5.weaken (rootPorts_twin_explicit d W e X aX) (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => work_le d W e) (fun _ _ _ _ => by omega)
  have hZ5 : 2 ^ 5 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨i1, i2, -, i4, i5⟩ := GateTwin.twin_machine hTw (xs := [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)])
    (m := m) (s := s) rfl ⟨rfl, hH⟩ hZ (by rw [rootP_lmax]; omega) (by rw [rootP_depth]; omega) hE hM h1 h2 hI
  exact ⟨rfl, i2, i1, i4, i5⟩

end RootTwin

end RandomSubcubic

end LinearQuerySynthesis

