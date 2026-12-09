import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Powers

set_option autoImplicit false

/-! # Assembled Gram-power twin (`powers_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

theorem encGtL_flatMap {α : Type*} (l : List α) (f : α → List Gt) :
    encGtL (l.flatMap f) = l.flatMap fun a => encGtL (f a) := by
  simp [encGtL, List.flatMap_assoc]

theorem encGtL_append (l₁ l₂ : List Gt) : encGtL (l₁ ++ l₂) = encGtL l₁ ++ encGtL l₂ := by
  simp [encGtL]

section
variable (TL : LProg) (CL : ℕ) (hL : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ),
      (∀ g ∈ gs, g.Reads top) →
      IsTwin TL 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => CL * (pins.length + gs.length + 1)) (fun _ => (b + top).size + CL))
  (K : Kernel) (d base z o u : ℕ) (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ)
  (hR : ∀ g ∈ K.gs, g.Reads (K.p + K.gs.length))

/-- The work of one power. -/
abbrev powWB : ℕ := 1 + (1 + (1 + (8 * powWT K d + powWG CL K + 10)))

include hL hR in
theorem powers_core :
    IsTwin (powersP TL) 11 (PE [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (d : ℤ), (K.W : ℤ),
        ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] (powQ K d A aA aG aT))
      (fun _ _ => encGtL (ComplexGram.powers K base z o H A u).gs)
      (fun _ => 1 + (1 + (1 + (1 + (1 + (1 + (2 + u * (powWB CL K d + 2))))))))
      (fun _ => powB CL K base u) := by
  have hQ : MS (powQ K d A aA aG aT) := MS_and MS_heapAt (MS_and MS_heapAt MS_heapAt)
  have hW1 : 1 ≤ K.W := K.pos
  have hk1 : 1 ≤ K.k ^ K.h := Nat.one_le_pow _ _ K.hk
  have hp : K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h ≤ K.p := by
    simp only [Kernel.p, BilinearEmit.cells]; nlinarith
  have hcB : K.cost ≤ base + (u + 1) * K.cost := by nlinarith
  have hc : K.p + K.gs.length + 1 = K.cost := rfl
  have hle : ∀ v, v ≤ K.cost → v < 2 ^ powB CL K base u := fun v hv =>
    lt_pow_size_of_le (hv.trans hcB) (by simp only [powB]; omega)
  have hws := (pow_body TL CL hL K d base z o 1 H A aA aG aT hR 0 (by norm_num)).ws
  have hl := loopE (k := 17) hQ (.var 3) (by simp [Atom.WS]) (by simp) u (by simp [Atom.ev]) hws
    (fun i hi => pow_body TL CL hL K d base z o u H A aA aG aT hR i hi)
  refine (bindE (k := 11) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := d + d) ?_
    (bindE (k := 12) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := K.k ^ K.h * K.k ^ K.h) ?_
      (bindE (k := 13) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
        (v := K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) ?_
        (bindE (k := 14) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
          (v := (K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W) ?_
          (bindE (k := 15) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (v := (K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length) ?_
            (bindE (k := 16) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
              (v := (K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length + 1) ?_ hl ?_) ?_) ?_)
              ?_) ?_) ?_).mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl) (fun _ => le_rfl)
  · show (d : ℤ) + (d : ℤ) = _; push_cast; ring
  · show ((K.k ^ K.h : ℕ) : ℤ) * ((K.k ^ K.h : ℕ) : ℤ) = _; push_cast; ring
  · show ((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ) + ((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ) = _; push_cast; ring
  · show ((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ) * (K.W : ℤ) = _; push_cast; ring
  · show (((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ) + (K.gs.length : ℤ) = _
    push_cast; ring
  · show (((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length : ℕ) : ℤ) + 1 = _
    push_cast; ring
  · refine Or.inl (hle _ ?_); exact (cost_eq K).le
  · refine Or.inl (hle _ ?_); rw [← cost_eq]; omega
  · refine Or.inl (hle _ ?_); rw [← cost_eq]; omega
  · refine Or.inl (hle _ ?_); omega
  · refine Or.inl (hle _ ?_); omega
  · refine Or.inl (hle _ ?_)
    have : K.k ^ K.h ≤ K.k ^ K.h * K.k ^ K.h := Nat.le_mul_of_pos_right _ hk1
    omega
  · intro _ _ _ _
    rw [powers_gs, encGtL_flatMap]

theorem powers_twin' : ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (d base z o u : ℕ) (H : d + d ≤ K.k ^ K.h)
    (A : Port (d + d) (d + d)) (aA aG aT : ℕ), (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 11 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (d : ℤ), (K.W : ℤ),
          ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => encGtL (ComplexGram.powers K base z o H A u).gs)
      (fun _ => C * (u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length))
      (fun _ => (base + (u + 1) * K.cost).size + C) := by
  obtain ⟨TL, CL, hL⟩ := link_twin
  refine ⟨powersP TL, 1400 + 3 * CL, fun K d base z o u H A aA aG aT hR =>
    (powers_core TL CL hL K d base z o u H A aA aG aT hR).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => ?_) (fun _ => by simp only [powB]; omega)⟩
  set X := (K.k ^ K.h + 1) ^ 2 * (K.W + 1) with hXd
  set Y := X + K.gs.length
  have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hdk : d + d + 1 ≤ K.k ^ K.h + 1 := by omega
  have hX1 : (d + d + 1) * (d + d + 1) * (K.W + 1) ≤ X := by
    rw [hXd, sq]; exact Nat.mul_le_mul (Nat.mul_le_mul hdk hdk) le_rfl
  have hX2 : (d + 1) ^ 2 * (K.W + 1) ≤ X := by
    rw [hXd, sq, sq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  have hWT : powWT K d ≤ 1 + 80 * X := by
    simp only [powWT]; have := max_le (show 24 * ((d + d + 1) * (d + d + 1) * (K.W + 1)) ≤ 80 * X by omega)
      (show 80 * ((d + 1) ^ 2 * (K.W + 1)) ≤ 80 * X by omega); omega
  have hp : K.p ≤ 2 * X := by
    have e1 : K.k ^ K.h * K.k ^ K.h ≤ (K.k ^ K.h + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have e2 : K.k ^ K.h * K.k ^ K.h * K.W ≤ X := Nat.mul_le_mul e1 (by omega)
    simp only [Kernel.p, BilinearEmit.cells]; rw [Nat.mul_assoc]; omega
  have hWG : powWG CL K ≤ 586 * Y + 3 * (CL * Y) := by
    simp only [powWG]
    have : CL * (K.p + K.gs.length + 1) ≤ CL * (3 * Y) := Nat.mul_le_mul_left _ (by omega)
    rw [show CL * (3 * Y) = 3 * (CL * Y) by ring] at this
    omega
  have hB : powWB CL K d + 2 ≤ 1400 * Y + 3 * (CL * Y) := by simp only [powWB]; omega
  calc 1 + (1 + (1 + (1 + (1 + (1 + (2 + u * (powWB CL K d + 2))))))) ≤ 8 + u * (1400 * Y + 3 * (CL * Y)) := by
        have := Nat.mul_le_mul_left u hB; omega
    _ ≤ (1400 + 3 * CL) * (u + 1) * Y := by
        have : 8 ≤ 1400 * Y := by omega
        nlinarith

end

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
