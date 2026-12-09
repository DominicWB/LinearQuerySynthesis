import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.PowersMain

set_option autoImplicit false

/-! # Gram product followed by powers (`plan_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

def planP1 (TL : LProg) : LProg :=
  matP 18 (shiftP (trP.call 4 18 [.var 5, .var 11, .var 11, .var 8]) 18 1)
    ((gateP TL).call 11 21 [.var 0, .var 1, .var 5, .var 6, .var 11, .var 11, .var 11, .var 20, .var 8, .var 9, .var 7])

def planP2 (TL : LProg) : LProg :=
  matP 18 (shiftP (pofP.call 7 18 [.var 0, .var 15, .var 5, .var 6, .var 11, .var 11, .var 10]) 18 1)
    ((powersP TL).call 11 21 [.var 17, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 20, .var 9,
      .var 10])

def planP (TL : LProg) : LProg :=
  .bind .add (.var 4) (.var 4) (.bind .mul (.var 6) (.var 6) (.bind .add (.var 12) (.var 12)
    (.bind .mul (.var 13) (.var 5) (.bind .add (.var 14) (.var 7) (.bind .add (.var 15) (.lit 1)
      (.bind .add (.var 0) (.var 16) (.seq (planP1 TL) (planP2 TL))))))))

section
variable (TL : LProg) (CL : ℕ) (hL : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ),
      (∀ g ∈ gs, g.Reads top) →
      IsTwin TL 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => CL * (pins.length + gs.length + 1)) (fun _ => (b + top).size + CL))
  (K : Kernel) (d base z o u : ℕ) (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ)
  (hR : ∀ g ∈ K.gs, g.Reads (K.p + K.gs.length))

/-- The fit width of the plan. -/
abbrev planB : ℕ := (base + (u + 1) * K.cost).size + 1 + CL + 72

include hL hR in
theorem plan_core :
    IsTwin (planP TL) 11 (PE [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (d : ℤ), (K.W : ℤ),
        ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] (powQ K d A aA aG aT))
      (fun _ _ => encGtL (ComplexGram.plan K base z o H A u).gs)
      (fun _ => 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((8 * (21 * ((d + d + 1) * (d + d + 1) * (K.W + 1))) +
        powWG CL K + 10) + (8 * (24 * ((d + d + 1) * (d + d + 1) * (K.W + 1))) +
        (1 + (1 + (1 + (1 + (1 + (1 + (2 + u * (powWB CL K d + 2)))))))) + 10)))))))))
      (fun _ => planB CL K base u) := by
  have hQ : MS (powQ K d A aA aG aT) := MS_and MS_heapAt (MS_and MS_heapAt MS_heapAt)
  have hW1 : 1 ≤ K.W := K.pos
  have hk1 : 1 ≤ K.k ^ K.h := Nat.one_le_pow _ _ K.hk
  have hp : K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h ≤ K.p := by
    simp only [Kernel.p, BilinearEmit.cells]; nlinarith
  have hc : K.p + K.gs.length + 1 = K.cost := rfl
  have hcB : K.cost ≤ base + (u + 1) * K.cost := by nlinarith
  have hcu : K.cost ≤ (u + 1) * K.cost := Nat.le_mul_of_pos_left _ (by omega)
  have hS2 : (base + K.cost + (u + 1) * K.cost).size ≤ (base + (u + 1) * K.cost).size + 1 := by
    rw [Nat.size_le]
    have h1 := Nat.lt_size_self (base + (u + 1) * K.cost)
    rw [pow_succ]
    have : base + K.cost + (u + 1) * K.cost ≤ 2 * (base + (u + 1) * K.cost) := by nlinarith
    omega
  have hle : ∀ v, v ≤ K.cost → v < 2 ^ planB CL K base u := fun v hv =>
    lt_pow_size_of_le (hv.trans hcB) (by simp only [planB]; omega)
  -- the transposed table, then the Gram product
  have h1 := matE (k := 18) (L := powL K d base z o u aA aG aT ++ [((base + K.cost : ℕ) : ℤ)]) (v := encPort K.W (fun (i : Fin (d + d)) (j : Fin (d + d)) (t : ℕ) => A j i t))
    (out := encGtL (gate K base z (fun i j t => A j i t) A)) hQ (by simp)
    (callE (k := 18) (Q' := fun m => HeapAt m aA (encPort K.W A))
      ((transpose_prog K.W (d + d) (d + d) A aA)) [.var 5, .var 11, .var 11, .var 8] rfl (by simp [Atom.WS])
      (by simp [argVals, Atom.ev]) (fun _ h => h.2.1) (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax]))
    (fun a => (callE (k := 21) (gate_core TL CL hL K (d + d) (d + d) (d + d) base z (fun i j t => A j i t) A a aA aG
      hR) [.var 0, .var 1, .var 5, .var 6, .var 11, .var 11, .var 11, .var 20, .var 8, .var 9, .var 7] rfl
      (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ h => ⟨h.2.2, h.2.1.1, h.2.1.2.1⟩)
      (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax])).mono (W' := fun _ => powWG CL K)
        (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_of_eq (by rw [pins_len_eq])) (fun _ => le_rfl))
  -- the output port of that product, then the powers
  have h2 := matE (k := 18) (L := powL K d base z o u aA aG aT ++ [((base + K.cost : ℕ) : ℤ)]) (v := encPort K.W (portOf K base H H))
    (out := encGtL (ComplexGram.powers K (base + K.cost) z o H (portOf K base H H) u).gs) hQ (by simp)
    ((callE (k := 18) (Q' := fun m => HeapAt m aT (encPort K.W (kOut K)))
      ((portOf_prog base (K.p + K.gs.length) K.W (K.k ^ K.h) (d + d) (d + d) (kOut K) aT H H))
      [.var 0, .var 15, .var 5, .var 6, .var 11, .var 11, .var 10] rfl (by simp [Atom.WS])
      (by simp [argVals, Atom.ev, Kernel.p, BilinearEmit.cells, two_mul, add_mul]) (fun _ h => h.2.2.2)
      (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax])).mono (fun _ _ _ h => h)
      (fun _ _ _ _ => (portOf_eq K (d + d) (d + d) base H H).symm) (fun _ => le_rfl) (fun _ => le_rfl))
    (fun a => callE (k := 21) (powers_core TL CL hL K d (base + K.cost) z o u H (portOf K base H H) a aG aT hR)
      [.var 17, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 20, .var 9, .var 10] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ h => ⟨h.2.2, h.2.1.2.1, h.2.1.2.2⟩)
      (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax]))
  have h12 := (seqE hQ h1 h2).mono (B' := fun _ => planB CL K base u) (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_rfl) (fun _ => by
      have e1 : base + (K.p + K.gs.length) ≤ base + (u + 1) * K.cost := by omega
      have s1 := Nat.size_le_size e1
      simp only [powB, planB]
      omega)
  have hl := bindE (o := .add) (a := .var 0) (b := .var 16) (k := 17) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (v := base + K.cost)
    (by show (base : ℤ) + (((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length + 1 : ℕ) : ℤ) = _
        rw [cost_eq, Nat.cast_add]) h12 (Or.inl (lt_pow_size_of_le (x := base + (u + 1) * K.cost)
        (by nlinarith) (by simp only [planB]; omega)))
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
    rw [plan_gs, encGtL_append]
end

theorem pow_bounds (CL : ℕ) (K : Kernel) (d : ℕ) (H : d + d ≤ K.k ^ K.h) :
    (d + d + 1) * (d + d + 1) * (K.W + 1) ≤ (K.k ^ K.h + 1) ^ 2 * (K.W + 1) ∧
    powWG CL K ≤ 586 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
      3 * (CL * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length)) ∧
    powWB CL K d + 2 ≤ 1400 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
      3 * (CL * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length)) := by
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
  exact ⟨hX1, hWG, by simp only [powWB]; omega⟩

theorem plan_twin' : ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (d base z o u : ℕ) (H : d + d ≤ K.k ^ K.h)
    (A : Port (d + d) (d + d)) (aA aG aT : ℕ), (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 11 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (d : ℤ), (K.W : ℤ),
          ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => encGtL (ComplexGram.plan K base z o H A u).gs)
      (fun _ => C * (u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length))
      (fun _ => (base + (u + 1) * K.cost).size + C) := by
  obtain ⟨TL, CL, hL⟩ := link_twin
  refine ⟨planP TL, 1400 + 3 * CL, fun K d base z o u H A aA aG aT hR =>
    (plan_core TL CL hL K d base z o u H A aA aG aT hR).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => ?_) (fun _ => by simp only [planB]; omega)⟩
  obtain ⟨hX1, hWG, hB⟩ := pow_bounds CL K d H
  have hX : 1 ≤ (K.k ^ K.h + 1) ^ 2 * (K.W + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  generalize powWB CL K d = wb at hB ⊢
  generalize powWG CL K = wg at hWG ⊢
  generalize (d + d + 1) * (d + d + 1) * (K.W + 1) = x1 at hX1 ⊢
  generalize (K.k ^ K.h + 1) ^ 2 * (K.W + 1) = X at hX1 hWG hB hX ⊢
  generalize K.gs.length = g at hWG hB ⊢
  have hu := Nat.mul_le_mul_left u hB
  have e : (1400 + 3 * CL) * (u + 1) * (X + g) =
      u * (1400 * (X + g) + 3 * (CL * (X + g))) + (1400 * (X + g) + 3 * (CL * (X + g))) := by ring
  rw [e]
  omega

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
