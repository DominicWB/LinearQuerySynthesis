import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Expl
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.IdPort

set_option autoImplicit false

/-! # Gram-power program components (supporting `powers_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- The table of the `i`-th power's input port (level 21). -/
def powTbl : LProg :=
  .ite (.var 17) (pofP.call 7 21 [.var 20, .var 15, .var 5, .var 6, .var 11, .var 11, .var 10])
    (idPortP.call 4 21 [.var 5, .var 1, .var 2, .var 4])

/-- The gate call (level 24). -/
def powGate (TL : LProg) : LProg :=
  (gateP TL).call 11 24 [.var 19, .var 1, .var 5, .var 6, .var 11, .var 11, .var 11, .var 23, .var 8, .var 9, .var 7]

def powBody (TL : LProg) : LProg :=
  .bind .mul (.var 17) (.var 16) (.bind .add (.var 0) (.var 18) (.bind .monus (.var 19) (.var 16)
    (matP 21 (shiftP powTbl 21 1) (powGate TL))))

def powersP (TL : LProg) : LProg :=
  .bind .add (.var 4) (.var 4) (.bind .mul (.var 6) (.var 6) (.bind .add (.var 12) (.var 12)
    (.bind .mul (.var 13) (.var 5) (.bind .add (.var 14) (.var 7) (.bind .add (.var 15) (.lit 1)
      (.loop (.var 3) (powBody TL)))))))

section
variable (TL : LProg) (CL : ℕ) (hL : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ),
      (∀ g ∈ gs, g.Reads top) →
      IsTwin TL 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => CL * (pins.length + gs.length + 1)) (fun _ => (b + top).size + CL))
  (K : Kernel) (d base z o u : ℕ) (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ)
  (hR : ∀ g ∈ K.gs, g.Reads (K.p + K.gs.length))

/-- The memory facts. -/
abbrev powQ : Mem → Prop := fun m =>
  HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K))

/-- The parameters and the six derived values. -/
abbrev powL : List ℤ :=
  [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (d : ℤ), (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ),
    (aA : ℤ), (aG : ℤ), (aT : ℤ), ((d + d : ℕ) : ℤ), ((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ),
    ((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ),
    (((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ),
    (((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length : ℕ) : ℤ),
    (((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length + 1 : ℕ) : ℤ)]

theorem cost_eq : (K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length + 1 = K.cost := by
  simp only [Kernel.cost, Kernel.p, BilinearEmit.cells]; ring

/-- The parameters of the table and gate of the `i`-th power. -/
abbrev powL4 (i : ℕ) : List ℤ :=
  powL K d base z o u aA aG aT ++ [(i : ℤ)] ++ [((i * K.cost : ℕ) : ℤ)] ++ [((base + i * K.cost : ℕ) : ℤ)] ++
    [((base + i * K.cost - K.cost : ℕ) : ℤ)]

/-- The input port of the `i`-th power. -/
abbrev powIn (i : ℕ) : Port (d + d) (d + d) :=
  if i = 0 then idP K z o (d := d) else portOf K (base + (i - 1) * K.cost) H H

theorem pow_tbl (i : ℕ) :
    IsTwin powTbl 21 (PE (powL4 K d base z o u aA aG aT i) (powQ K d A aA aG aT))
      (fun _ _ => encPort K.W (powIn K d base z o H i))
      (fun _ => 1 + max (24 * ((d + d + 1) * (d + d + 1) * (K.W + 1))) (80 * ((d + 1) ^ 2 * (K.W + 1))))
      (fun _ => max (base + i * K.cost - K.cost + (K.p + K.gs.length)).size 0) := by
  have h1 := callE (k := 21) (pre := fun xs m => PE (powL4 K d base z o u aA aG aT i)
      (powQ K d A aA aG aT) xs m ∧ (Atom.var 17).ev (powL4 K d base z o u aA aG aT i) ≠ 0)
    ((portOf_prog (base + i * K.cost - K.cost) (K.p + K.gs.length) K.W (K.k ^ K.h) (d + d) (d + d) (kOut K) aT
      H H)) [.var 20, .var 15, .var 5, .var 6, .var 11, .var 11, .var 10] rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev, Kernel.p, BilinearEmit.cells, two_mul, add_mul]) (fun _ h => h.1.2.2.2)
    (fun _ _ h => h.1.1) (by simp [TW5.argsLmax, Atom.lmax])
  have h2 := callE (k := 21) (Q' := fun _ => True) (pre := fun xs m => PE (powL K d base z o u aA aG aT ++
      [(i : ℤ), ((i * K.cost : ℕ) : ℤ), ((base + i * K.cost : ℕ) : ℤ), ((base + i * K.cost - K.cost : ℕ) : ℤ)])
      (powQ K d A aA aG aT) xs m ∧ (Atom.var 17).ev (powL4 K d base z o u aA aG aT i) = 0)
    ((idPort_prog K.W z o d).mono (fun _ _ _ h => h.1) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl))
    [.var 5, .var 1, .var 2, .var 4] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial)
    (fun _ _ h => h.1.1) (by simp [TW5.argsLmax, Atom.lmax])
  have h := iteE (.var 17) (by simp [Atom.WS]) h1 h2
  refine h.mono (fun _ _ _ hp => hp) ?_ (fun _ => ?_) (fun _ => ?_)
  · intro xs m _ _
    by_cases hi : i = 0
    · subst hi; simp [Atom.ev, powIn]
    · have hev : (Atom.var 17).ev (powL4 K d base z o u aA aG aT i) ≠ 0 := by
        simp [Atom.ev, hi]
      simp only [ne_eq, hev, not_false_eq_true, ite_true, powIn, hi, ite_false]
      rw [portOf_eq]
      have : base + i * K.cost - K.cost = base + (i - 1) * K.cost := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        simp [Nat.succ_mul]; omega
      rw [this]
  · simp only [max_def]; split_ifs <;> omega
  · rfl

theorem lt_pow_size_of_le {v x B : ℕ} (h : v ≤ x) (hB : x.size ≤ B) : v < 2 ^ B :=
  lt_of_le_of_lt h (lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) hB))

/-- The work of the gate call. -/
abbrev powWG : ℕ := 8 * (72 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1))) +
  CL * (K.p + K.gs.length + 1) + 10

/-- The work of the table. -/
abbrev powWT : ℕ := 1 + max (24 * ((d + d + 1) * (d + d + 1) * (K.W + 1))) (80 * ((d + 1) ^ 2 * (K.W + 1)))

/-- The fit width of every step. -/
abbrev powB : ℕ := (base + (u + 1) * K.cost).size + CL + 72

theorem pins_len_eq {a b c : ℕ} (A : Port a b) (B : Port b c) (z' : ℕ) :
    (pins (k := K.k) (h := K.h) K.W z' A B).length = K.p := by
  simp [pins, Kernel.p]

include hL hR in
theorem pow_body (i : ℕ) (hi : i < u) :
    IsTwin (powBody TL) 18 (PE (powL K d base z o u aA aG aT ++ [(i : ℤ)]) (powQ K d A aA aG aT))
      (fun _ _ => encGtL (gate K (base + i * K.cost) z (powIn K d base z o H i) A))
      (fun _ => 1 + (1 + (1 + (8 * powWT K d + powWG CL K + 10)))) (fun _ => powB CL K base u) := by
  have hiu : base + i * K.cost + K.cost ≤ base + (u + 1) * K.cost := by
    have : i * K.cost + K.cost ≤ (u + 1) * K.cost := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hgate : ∀ a, IsTwin (powGate TL) (21 + 3) (PE (powL4 K d base z o u aA aG aT i ++
        [((encPort K.W (powIn K d base z o H i)).length : ℤ),
          ((a + (encPort K.W (powIn K d base z o H i)).length : ℕ) : ℤ), (a : ℤ)])
        (fun m => powQ K d A aA aG aT m ∧ HeapAt m a (encPort K.W (powIn K d base z o H i))))
      (fun _ _ => encGtL (gate K (base + i * K.cost) z (powIn K d base z o H i) A))
      (fun _ => powWG CL K)
      (fun _ => max (max 72 0) (max ((base + i * K.cost + (K.p + K.gs.length)).size + CL) 0)) := by
    intro a
    have hg := gate_core TL CL hL K (d + d) (d + d) (d + d) (base + i * K.cost) z (powIn K d base z o H i) A
      a aA aG hR
    refine (callE hg _ rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun m h => ?_)
      (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax])).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => le_of_eq (by rw [pins_len_eq])) (fun _ => le_rfl)
    exact ⟨h.2.2, h.2.1.1, h.2.1.2.1⟩
  have hm := matE (k := 21) (MS_and MS_heapAt (MS_and MS_heapAt MS_heapAt)) (by simp) (pow_tbl K d base z o u H A aA aG aT i)
    hgate
  have hm' : IsTwin (matP 21 (shiftP powTbl 21 1) (powGate TL)) 21
      (PE (powL4 K d base z o u aA aG aT i) (powQ K d A aA aG aT))
      (fun _ _ => encGtL (gate K (base + i * K.cost) z (powIn K d base z o H i) A))
      (fun _ => 8 * powWT K d + powWG CL K + 10) (fun _ => powB CL K base u) := by
    refine hm.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => ?_)
    have hc : K.cost = K.p + K.gs.length + 1 := rfl
    have e1 : base + i * K.cost - K.cost + (K.p + K.gs.length) ≤ base + (u + 1) * K.cost := by omega
    have e2 : base + i * K.cost + (K.p + K.gs.length) ≤ base + (u + 1) * K.cost := by omega
    have s1 := Nat.size_le_size e1
    have s2 := Nat.size_le_size e2
    simp only [powB]
    exact max_le (max_le (by omega) (by omega)) (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega)))
  have hc1 : K.cost ≤ base + (u + 1) * K.cost := by nlinarith
  refine bindE (k := 18) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := i * K.cost) ?_
    (bindE (k := 19) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := base + i * K.cost) ?_
      (bindE (k := 20) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := base + i * K.cost - K.cost) ?_
        hm' ?_) ?_) ?_
  · show (i : ℤ) * (((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length + 1 : ℕ) : ℤ) = _
    rw [cost_eq]; push_cast; ring
  · show (base : ℤ) + ((i * K.cost : ℕ) : ℤ) = _
    push_cast; ring
  · show max (((base + i * K.cost : ℕ) : ℤ) -
      (((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length + 1 : ℕ) : ℤ)) 0 = _
    rw [cost_eq]; omega
  · left; exact lt_pow_size_of_le (x := base + (u + 1) * K.cost) (by omega) (by simp only [powB]; omega)
  · left; exact lt_pow_size_of_le (x := base + (u + 1) * K.cost) (by omega) (by simp only [powB]; omega)
  · left
    have : i * K.cost ≤ base + i * K.cost := Nat.le_add_left _ _
    exact lt_pow_size_of_le (x := base + (u + 1) * K.cost) (by omega) (by simp only [powB]; omega)

end

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
