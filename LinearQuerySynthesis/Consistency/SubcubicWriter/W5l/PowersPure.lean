import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Gate

set_option autoImplicit false

/-!  # Gate lists and output ports of `ComplexGram.powers` and `ComplexGram.plan` -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

section
variable (K : Kernel) {d : ℕ} (base z o : ℕ) (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d))

/-- The identity port (the zeroth power). -/
abbrev idP : Port (d + d) (d + d) :=
  ComplexGram.constP K.W z o (ComplexWire.block (ComplexWire.encode 0 (1 : Matrix (Fin d) (Fin d) QC)))

theorem powers_succ (u : ℕ) : ComplexGram.powers K base z o H A (u + 1) =
    ⟨(ComplexGram.powers K base z o H A u).gs ++ gate K (base + (ComplexGram.powers K base z o H A u).gs.length) z
      (ComplexGram.powers K base z o H A u).out A,
     portOf K (base + (ComplexGram.powers K base z o H A u).gs.length) H H⟩ := rfl

theorem powers_len (u : ℕ) : (ComplexGram.powers K base z o H A u).gs.length = u * K.cost := by
  induction u with
  | zero => simp [ComplexGram.powers]
  | succ u ih =>
    rw [powers_succ, List.length_append, ih, gate_length, Nat.succ_mul]

theorem powers_out' (u : ℕ) :
    (ComplexGram.powers K base z o H A u).out =
      if u = 0 then idP K z o (d := d) else portOf K (base + (u - 1) * K.cost) H H := by
  cases u with
  | zero => rfl
  | succ u =>
    rw [powers_succ, powers_len]
    simp

theorem powers_gs (u : ℕ) : (ComplexGram.powers K base z o H A u).gs =
    (List.range u).flatMap fun i => gate K (base + i * K.cost) z
      (if i = 0 then idP K z o (d := d) else portOf K (base + (i - 1) * K.cost) H H) A := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [powers_succ, powers_len, powers_out', ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

theorem plan_out' (u : ℕ) :
    (ComplexGram.plan K base z o H A u).out =
      if u = 0 then idP K z o (d := d) else portOf K (base + u * K.cost) H H := by
  show (ComplexGram.powers K (base + (gate K base z (fun i j t => A j i t) A).length) z o H
    (portOf K base H H) u).out = _
  rw [powers_out', gate_length]
  rcases u with _ | u
  · rfl
  · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, Nat.succ_mul]
    congr 1
    ring

theorem plan_gs (u : ℕ) : (ComplexGram.plan K base z o H A u).gs =
    gate K base z (fun i j t => A j i t) A ++
      (ComplexGram.powers K (base + K.cost) z o H (portOf K base H H) u).gs := by
  show gate K base z (fun i j t => A j i t) A ++ (ComplexGram.powers K
    (base + (gate K base z (fun i j t => A j i t) A).length) z o H (portOf K base H H) u).gs = _
  rw [gate_length]

end

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
