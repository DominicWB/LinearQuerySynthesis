import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
set_option autoImplicit false

/-! Supporting definitions and lemmas (`L0.ins_run_cost`, `L0.toNat_le_natAbs`, `L0.dst_cost_le_of_small`, `Arg.cost_le_of_small`, `Ins.over_le_of_small`). -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen


/-! ## Section definitions (`L0.ins_run_cost`, `L0.toNat_le_natAbs`, `L0.dst_cost_le_of_small`, `Arg.cost_le_of_small`, `Ins.over_le_of_small`) -/


/-- The machine charge of one instruction is its package-style charge plus its access charges. -/
theorem L0.ins_run_cost (s : St) (i : Ins) : (i.run s).cost = i.chg s + i.over s := by
  cases i <;> simp only [Ins.run, Ins.chg, Ins.over] <;> omega


theorem L0.toNat_le_natAbs (z : ℤ) : z.toNat ≤ z.natAbs := by
  omega

/-- A small destination costs at most `5 Z + 2`. -/
theorem L0.dst_cost_le_of_small {Z : ℕ} {s : St} {x : ℤ} {d : Dst} (h : d.Small Z s x) :
    d.cost s x ≤ 5 * Z + 2 := by
  cases d with
  | reg r =>
    obtain ⟨h1, h2⟩ := h
    have := Nat.size_le.2 h1
    have := Nat.size_le.2 h2
    simp only [Dst.cost, acc]
    omega
  | idx A r =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h5 : (s.reg r).toNat < 2 ^ Z := lt_of_le_of_lt (L0.toNat_le_natAbs _) h3
    have := Nat.size_le.2 h1
    have := Nat.size_le.2 h2
    have := Nat.size_le.2 h3
    have := Nat.size_le.2 h4
    have := Nat.size_le.2 h5
    simp only [Dst.cost, acc]
    omega


theorem Arg.cost_le_of_small {Z : ℕ} {s : St} {x : Arg} (h : x.Small Z s) : x.cost s ≤ 5 * Z + 3 := by
  cases x with
  | imm k =>
    have h1 := Nat.size_le.2 (show k.natAbs < 2 ^ Z from h)
    simp only [Arg.cost]
    omega
  | reg r =>
    obtain ⟨h1, h2⟩ := h
    have := Nat.size_le.2 h1
    have := Nat.size_le.2 h2
    simp only [Arg.cost, acc]
    omega
  | idx A r =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h5 : (s.reg r).toNat < 2 ^ Z := lt_of_le_of_lt (L0.toNat_le_natAbs _) h3
    have := Nat.size_le.2 h1
    have := Nat.size_le.2 h2
    have := Nat.size_le.2 h3
    have := Nat.size_le.2 h4
    have := Nat.size_le.2 h5
    simp only [Arg.cost, acc]
    omega

theorem Ins.over_le_of_small {Z : ℕ} {s : St} {i : Ins} (h : i.Small Z s) : i.over s ≤ 16 * Z + 16 := by
  cases i with
  | mov d x =>
    obtain ⟨h1, h2⟩ := h
    have := Arg.cost_le_of_small h1
    have := L0.dst_cost_le_of_small h2
    simp only [Ins.over]
    omega
  | op o d x y =>
    obtain ⟨h1, h2, h3⟩ := h
    have := Arg.cost_le_of_small h1
    have := Arg.cost_le_of_small h2
    have := L0.dst_cost_le_of_small h3
    simp only [Ins.over]
    omega
  | emit u x =>
    obtain ⟨h1, h2⟩ := h
    have := Arg.cost_le_of_small h1
    have := Arg.cost_le_of_small h2
    simp only [Ins.over]
    omega


end IBC

end LinearQuerySynthesis

