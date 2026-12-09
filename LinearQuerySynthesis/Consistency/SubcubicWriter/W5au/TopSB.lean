import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.TopS

set_option autoImplicit false

/-!
# The arithmetic of the reader block (chains, bounds)

`chain1_ok`, `chain2_ok`: the two chains bind `Pm.vs1`, `Pm.vs2`; `vs_le`: every chain value is at most
`Pm.Xmax = 25000 X²` (`X` the sum of the plan numbers plus one).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5au

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC

/-- The environment after a copy of `v` to the heap at `a` (`pt_mat`). -/
abbrev eM (L v : List ℤ) (a : ℕ) : List ℤ := L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)]

namespace SIn

variable (s : SIn)

def E42 : List ℤ := s.args ++ s.p.vs1.map (fun x : ℕ => (x : ℤ))
def E46 (a1 : ℕ) : List ℤ := eM s.E42 [(s.p.D.size : ℤ)] a1 ++ [(s.p.D.size : ℤ)]
def E50 (a1 a2 : ℕ) : List ℤ := eM (s.E46 a1) [(s.p.L.size : ℤ)] a2 ++ [(s.p.L.size : ℤ)]
def E69 (a1 a2 : ℕ) : List ℤ := s.E50 a1 a2 ++ s.p.vs2.map (fun x : ℕ => (x : ℤ))

theorem chain1_ok : ChainOK chain1 (s.p.vs1.map (fun x : ℕ => (x : ℤ))) s.args := by
  simp [ChainOK, chain1, Pm.vs1, SIn.args, Pm.args, Atom.WS, Atom.ev, Op.app, Pm.D, Pm.e, Pm.m, Pm.w]
  omega

theorem chain2_ok (a1 a2 : ℕ) : ChainOK chain2 (s.p.vs2.map (fun x : ℕ => (x : ℤ))) (s.E50 a1 a2) := by
  simp [ChainOK, chain2, Pm.vs2, E50, E46, E42, Pm.vs1, SIn.args, Pm.args, Atom.WS, Atom.ev, Op.app, Pm.wp,
    Pm.aw, Pm.Wd, Pm.wA]
  ring_nf

end SIn

/-! ## Bounds -/

theorem vs_le (p : Pm) : ∀ x ∈ p.vs1 ++ p.vs2, x ≤ p.Xmax := by
  have hX : 1 ≤ p.X := by unfold Pm.X; omega
  have hk : p.k ≤ p.X := by unfold Pm.X; omega
  have hL1 : p.L + 1 ≤ p.X := by unfold Pm.X; omega
  have hn : p.n ≤ p.X := by unfold Pm.X; omega
  have hva : p.va + p.vz ≤ p.X := by unfold Pm.X; omega
  have hsm : p.Qs + p.bB + p.K₁ + p.K₂ ≤ p.X := by unfold Pm.X; omega
  have he : p.e ≤ p.X := by unfold Pm.e Pm.X; omega
  have hb : p.b ≤ p.X := by unfold Pm.X; omega
  have hpr : p.prec + 3 ≤ 4 * p.X := by unfold Pm.X; omega
  have hbB : p.bB + 1 ≤ 2 * p.X := by unfold Pm.X; omega
  have hXX : p.X ≤ p.X * p.X := Nat.le_mul_of_pos_left _ hX
  have hD : p.D ≤ p.X * p.X := Nat.mul_le_mul hL1 hk
  have hDs : p.D.size ≤ p.D := Nat.size_le.2 Nat.lt_two_pow_self
  have hLs : p.L.size ≤ p.L := Nat.size_le.2 Nat.lt_two_pow_self
  have hm : p.m ≤ 136 * p.X := by unfold Pm.m; omega
  have hLm : p.L * (p.n + p.m + 2) ≤ 139 * (p.X * p.X) := by
    calc p.L * (p.n + p.m + 2) ≤ p.X * (139 * p.X) := Nat.mul_le_mul (by omega) (by omega)
      _ = 139 * (p.X * p.X) := by ring
  have hpb : (p.prec + 3) * (p.bB + 1) ≤ 8 * (p.X * p.X) := by
    calc (p.prec + 3) * (p.bB + 1) ≤ (4 * p.X) * (2 * p.X) := Nat.mul_le_mul hpr hbB
      _ = 8 * (p.X * p.X) := by ring
  have hw : p.w ≤ 278 * (p.X * p.X) := by unfold Pm.w; omega
  have hwp : p.wp ≤ 600 * (p.X * p.X) := by unfold Pm.wp; omega
  have haw : p.aw ≤ 610 * (p.X * p.X) := by unfold Pm.aw; omega
  have hWd : p.Wd ≤ 24500 * (p.X * p.X) := by unfold Pm.Wd; omega
  have hwA : p.wA ≤ 600 * (p.X * p.X) := by unfold Pm.wA; omega
  intro x hx
  simp only [Pm.vs1, Pm.vs2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  unfold Pm.Xmax
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> first | omega | (unfold Pm.wp at hwp; omega) | (unfold Pm.aw at haw; omega) |
      (unfold Pm.e at he; omega)

end W5au

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
