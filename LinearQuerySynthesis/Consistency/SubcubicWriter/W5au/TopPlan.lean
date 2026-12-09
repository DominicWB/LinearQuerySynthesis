import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.TopSPf

set_option autoImplicit false

/-!
# The plan numbers of a reader block

`pmOf G`: the numbers of a plan the reader block reads (`Pm`); `pmOf_D`, `pmOf_wp`, `pmOf_aw`,
`pmOf_Wd`, `pmOf_wA`: they give the plan's own `G.D`, `G.w'`, `G.aw`, the index width and the
phase width. Bounds in `S = planSmall + 1` and `Y = P.s + P.k + 1`: `D + 1 ≤ S Y`, the reader width,
`connWork ≤ Cc Y² S^(2jC+2)` (`size_succ_pow_le`: `(D.size + 1)^j ≤ 2 j^j (D + 1)`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5au

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC ColumnWords

variable {P : RecordColumn.Shape} {d : ℕ}

/-- The numbers of a plan the reader block reads. -/
def pmOf (G : Plan P d) : Pm :=
  ⟨G.L, P.k, G.n, G.ea, G.ez, P.b, G.va, G.vz, G.Q.size, G.bB, G.K₁, G.K₂, G.prec⟩

theorem pmOf_D (G : Plan P d) : (pmOf G).D = G.D := rfl

theorem pmOf_w (G : Plan P d) : (pmOf G).w = G.w := by
  simp only [pmOf, Pm.w, Pm.m, Pm.e, Plan.w, Plan.e, RecordColumn.Arrays.Route.wide,
    RecordColumn.Arrays.Route.E, RecordColumn.Arrays.Route.M, RecordColumn.Shape.W, RecordColumn.Shape.expN,
    RecordColumn.Seed.outBits]
  ring

theorem pmOf_wp (G : Plan P d) : (pmOf G).wp = G.w' := by
  simp only [Pm.wp, Plan.w', RecordColumnMass.wide, RecordColumnPrefix.width, clog_succ, ← pmOf_w, pmOf_D]
  simp only [pmOf, Plan.D, RecordColumnMass.dim]

theorem pmOf_aw (G : Plan P d) : (pmOf G).aw = G.aw := by
  simp only [Pm.aw, pmOf_wp, Plan.aw, pmOf_D]
  simp only [pmOf]

theorem pmOf_Wd (G : Plan P d) : (pmOf G).Wd = RecordTerminalRead.Idx.W G.D G.aw := by
  simp only [Pm.Wd, pmOf_aw, RecordTerminalRead.Idx.W, RecordTerminalIndex.width]

theorem pmOf_wA (G : Plan P d) : (pmOf G).wA = Wp G.w G.prec G.bB := by
  simp only [Pm.wA, pmOf_w, Wp, WiredTerminalPhase.width]
  simp only [pmOf]

/-! ## Bounds -/

namespace Pm

variable (p : Pm) (S Y : ℕ)

/-- The small numbers of `p` are below `S`. -/
def Small : Prop :=
  p.L + p.n + p.ea + p.ez + p.b + p.va + p.vz + p.Qs + p.bB + p.K₁ + p.K₂ + p.prec + 1 ≤ S

variable {p S Y}

theorem A_le (h : p.Small S) :
    p.L.size + 2 * p.w + 8 + p.bB + 2 * p.K₁ + 2 * p.K₂ + 2 * p.Qs + 2 ≤ 600 * (S * S) := by
  unfold Small at h
  have hS : 1 ≤ S := by omega
  have he : p.e ≤ S := by simp only [Pm.e]; omega
  have hm : p.m ≤ 136 * S := by simp only [Pm.m]; omega
  have hLm : p.L * (p.n + p.m + 2) ≤ 139 * (S * S) := by
    calc p.L * (p.n + p.m + 2) ≤ S * (139 * S) := Nat.mul_le_mul (by omega) (by omega)
      _ = 139 * (S * S) := by ring
  have hSS : S ≤ S * S := Nat.le_mul_of_pos_left _ hS
  have hLs : p.L.size ≤ p.L := Nat.size_le.2 Nat.lt_two_pow_self
  have hw : p.w ≤ 278 * (S * S) := by simp only [Pm.w]; omega
  omega

theorem D_le (h : p.Small S) (hk : p.k + 1 ≤ Y) : p.D + 1 ≤ S * Y := by
  unfold Small at h
  simp only [Pm.D]
  calc (p.L + 1) * p.k + 1 ≤ S * p.k + S := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
    _ = S * (p.k + 1) := by ring
    _ ≤ S * Y := Nat.mul_le_mul_left _ hk

theorem aw_le (h : p.Small S) : p.aw + p.K₁ + p.K₂ + p.D.size + 1 ≤ 1800 * (S * S) * (p.D.size + 1) := by
  have hA := A_le h
  unfold Small at h
  have e1 : p.aw + p.K₁ + p.K₂ + p.D.size + 1 =
      3 * p.D.size + (p.L.size + 2 * p.w + 8 + p.bB + 2 * p.K₁ + 2 * p.K₂ + 2 * p.Qs + 2) := by
    simp only [Pm.aw, Pm.wp]; ring
  have h1 : 1 ≤ S * S := Nat.mul_pos (by omega) (by omega)
  have h2 : p.D.size ≤ (S * S) * p.D.size := Nat.le_mul_of_pos_left _ h1
  rw [e1]
  calc 3 * p.D.size + (p.L.size + 2 * p.w + 8 + p.bB + 2 * p.K₁ + 2 * p.K₂ + 2 * p.Qs + 2)
      ≤ 1800 * ((S * S) * p.D.size) + 1800 * (S * S) := by omega
    _ = 1800 * (S * S) * (p.D.size + 1) := by ring

theorem Wd_le (h : p.Small S) (hk : p.k + 1 ≤ Y) : p.Wd + 1 ≤ 80000 * (S * S) * Y := by
  have hA := A_le h
  have hD := D_le h hk
  unfold Small at h
  have hDs : p.D.size ≤ p.D := Nat.size_le.2 Nat.lt_two_pow_self
  have hY : 1 ≤ Y := by omega
  have hS : 1 ≤ S := by omega
  have e1 : p.Wd + 1 = 40 * (p.wp + p.bB + p.K₁ + p.K₂ + p.Qs + p.D.size + 1) + 83 := by
    simp only [Pm.Wd, Pm.aw]; ring
  have h2 : p.wp + p.bB + p.K₁ + p.K₂ + p.Qs + p.D.size + 1 ≤ 2 * p.D + 600 * (S * S) := by
    simp only [Pm.wp]; omega
  have h4 : S * Y ≤ (S * S) * Y := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hS)
  have h5 : S * S ≤ (S * S) * Y := Nat.le_mul_of_pos_right _ hY
  have h6 : 1 ≤ S * S := Nat.mul_pos hS hS
  rw [e1]
  calc 40 * (p.wp + p.bB + p.K₁ + p.K₂ + p.Qs + p.D.size + 1) + 83 ≤ 80000 * ((S * S) * Y) := by omega
    _ = 80000 * (S * S) * Y := by ring

/-- **The connector's work in the plan's measures.** -/
theorem conn_le (h : p.Small S) (hk : p.k + 1 ≤ Y) (cC jC : ℕ) :
    connWork p.D p.aw p.K₁ p.K₂ cC jC ≤ (2 * cC * jC ^ jC * 1800 ^ jC) * Y ^ 2 * S ^ (2 * jC + 2) := by
  have haw := aw_le h
  have hD := D_le h hk
  have hsz := size_succ_pow_le p.D jC
  unfold connWork
  have e1 : (1800 * (S * S) * (p.D.size + 1)) ^ jC = 1800 ^ jC * S ^ (2 * jC) * (p.D.size + 1) ^ jC := by
    rw [mul_pow, mul_pow, ← pow_two, ← pow_mul]
  calc cC * (p.D + 1) * (p.aw + p.K₁ + p.K₂ + p.D.size + 1) ^ jC
      ≤ cC * (p.D + 1) * (1800 * (S * S) * (p.D.size + 1)) ^ jC :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left haw _)
    _ = (cC * 1800 ^ jC * S ^ (2 * jC)) * ((p.D + 1) * (p.D.size + 1) ^ jC) := by rw [e1]; ring
    _ ≤ (cC * 1800 ^ jC * S ^ (2 * jC)) * ((p.D + 1) * (2 * jC ^ jC * (p.D + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsz)
    _ = (2 * cC * jC ^ jC * 1800 ^ jC) * (p.D + 1) ^ 2 * S ^ (2 * jC) := by ring
    _ ≤ (2 * cC * jC ^ jC * 1800 ^ jC) * (S * Y) ^ 2 * S ^ (2 * jC) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _))
    _ = (2 * cC * jC ^ jC * 1800 ^ jC) * Y ^ 2 * S ^ (2 * jC + 2) := by ring

theorem Xmax_le (h : p.Small S) (hk : p.k + 1 ≤ Y) : p.Xmax ≤ 100000 * Y ^ 2 * S ^ 2 := by
  unfold Small at h
  have hX : p.X ≤ 2 * (S * Y) := by
    have h1 : S ≤ S * Y := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : Y ≤ S * Y := Nat.le_mul_of_pos_left _ (by omega)
    simp only [Pm.X]; omega
  simp only [Pm.Xmax]
  calc 25000 * (p.X * p.X) ≤ 25000 * ((2 * (S * Y)) * (2 * (S * Y))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hX hX)
    _ = 100000 * Y ^ 2 * S ^ 2 := by ring

end Pm

section Plans

variable (G : Plan P d) (wa wz : ℕ)

theorem planWork_mono {c c' j j' : ℕ} (hc : c ≤ c') (hj : j ≤ j') :
    planWork G wa wz c j ≤ planWork G wa wz c' j' := by
  unfold planWork
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_right (by omega) hj)

theorem planFit_mono {c c' j j' : ℕ} (hc : c ≤ c') (hj : j ≤ j') :
    planFit G wa wz c j ≤ planFit G wa wz c' j' := by
  unfold planFit
  exact Nat.add_le_add (Nat.size_le_size (Nat.add_le_add_left (planWork_mono G wa wz hc hj) _))
    (Nat.mul_le_mul_right _ hc)

theorem pm_small : (pmOf G).Small (planSmall G wa wz + 1) := by
  simp only [Pm.Small, pmOf, planSmall]; omega

theorem pm_k : (pmOf G).k + 1 ≤ P.s + P.k + 1 := by simp only [pmOf]; omega

end Plans

end W5au

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
