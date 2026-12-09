import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Gen2

set_option autoImplicit false

/-!
`wP Kz eLen eI eJ eV eUpd big A b` (block at `c = b + 16`, scratch from `w = c + 64`): the setup (`n, p, J, d₀`
and the big width `Zb = Kz (n + p + 1) + 2` in `b + 7`), the small width `Zs = 256 vA2 + 2` into `c + 30`, the
global atoms `gL n p` into the block, `len = J M` into `c + 32`, `oc:= oc 0`, then the indexed table writer whose
entry `y` is: `levP` (`i = y / M`, the level atoms), `ordP` (`j = y % M`, `oRdL`, `oRd j`), the value `eV` (at the big
width when `big`, else at the small one) and the update `oc:= eUpd` (`oc (i + 1)` at the last entry of a level).

Defines `wP`, `entC`, `totC`, and `oc_upd`; the full table-writer specification `wP_spec` is proved
downstream in `W1ge/Gen4.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB W1gd

/-- The coefficient of the big width: `Zb = Kz (n + p + 1) + 2`. -/
def KzB : ℕ := 2097152000

theorem Zb_eq (n p : ℕ) : Zb n p = KzB * (n + p + 1) + 2 := by unfold Zb Prm.Tb KzB; ring

/-- **The writer of a table of the rounds or of the levels.** -/
def wP (eLen eI eJ eV eUpd : AE) (big : Bool) (A b : ℕ) : Prog :=
  .seq (setupP b KzB)
    (.seq (W1ga.evP b 4 (b + 7) (b + 80) (b + 46) zsE)
      (.seq (W1ga.evPL b 4 (b + 46) (b + 80) (b + 16) gE)
        (.seq (W1ga.evP b 4 (b + 7) (b + 80) (b + 48) eLen)
          (.seq (W1ga.evP (b + 16) 5 (b + 46) (b + 80) (b + 38) (.atom 0))
            (W1jB.wrLoop A (b + 21) (b + 47) (b + 48)
              (.seq (levP (b + 16) (b + 80) (b + 46) eI)
                (.seq (ordP (b + 16) (b + 80) (b + 46) eJ)
                  (.seq (W1ga.evP (b + 16) 25 (if big then b + 7 else b + 46) (b + 80) (b + 47) eV)
                    (W1ga.evP (b + 16) 25 (b + 46) (b + 80) (b + 38) eUpd)))))))))

/-- The value width. -/
def Zv (big : Bool) (n p : ℕ) : ℕ := if big then Zb n p else Zs n p

/-- The time of one entry. -/
def entC (eI eJ eV eUpd : AE) (big : Bool) (n p Zx : ℕ) : ℕ :=
  levC eI n p Zx + ordC eJ n p Zx + 8 * (eV.ops + 1) * AE.opC (Zv big n p) * cB Zx +
    8 * (eUpd.ops + 1) * AE.opC (Zs n p) * cB Zx

/-- The time of the writer at the index width `Zx`. -/
def totC (eLen eI eJ eV eUpd : AE) (big : Bool) (M : ℕ) (n p Zx : ℕ) : ℕ :=
  1000000 * (KzB + 4) ^ 2 * (n + p + 1) ^ 3 * cB Zx + 8 * (zsE.ops + 1) * AE.opC (Zb n p) * cB Zx +
    8 * (AE.opsL gE + gE.length) * AE.opC (Zs n p) * cB Zx + 8 * (eLen.ops + 1) * AE.opC (Zb n p) * cB Zx +
    8 * ((AE.atom 0).ops + 1) * AE.opC (Zs n p) * cB Zx +
    ((3 * Zx + 4) + Prm.J n * M * (3 * cB Zx + entC eI eJ eV eUpd big n p Zx + 10 * Zx + 2 * Zv big n p + 8))

theorem oc_upd (n p r M k : ℕ) (hM : 1 ≤ M) :
    WireR.oc n p r ((k + 1) / M) = if k % M + 1 = M then WireR.oc n p r (k / M) + WireR.nE n p r (k / M)
      else WireR.oc n p r (k / M) := by
  have h1 : k / M * M + k % M = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k M
  have h2 := Nat.mod_lt k (show 0 < M by omega)
  split_ifs with h
  · have : (k + 1) / M = k / M + 1 := Nat.div_eq_of_lt_le (by rw [Nat.add_mul, one_mul]; omega)
      (by rw [Nat.add_mul, Nat.add_mul, one_mul]; omega)
    rw [this]; rfl
  · have : (k + 1) / M = k / M := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
    rw [this]

set_option maxRecDepth 100000 in
theorem f_big : zsE.wf 1 ca4b = true ∧ zsE.mx ca4b ≤ 1048576 := by decide
set_option maxRecDepth 100000 in
theorem f_at0 : (AE.atom 0).wf 1 caS = true ∧ (AE.atom 0).mx caS ≤ 256 := by decide

theorem k_le_V {n p k M : ℕ} (hM : M ≤ Prm.L n p + 2) (hk : k < Prm.J n * M) : k ≤ 2 ^ (20 * vA2 n p) := by
  have hJ := J_le_V n p
  have hL := L2_le n p
  have hV := V_ge n p
  have h1 : k ≤ 180 * vA2 n p * 2 ^ (9 * vA2 n p) :=
    le_trans hk.le (Nat.mul_le_mul (by omega) (hM.trans hL))
  have h2 : 180 * vA2 n p ≤ 2 ^ (11 * vA2 n p) := by
    have := (mJ (T := vA2 n p) (v := 180 * vA2 n p) (by omega) le_rfl).2 (by decide)
    simp only [pow_one] at this
    exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : 2 ^ (11 * vA2 n p) * 2 ^ (9 * vA2 n p) = 2 ^ (20 * vA2 n p) := by rw [← pow_add]; ring_nf
  calc k ≤ 180 * vA2 n p * 2 ^ (9 * vA2 n p) := h1
    _ ≤ 2 ^ (11 * vA2 n p) * 2 ^ (9 * vA2 n p) := Nat.mul_le_mul_right _ h2
    _ = _ := h3

end W1ge

end IBC

end LinearQuerySynthesis
