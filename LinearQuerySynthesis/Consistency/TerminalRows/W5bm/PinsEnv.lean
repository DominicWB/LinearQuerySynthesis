import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRLib
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib2
import LinearQuerySynthesis.Consistency.TerminalRows.W5bm.PinsDefs
set_option autoImplicit false

/-!
# Environments of `pinsP` and the twin of the pairs (`prs_pt`)

`E6 … E17`: the parameters and the computed numbers of `pinsP`; `G18 … G25`: one iteration of the
pairs loop. `hx*`: the value of each bind. `prs_pt`: `prsP` writes `encPr (prs …)` with work
`2 + (D.o - 1)(11 + 6 W)`, every value at most `SB = o + nQ + W` or a bound variable.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bm

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

/-! ## Sizes -/

/-- `nR` of the decoder (`FqC.QPar.nR`) at `L, s`. -/
def nRf (L s : ℕ) : ℕ := 7 * L + s * (L + 4) + 3

/-- `oFin` of the decoder at `L, s`. -/
def oFf (L s : ℕ) : ℕ := L + 2 + L * nRf L s

/-- The fit numbers: `o + nQ + W`. -/
def SB (L s W : ℕ) : ℕ := L + 2 + (oFf L s + s + 1) + W

/-- The pairs of the twin. -/
def PR (W s L Do : ℕ) : List (ℕ × ℕ) := prs (L + 2) (oFf L s) s (Do - 1) W

theorem sizes (L s : ℕ) :
    L * nRf L s = 7 * (L * L) + L * s * (L + 4) + 3 * L ∧ L * s ≤ L * s * (L + 4) :=
  ⟨by unfold nRf; ring, Nat.le_mul_of_pos_right _ (by omega)⟩

theorem envB_get {Z : ℕ} {E : List ℤ} (hE : EnvB Z E) {x : ℕ} (hx : (x : ℤ) ∈ E) : x < 2 ^ Z := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.envB_get, *]

theorem abs_of_le {x y Z : ℕ} (h : x ≤ y) (hy : y < 2 ^ Z) : ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; omega

theorem lt_of_SB {x S K Z : ℕ} (hx : x ≤ S) (hZ : S.size + K ≤ Z) : x < 2 ^ Z := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.ConnTwin.lt_pow_of_size, *]

theorem pt_maxB {P : LProg} {L : List ℤ} {Q : IBC.LP.Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT P L Q o W (max B B)) : PT P L Q o W B := by rwa [max_self] at h

/-! ## Environments -/

section Env

variable (W s L Do aE nE u M a N : ℕ)

@[simp] def E6 : List ℤ := [(W : ℤ), (s : ℤ), (L : ℤ), (Do : ℤ), (aE : ℤ), (nE : ℤ)]
@[simp] def E7 : List ℤ := E6 W s L Do aE nE ++ [((L + 2 : ℕ) : ℤ)]
@[simp] def E8 : List ℤ := E7 W s L Do aE nE ++ [((L + 4 : ℕ) : ℤ)]
@[simp] def E9 : List ℤ := E8 W s L Do aE nE ++ [((L * s : ℕ) : ℤ)]
@[simp] def E10 : List ℤ := E9 W s L Do aE nE ++ [((L * s * (L + 4) : ℕ) : ℤ)]
@[simp] def E11 : List ℤ := E10 W s L Do aE nE ++ [((L * L : ℕ) : ℤ)]
@[simp] def E12 : List ℤ := E11 W s L Do aE nE ++ [((7 * (L * L) : ℕ) : ℤ)]
@[simp] def E13 : List ℤ := E12 W s L Do aE nE ++ [((7 * (L * L) + L * s * (L + 4) : ℕ) : ℤ)]
@[simp] def E14 : List ℤ := E13 W s L Do aE nE ++ [((3 * L : ℕ) : ℤ)]
@[simp] def E15 : List ℤ := E14 W s L Do aE nE ++ [((L * nRf L s : ℕ) : ℤ)]
@[simp] def E16 : List ℤ := E15 W s L Do aE nE ++ [((oFf L s : ℕ) : ℤ)]
@[simp] def E17 : List ℤ := E16 W s L Do aE nE ++ [((Do - 1 : ℕ) : ℤ)]
@[simp] def G18 : List ℤ := E17 W s L Do aE nE ++ [(u : ℤ)]
@[simp] def G19 : List ℤ := G18 W s L Do aE nE u ++ [((u - 1 : ℕ) : ℤ)]
@[simp] def G20 : List ℤ := G19 W s L Do aE nE u ++ [((u - (u - 1) : ℕ) : ℤ)]
@[simp] def G21 : List ℤ := G20 W s L Do aE nE u ++ [((u - 1 - s : ℕ) : ℤ)]
@[simp] def G22 : List ℤ := G21 W s L Do aE nE u ++ [((u - 1 - (u - 1 - s) : ℕ) : ℤ)]
@[simp] def G23 : List ℤ := G22 W s L Do aE nE u ++ [(((u - (u - 1)) * oFf L s : ℕ) : ℤ)]
@[simp] def G24 : List ℤ := G23 W s L Do aE nE u ++ [((L + 2 + (u - (u - 1)) * oFf L s : ℕ) : ℤ)]
@[simp] def G25 : List ℤ := G24 W s L Do aE nE u ++ [((vF (L + 2) (oFf L s) s u : ℕ) : ℤ)]
@[simp] def E20 : List ℤ := E17 W s L Do aE nE ++ [(M : ℤ), ((a + M : ℕ) : ℤ), (a : ℤ)]
@[simp] def E21 : List ℤ := E20 W s L Do aE nE M a ++ [(N : ℤ)]

theorem E17_length : (E17 W s L Do aE nE).length = 17 := by simp
theorem E21_length : (E21 W s L Do aE nE M a N).length = 21 := by simp

/-! ## The value of each bind -/

theorem hx7 : Op.app .add ((av 2).ev (E6 W s L Do aE nE)) ((al 2).ev (E6 W s L Do aE nE)) =
    ((L + 2 : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx8 : Op.app .add ((av 2).ev (E7 W s L Do aE nE)) ((al 4).ev (E7 W s L Do aE nE)) =
    ((L + 4 : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx9 : Op.app .mul ((av 2).ev (E8 W s L Do aE nE)) ((av 1).ev (E8 W s L Do aE nE)) =
    ((L * s : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx10 : Op.app .mul ((av 8).ev (E9 W s L Do aE nE)) ((av 7).ev (E9 W s L Do aE nE)) =
    ((L * s * (L + 4) : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx11 : Op.app .mul ((av 2).ev (E10 W s L Do aE nE)) ((av 2).ev (E10 W s L Do aE nE)) =
    ((L * L : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx12 : Op.app .mul ((al 7).ev (E11 W s L Do aE nE)) ((av 10).ev (E11 W s L Do aE nE)) =
    ((7 * (L * L) : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx13 : Op.app .add ((av 11).ev (E12 W s L Do aE nE)) ((av 9).ev (E12 W s L Do aE nE)) =
    ((7 * (L * L) + L * s * (L + 4) : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx14 : Op.app .mul ((al 3).ev (E13 W s L Do aE nE)) ((av 2).ev (E13 W s L Do aE nE)) =
    ((3 * L : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx15 : Op.app .add ((av 12).ev (E14 W s L Do aE nE)) ((av 13).ev (E14 W s L Do aE nE)) =
    ((L * nRf L s : ℕ) : ℤ) := by
  rw [(sizes L s).1]; try simp [Op.app, Atom.ev]
theorem hx16 : Op.app .add ((av 6).ev (E15 W s L Do aE nE)) ((av 14).ev (E15 W s L Do aE nE)) =
    ((oFf L s : ℕ) : ℤ) := by simp [Op.app, Atom.ev, oFf]
theorem hx17 : Op.app .monus ((av 3).ev (E16 W s L Do aE nE)) ((al 1).ev (E16 W s L Do aE nE)) =
    ((Do - 1 : ℕ) : ℤ) := by simp [Op.app, Atom.ev]

theorem hx18 : Op.app .monus ((av 17).ev (G18 W s L Do aE nE u)) ((al 1).ev (G18 W s L Do aE nE u)) =
    ((u - 1 : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx19 : Op.app .sub ((av 17).ev (G19 W s L Do aE nE u)) ((av 18).ev (G19 W s L Do aE nE u)) =
    ((u - (u - 1) : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx20 : Op.app .monus ((av 18).ev (G20 W s L Do aE nE u)) ((av 1).ev (G20 W s L Do aE nE u)) =
    ((u - 1 - s : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx21 : Op.app .sub ((av 18).ev (G21 W s L Do aE nE u)) ((av 20).ev (G21 W s L Do aE nE u)) =
    ((u - 1 - (u - 1 - s) : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx22 : Op.app .mul ((av 19).ev (G22 W s L Do aE nE u)) ((av 15).ev (G22 W s L Do aE nE u)) =
    (((u - (u - 1)) * oFf L s : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx23 : Op.app .add ((av 6).ev (G23 W s L Do aE nE u)) ((av 22).ev (G23 W s L Do aE nE u)) =
    ((L + 2 + (u - (u - 1)) * oFf L s : ℕ) : ℤ) := by simp [Op.app, Atom.ev]
theorem hx24 : Op.app .add ((av 23).ev (G24 W s L Do aE nE u)) ((av 21).ev (G24 W s L Do aE nE u)) =
    ((vF (L + 2) (oFf L s) s u : ℕ) : ℤ) := by simp [Op.app, Atom.ev, vF]

theorem hxN (hM : M = 2 * N) :
    Op.app .div ((av 17).ev (E20 W s L Do aE nE M a)) ((al 2).ev (E20 W s L Do aE nE M a)) = (N : ℤ) := by
  simp [Op.app, Atom.ev, hM]

end Env

/-! ## The pairs -/

section Prs

variable (W s L Do aE nE : ℕ) (Q : IBC.LP.Mem → Prop) (hS : StableM Q)
include hS

/-- The inner loop: `[v, t]` for `t < W`. -/
theorem inner_pt (u B : ℕ) :
    PT (.loop (av 0) (outs [av 24, av 25])) (G25 W s L Do aE nE u) Q
      ((List.range W).flatMap fun t : ℕ => [((vF (L + 2) (oFf L s) s u : ℕ) : ℤ), (t : ℤ)]) (2 + 6 * W) B := by
  have h := pt_loop (L := G25 W s L Do aE nE u) (Q := Q) (av 0) (by simp [Atom.WS]) (by simp [Atom.lmax])
    (C := W) (by simp [Atom.ev]) hS (body := outs [av 24, av 25])
    (by simp [LProg.WS, Atom.WS, outs])
    (fun t : ℕ => [((vF (L + 2) (oFf L s) s u : ℕ) : ℤ), (t : ℤ)]) (fun _ => 4) B (fun t _ => by
      have h := pt_outs (L := G25 W s L Do aE nE u ++ [(t : ℤ)]) (Q := Q) [av 24, av 25]
        (by simp [Atom.WS])
      exact pt_mono (pt_eq h (by simp [Atom.ev])) (by simp) (by simp [argsLmax, Atom.lmax]))
  refine pt_mono h ?_ le_rfl
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- One iteration of the pairs loop: the variable `vF`, then the inner loop. -/
theorem body_pt (u K : ℕ) :
    PT prsB (G18 W s L Do aE nE u) Q
      ((List.range W).flatMap fun t : ℕ => [((vF (L + 2) (oFf L s) s u : ℕ) : ℤ), (t : ℤ)])
      (9 + 6 * W) ((SB L s W).size + K) := by
  have hI := inner_pt W s L Do aE nE Q hS u ((SB L s W).size + K)
  have hvF := vF_le (L + 2) (oFf L s) s u
  have hSB : L + 2 + oFf L s + s ≤ SB L s W := by unfold SB; omega
  have hc : u - (u - 1) ≤ 1 := by omega
  have hcF : (u - (u - 1)) * oFf L s ≤ oFf L s := by
    calc (u - (u - 1)) * oFf L s ≤ 1 * oFf L s := Nat.mul_le_mul_right _ hc
      _ = oFf L s := one_mul _
  have b24 := pt_bind .add (av 23) (av 21) (by simp [Atom.WS]) (by simp [Atom.WS])
    (hx24 W s L Do aE nE u) hI
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (by omega) hB))
  have b23 := pt_bind .add (av 6) (av 22) (by simp [Atom.WS]) (by simp [Atom.WS])
    (hx23 W s L Do aE nE u) b24
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show L + 2 + (u - (u - 1)) * oFf L s ≤ SB L s W by
      omega) hB))
  have b22 := pt_bind .mul (av 19) (av 15) (by simp [Atom.WS]) (by simp [Atom.WS])
    (hx22 W s L Do aE nE u) b23
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show (u - (u - 1)) * oFf L s ≤ SB L s W by
      omega) hB))
  have b21 := pt_bind .sub (av 18) (av 20) (by simp [Atom.WS]) (by simp [Atom.WS])
    (hx21 W s L Do aE nE u) b22
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show u - 1 - (u - 1 - s) ≤ SB L s W by
      omega) hB))
  have b20 := pt_bind .monus (av 18) (av 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (hx20 W s L Do aE nE u) b21
    (fun Z m _ hE _ _ _ => abs_of_le (show u - 1 - s ≤ u by omega) (envB_get hE (x := u) (by simp)))
  have b19 := pt_bind .sub (av 17) (av 18) (by simp [Atom.WS]) (by simp [Atom.WS])
    (hx19 W s L Do aE nE u) b20
    (fun Z m _ hE _ _ _ => abs_of_le (show u - (u - 1) ≤ u by omega) (envB_get hE (x := u) (by simp)))
  have b18 := pt_bind .monus (av 17) (al 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (hx18 W s L Do aE nE u) b19
    (fun Z m _ hE _ _ _ => abs_of_le (show u - 1 ≤ u by omega) (envB_get hE (x := u) (by simp)))
  exact pt_mono b18 (by omega) le_rfl

/-- **The pairs** `encPr (PR W s L Do)`. -/
theorem prs_pt (K : ℕ) :
    PT prsP (E17 W s L Do aE nE) Q (encPr (PR W s L Do)) (2 + (Do - 1) * (11 + 6 * W))
      ((SB L s W).size + K) := by
  have h := pt_loop (L := E17 W s L Do aE nE) (Q := Q) (av 16) (by simp [Atom.WS]) (by simp [Atom.lmax])
    (C := Do - 1) (by simp [Atom.ev]) hS (body := prsB) (by simp [prsB, LProg.WS, Atom.WS, outs])
    (fun u => (List.range W).flatMap fun t : ℕ => [((vF (L + 2) (oFf L s) s u : ℕ) : ℤ), (t : ℤ)])
    (fun _ => 9 + 6 * W) ((SB L s W).size + K) (fun u _ => body_pt W s L Do aE nE Q hS u K)
  refine pt_eq (pt_mono h (le_of_eq ?_) le_rfl) ?_
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  · simp [encPr, PR, prs, List.flatMap_assoc, List.flatMap_map]

end Prs

end W5bm

end RandomSubcubic

end LinearQuerySynthesis
