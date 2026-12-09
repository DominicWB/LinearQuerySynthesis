/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Circuit

/-!
# The size of the program of two stages

* the selectors: `letsSize P.prog ≤ 640 (K + 1)(d + s + 1)⁴` each (`SelC.Par.letsSize_prog`);
* the scan, the products and the rounded updates: at most `32 (n_I + 3)(d + 1)³` nodes;
* the phases: at most `s (7K + 4)(3L + 5)` nodes.

**`letsSize_prog_le`**: the program has at most
`640((K₁+1)(d+s+1)⁴ + (K₂+1)(k+s₂+1)⁴) + 32(n_I+3)(d+1)³ + s(7K+4)(3L+5)` nodes, so the circuit of
`two_stage_circuit` has `d⁴ poly(n + p)` gates.
-/

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC
open SelC.Par (cmulE)

theorem letsSize_ofFn_le {n c : ℕ} {f : Fin n → WExp} (h : ∀ u, (f u).size ≤ c) :
    letsSize (List.ofFn f) ≤ n * c := by
  have := list_sum_map_le (List.ofFn f) WExp.size c fun x hx => by
    obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hx
    exact h u
  simpa [letsSize] using this

theorem letsSize_map_shift (b : ℕ) (l : List WExp) : letsSize (l.map (shift b)) = letsSize l := by
  simp only [letsSize, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact size_shift b e

theorem size_geZ' (W : ℕ) (e : WExp) : (geZ W e).size = e.size + 3 := size_geZ W e

namespace FPar

variable (F : FPar)

theorem size_in1E (u : ℕ) : (F.in1E u).size = 2 := rfl

theorem size_in2E (u : ℕ) : (F.in2E u).size = 2 := rfl

theorem size_eqE (r p : ℕ) : (F.eqE r p).size = 11 := by
  simp only [eqE, size, size_geZ']

theorem size_wE (p c q : ℕ) : (F.wE p c q).size ≤ 2 * F.d + 1 := by
  have := Par.size_sumE_range (m := F.d) (c := 1)
    (f := fun r => mul (var (F.eqI r p)) (var (F.vI r c q))) fun _ _ => by simp [size]
  unfold wE; omega

theorem size_xE (i j q : ℕ) : (F.xE i j q).size = 3 := Par.size_cmulE _ _ _ _ _

theorem size_bzE (i j q : ℕ) : (F.bzE i j q).size = 3 := Par.size_cmulE _ _ _ _ _

theorem size_upd (q w c : ℕ) (a b : ℕ → ℕ → ℕ) :
    (sar (add (mul (cst F.cScale) (var w))
      (sumE ((List.range F.s).map fun l =>
        cmulE q (var (a l 0)) (var (a l 1)) (var (b l 0)) (var (b l 1))))) c).size ≤
      4 * F.s + 5 := by
  have := Par.size_sumE_range (m := F.s) (c := 3)
    (f := fun l => cmulE q (var (a l 0)) (var (a l 1)) (var (b l 0)) (var (b l 1)))
    fun _ _ => le_of_eq (Par.size_cmulE _ _ _ _ _)
  simp only [size]
  omega

theorem size_hAt (u : ℕ) : (F.hAt u).size ≤ 4 * F.s + 5 := by
  unfold hAt
  split_ifs
  · simp [size]
  · exact F.size_upd _ _ _ _ _

theorem size_fE (i j q : ℕ) : (F.fE i j q).size ≤ 4 * F.s + 5 := F.size_upd _ _ _ _ _

theorem size_phE (j ℓ : ℕ) : (F.phE j ℓ).size ≤ 3 * F.L + 5 := by
  unfold phE
  split_ifs
  · have := Par.size_sumE_range (m := F.L) (c := 2)
      (f := fun l => mul (cst (F.coef j l : ℤ)) (var (F.zIl l))) fun _ _ => by simp [size]
    rw [show (var F.zI0 :: (List.range F.L).map fun l => mul (cst (F.coef j l : ℤ)) (var (F.zIl l)))
      = [var F.zI0] ++ (List.range F.L).map fun l => mul (cst (F.coef j l : ℤ)) (var (F.zIl l))
      from rfl]
    simp only [List.singleton_append, sumE, size]
    omega
  all_goals first
    | (simp only [size]; omega)
    | (dsimp only; split_ifs <;> simp only [size] <;> omega)

theorem mul_le_cube {a b d : ℕ} (ha : a ≤ d) (hb : b ≤ d) :
    a * b ≤ (d + 1) * (d + 1) * (d + 1) :=
  calc a * b ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ = (d + 1) * (d + 1) * 1 := by ring
    _ ≤ (d + 1) * (d + 1) * (d + 1) := Nat.mul_le_mul_left _ (by omega)

theorem cube_le_cube (d : ℕ) : d * d * d ≤ (d + 1) * (d + 1) * (d + 1) :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ d) (Nat.le_succ d)) (Nat.le_succ d)

theorem upd_cube {a b c d : ℕ} (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
    a * b * (4 * c + 5) ≤ 9 * ((d + 1) * (d + 1) * (d + 1)) := by
  have h1 : a * b * (4 * c + 5) ≤ d * d * (4 * d + 5) :=
    Nat.mul_le_mul (Nat.mul_le_mul ha hb) (by omega)
  have h2 : d * d * (4 * d + 5) ≤ 9 * ((d + 1) * (d + 1) * (d + 1)) := by nlinarith
  omega

/-- **The size of the program of two stages.** -/
theorem letsSize_prog_le (hs2 : F.s2 ≤ F.k) :
    letsSize F.prog ≤ 640 * ((F.P1.K + 1) * (F.d + F.s + 1) ^ 4 +
      (F.P2.K + 1) * (F.k + F.s2 + 1) ^ 4) + 32 * (F.nI + 3) * (F.d + 1) ^ 3 +
      F.s * F.Phs * (3 * F.L + 5) := by
  have hs1 := F.P1.letsSize_prog
  have hs2' := F.P2.letsSize_prog
  have ht1 := F.P1.total_le
  have ht2 := F.P2.total_le
  have hS1 : F.P1.Smax ≤ 20 * (F.P1.n + F.P1.s + 1) := by unfold Par.Smax; omega
  have hS2 : F.P2.Smax ≤ 20 * (F.P2.n + F.P2.s + 1) := by unfold Par.Smax; omega
  have st1 : letsSize F.P1.prog ≤ 640 * ((F.P1.K + 1) * (F.d + F.s + 1) ^ 4) := by
    have := Nat.mul_le_mul ht1 hS1
    have e : 32 * ((F.P1.K + 1) * (F.P1.n + F.P1.s + 1) ^ 3) * (20 * (F.P1.n + F.P1.s + 1)) =
        640 * ((F.P1.K + 1) * (F.d + F.s + 1) ^ 4) := by
      show 32 * ((F.P1.K + 1) * (F.d + F.s + 1) ^ 3) * (20 * (F.d + F.s + 1)) = _
      ring
    omega
  have st2 : letsSize F.P2.prog ≤ 640 * ((F.P2.K + 1) * (F.k + F.s2 + 1) ^ 4) := by
    have := Nat.mul_le_mul ht2 hS2
    have e : 32 * ((F.P2.K + 1) * (F.P2.n + F.P2.s + 1) ^ 3) * (20 * (F.P2.n + F.P2.s + 1)) =
        640 * ((F.P2.K + 1) * (F.k + F.s2 + 1) ^ 4) := by
      show 32 * ((F.P2.K + 1) * (F.k + F.s2 + 1) ^ 3) * (20 * (F.k + F.s2 + 1)) = _
      ring
    omega
  have b1 : letsSize (List.ofFn fun u : Fin F.P1.nIn => F.in1E u) ≤ F.P1.nIn * 2 :=
    letsSize_ofFn_le fun u => le_of_eq (F.size_in1E u)
  have b2 : letsSize F.Meq ≤ F.d * F.d * 11 := letsSize_ofFn_le fun u => le_of_eq (F.size_eqE _ _)
  have b3 : letsSize F.Mw ≤ 2 * (F.d * F.d) * (2 * F.d + 1) :=
    letsSize_ofFn_le fun u => F.size_wE _ _ _
  have b4 : letsSize F.Phi ≤ F.s * F.Phs * (3 * F.L + 5) :=
    letsSize_ofFn_le fun u => F.size_phE _ _
  have b5 : letsSize F.Xb ≤ 2 * (F.s * F.s) * 3 := letsSize_ofFn_le fun u => le_of_eq (F.size_xE _ _ _)
  have b6 : letsSize F.BZb ≤ 2 * (F.k * F.s) * 3 :=
    letsSize_ofFn_le fun u => le_of_eq (F.size_bzE _ _ _)
  have b7 : letsSize F.Hb ≤ (F.nI + 1) * F.hsz * (4 * F.s + 5) :=
    letsSize_ofFn_le fun u => F.size_hAt _
  have b8 : letsSize F.Fb ≤ 2 * (F.k * F.k) * (4 * F.s + 5) :=
    letsSize_ofFn_le fun u => F.size_fE _ _ _
  have b9 : letsSize (List.ofFn fun u : Fin F.P2.nIn => F.in2E u) ≤ F.P2.nIn * 2 :=
    letsSize_ofFn_le fun u => le_of_eq (F.size_in2E u)
  have hS1e : letsSize F.S1 = letsSize (List.ofFn fun u : Fin F.P1.nIn => F.in1E u) +
      letsSize F.P1.prog := by
    unfold S1; rw [letsSize_append, letsSize_map_shift]
  have hS2e : letsSize F.S2 = letsSize (List.ofFn fun u : Fin F.P2.nIn => F.in2E u) +
      letsSize F.P2.prog := by
    unfold S2; rw [letsSize_append, letsSize_map_shift]
  have hP : letsSize F.prog = letsSize F.S1 + letsSize F.Meq + letsSize F.Mw + letsSize F.Phi +
      letsSize F.Xb + letsSize F.BZb + letsSize F.Hb + letsSize F.Fb + letsSize F.S2 := by
    unfold prog; simp only [letsSize_append]
  -- the feedback blocks
  have hn1 : F.P1.nIn = 2 * (F.d * F.s) := rfl
  have hn2 : F.P2.nIn = 2 * (F.k * F.s2) := rfl
  have hsz : F.hsz = 2 * (F.s * F.k) := rfl
  have hkd : F.k ≤ F.d := by unfold d; omega
  have hsd : F.s ≤ F.d := by unfold d; omega
  have hs2d : F.s2 ≤ F.d := hs2.trans hkd
  set X := (F.d + 1) * (F.d + 1) * (F.d + 1) with hX
  have hD3 : (F.d + 1) ^ 3 = X := by rw [hX]; ring
  have c1 : F.d * F.s ≤ X := mul_le_cube le_rfl hsd
  have c2 : F.d * F.d ≤ X := mul_le_cube le_rfl le_rfl
  have c3 : F.d * F.d * F.d ≤ X := cube_le_cube F.d
  have c4 : F.s * F.s ≤ X := mul_le_cube hsd hsd
  have c5 : F.k * F.s ≤ X := mul_le_cube hkd hsd
  have c7 : F.k * F.s2 ≤ X := mul_le_cube hkd hs2d
  have c8 : F.s * F.k * (4 * F.s + 5) ≤ 9 * X := upd_cube hsd hkd hsd
  have c9 : F.k * F.k * (4 * F.s + 5) ≤ 9 * X := upd_cube hkd hkd hsd
  set Y := (F.nI + 1) * X with hY
  have b7' : letsSize F.Hb ≤ 18 * Y := by
    rw [hsz] at b7
    have e : (F.nI + 1) * (2 * (F.s * F.k)) * (4 * F.s + 5) =
        (F.nI + 1) * (2 * (F.s * F.k * (4 * F.s + 5))) := by ring
    rw [e] at b7
    have := Nat.mul_le_mul_left (F.nI + 1)
      (show 2 * (F.s * F.k * (4 * F.s + 5)) ≤ 18 * X by omega)
    have e2 : (F.nI + 1) * (18 * X) = 18 * Y := by rw [hY]; ring
    omega
  have b8' : letsSize F.Fb ≤ 18 * X := by
    have : 2 * (F.k * F.k) * (4 * F.s + 5) = 2 * (F.k * F.k * (4 * F.s + 5)) := by ring
    omega
  have b3' : letsSize F.Mw ≤ 6 * X := by
    have : 2 * (F.d * F.d) * (2 * F.d + 1) = 4 * (F.d * F.d * F.d) + 2 * (F.d * F.d) := by ring
    omega
  have e3 : 32 * (F.nI + 3) * (F.d + 1) ^ 3 = 32 * Y + 64 * X := by rw [hD3, hY]; ring
  rw [e3]
  omega

end FPar

end FbC

end LinearQuerySynthesis
