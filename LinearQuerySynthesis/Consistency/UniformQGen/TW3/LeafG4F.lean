import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafG4C

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`g4_chainG` at `k = e_*(L)`, `mb = K₁`, `L = L n p`, the tables `prmV`, `pw2`, `nuDtT` (TwinNum Iface,
Iface3) and the call of `lpermCan_twin` (TwinLX IfaceB); the output is `encC (g4E n p i)` (`g4E_eq`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-- The work and width bound of the leaf, from the chain's. -/
theorem g4_work_le {N Cp Cw Cn Cl jp jw jn jl j k mb a Wch : ℕ} (hN : 1 ≤ N)
    (hj : jp + jw + jn + jl + 1 ≤ j) (hkm : k + mb ≤ 600 * N) (ha : a ≤ 73000 * N)
    (hW : Wch ≤ 8 * (Cp * N ^ jp) + 8 * (Cw * N ^ jw) + 8 * (Cn * N ^ jn) + 48 * (k + mb) + Cl * a ^ jl + 7000) :
    Wch ≤ (8 * Cp + 8 * Cw + 8 * Cn + Cl * 73000 ^ jl + Cl + 60036000) * N ^ j := by
  have e1 : N ^ jp ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e2 : N ^ jw ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e3 : N ^ jn ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e4 : N ^ jl ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e5 : N ≤ N ^ j := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e6 : 1 ≤ N ^ j := Nat.one_le_pow _ _ hN
  have h1 : Cp * N ^ jp ≤ Cp * N ^ j := Nat.mul_le_mul_left _ e1
  have h2 : Cw * N ^ jw ≤ Cw * N ^ j := Nat.mul_le_mul_left _ e2
  have h3 : Cn * N ^ jn ≤ Cn * N ^ j := Nat.mul_le_mul_left _ e3
  have h4 : Cl * a ^ jl ≤ Cl * 73000 ^ jl * N ^ j := by
    calc Cl * a ^ jl ≤ Cl * (73000 * N) ^ jl := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      _ = Cl * 73000 ^ jl * N ^ jl := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ Cl * 73000 ^ jl * N ^ j := Nat.mul_le_mul_left _ e4
  have e : (8 * Cp + 8 * Cw + 8 * Cn + Cl * 73000 ^ jl + Cl + 60036000) * N ^ j =
      8 * (Cp * N ^ j) + 8 * (Cw * N ^ j) + 8 * (Cn * N ^ j) + Cl * 73000 ^ jl * N ^ j + Cl * N ^ j +
        60036000 * N ^ j := by ring
  rw [e]
  have : 0 ≤ Cl * N ^ j := Nat.zero_le _
  omega

theorem g4_arg_le (k mb L N : ℕ) (hv : k + mb + L + 1 ≤ 600 * N) :
    1 * (k + mb + 4 + (k + mb + 1)) + (k + mb + 4) + (2 + 117 * (k + mb + 4)) + 200 + 200 + 0 + 1 ≤
      73000 * N := by
  omega

theorem g4Leaf : G4Leaf := by
  obtain ⟨Tp, Cp, jp, hP⟩ := prmV_twin
  obtain ⟨Tw, Cw, jw, hW⟩ := TW11.pw2_twin
  obtain ⟨Tn, Cn, jn, hN⟩ := TW11.nuDtT_twin
  obtain ⟨Tl, Cl, jl, hL⟩ := lpermCan_twin'
  refine ⟨g4P Tp Tw Tn Tl, 8 * Cp + 8 * Cw + 8 * Cn + Cl * 73000 ^ jl + Cl + 60036000,
    jp + jw + jn + jl + 1, fun n p i => ?_⟩
  set C := 8 * Cp + 8 * Cw + 8 * Cn + Cl * 73000 ^ jl + Cl + 60036000 with hC
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hv := g4_vals_le n p
  have hBp : Cp * (n + p + 1) ≤ C * (n + p + 1) := Nat.mul_le_mul_right _ (by omega)
  have hBw : Cw * (n + p + 1) ≤ C * (n + p + 1) := Nat.mul_le_mul_right _ (by omega)
  have hBn : Cn * (n + p + 1) ≤ C * (n + p + 1) := Nat.mul_le_mul_right _ (by omega)
  have hCl : Cl ≤ C * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
  have hBv : 100000 * (estar (Prm.L n p) + Prm.K₁ n p + Prm.L n p + 1) ≤ C * (n + p + 1) := by
    have : 60000000 * (n + p + 1) ≤ C * (n + p + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨W, hWle, hT⟩ := g4_chainG (Tp := Tp) (Tw := Tw) (Tn := Tn) (Tl := Tl) (Cl := Cl) (jl := jl) n p i
    (i + 1 ≤ Prm.J n) (prmV n p) (encL ((List.range (estar (Prm.L n p) + 1)).map (fun t => 2 ^ t)))
    (nuDtT n p i) (estar (Prm.L n p)) (Prm.K₁ n p) (Prm.L n p)
    (nuDt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl) ∘
        (Sum.elim (dtInX1 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p)) Sum.inr :
          LocW (estar (Prm.L n p) + Prm.K₁ n p + 4) (estar (Prm.L n p) + Prm.K₁ n p + 1) 1
            (ldtG (estar (Prm.L n p)) (Prm.K₁ n p)) → _))
    (prmV_get1 n p) (prmV_get2 n p) (prmV_get10 n p) (prmV_len n p) (pw2_get _) (pw2_len _) rfl
    (mono_K (np_and (hP n p)) le_rfl hBp) (mono_K (np_and (hW n p)) le_rfl hBw)
    (hN 0 0 0 (Nat.zero_le _)).ws (fun hA => mono_K (np_and (hN n p i (by omega))) le_rfl hBn)
    hL hCl hBv
  refine (mono_K hT ?_ le_rfl).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_rfl)
    (fun _ => le_rfl)
  · refine g4_work_le hN1 le_rfl (by omega) ?_ hWle
    rw [encLEs_dt_len _ _ _ _ (Or.inr rfl), encLEs_dt_len _ _ _ _ (Or.inl rfl)]
    unfold ldtG
    exact g4_arg_le _ _ _ _ hv
  · rw [tw3_encCz_zero, g4E_eq]
    rfl

end GenA2

end RS

end Refined

end LinearQuerySynthesis
