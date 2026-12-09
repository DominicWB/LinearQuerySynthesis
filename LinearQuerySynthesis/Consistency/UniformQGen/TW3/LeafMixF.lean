import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafMixC

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
**`mixTwin`**: a twin over `[n, p, i]` (levels `i + 1 ≤ J`) writing `encC (mixEx n p i)`, the numbered
mixed exchange of stage `i + 1`: `mix_chainG` at `K = K₁`, `L = L n p`, `e = e_*(L)`, `ℓ = ⌈log₂(L+1)⌉`,
`c = dimR i`, the tables `prmV`, `dimR`, `pw2` (TwinNum Iface, Iface3), `nuMxT` (Iface3) and the call of
`lpermCan_twin` (IfaceB).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem pw2_getD {e t : ℕ} (ht : t ≤ e) :
    (encL ((List.range (e + 1)).map (fun t => 2 ^ t))).getD t 0 = ((2 ^ t : ℕ) : ℤ) := by
  simp [encL, List.getD_eq_getElem?_getD, show t < e + 1 by omega]

theorem mul2_lt_pow {X Y B : ℕ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hB : X + Y ≤ B) : 2 + X * Y < 2 ^ B := by
  have h1 : X + 1 ≤ 2 ^ X := Nat.lt_two_pow_self
  have h2 : Y + 1 ≤ 2 ^ Y := Nat.lt_two_pow_self
  have h3 := Nat.mul_le_mul h1 h2
  rw [← pow_add] at h3
  have h4 : 2 ^ (X + Y) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  nlinarith

theorem prodD_lt_pow {L c n B : ℕ} (hc : c ≤ 2 ^ n) (hB : n + L + 2 ≤ B) : (L + 1) * c * 2 < 2 ^ B := by
  have h1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have h2 : (L + 1) * c * 2 ≤ 2 ^ L * 2 ^ n * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 hc)
  have h3 : 2 ^ L * 2 ^ n * 2 = 2 ^ (n + L + 1) := by rw [pow_succ, pow_add]; ring
  have h4 : 2 ^ (n + L + 1) < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem prodC_lt_pow {c ℓ n B : ℕ} (hc : c ≤ 2 ^ n) (hB : n + ℓ + 1 ≤ B) : c * 2 ^ ℓ < 2 ^ B := by
  have h2 : c * 2 ^ ℓ ≤ 2 ^ n * 2 ^ ℓ := Nat.mul_le_mul_right _ hc
  have h3 : 2 ^ n * 2 ^ ℓ = 2 ^ (n + ℓ) := by rw [pow_add]
  have h4 : 2 ^ (n + ℓ) < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem mix_arg_le (K ℓ N : ℕ) (hK : K ≤ 600 * N) (hℓ : ℓ ≤ 600 * N) (hN : 1 ≤ N) :
    1 * ((K + K + K + 4) + (K + K + 1 + K)) + (K + K + K + 4) + (2 + (55 + 42 * ℓ) * (K + K + K + 4)) +
      (140 + 96 * ℓ) + (140 + 96 * ℓ) + 0 + 1 ≤ 50000000 * N ^ 2 := by
  have h1 : (55 + 42 * ℓ) * (K + K + K + 4) ≤ (25255 * N) * (1804 * N) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (25255 * N) * (1804 * N) = 45560020 * N ^ 2 := by ring
  have h3 : N ≤ N ^ 2 := by nlinarith
  omega

theorem mix_work_le {N Cp Cd Cw Cn Cl jp jd jw jn jl j K ℓ a Wch : ℕ} (hN : 1 ≤ N)
    (hj : jp + jd + jw + jn + 2 * jl + 1 ≤ j) (hK : K + ℓ ≤ 1200 * N) (ha : a ≤ 50000000 * N ^ 2)
    (hW : Wch ≤ 8 * (Cp * N ^ jp) + 8 * (Cd * N ^ jd) + 8 * (Cw * N ^ jw) + 8 * (Cn * N ^ jn) +
      10000 * (K + ℓ + 1) + Cl * a ^ jl) :
    Wch ≤ (8 * Cp + 8 * Cd + 8 * Cw + 8 * Cn + Cl * 50000000 ^ jl + Cl + 80000000) * N ^ j := by
  have e1 : N ^ jp ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e2 : N ^ jd ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e3 : N ^ jw ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e4 : N ^ jn ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e5 : N ^ (2 * jl) ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e6 : N ≤ N ^ j := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e7 : 1 ≤ N ^ j := Nat.one_le_pow _ _ hN
  have h1 : Cp * N ^ jp ≤ Cp * N ^ j := Nat.mul_le_mul_left _ e1
  have h2 : Cd * N ^ jd ≤ Cd * N ^ j := Nat.mul_le_mul_left _ e2
  have h3 : Cw * N ^ jw ≤ Cw * N ^ j := Nat.mul_le_mul_left _ e3
  have h4 : Cn * N ^ jn ≤ Cn * N ^ j := Nat.mul_le_mul_left _ e4
  have h5 : Cl * a ^ jl ≤ Cl * 50000000 ^ jl * N ^ j := by
    calc Cl * a ^ jl ≤ Cl * (50000000 * N ^ 2) ^ jl := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      _ = Cl * 50000000 ^ jl * N ^ (2 * jl) := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]
      _ ≤ Cl * 50000000 ^ jl * N ^ j := Nat.mul_le_mul_left _ e5
  have e : (8 * Cp + 8 * Cd + 8 * Cw + 8 * Cn + Cl * 50000000 ^ jl + Cl + 80000000) * N ^ j =
      8 * (Cp * N ^ j) + 8 * (Cd * N ^ j) + 8 * (Cw * N ^ j) + 8 * (Cn * N ^ j) +
        Cl * 50000000 ^ jl * N ^ j + Cl * N ^ j + 80000000 * N ^ j := by ring
  rw [e]
  have : 0 ≤ Cl * N ^ j := Nat.zero_le _
  omega

theorem mixTwin : ∃ (T : LProg) (C j : ℕ), ∀ (n p i : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ Prm.J n)
      (fun _ _ => encC (mixEx n p i)) (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨Tp, Cp, jp, hP⟩ := prmV_twin
  obtain ⟨Td, Cd, jd, hD⟩ := dimR_twin
  obtain ⟨Tw, Cw, jw, hW⟩ := TW11.pw2_twin
  obtain ⟨Tn, Cn, jn, hN⟩ := TW11.nuMxT_twin
  obtain ⟨Tl, Cl, jl, hL⟩ := lpermCan_twin'
  refine ⟨mixP Tp Td Tw Tn Tl, 8 * Cp + 8 * Cd + 8 * Cw + 8 * Cn + Cl * 50000000 ^ jl + Cl + 80000000,
    jp + jd + jw + jn + 2 * jl + 1, fun n p i => ?_⟩
  set C := 8 * Cp + 8 * Cd + 8 * Cw + 8 * Cn + Cl * 50000000 ^ jl + Cl + 80000000 with hC
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hv := g4_vals_le n p
  have hL1 : 1 ≤ Prm.L n p := (Prm.ok n p).hL1
  have hℓe : Nat.clog 2 (Prm.L n p + 1) + 1 = estar (Prm.L n p) := clog_succ_eq hL1
  have hℓ : 1 ≤ Nat.clog 2 (Prm.L n p + 1) := Nat.clog_pos (by norm_num) (by omega)
  have hB : ∀ X, X ≤ C → X * (n + p + 1) ≤ C * (n + p + 1) := fun X hX => Nat.mul_le_mul_right _ hX
  have hBig : 80000000 * (n + p + 1) ≤ C * (n + p + 1) := hB _ (by omega)
  have hLl := Elem.L_le_lin n p
  have hCl : Cl ≤ C * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
  have hc : i + 1 ≤ Prm.J n → dimR (Prm.d₀ n) (Prm.s n) i ≤ 2 ^ n := fun hi => by
    have := (Prm.ok n p).hDmax i (by omega)
    simpa only [dimR] using this
  obtain ⟨W, hWle, hT⟩ := mix_chainG (Tp := Tp) (Td := Td) (Tw := Tw) (Tn := Tn) (Tl := Tl) (Cl := Cl)
    (jl := jl) n p i (Prm.J n) (prmV n p) [(dimR (Prm.d₀ n) (Prm.s n) i : ℤ)]
    (encL ((List.range (estar (Prm.L n p) + 1)).map (fun t => 2 ^ t))) (nuMxT n p i)
    (Prm.K₁ n p) (Prm.L n p) (estar (Prm.L n p)) (Nat.clog 2 (Prm.L n p + 1)) (dimR (Prm.d₀ n) (Prm.s n) i)
    (nuMx (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl) ∘
        (Sum.elim (lpMixIn (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (Prm.K₁ n p) (Prm.K₁ n p)) Sum.inr :
          LocW (Prm.K₁ n p + Prm.K₁ n p + Prm.K₁ n p + 4) (Prm.K₁ n p + Prm.K₁ n p + 1 + Prm.K₁ n p) 1
            (2 + (55 + 42 * Nat.clog 2 (Prm.L n p + 1)) * (Prm.K₁ n p + Prm.K₁ n p + Prm.K₁ n p + 4)) → _))
    (prmV_get1 n p) (prmV_get2 n p) (prmV_get10 n p) (prmV_len n p) hℓe hℓ rfl
    (fun t ht => pw2_getD (by omega)) (by simp [encL]; omega) rfl
    (mono_K (np_and (hP n p)) le_rfl (hB _ (by omega))) (hD 0 0 0 (Nat.zero_le _)).ws
    (fun hA => mono_K (np_and (hD n p i (by omega))) le_rfl (hB _ (by omega)))
    (mono_K (np_and (hW n p)) le_rfl (hB _ (by omega)))
    (hN 0 0 0 (Nat.zero_le _)).ws (fun hA => mono_K (np_and (hN n p i (by omega))) le_rfl (hB _ (by omega)))
    hL hCl (by omega)
    (fun hi => prodD_lt_pow (hc hi) (by omega))
    (fun hi => prodC_lt_pow (hc hi) (by omega))
    (mul2_lt_pow (by omega) (by omega) (by omega))
  refine (mono_K hT ?_ le_rfl).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_rfl)
    (fun _ => le_rfl)
  · refine mix_work_le hN1 le_rfl (by omega) ?_ hWle
    rw [encLEs_lmixProg_len _ _ _ _ hℓ]
    exact mix_arg_le _ _ _ (by omega) (by omega) hN1
  · rw [tw3_encCz_zero, mixE_eq]

end GenA2

end RS

end Refined

end LinearQuerySynthesis
