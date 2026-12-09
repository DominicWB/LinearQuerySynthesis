import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafDecC

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
**`decTwin`**: a twin over `[n, p, i]` (levels `i + 1 ≤ J`) writing `encC (decEx n p i)`, the numbered
label exchange of stage `i + 1`: `dec_chainG` at `K = K₁`, `L = L n p`, `c = dimR i`, `s = s (i + 1)`, the
tables `prmV`, `dimR`, `s` (TwinNum Iface), `nuDcT` (Iface3) and the call of `lpermCan_twin` (IfaceB).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem dec_work_le {N Cp Cd Cs Cn Cl jp jd js jn jl j K a Wch : ℕ} (hN : 1 ≤ N)
    (hj : jp + jd + js + jn + jl + 1 ≤ j) (hK : K ≤ 600 * N) (ha : a ≤ 20000 * N)
    (hW : Wch ≤ 8 * (Cp * N ^ jp) + 8 * (Cd * N ^ jd) + 8 * (Cs * N ^ js) + 8 * (Cn * N ^ jn) + 96 * K +
      Cl * a ^ jl + 2000) :
    Wch ≤ (8 * Cp + 8 * Cd + 8 * Cs + 8 * Cn + Cl * 20000 ^ jl + Cl + 80000000) * N ^ j := by
  have e1 : N ^ jp ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e2 : N ^ jd ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e3 : N ^ js ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e4 : N ^ jn ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e5 : N ^ jl ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e6 : N ≤ N ^ j := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have h1 : Cp * N ^ jp ≤ Cp * N ^ j := Nat.mul_le_mul_left _ e1
  have h2 : Cd * N ^ jd ≤ Cd * N ^ j := Nat.mul_le_mul_left _ e2
  have h3 : Cs * N ^ js ≤ Cs * N ^ j := Nat.mul_le_mul_left _ e3
  have h4 : Cn * N ^ jn ≤ Cn * N ^ j := Nat.mul_le_mul_left _ e4
  have h5 : Cl * a ^ jl ≤ Cl * 20000 ^ jl * N ^ j := by
    calc Cl * a ^ jl ≤ Cl * (20000 * N) ^ jl := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      _ = Cl * 20000 ^ jl * N ^ jl := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ Cl * 20000 ^ jl * N ^ j := Nat.mul_le_mul_left _ e5
  have e : (8 * Cp + 8 * Cd + 8 * Cs + 8 * Cn + Cl * 20000 ^ jl + Cl + 80000000) * N ^ j =
      8 * (Cp * N ^ j) + 8 * (Cd * N ^ j) + 8 * (Cs * N ^ j) + 8 * (Cn * N ^ j) + Cl * 20000 ^ jl * N ^ j +
        Cl * N ^ j + 80000000 * N ^ j := by ring
  rw [e]
  have : 0 ≤ Cl * N ^ j := Nat.zero_le _
  omega

theorem dec_arg_le (K N : ℕ) (hK : K ≤ 600 * N) (hN : 1 ≤ N) :
    2 * (K + 2 + K) + (K + 2) + (2 + 20 * (K + 2)) + 32 + 32 + 0 + 1 ≤ 20000 * N := by
  omega

/-- `c + s + L < 2 ^ B` from `c + s ≤ 2 ^ n` and `n + L + 2 ≤ B`. -/
theorem sum_lt_pow {c s L n B : ℕ} (hcs : c + s ≤ 2 ^ n) (hB : n + L + 2 ≤ B) :
    c + s + L < 2 ^ B := by
  have h1 : L < 2 ^ L := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ 2 ^ (n + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ L ≤ 2 ^ (n + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (n + L + 2) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have h5 : 2 ^ (n + L + 2) = 4 * 2 ^ (n + L) := by rw [pow_add]; ring
  omega

theorem decTwin : ∃ (T : LProg) (C j : ℕ), ∀ (n p i : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ Prm.J n)
      (fun _ _ => encC (decEx n p i)) (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨Tp, Cp, jp, hP⟩ := prmV_twin
  obtain ⟨Td, Cd, jd, hD⟩ := dimR_twin
  obtain ⟨Ts, Cs, js, hS⟩ := s_twin
  obtain ⟨Tn, Cn, jn, hN⟩ := TW11.nuDcT_twin
  obtain ⟨Tl, Cl, jl, hL⟩ := lpermCan_twin'
  refine ⟨decP Tp Td Ts Tn Tl, 8 * Cp + 8 * Cd + 8 * Cs + 8 * Cn + Cl * 20000 ^ jl + Cl + 80000000,
    jp + jd + js + jn + jl + 1, fun n p i => ?_⟩
  set C := 8 * Cp + 8 * Cd + 8 * Cs + 8 * Cn + Cl * 20000 ^ jl + Cl + 80000000 with hC
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hv := g4_vals_le n p
  have hJ := Prm.J_le n
  have hB : ∀ X, X ≤ C → X * (n + p + 1) ≤ C * (n + p + 1) := fun X hX => Nat.mul_le_mul_right _ hX
  have hCl : Cl ≤ C * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
  have hBv : 100000 * (Prm.K₁ n p + Prm.J n + 1) ≤ C * (n + p + 1) := by
    have : 80000000 * (n + p + 1) ≤ C * (n + p + 1) := hB _ (by omega)
    omega
  have hDB : i + 1 ≤ Prm.J n → dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p <
      2 ^ (C * (n + p + 1)) := fun hi =>
    sum_lt_pow (by have := (Prm.ok n p).hDmax (i + 1) hi; simpa only [dimR] using this) (by
      have : 200 * (n + p + 1) ≤ C * (n + p + 1) := hB _ (by omega)
      have := Elem.L_le_lin n p
      omega)
  obtain ⟨W, hWle, hT⟩ := dec_chainG (Tp := Tp) (Td := Td) (Ts := Ts) (Tn := Tn) (Tl := Tl) (Cl := Cl)
    (jl := jl) n p i (Prm.J n) (prmV n p) [(dimR (Prm.d₀ n) (Prm.s n) i : ℤ)] [(Prm.s n (i + 1) : ℤ)]
    (nuDcT n p i) (Prm.K₁ n p) (Prm.L n p) (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1))
    (nuDc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl) ∘
        (Sum.elim (lpDecIn (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) Sum.inr :
          LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (2 + 20 * (Prm.K₁ n p + 2)) → _))
    (prmV_get1 n p) (prmV_get2 n p) (by have := prmV_len n p; omega) rfl rfl rfl
    (mono_K (np_and (hP n p)) le_rfl (hB _ (by omega))) (hD 0 0 0 (Nat.zero_le _)).ws
    (fun hA => mono_K (np_and (hD n p i (by omega))) le_rfl (hB _ (by omega)))
    (IsTwin.of_imp (hS 0 0 0 (Nat.zero_le _)).ws
      (fun hA => mono_K (np_and (hS n p (i + 1) hA)) le_rfl (hB _ (by omega))))
    (hN 0 0 0 (Nat.zero_le _)).ws (fun hA => mono_K (np_and (hN n p i (by omega))) le_rfl (hB _ (by omega)))
    hL hCl hBv hDB
  refine (mono_K hT ?_ le_rfl).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_rfl)
    (fun _ => le_rfl)
  · refine dec_work_le hN1 le_rfl (by omega) ?_ hWle
    rw [encLEs_dec_len]
    exact dec_arg_le _ _ (by omega) hN1
  · rw [tw3_encCz_zero, decE_eq]

end GenA2

end RS

end Refined

end LinearQuerySynthesis
