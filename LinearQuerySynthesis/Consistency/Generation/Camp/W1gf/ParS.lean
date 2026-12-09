import LinearQuerySynthesis.Consistency.Generation.Camp.W1gf.Par

set_option autoImplicit false

/-!
`parP = parA; parB; parC` at the width `Z = 3 vA2 + 20`. Its time is `(costPA + costPB + 4) uC Z`, and
`par_cost` bounds that by `32974560 · BdG`: the modulus search is `≤ 2672 (2^n)² (n+1)²` steps, the rest
`≤ 1000 (n + p + 1)` steps, and `uC Z ≤ 8980 vA2²`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gf

open Exec Gen W1jB Refined GF2 W1y

/-- **The parameter program.** -/
def parP : Prog := .seq parA (.seq parB parC)

/-- The width of the parameter program. -/
def Zpar (n p : ℕ) : ℕ := 3 * vA2 n p + 20

/-! ### The time -/

theorem uC_Zpar (n p : ℕ) : uC (Zpar n p) ≤ 8980 * vA2 n p ^ 2 := by
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  unfold uC Zpar cB
  generalize vA2 n p = v at hv ⊢
  nlinarith

theorem modSearch_le (n : ℕ) :
    2 ^ fieldDeg n * (cF (fieldDeg n) (2 * fieldDeg n + 4) + 1) ≤ 2672 * ((2 ^ n) ^ 2 * (n + 1) ^ 2) := by
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  set m := fieldDeg n with hm
  have hq1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hq2 : 2 ^ (m / 2 + 1) ≤ 2 * 2 ^ m := by
    rw [← pow_succ']; exact two_pow_le (by omega)
  have hQ : (m + 1) * (16 * (2 * m + 4) + 16) + 4 * (2 * m + 4) + 13 ≤ 75 * (m + 1) ^ 2 := by nlinarith
  have hcF : cF m (2 * m + 4) + 1 ≤ 167 * (2 ^ m * (m + 1) ^ 2) := by
    unfold W1y.cF
    have h1 : 2 ^ (m / 2 + 1) * ((m + 1) * (16 * (2 * m + 4) + 16) + 4 * (2 * m + 4) + 13) ≤
        (2 * 2 ^ m) * (75 * (m + 1) ^ 2) := Nat.mul_le_mul hq2 hQ
    have h2 : m + 17 ≤ 17 * (2 ^ m * (m + 1) ^ 2) := by
      have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have : (m + 1) ^ 2 ≤ 2 ^ m * (m + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have e : (2 * 2 ^ m) * (75 * (m + 1) ^ 2) = 150 * (2 ^ m * (m + 1) ^ 2) := by ring
    omega
  have hqn : 2 ^ m ≤ 2 * 2 ^ n := by rw [← pow_succ']; exact two_pow_le (by omega)
  have hm2 : (m + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
    have : m + 1 ≤ 2 * (n + 1) := by omega
    calc (m + 1) ^ 2 ≤ (2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 4 * (n + 1) ^ 2 := by ring
  calc 2 ^ m * (cF m (2 * m + 4) + 1) ≤ 2 ^ m * (167 * (2 ^ m * (m + 1) ^ 2)) := Nat.mul_le_mul_left _ hcF
    _ = 167 * ((2 ^ m) ^ 2 * (m + 1) ^ 2) := by ring
    _ ≤ 167 * ((2 * 2 ^ n) ^ 2 * (4 * (n + 1) ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hqn 2) hm2)
    _ = 2672 * ((2 ^ n) ^ 2 * (n + 1) ^ 2) := by ring

theorem rest_le (n p : ℕ) : 4 * fieldDeg n + 14 + costPB n p + 4 ≤ 1000 * (n + p + 1) := by
  have hmn := fieldDeg_le n
  have hJ := Prm.J_le n
  have hL := Refined.RS.L_le_clog n p
  have h3 : Nat.clog 2 (n + 2) ≤ n + 2 := clog_le_self _
  unfold costPB; omega

theorem bdG_ge (n p : ℕ) :
    (2 ^ n) ^ 2 * (n + 1) ^ 2 * vA2 n p ^ 2 ≤ BdG n p ∧ (n + p + 1) * vA2 n p ^ 2 ≤ BdG n p := by
  have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1 ≤ (n + p + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : n + p + 1 ≤ (n + p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h4 : 1 ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hT : (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 ≤ BdG n p := by unfold BdG; omega
  refine ⟨le_trans ?_ hT, le_trans ?_ hT⟩
  · have : (2 ^ n) ^ 2 * (n + 1) ^ 2 ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 :=
      calc (2 ^ n) ^ 2 * (n + 1) ^ 2 ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 := Nat.mul_le_mul_left _ h1
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_right _ this
  · have : n + p + 1 ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 :=
      h3.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.mul_le_mul_right _ this

/-- **The time of the parameter program** against the budget. -/
theorem par_cost (n p : ℕ) : (costPA n + costPB n p + 4) * uC (Zpar n p) ≤ 32974560 * BdG n p := by
  have hA := modSearch_le n
  have hR := rest_le n p
  have hU := uC_Zpar n p
  obtain ⟨hB1, hB2⟩ := bdG_ge n p
  have hc : costPA n + costPB n p + 4 ≤ 2672 * ((2 ^ n) ^ 2 * (n + 1) ^ 2) + 1000 * (n + p + 1) := by
    unfold costPA; omega
  calc (costPA n + costPB n p + 4) * uC (Zpar n p)
      ≤ (2672 * ((2 ^ n) ^ 2 * (n + 1) ^ 2) + 1000 * (n + p + 1)) * (8980 * vA2 n p ^ 2) := Nat.mul_le_mul hc hU
    _ = 2672 * 8980 * ((2 ^ n) ^ 2 * (n + 1) ^ 2 * vA2 n p ^ 2) + 1000 * 8980 * ((n + p + 1) * vA2 n p ^ 2) := by
        ring
    _ ≤ 2672 * 8980 * BdG n p + 1000 * 8980 * BdG n p :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hB1) (Nat.mul_le_mul_left _ hB2)
    _ = 32974560 * BdG n p := by ring

/-! ### The values fit the width -/

theorem Zpar_facts (n p : ℕ) :
    9 ≤ Zpar n p ∧ 2 * n + 10 ≤ Zpar n p ∧ 512 * (n + p + 3) ≤ 2 ^ Zpar n p ∧
      32 * (2 ^ n * 2 ^ Nat.clog 2 (n + p + 3)) ≤ 2 ^ Zpar n p := by
  have h1 : n + p + 3 ≤ 2 ^ Nat.clog 2 (n + p + 3) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ (Nat.clog 2 (n + p + 3) + 9) ≤ 2 ^ Zpar n p := two_pow_le (by unfold Zpar vA2; omega)
  have h3 : 2 ^ (n + Nat.clog 2 (n + p + 3) + 5) ≤ 2 ^ Zpar n p := two_pow_le (by unfold Zpar vA2; omega)
  rw [pow_add] at h2
  rw [pow_add, pow_add] at h3
  refine ⟨by unfold Zpar; omega, by unfold Zpar vA2; omega, by norm_num at h2; nlinarith, ?_⟩
  norm_num at h3; linarith

/-! ### The parameters -/

theorem aMr_get (n p i : ℕ) :
    (PrmC.aMr n p i).getD 0 0 = n ∧ (PrmC.aMr n p i).getD 1 0 = p ∧ (PrmC.aMr n p i).getD 2 0 = Prm.J n ∧
      (PrmC.aMr n p i).getD 7 0 = Prm.s n (i + 1) ∧ (PrmC.aMr n p i).getD 9 0 = Prm.s n (i + 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`ParSpec`**: the nine table parameters into registers `32, …, 40`. -/
theorem parSpec : W1z.ParSpec := by
  refine ⟨parP, 32974560, fun n p i _ s hat => ?_⟩
  obtain ⟨g0, g1, g2, g7, g9⟩ := aMr_get n p i
  have a20 : s.reg 20 = (n : ℤ) := by have := hat 0 (by norm_num); rw [g0] at this; exact this
  have a21 : s.reg 21 = (p : ℤ) := by have := hat 1 (by norm_num); rw [g1] at this; exact this
  have a22 : s.reg 22 = (Prm.J n : ℤ) := by have := hat 2 (by norm_num); rw [g2] at this; exact this
  have a27 : s.reg 27 = (Prm.s n (i + 1) : ℤ) := by have := hat 7 (by norm_num); rw [g7] at this; exact this
  have a29 : s.reg 29 = (Prm.s n (i + 2) : ℤ) := by have := hat 9 (by norm_num); rw [g9] at this; exact this
  obtain ⟨z9, z2n, z512, z32⟩ := Zpar_facts n p
  set Z := Zpar n p with hZ
  -- chunk A
  obtain ⟨A32, A33, A34, A36, Afr, Aarr, Aout, Acost⟩ := parA_spec (Z := Z) s z9 z2n a20
  set s1 := (parA.run s).val with hs1
  -- chunk B
  obtain ⟨B35, B37, Bfr, Barr, Bout, Bcost⟩ := parB_spec (Z := Z) (n := n) (p := p) s1 z9 (by
      have := Prm.J_le n; omega) (by rw [Afr 21 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact a21)
    (by rw [Afr 22 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact a22)
  set s2 := (parB.run s1).val with hs2
  -- chunk C
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  have hnZ1 : W1z.nZ n p = 1 + Prm.L n p * fieldDeg n := rfl
  have hnZ := W1z.nZ_le n p
  have hlen := W1z.lenB_lt n p i 12
  rw [show 12 + 3 * vA2 n p + 8 = Z by rw [hZ]; unfold Zpar; omega] at hlen
  have hnZZ : W1z.nZ n p < 2 ^ Z := by
    have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h2 : n + p + 1 ≤ 2 ^ Nat.clog 2 (n + p + 3) := by
      have := Nat.le_pow_clog (show 1 < 2 by norm_num) (n + p + 3); omega
    have h3 : (n + 1) * (n + p + 1) ≤ 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) := Nat.mul_le_mul h1 h2
    have h4 : 21 * (n + 1) * (n + p + 1) = 21 * ((n + 1) * (n + p + 1)) := by ring
    have h5 : 0 < 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) := by positivity
    omega
  have hLm : Prm.L n p ≤ Prm.L n p * fieldDeg n := Nat.le_mul_of_pos_right _ (by omega)
  have hs2b : Prm.s n (i + 2) < 2 ^ Z := by
    have := _root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n (i + 2)
    have : 2 ^ n < 2 ^ Z := two_pow_lt (by omega)
    omega
  obtain ⟨C38, C39, C40, Cfr, Carr, Cout, Ccost⟩ := parC_spec (Z := Z) (L := Prm.L n p) (m := fieldDeg n)
    (a := Prm.s n (i + 1)) (b := Prm.s n (i + 2)) s2 z9 (by omega) (by omega) hs2b (by omega) (W1z.s_mono n i)
    (by rw [← hnZ1]; exact hlen) B35
    (by rw [Bfr 36 (by omega) (by omega) (by omega)]; exact A36)
    (by rw [Bfr 27 (by omega) (by omega) (by omega), Afr 27 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact a27)
    (by rw [Bfr 29 (by omega) (by omega) (by omega), Afr 29 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact a29)
  set s3 := (parC.run s2).val with hs3
  have hrun : (parP.run s).val = s3 := rfl
  have hcost : (parP.run s).cost = (parA.run s).cost + ((parB.run s1).cost + (parC.run s2).cost) := rfl
  rw [hrun, hcost]
  refine ⟨⟨fun j hj => ?_, fun r hr hr' => ?_, ?_, ?_⟩, ?_⟩
  · interval_cases j
    · rw [Cfr 32 (by omega) (by omega) (by omega) (by omega), Bfr 32 (by omega) (by omega) (by omega), A32]; rfl
    · rw [Cfr 33 (by omega) (by omega) (by omega) (by omega), Bfr 33 (by omega) (by omega) (by omega), A33]; rfl
    · rw [Cfr 34 (by omega) (by omega) (by omega) (by omega), Bfr 34 (by omega) (by omega) (by omega), A34]; rfl
    · rw [Cfr 35 (by omega) (by omega) (by omega) (by omega), B35]; rfl
    · rw [Cfr 36 (by omega) (by omega) (by omega) (by omega), Bfr 36 (by omega) (by omega) (by omega), A36]; rfl
    · rw [Cfr 37 (by omega) (by omega) (by omega) (by omega), B37]; rfl
    · rw [C38, ← hnZ1]; rfl
    · rw [C39, ← hnZ1]; rfl
    · rw [C40, ← hnZ1]; rfl
  · rw [Cfr r (by omega) (by omega) (by omega) (by omega), Bfr r (by omega) (by omega) (by omega),
      Afr r (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [Carr, Barr, Aarr]
  · rw [Cout, Bout, Aout]
  · have := par_cost n p
    rw [← hZ] at this
    have e : (costPA n + costPB n p + 4) * uC Z = costPA n * uC Z + (costPB n p * uC Z + 4 * uC Z) := by ring
    omega

end W1gf

end IBC

end LinearQuerySynthesis

