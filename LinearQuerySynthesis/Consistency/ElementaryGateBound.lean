import LinearQuerySynthesis.Elem.MainEG

/-!
# Eq. (E.34): the elementary gate bound with the rotation word length explicit

* `Elem.gatesE_le_ms`, `Elem.thm11_elementary_bit_ms`: the elementary gate count of the equal-register construction is at
  most `11·10⁹ (J+1)[(J+1) X + X²](b⁴ + L_w)`, `X = Elem.XE n p`, `b = Elem.bE n p`, for rotation words
  of length at most `L_w`; `Elem.gatesE_le_ms_of_word` is the printed form of Eq. (E.34) for
  `L_w ≤ c b⁴`.
* PARTIAL: the bound carries `L_w`; the printed form needs rotation words of length `O(b⁴)`, and the
  exponent of `RzSynth` is existential. The width is not improved.
-/

/-!
## The elementary gate count of the equal-register construction in the form of Eq. (E.34)

The manuscript's bound is `O((J+1)[(J+1)(K+b_work) + (K+b_work)²](1+b_work)⁴)`, the last factor
being the length of the rotation words. `Elem.gatesE_le` bounds the same count by `Z⁶ (Lw + 1)`
after replacing every parameter by `Z = 1300 (n+p+1)`. Here the stage count is kept apart from the
small parameters:

* `Elem.bE n p = K₂ + K_M + ⌈log₂(L+1)⌉` bounds every small parameter (`ppT_le_bE`) and is
  `O(n + p + log(J+1))` (`bE_le`): the manuscript's `b_work`;
* `Elem.XE n p = (L+1) K_M + 6K₁ + 2K_W + 2q + mb + 4` is the number of register wires of one stage
  (`Elem.cEW`), at most `(L+1) K_M + 18 b` (`XE_le`): the manuscript's `K + b_work`, with
  `K = (L+1) K_M` the phase register of one depth;
* **`Elem.gatesE_le_ms`**:
  `gatesE n p Lw ≤ 11·10⁹ (J+1)[(J+1) X + X²](b⁴ + Lw)` for rotation words of length at most `Lw`;
* `Elem.gatesE_le_ms_of_word`: for `Lw ≤ c b⁴` this is `11·10⁹ (c+1) (J+1)[(J+1) X + X²] b⁴`,
  the expression of Eq. (E.34);
* **`Elem.thm11_elementary_bit_ms`**: `Elem.thm11_elementary_bit` with that gate bound.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The stage count, split -/

/-- The gates of a stage that depend neither on the truncation `L` nor on the child: the
preparations, exchanges and the degree test. -/
abbrev stS (pp : PPar) (k mb Lw : ℕ) : ℕ :=
  6 * (2 * prepG pp Lw + mixB pp mb pp.K₁ + decB pp + dtB k mb) + 2 * bsB pp.K₁ + decB pp

/-- **The gates of a stage**: the `L`-free part, eighteen grid Fourier transforms, three grid
negations and four port tests. -/
theorem stG_split (pp : PPar) (k L mb Lw nO wO nI wI : ℕ) :
    stG pp k L mb Lw nO wO nI wI =
      stS pp k mb Lw + 18 * qG k L Lw + 3 * negB k L + 2 * portsB pp nO wO nI wI := by
  simp only [stG, unOutB, unInB, stS]
  ring

theorem stS_le_ppZ {pp : PPar} {Z : ℕ} (h : PLe pp Z) {k mb : ℕ} (Lw : ℕ) (hk : k ≤ Z)
    (hmb : mb ≤ Z) : stS pp k mb Lw ≤ stS (ppZ Z) Z Z Lw := by
  obtain ⟨hK₁, hq, hK₂, hKh, hb, hbB⟩ := h
  simp only [stS, prepG, pUB, pAB, mixB, decB, dtB, bsB, pSubG, pXG, pDG, pNG, pPhG, pDecG,
    pMixG, pMixN, pMixWd, dtG, bsG, pSubWd, pXWd, pDWd, pNWd, pPhWd, pDecWd]
  gcongr

theorem stS_poly {Z : ℕ} (hZ : 1 ≤ Z) (Lw : ℕ) :
    stS (ppZ Z) Z Z Lw ≤ 136339992 * Z ^ 4 + 96 * (Z * Lw) := by
  simp only [stS, prepG, pUB, pAB, mixB, decB, dtB, bsB, pSubG, pXG, pDG, pNG, pPhG, pDecG,
    pMixG, pMixN, pMixWd, dtG, bsG, pSubWd, pXWd, pDWd, pNWd, pPhWd, pDecWd]
  have p1 : Z ≤ Z ^ 4 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ
  ring_nf
  omega

theorem trmBW_poly' {Z : ℕ} (hZ : 1 ≤ Z) (Lw : ℕ) :
    trmBW (ppZ Z) 255 Lw 26 (7 * Z + 3) (8 * Z + 5) (Z + 2) Z ≤
      10405852512 * Z ^ 4 + 27560 * (Z * Lw) := by
  simp only [trmBW, ctGW, prepG, pUB, pAB, mixB, shB, bsB, portB, ptG, pSubG, pXG, pDG, pNG,
    pPhG, pMixG, pMixN, pMixWd, shG, bsG, pSubWd, pXWd, pDWd, pNWd, pPhWd]
  have p1 : Z ≤ Z ^ 4 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ
  have q0 : Lw ≤ Z * Lw := Nat.le_mul_of_pos_left _ (by omega)
  ring_nf
  ring_nf at q0
  omega

/-- The grid Fourier transforms: `(L+1) k² (2 Lw + 60)` gates. -/
theorem qG_le (k L Lw : ℕ) : qG k L Lw ≤ (L + 1) * k * k * (2 * Lw + 60) := by
  simp only [qG]
  calc (L + 1) * (k * k * (2 * Lw + 59) + k) ≤ (L + 1) * (k * k * (2 * Lw + 59) + k * k) := by
        gcongr; exact Nat.le_mul_self k
    _ = (L + 1) * k * k * (2 * Lw + 60) := by ring

/-- The grid negation: `49647 (L+1) k³` gates. -/
theorem negB_le {k : ℕ} (hk : 1 ≤ k) (L : ℕ) : negB k L ≤ 49647 * ((L + 1) * k) * k ^ 2 := by
  simp only [negB, negG, letsSize_negEs]
  obtain ⟨t, ht⟩ : ∃ t, t = (L + 1) * k * k ^ 2 := ⟨_, rfl⟩
  have h1 : (k + 2) ^ 2 ≤ 9 * k ^ 2 := by
    calc (k + 2) ^ 2 ≤ (3 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * k ^ 2 := by ring
  have h2 : 3 * k + 3 ≤ 6 * k := by omega
  have hmain : 6 * (k + 2) ^ 2 * ((L + 1) * (3 * k + 3)) ≤ 324 * t := by
    calc 6 * (k + 2) ^ 2 * ((L + 1) * (3 * k + 3)) ≤ 6 * (9 * k ^ 2) * ((L + 1) * (6 * k)) := by
          gcongr
      _ = 324 * t := by rw [ht]; ring
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  have ha2 : (L + 1) * k ≤ t := by rw [ht]; exact Nat.le_mul_of_pos_right _ (by omega)
  have ha1 : 1 ≤ t := le_trans (Nat.mul_pos (by omega) (by omega)) ha2
  have e : 49647 * ((L + 1) * k) * k ^ 2 = 49647 * t := by rw [ht]; ring
  rw [e]
  omega

theorem portB_eq (n K w : ℕ) : portB n K w = 346 + 912 * (w ^ 2 * (3 * n + 3 * K + 15)) := by
  simp only [portB, ptG]
  ring

/-- The four port tests of a stage, on at most `T` wires of width at most `w`. -/
theorem portsB_le {pp : PPar} {B : ℕ} (hK : pp.K₁ ≤ B) {nT wO wI w T : ℕ} (hO : wO ≤ w)
    (hI : wI ≤ w) (hT : nT ≤ T) :
    portsB pp nT wO nT wI ≤ 2 * (346 + 912 * (w ^ 2 * (3 * T + 3 * B + 15))) := by
  simp only [portsB]
  rw [portB_eq, portB_eq]
  have h1 : wO ^ 2 * (3 * nT + 3 * 0 + 15) ≤ w ^ 2 * (3 * T + 3 * B + 15) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hO 2) (by omega)
  have h2 : wI ^ 2 * (3 * nT + 3 * pp.K₁ + 15) ≤ w ^ 2 * (3 * T + 3 * B + 15) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hI 2) (by omega)
  omega

/-! ### The arithmetic -/

/-- **The arithmetic of the gate bound**: the terminal `T`, `J` stages (`S` the `L`-free part, `Q`
a grid Fourier transform, `N` a grid negation, `Pt` two port tests) and the lookups `Lk`, in terms
of the stage size `X`, the bit length `B` and the word length `Lw`. -/
theorem gates_arith (J X B Lw kk k T S Q N Pt Lk : ℕ) (hB1 : 1 ≤ B) (hBX : B ≤ X)
    (hkk : kk ≤ X) (hk : k ≤ B)
    (hT : T ≤ 10405852512 * B ^ 4 + 27560 * (B * Lw))
    (hS : S ≤ 136339992 * B ^ 4 + 96 * (B * Lw))
    (hQ : Q ≤ kk * k * (2 * Lw + 60))
    (hN : N ≤ 49647 * kk * k ^ 2)
    (hP : Pt ≤ 2 * (346 + 912 * ((13 * B) ^ 2 * (3 * (2 * ((J + 1) * X)) + 3 * B + 15))))
    (hLk : Lk ≤ 54696 * ((J + 1) * B)) :
    T + J * (S + 18 * Q + 3 * N + 2 * Pt) + Lk ≤
      11000000000 * ((J + 1) * ((J + 1) * X + X ^ 2)) * (B ^ 4 + Lw) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (J + 1) * ((J + 1) * X + X ^ 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = B ^ 4 + Lw := ⟨_, rfl⟩
  rw [← hM, ← hR]
  have hX1 : 1 ≤ X := hB1.trans hBX
  have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB1
  have hB2 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB1 (by norm_num)
  have hB4R : B ^ 4 ≤ R := by omega
  have hLwR : Lw ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  have x2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX1
  have bx : B ≤ X ^ 2 := hBX.trans hXX
  have i1 : X ^ 2 ≤ (J + 1) * X + X ^ 2 := Nat.le_add_left _ _
  have i2 : (J + 1) * X ≤ (J + 1) * X + X ^ 2 := Nat.le_add_right _ _
  have mJX2 : J * X ^ 2 ≤ M := by rw [hM]; exact Nat.mul_le_mul (Nat.le_succ J) i1
  have mJ : J ≤ M := (Nat.le_mul_of_pos_right J (by omega)).trans mJX2
  have mJB : J * B ≤ M := (Nat.mul_le_mul_left J bx).trans mJX2
  have mJX : J * X ≤ M := (Nat.mul_le_mul_left J hXX).trans mJX2
  have mJJX : J * ((J + 1) * X) ≤ M := by rw [hM]; exact Nat.mul_le_mul (Nat.le_succ J) i2
  have mJ1B : (J + 1) * B ≤ M := by rw [hM]; exact Nat.mul_le_mul le_rfl (bx.trans i1)
  have mB : B ≤ M := (Nat.le_mul_of_pos_left B (Nat.succ_pos J)).trans mJ1B
  have m1 : 1 ≤ M := hB1.trans mB
  -- the terminal
  have tT : T ≤ 10405880072 * (M * R) := by
    have a1 : B ^ 4 ≤ M * R := by
      calc B ^ 4 = 1 * B ^ 4 := (one_mul _).symm
        _ ≤ M * R := Nat.mul_le_mul m1 hB4R
    have a2 : B * Lw ≤ M * R := Nat.mul_le_mul mB hLwR
    omega
  -- the L-free part of the stages
  have tS : J * S ≤ 136340088 * (M * R) := by
    have a0 : J * S ≤ 136339992 * (J * B ^ 4) + 96 * (J * B * Lw) := by
      calc J * S ≤ J * (136339992 * B ^ 4 + 96 * (B * Lw)) := Nat.mul_le_mul_left J hS
        _ = 136339992 * (J * B ^ 4) + 96 * (J * B * Lw) := by ring
    have a1 : J * B ^ 4 ≤ M * R := Nat.mul_le_mul mJ hB4R
    have a2 : J * B * Lw ≤ M * R := Nat.mul_le_mul mJB hLwR
    omega
  -- the grid Fourier transforms
  have tQ : J * Q ≤ 60 * (M * R) := by
    have a1 : kk * k ≤ X ^ 2 := by
      calc kk * k ≤ X * X := Nat.mul_le_mul hkk (hk.trans hBX)
        _ = X ^ 2 := by ring
    have a2 : 2 * Lw + 60 ≤ 60 * R := by omega
    calc J * Q ≤ J * (kk * k * (2 * Lw + 60)) := Nat.mul_le_mul_left J hQ
      _ ≤ J * (X ^ 2 * (60 * R)) := Nat.mul_le_mul_left J (Nat.mul_le_mul a1 a2)
      _ = 60 * (J * X ^ 2 * R) := by ring
      _ ≤ 60 * (M * R) := Nat.mul_le_mul_left 60 (Nat.mul_le_mul_right R mJX2)
  -- the grid negations
  have tN : J * N ≤ 49647 * (M * R) := by
    have a1 : k ^ 2 ≤ R := (Nat.pow_le_pow_left hk 2).trans (hB2.trans hB4R)
    calc J * N ≤ J * (49647 * kk * k ^ 2) := Nat.mul_le_mul_left J hN
      _ ≤ J * (49647 * X * R) :=
          Nat.mul_le_mul_left J (Nat.mul_le_mul (Nat.mul_le_mul_left 49647 hkk) a1)
      _ = 49647 * (J * X * R) := by ring
      _ ≤ 49647 * (M * R) := Nat.mul_le_mul_left 49647 (Nat.mul_le_mul_right R mJX)
  -- the port tests
  have tP : J * Pt ≤ 7398836 * (M * R) := by
    have jx : X ≤ (J + 1) * X := Nat.le_mul_of_pos_left X (Nat.succ_pos J)
    have a1 : 3 * (2 * ((J + 1) * X)) + 3 * B + 15 ≤ 24 * ((J + 1) * X) := by omega
    have a2 : Pt ≤ 692 + 7398144 * (B ^ 2 * ((J + 1) * X)) := by
      calc Pt ≤ 2 * (346 + 912 * ((13 * B) ^ 2 * (3 * (2 * ((J + 1) * X)) + 3 * B + 15))) := hP
        _ ≤ 2 * (346 + 912 * ((13 * B) ^ 2 * (24 * ((J + 1) * X)))) := by gcongr
        _ = 692 + 7398144 * (B ^ 2 * ((J + 1) * X)) := by ring
    have a3 : J * Pt ≤ 692 * J + 7398144 * (J * ((J + 1) * X) * B ^ 2) := by
      calc J * Pt ≤ J * (692 + 7398144 * (B ^ 2 * ((J + 1) * X))) := Nat.mul_le_mul_left J a2
        _ = 692 * J + 7398144 * (J * ((J + 1) * X) * B ^ 2) := by ring
    have a4 : J * ((J + 1) * X) * B ^ 2 ≤ M * R := Nat.mul_le_mul mJJX (hB2.trans hB4R)
    have a5 : J ≤ M * R := by
      calc J = J * 1 := (mul_one J).symm
        _ ≤ M * R := Nat.mul_le_mul mJ hR1
    omega
  -- the lookups
  have tL : Lk ≤ 54696 * (M * R) := by
    have a1 : (J + 1) * B ≤ M * R := by
      calc (J + 1) * B = (J + 1) * B * 1 := (mul_one _).symm
        _ ≤ M * R := Nat.mul_le_mul mJ1B hR1
    omega
  have e1 : J * (S + 18 * Q + 3 * N + 2 * Pt) = J * S + 18 * (J * Q) + 3 * (J * N) + 2 * (J * Pt) := by
    ring
  rw [e1, mul_assoc]
  omega

/-! ### The equal-register parameters -/

section Final

variable (n p : ℕ)

/-- **The bit length of the equal-register construction** (the manuscript's `b_work`): it bounds every preparation
parameter, the grid modulus bits `K_M`, `⌈log₂(L+1)⌉` and `⌈log₂(J+1)⌉`. -/
def bE : ℕ := Prm.K₂ n p + Prm.KM n p + mbT n p

/-- **The register wires of one stage** (the manuscript's `K + b_work`). -/
noncomputable abbrev XE : ℕ := cEW (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p)

theorem qQ_le_K₂ : Prm.qQ n p ≤ Prm.K₂ n p := (ppT_ok n p).qK

theorem D_le_qQ : Prm.D n p + 5 ≤ Prm.qQ n p := by
  have h1 : Prm.qQ n p = Prm.K₁ n p + 2 * Prm.D n p + 3 := rfl
  have h2 : Prm.D n p = 85 + (p + 9 + Prm.cJ n) := rfl
  omega

theorem Kh_le_qQ : Prm.Kh n p ≤ Prm.qQ n p := clog_two_le _

theorem ppT_le_bE : PLe (ppT n p) (bE n p) := by
  have h1 := qQ_le_K₂ n p
  have h2 := D_le_qQ n p
  have h3 := Kh_le_qQ n p
  have h4 : Prm.qQ n p = Prm.K₁ n p + 2 * Prm.D n p + 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Prm.K₁ n p ≤ _; unfold bE; omega
  · show Prm.qQ n p ≤ _; unfold bE; omega
  · show Prm.K₂ n p ≤ _; unfold bE; omega
  · show Prm.Kh n p ≤ _; unfold bE; omega
  · show Prm.bF n p ≤ _; unfold Prm.bF bE; omega
  · show Prm.D n p + 3 ≤ _; unfold bE; omega

theorem one_le_KM : 1 ≤ Prm.KM n p := by
  unfold Prm.KM
  exact Nat.clog_pos (by norm_num) (by omega)

theorem one_le_bE : 1 ≤ bE n p := by have := one_le_KM n p; unfold bE; omega

/-- The bit length is `O(n + p + log(J+1))`. -/
theorem bE_le : bE n p ≤ 3 * n + 8 * p + 8 * Prm.cJ n + 521 := by
  have h1 := K₂_le_lin n p
  have h2 := K₁_le_lin n p
  have h3 := KM_le_lin n p
  have h4 : mbT n p ≤ Prm.L n p + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h5 : Prm.D n p = 85 + (p + 9 + Prm.cJ n) := rfl
  have h6 : Prm.L n p = (p + 10 + Prm.cJ n) / 2 := rfl
  unfold bE
  omega

theorem XE_eq : XE n p = 6 * Prm.K₁ n p + 2 * (Prm.K₂ n p + (Prm.Kh n p + Prm.bF n p)) +
    2 * Prm.qQ n p + (Prm.L n p + 1) * Prm.KM n p + mbT n p + 4 :=
  card_StEW (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p)

/-- The stage size is the phase register `(L+1) K_M` plus `O(b)`. -/
theorem XE_le : XE n p ≤ (Prm.L n p + 1) * Prm.KM n p + 18 * bE n p := by
  have h := XE_eq n p
  have h1 := qQ_le_K₂ n p
  have h2 := D_le_qQ n p
  have h3 := Kh_le_qQ n p
  have h4 : Prm.qQ n p = Prm.K₁ n p + 2 * Prm.D n p + 3 := rfl
  have h5 : Prm.bF n p = Prm.D n p + 5 := rfl
  have h6 := one_le_KM n p
  unfold bE
  omega

theorem bE_le_XE : bE n p ≤ XE n p := by
  have h := XE_eq n p
  have h1 : Prm.KM n p ≤ (Prm.L n p + 1) * Prm.KM n p := Nat.le_mul_of_pos_left _ (by omega)
  unfold bE
  omega

theorem grid_le_XE : (Prm.L n p + 1) * Prm.KM n p ≤ XE n p := by
  have h := XE_eq n p
  omega

/-- The tested wires of a stage: at most `2 (J+1) X`. -/
theorem nTB_le_XE : nTB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p) ≤
    2 * ((Prm.J n + 1) * XE n p) := by
  have h := XE_eq n p
  have h1 : Fintype.card (TWr (ppT n p)) = 4 * Prm.K₁ n p +
      (Prm.K₂ n p + (Prm.Kh n p + Prm.bF n p)) + Prm.qQ n p + 3 := card_TWr_eq (ppT n p)
  have e : 2 * ((Prm.J n + 1) * XE n p) = 2 * (Prm.J n * XE n p) + 2 * XE n p := by ring
  show XE n p + (Fintype.card (TWr (ppT n p)) + Prm.J n * XE n p) ≤ _
  rw [e]
  omega

/-- The width of the port tests: `⌈log₂(n_T + 1)⌉ ≤ 3 b + 6`. -/
theorem clog_nTB_le : Nat.clog 2 (nTB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p) + 1) ≤
    3 * bE n p + 6 := by
  have hnT := nTB_le_XE n p
  have hX := XE_le n p
  have hB1 := one_le_bE n p
  have hJ : Prm.J n + 1 ≤ 2 ^ bE n p := by
    have h1 : Prm.J n + 1 ≤ 2 ^ Prm.cJ n := Nat.le_pow_clog (by norm_num) _
    have h2 : Prm.cJ n ≤ bE n p := by
      have := qQ_le_K₂ n p; have := D_le_qQ n p
      have h5 : Prm.D n p = 85 + (p + 9 + Prm.cJ n) := rfl
      unfold bE; omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hL : Prm.L n p + 1 ≤ 2 ^ bE n p := by
    have h1 : Prm.L n p + 1 ≤ 2 ^ mbT n p := Nat.le_pow_clog (by norm_num) _
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by unfold bE; omega))
  have hKM : Prm.KM n p ≤ bE n p := by unfold bE; omega
  have hBP : bE n p < 2 ^ bE n p := Nat.lt_two_pow_self
  refine Nat.clog_le_of_le_pow ?_
  have e : 2 ^ (3 * bE n p + 6) = 64 * (2 ^ bE n p * (2 ^ bE n p * 2 ^ bE n p)) := by ring
  rw [e]
  generalize 2 ^ bE n p = P at hJ hL hBP ⊢
  generalize nTB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p) = nT at hnT ⊢
  generalize XE n p = X at hnT hX
  generalize bE n p = B at *
  have hPP : P ≤ P * P := Nat.le_mul_of_pos_left P (by omega)
  have hg : (Prm.L n p + 1) * Prm.KM n p ≤ P * P := Nat.mul_le_mul hL (hKM.trans hBP.le)
  have hX' : X ≤ 20 * (P * P) := by omega
  have hJX : (Prm.J n + 1) * X ≤ P * (20 * (P * P)) := Nat.mul_le_mul hJ hX'
  have e2 : P * (20 * (P * P)) = 20 * (P * (P * P)) := by ring
  have hPPP : 1 ≤ P * (P * P) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  omega

/-- **The elementary gates of the equal-register construction in the form of Eq. (E.34)**: at most
`11·10⁹ (J+1)[(J+1) X + X²](b⁴ + Lw)` for rotation words of length at most `Lw`, with `X = XE n p`
the register wires of one stage (`K + b_work`) and `b = bE n p` the bit length (`b_work`). -/
theorem gatesE_le_ms (Lw : ℕ) :
    gatesE n p Lw ≤ 11000000000 *
      ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) * (bE n p ^ 4 + Lw) := by
  have h := ppT_le_bE n p
  have hB1 := one_le_bE n p
  have hKM : Prm.KM n p ≤ bE n p := by unfold bE; omega
  have hmb : mbT n p ≤ bE n p := by unfold bE; omega
  -- the terminal
  have hT : trmB (ppT n p) (Prm.d₀ n) Lw 26 ≤
      10405852512 * bE n p ^ 4 + 27560 * (bE n p * Lw) := by
    rw [trmB_eq]
    exact (trmBW_le_ppZ h (by have := d₀_le n; omega) (nWT_le h) (wdT_le h) (wdC_le h)
      (nCt_le h)).trans (trmBW_poly' hB1 Lw)
  -- the parts of a stage
  have hS : stS (ppT n p) (Prm.KM n p) (mbT n p) Lw ≤
      136339992 * bE n p ^ 4 + 96 * (bE n p * Lw) :=
    (stS_le_ppZ h Lw hKM hmb).trans (stS_poly hB1 Lw)
  have hQ : qG (Prm.KM n p) (Prm.L n p) Lw ≤
      (Prm.L n p + 1) * Prm.KM n p * Prm.KM n p * (2 * Lw + 60) := qG_le _ _ _
  have hN := negB_le (one_le_KM n p) (Prm.L n p)
  have hc := clog_nTB_le n p
  have hK₁ : (ppT n p).K₁ ≤ bE n p := h.K₁
  have hP := portsB_le (pp := ppT n p) hK₁
    (nT := nTB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p))
    (wO := wOB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p))
    (wI := wIB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p)) (w := 13 * bE n p)
    (by unfold wOB; omega) (by unfold wIB; omega) (nTB_le_XE n p)
  -- the lookups
  have hLk : (26 * Prm.J n + 106) * (2 * (19 * (3 * ((ppT n p).K₁ + (ppT n p).KW) + 1) + 7 +
      ((ppT n p).K₁ + (ppT n p).KW))) ≤ 54696 * ((Prm.J n + 1) * bE n p) := by
    have hKW := KW_le h
    calc _ ≤ (106 * (Prm.J n + 1)) * (516 * bE n p) := Nat.mul_le_mul (by omega) (by omega)
      _ = 54696 * ((Prm.J n + 1) * bE n p) := by ring
  have hsplit : stGB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) Lw (nRE n p) =
      stS (ppT n p) (Prm.KM n p) (mbT n p) Lw + 18 * qG (Prm.KM n p) (Prm.L n p) Lw +
        3 * negB (Prm.KM n p) (Prm.L n p) +
        2 * portsB (ppT n p) (nTB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p))
          (wOB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p))
          (nTB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p))
          (wIB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p)) :=
    stG_split _ _ _ _ _ _ _ _ _
  show trmB (ppT n p) (Prm.d₀ n) Lw 26 +
      Prm.J n * stGB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) Lw (nRE n p) +
      (26 * Prm.J n + 106) * (2 * (19 * (3 * ((ppT n p).K₁ + (ppT n p).KW) + 1) + 7 +
        ((ppT n p).K₁ + (ppT n p).KW))) ≤ _
  rw [hsplit]
  exact gates_arith (Prm.J n) (XE n p) (bE n p) Lw ((Prm.L n p + 1) * Prm.KM n p) (Prm.KM n p)
    _ _ _ _ _ _ hB1 (bE_le_XE n p) (grid_le_XE n p) hKM hT hS hQ hN hP hLk

/-- **Eq. (E.34)**: for rotation words of length at most `c b⁴`, the elementary
gates of the equal-register construction are at most `11·10⁹ (c+1) (J+1)[(J+1) X + X²] b⁴`. -/
theorem gatesE_le_ms_of_word {Lw c : ℕ} (hLw : Lw ≤ c * bE n p ^ 4) :
    gatesE n p Lw ≤ 11000000000 * (c + 1) *
      ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) * bE n p ^ 4 := by
  refine (gatesE_le_ms n p Lw).trans ?_
  calc 11000000000 * ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) *
        (bE n p ^ 4 + Lw)
      ≤ 11000000000 * ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) *
        ((c + 1) * bE n p ^ 4) := Nat.mul_le_mul_left _ (by rw [Nat.succ_mul]; omega)
    _ = _ := by ring

end Final

-- the statement of the endpoint (as in `Elem/MainEG.lean`) needs the larger limits
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

/-- **Equal-register synthesis in elementary gates with the compiled Boolean oracle, with the gate count of
Eq. (E.34).** `thm11_elementary_bit` with the gate count
`gatesE n p Lw ≤ 11·10⁹ (J+1)[(J+1) X + X²](b⁴ + Lw)` (`X = XE n p`, `b = bE n p`). -/
theorem thm11_elementary_bit_ms (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η)
    {Lw : ℕ} (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧
      EOps.gates ops ≤ 11000000000 *
        ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) * (bE n p ^ 4 + Lw) ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (dataSplit dW).symm (dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : CW Wr (Kq n p) (Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5⟩ :=
    thm11_elementary_bit (n := n) (p := p) hwd hwL
  exact ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3,
    h4.trans (gatesE_le_ms n p Lw), h5⟩

end Elem

end LinearQuerySynthesis
