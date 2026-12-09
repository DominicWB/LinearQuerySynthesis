/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LevelSize
import LinearQuerySynthesis.Refined.BinOracle

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# An explicit word length for the levels, and the history of the refined evaluator

* `bd_le`, `tph_le`, `mv_le`, `tb_le`: the three word-length conditions of a level are powers of
  two in the input scale `e`, the accuracy `t`, `e_*` and `c` with `d + 1 ≤ 2^c`.
* `PrmB.eS`, `PrmB.Wh`: the scales of the levels of the refined construction (the scale `2^{800(n+p+1)}`
  of the input at the top, `stepBits` of the level above below it) and an explicit word length
  `Wh = O(n + p)`; **`PrmB.lvW_all`**: `Wh` meets the conditions of every level.
* **`PrmB.history_circuit`**: for every admissible input `U_in` of `n ≥ 8` qubits and every history
  `zs` of grid points, the circuit of the chain at word length `Wh` holds the words of the matrix of
  every level of the refined evaluator `PrmB.qEval` along `zs`, with at most
  `2 + 32 Wh² ∑_l (604 (d_{l+1}+1)³ + 38 s_{l+1} (2 + L m + e_*))` gates.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WordB

open Exec CholE

theorem pw {a b : ℕ} (h : a ≤ b) : (2 : ℤ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

theorem clog_le {x c : ℕ} (h : x ≤ 2 ^ c) : Nat.clog 2 x ≤ c := Nat.clog_le_of_le_pow h

section Bounds

variable {k s c : ℕ}

/-- The feedback condition `Bd` of a level is at most `2^{e + 4t + 2e_* + 10c + 64}`. -/
theorem bd_le (e t K : ℕ) (hc : k + s + 1 ≤ 2 ^ c) :
    ChildC.Bd k s e (phaseBits s K t) (cholBits k s t) (stepBits k s t) ≤
      2 ^ (e + 4 * t + 2 * K + 10 * c + 64) := by
  have h1 : Nat.clog 2 s ≤ c := clog_le (by omega)
  have h2 : Nat.clog 2 (k + s) ≤ c := clog_le (by omega)
  have hexp : e + phaseBits s K t + 2 * cholBits k s t + stepBits k s t + 16 ≤
      e + 4 * t + 2 * K + 6 * c + 64 := by
    unfold phaseBits cholBits stepBits; omega
  have hp : (((k + s + 1 : ℕ) : ℤ)) ^ 4 ≤ ((2 : ℤ) ^ c) ^ 4 := by
    have : ((k + s + 1 : ℕ) : ℤ) ≤ 2 ^ c := by exact_mod_cast hc
    exact pow_le_pow_left₀ (by positivity) this 4
  unfold ChildC.Bd
  calc _ ≤ ((2 : ℤ) ^ c) ^ 4 * 2 ^ (e + 4 * t + 2 * K + 6 * c + 64) :=
        mul_le_mul hp (pw hexp) (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- The phase condition `Tph` of a level is at most `2^{c_z + 8e_* + 3t + 3c + 41}`. -/
theorem tph_le (nZ K t cz : ℕ) (hs : s ≤ 2 ^ c) (hz : nZ + 1 ≤ 2 ^ cz) :
    PhaseC.Tph nZ K (phaseBits s K t) ≤ 2 ^ (cz + 8 * K + 3 * t + 3 * c + 41) := by
  have h1 : Nat.clog 2 s ≤ c := clog_le hs
  have hexp : 2 * K + 3 * phaseBits s K t + 8 ≤ 8 * K + 3 * t + 3 * c + 41 := by
    unfold phaseBits; omega
  have hz' : ((nZ : ℤ) + 1) ≤ 2 ^ cz := by exact_mod_cast hz
  unfold PhaseC.Tph
  calc _ ≤ (2 : ℤ) ^ cz * 2 ^ (8 * K + 3 * t + 3 * c + 41) :=
        mul_le_mul hz' (pw hexp) (by positivity) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; ring

/-- **The bound on the values of the selection program** is a power of two. -/
theorem mv_le (e bs b B : ℕ) (hc : k + s + 1 ≤ 2 ^ c) (hB : (B : ℤ) ≤ 2 ^ (b + 24 + 4 * c)) :
    0 ≤ SelC.Mv k s e bs b B ∧ SelC.Mv k s e bs b B ≤ 2 ^ (e + 2 * b + 2 * bs + 7 * c + 53) := by
  set P : ℤ := 2 ^ c with hP
  have hd1 : (k : ℤ) + s + 1 ≤ P := by rw [hP]; exact_mod_cast hc
  have hd : (k : ℤ) + s ≤ P := by linarith
  have hs : (s : ℤ) ≤ P := by have : (0 : ℤ) ≤ k := Nat.cast_nonneg k; linarith
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hP0 : (0 : ℤ) ≤ P := by positivity
  set Y := e + 2 * b + 2 * bs + 7 * c + 49 with hY
  -- the pieces
  have hYb : SelC.Yb bs = 2 ^ (bs + 4) := rfl
  have hRb0 : 0 ≤ SelC.Rb k s b := by unfold SelC.Rb; positivity
  have hRb : SelC.Rb k s b ≤ 2 ^ (b + 9 + c) := by
    unfold SelC.Rb
    calc (2 : ℤ) ^ (b + 9) * ((k : ℤ) + s) ≤ 2 ^ (b + 9) * P :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by rw [hP, ← pow_add]
  have hVb0 : 0 ≤ SelC.Vb k s bs b := by
    unfold SelC.Vb; rw [hYb]; positivity
  have hVb : SelC.Vb k s bs b ≤ 2 ^ (b + bs + 2 * c + 14) := by
    unfold SelC.Vb; rw [hYb]
    calc (s : ℤ) * (SelC.Rb k s b * 2 ^ (bs + 4) + SelC.Rb k s b * 2 ^ (bs + 4)) =
          2 * s * SelC.Rb k s b * 2 ^ (bs + 4) := by ring
      _ ≤ 2 * P * 2 ^ (b + 9 + c) * 2 ^ (bs + 4) := by gcongr
      _ = _ := by rw [hP]; ring
  have hLb0 : 0 ≤ SelC.Lb k s bs b := by
    unfold SelC.Lb; rw [hYb]; positivity
  have hLb : SelC.Lb k s bs b ≤ 2 ^ (b + 2 * bs + 3 * c + 19) := by
    unfold SelC.Lb; rw [hYb]
    calc (s : ℤ) * (SelC.Vb k s bs b * 2 ^ (bs + 4) + SelC.Vb k s bs b * 2 ^ (bs + 4)) =
          2 * s * SelC.Vb k s bs b * 2 ^ (bs + 4) := by ring
      _ ≤ 2 * P * 2 ^ (b + bs + 2 * c + 14) * 2 ^ (bs + 4) := by gcongr
      _ = _ := by rw [hP]; ring
  have hQb0 : 0 ≤ SelC.Qb k s bs b := by unfold SelC.Qb; positivity
  have hQb : SelC.Qb k s bs b ≤ 2 ^ (2 * b + 2 * bs + 5 * c + 29) := by
    unfold SelC.Qb
    calc (s : ℤ) * (SelC.Vb k s bs b * SelC.Vb k s bs b + SelC.Vb k s bs b * SelC.Vb k s bs b) =
          2 * s * (SelC.Vb k s bs b * SelC.Vb k s bs b) := by ring
      _ ≤ 2 * P * (2 ^ (b + bs + 2 * c + 14) * 2 ^ (b + bs + 2 * c + 14)) := by gcongr
      _ = _ := by rw [hP]; ring
  have hPb0 : 0 ≤ SelC.Pb k s bs b := by unfold SelC.Pb; positivity
  have hPb : SelC.Pb k s bs b ≤ 2 ^ (2 * b + 2 * bs + 4 * c + 29) := by
    unfold SelC.Pb
    calc SelC.Vb k s bs b * SelC.Vb k s bs b + SelC.Vb k s bs b * SelC.Vb k s bs b =
          2 * (SelC.Vb k s bs b * SelC.Vb k s bs b) := by ring
      _ ≤ 2 * (2 ^ (b + bs + 2 * c + 14) * 2 ^ (b + bs + 2 * c + 14)) := by gcongr
      _ = _ := by ring
  have hxab0 : 0 ≤ SelC.xab k s bs b := by unfold SelC.xab; positivity
  have hxab : SelC.xab k s bs b ≤ 2 ^ (2 * b + 2 * bs + 5 * c + 31) := by
    unfold SelC.xab
    have h1 : (2 : ℤ) ^ (2 * b + 2 * (bs + 3) + 7) ≤ 2 ^ (2 * b + 2 * bs + 5 * c + 29) :=
      pw (by omega)
    have h2 : (2 : ℤ) ^ (b + 8) * SelC.Lb k s bs b ≤ 2 ^ (2 * b + 2 * bs + 5 * c + 29) := by
      calc (2 : ℤ) ^ (b + 8) * SelC.Lb k s bs b ≤ 2 ^ (b + 8) * 2 ^ (b + 2 * bs + 3 * c + 19) :=
            mul_le_mul_of_nonneg_left hLb (by positivity)
        _ = 2 ^ (2 * b + 2 * bs + 3 * c + 27) := by rw [← pow_add]; congr 1; ring
        _ ≤ _ := pw (by omega)
    have h3 : (2 : ℤ) ^ (2 * b + 2 * bs + 5 * c + 31) = 4 * 2 ^ (2 * b + 2 * bs + 5 * c + 29) := by
      ring
    rw [h3]
    have : (0 : ℤ) ≤ 2 ^ (2 * b + 2 * bs + 5 * c + 29) := by positivity
    linarith
  have hDb0 : 0 ≤ SelC.Db k s bs b := by unfold SelC.Db; positivity
  have hDb : SelC.Db k s bs b ≤ 2 ^ (b + 2 * bs + 3 * c + 24) := by
    unfold SelC.Db
    have h1 : (16 : ℤ) * 2 ^ (b + 2 * (bs + 3)) ≤ 2 ^ (b + 2 * bs + 3 * c + 23) := by
      calc (16 : ℤ) * 2 ^ (b + 2 * (bs + 3)) = 2 ^ (b + 2 * bs + 10) := by ring
        _ ≤ _ := pw (by omega)
    have h2 : (15 : ℤ) * SelC.Lb k s bs b ≤ 15 * 2 ^ (b + 2 * bs + 3 * c + 19) := by linarith
    have h3 : (2 : ℤ) ^ (b + 2 * bs + 3 * c + 24) = 2 * 2 ^ (b + 2 * bs + 3 * c + 23) := by ring
    have h4 : (2 : ℤ) ^ (b + 2 * bs + 3 * c + 23) = 16 * 2 ^ (b + 2 * bs + 3 * c + 19) := by ring
    rw [h3]
    have : (0 : ℤ) ≤ 2 ^ (b + 2 * bs + 3 * c + 19) := by positivity
    linarith
  have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
  have hnumb0 : 0 ≤ SelC.numb k s bs b B := by unfold SelC.numb; positivity
  have hnumb : SelC.numb k s bs b B ≤ 2 ^ Y := by
    unfold SelC.numb
    have h1 : (B : ℤ) * SelC.Db k s bs b ≤ 2 ^ (2 * b + 2 * bs + 7 * c + 48) := by
      calc (B : ℤ) * SelC.Db k s bs b ≤ 2 ^ (b + 24 + 4 * c) * 2 ^ (b + 2 * bs + 3 * c + 24) :=
            mul_le_mul hB hDb hDb0 (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; ring
    have h2 : (15 : ℤ) * SelC.Pb k s bs b ≤ 2 ^ (2 * b + 2 * bs + 7 * c + 48) := by
      calc (15 : ℤ) * SelC.Pb k s bs b ≤ 16 * 2 ^ (2 * b + 2 * bs + 4 * c + 29) := by linarith
        _ = 2 ^ (2 * b + 2 * bs + 4 * c + 33) := by ring
        _ ≤ _ := pw (by omega)
    have h3 : (2 : ℤ) ^ (2 * b + 2 * bs + 7 * c + 49) = 2 * 2 ^ (2 * b + 2 * bs + 7 * c + 48) := by
      ring
    have h4 : (2 : ℤ) ^ (2 * b + 2 * bs + 7 * c + 49) ≤ 2 ^ Y := pw (by omega)
    linarith
  -- every term is at most `2^Y`
  have t1 : (2 : ℤ) ^ (e + 1) * ((k : ℤ) + s + 1) ≤ 2 ^ Y := by
    calc (2 : ℤ) ^ (e + 1) * ((k : ℤ) + s + 1) ≤ 2 ^ (e + 1) * P :=
          mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = 2 ^ (e + 1 + c) := by rw [hP, ← pow_add]
      _ ≤ _ := pw (by omega)
  have t2 : 8 * SelC.Yb bs ≤ 2 ^ Y := by
    rw [hYb]
    calc (8 : ℤ) * 2 ^ (bs + 4) = 2 ^ (bs + 7) := by ring
      _ ≤ _ := pw (by omega)
  have t3 : (16 : ℤ) * 2 ^ b ≤ 2 ^ Y := by
    calc (16 : ℤ) * 2 ^ b = 2 ^ (b + 4) := by ring
      _ ≤ _ := pw (by omega)
  have t4 : SelC.Rb k s b ≤ 2 ^ Y := hRb.trans (pw (by omega))
  have t5 : SelC.Vb k s bs b ≤ 2 ^ Y := hVb.trans (pw (by omega))
  have t6 : SelC.Lb k s bs b ≤ 2 ^ Y := hLb.trans (pw (by omega))
  have t7 : SelC.Qb k s bs b ≤ 2 ^ Y := hQb.trans (pw (by omega))
  have t8 : SelC.Pb k s bs b ≤ 2 ^ Y := hPb.trans (pw (by omega))
  have t9 : SelC.xab k s bs b ≤ 2 ^ Y := hxab.trans (pw (by omega))
  have t10 : SelC.Db k s bs b ≤ 2 ^ Y := hDb.trans (pw (by omega))
  have t12 : (B : ℤ) ≤ 2 ^ Y := hB.trans (pw (by omega))
  have t13 : 4 * ((k : ℤ) + s + 1) ≤ 2 ^ Y := by
    calc 4 * ((k : ℤ) + s + 1) ≤ 4 * P := by linarith
      _ = 2 ^ (c + 2) := by rw [hP]; ring
      _ ≤ _ := pw (by omega)
  have t14 : (2 : ℤ) ^ (b + 8) ≤ 2 ^ Y := pw (by omega)
  have hY4 : (2 : ℤ) ^ (e + 2 * b + 2 * bs + 7 * c + 53) = 16 * 2 ^ Y := by rw [hY]; ring
  have hYb0 : 0 ≤ SelC.Yb bs := by rw [hYb]; positivity
  unfold SelC.Mv
  refine ⟨by positivity, ?_⟩
  rw [hY4]
  have : (0 : ℤ) ≤ 2 ^ Y := by positivity
  linarith

/-- **The selection condition `Tb`** at the bits of Lemma H.1 is at most `2^{2e + 27c + 205}`. -/
theorem tb_le (e : ℕ) (hc : k + s + 1 ≤ 2 ^ c) :
    SelC.Tb k s (SelC.Mv k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
      (SelC.selB k s)) ≤ 2 ^ (2 * e + 27 * c + 205) := by
  have h1 : Nat.clog 2 (k + s) ≤ c := clog_le (by omega)
  have hbs : onePassSelBits (k + s) ≤ c + 10 := by unfold onePassSelBits; omega
  have hb : onePassMeshBits (k + s) s ≤ 2 * c + 14 := by
    unfold onePassMeshBits
    apply clog_le
    calc 2 ^ 14 * (k + s) * s ≤ 2 ^ 14 * 2 ^ c * 2 ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = 2 ^ (2 * c + 14) := by ring
  have hB : ((SelC.selB k s : ℕ) : ℤ) ≤ 2 ^ (onePassMeshBits (k + s) s + 24 + 4 * c) := by
    unfold SelC.selB
    push_cast
    have : ((k : ℤ) + s + 1) ^ 4 ≤ ((2 : ℤ) ^ c) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc) 4
    calc (2 : ℤ) ^ (onePassMeshBits (k + s) s + 24) * ((k : ℤ) + s + 1) ^ 4 ≤
          2 ^ (onePassMeshBits (k + s) s + 24) * ((2 : ℤ) ^ c) ^ 4 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  obtain ⟨hM0, hM⟩ := mv_le (k := k) (s := s) (c := c) e (onePassSelBits (k + s))
    (onePassMeshBits (k + s) s) (SelC.selB k s) hc hB
  have hM' : SelC.Mv k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (SelC.selB k s) ≤
      2 ^ (e + 13 * c + 101) := hM.trans (pw (by omega))
  have h2 : 2 * ((k : ℤ) + s) + 6 ≤ 2 ^ (c + 3) := by
    have : (k : ℤ) + s + 1 ≤ 2 ^ c := by exact_mod_cast hc
    have e8 : (2 : ℤ) ^ (c + 3) = 8 * 2 ^ c := by ring
    have : (1 : ℤ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    linarith
  unfold SelC.Tb
  calc (2 * ((k : ℤ) + s) + 6) * (SelC.Mv k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
        (SelC.selB k s) * SelC.Mv k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
        (SelC.selB k s)) ≤ 2 ^ (c + 3) * (2 ^ (e + 13 * c + 101) * 2 ^ (e + 13 * c + 101)) :=
        mul_le_mul h2 (mul_le_mul hM' hM' hM0 (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

end Bounds

end WordB

namespace ChainC

open SLC XC Exec CholE

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {L m d₀ W Dτ : ℕ} {s : ℕ → ℕ}
  {Kf : (s : ℕ) → Bin.Code 𝔽 s m} {eS : ℕ → ℕ}

/-- `chain_circuit` for any number `i ≥ 1` of levels. -/
theorem chain_circuit_pos {τ₀ : ℝ} (hτ₀ : τ₀ = (1 / 2 : ℝ) ^ Dτ) (hτ1 : τ₀ ≤ 1 / 16)
    (zs : ℕ → BGrid L m) (i : ℕ) (hi : 0 < i)
    (hstep : ∀ l < i, 256 ≤ dimR d₀ s (l + 1) ∧ s (l + 1) = dimR d₀ s (l + 1) / 128)
    (heS : ∀ l < i, eS l = stepBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1)))
    (hW : ∀ l < i, LvW L m d₀ W Dτ s eS l) (U : Mat d₀ s i)
    (hden : ∀ x y, DenC (2 ^ eS i) (U x y))
    (Uc : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ)
    (hUc : Uc ∈ Matrix.unitaryGroup (Fin (dimR d₀ s i)) ℂ)
    (hUe : ‖cm U - Uc‖ ≤ τ₀ * (1 / 17) ^ i) :
    WF (inCh L m d₀ s i * W) (chCirc L m d₀ W Dτ s Kf eS i) ∧
      (chCirc L m d₀ W Dτ s Kf eS i).length ≤
        2 + 32 * W ^ 2 * xletsSize (chP L m d₀ W Dτ s Kf eS i) ∧
      (∀ u < inCh L m d₀ s i + (chP L m d₀ W Dτ s Kf eS i).length,
        Holds (run (inBits W (inCh L m d₀ s i) (chIn L m d₀ s eS i U zs))
            (inCh L m d₀ s i * W) (chCirc L m d₀ W Dτ s Kf eS i))
          (chOut L m d₀ W Dτ s Kf eS i u) W (chV L m d₀ W Dτ s Kf eS i U zs u)) ∧
      ChOut L m d₀ W Dτ s Kf eS (chV L m d₀ W Dτ s Kf eS i U zs) zs i 0 U := by
  obtain ⟨hok, hfix, hall, hagree, -, hin, hout⟩ :=
    chain_parts (Kf := Kf) hτ₀ hτ1 zs i hstep heS hW U hden Uc hUc hUe
  have hW1 : 1 ≤ W := by
    have := ChildC.w_three (hW 0 hi).2.1
    omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 hok hagree (hin hi) hfix hall
  exact ⟨c1, c3, c2, hout⟩

end ChainC

namespace Bin

namespace PrmB

open SLC XC WordB ChainC CholE Exec

variable (n p : ℕ)

/-- The input scale of level `l` of the refined construction: `stepBits` of the level above, and
the scale `2^{800(n+p+1)}` of the input at the top. -/
def eS (l : ℕ) : ℕ :=
  if l < Prm.J n then
    stepBits (dimR (Prm.d₀ n) (Prm.s n) l) (Prm.s n (l + 1)) (Prm.Dτ n p + 5 * (l + 1))
  else Prm.inExp n p

/-- The largest accuracy exponent of a level. -/
def tP : ℕ := Prm.Dτ n p + 5 * (Prm.J n + 1)

/-- A bound on the input scales. -/
def eP : ℕ := Prm.inExp n p + tP n p + n + 10

/-- **The word length of the levels**: `2 e_P + 4 t_P + 8 e_* + 27 (n + 1) + ⌈log₂(2 + L m)⌉ + 207`. -/
def Wh : ℕ := 2 * eP n p + 4 * tP n p + 8 * estar (Prm.L n p) + 27 * (n + 1) +
  Nat.clog 2 (2 + Prm.L n p * fieldDeg n) + 207

theorem eS_le (l : ℕ) : eS n p l ≤ eP n p := by
  have h := Prm.ok n p
  unfold eS eP tP
  split_ifs with hl
  · unfold stepBits
    have : Nat.clog 2 (dimR (Prm.d₀ n) (Prm.s n) l + Prm.s n (l + 1)) ≤ n := by
      apply clog_le
      exact h.hDmax (l + 1) (by omega)
    have : 5 * (l + 1) ≤ 5 * (Prm.J n + 1) := by omega
    omega
  · omega

/-- **The word length `Wh` meets the conditions of every level** of the refined construction. -/
theorem lvW_all {l : ℕ} (hl : l < Prm.J n) :
    LvW (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (eS n p) l := by
  have h := Prm.ok n p
  have hd : dimR (Prm.d₀ n) (Prm.s n) l + Prm.s n (l + 1) + 1 ≤ 2 ^ (n + 1) := by
    have := h.hDmax (l + 1) (by omega)
    have e : dimR (Prm.d₀ n) (Prm.s n) (l + 1) = dimR (Prm.d₀ n) (Prm.s n) l + Prm.s n (l + 1) :=
      rfl
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have he := eS_le n p (l + 1)
  have ht : Prm.Dτ n p + 5 * (l + 1) ≤ tP n p := by unfold tP; omega
  have hW1 : 2 * eP n p + 27 * (n + 1) + 205 < Wh n p - 1 := by unfold Wh; omega
  have hz : 1 + Prm.L n p * fieldDeg n + 1 ≤ 2 ^ Nat.clog 2 (2 + Prm.L n p * fieldDeg n) := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (2 + Prm.L n p * fieldDeg n); omega
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (tb_le (c := n + 1) _ hd)
      (pow_lt_pow_right₀ (by norm_num) (by unfold Wh; omega))
  · exact lt_of_le_of_lt (bd_le (c := n + 1) _ _ _ hd)
      (pow_lt_pow_right₀ (by norm_num) (by unfold Wh; omega))
  · exact lt_of_le_of_lt (tph_le (c := n + 1) _ _ _ _ (by omega) hz)
      (pow_lt_pow_right₀ (by norm_num) (by unfold Wh; omega))

/-- **The history of the refined evaluator as one Boolean circuit.** For `n` qubits with at least
one stage (`n ≥ 8`), every unitary `U`, every input `U_in` with real and imaginary coordinates in `2^{-800(n+p+1)} ℤ` (`DyC (Prm.inExp n p)`) within
`2^{-800(n+p+1)}` entrywise of `U`, and every history `zs` of points of the binary grid, the circuit
of the chain of the `J` levels at the word length `Wh = O(n + p)` is well formed, has at most
`2 + 32 Wh² ∑_{l<J} (604 (d_{l+1}+1)³ + 38 s_{l+1} (2 + L m + e_*))` gates, holds every value of the
chain on the words of `zs 1, …, zs J` and of the top matrix `toTopQ (inQC U_in)`, and these values
hold the words of the matrix of every level along `zs` (`ChOut`): the matrices of the refined
evaluator `qEval` (`= qTreeB … (toTopQ (inQC U_in))`) along the history (`ChainC.qTreeB_child`). -/
theorem history_circuit (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (zs : ℕ → BGrid (Prm.L n p) (fieldDeg n)) :
    WF (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n) * Wh n p)
        (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
          (eS n p) (Prm.J n)) ∧
      (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
          (eS n p) (Prm.J n)).length ≤ 2 + 32 * Wh n p ^ 2 *
        ∑ l ∈ Finset.range (Prm.J n), (604 * (dimR (Prm.d₀ n) (Prm.s n) (l + 1) + 1) ^ 3 +
          38 * Prm.s n (l + 1) * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) ∧
      (∀ u < inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n) +
          (chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
            (eS n p) (Prm.J n)).length,
        Holds (run (inBits (Wh n p) (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n))
            (chIn (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (eS n p) (Prm.J n)
              (Prm.toTopQ n (Prm.inQC n p Uin)) zs))
            (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n) * Wh n p)
            (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
              (eS n p) (Prm.J n)))
          (chOut (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
            (eS n p) (Prm.J n) u) (Wh n p)
          (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
            (eS n p) (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) zs u)) ∧
      ChOut (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n) (eS n p)
        (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n) (eS n p)
          (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) zs) zs (Prm.J n) 0
        (Prm.toTopQ n (Prm.inQC n p Uin)) := by
  have h := Prm.ok n p
  have hτ₀ : Prm.τ₀ n p = (1 / 2 : ℝ) ^ Prm.Dτ n p := rfl
  have heS : ∀ l < Prm.J n, eS n p l = stepBits (dimR (Prm.d₀ n) (Prm.s n) l) (Prm.s n (l + 1))
      (Prm.Dτ n p + 5 * (l + 1)) := fun l hl => by unfold eS; rw [ite_eq_left hl]
  have hden : ∀ x y, DenC (2 ^ eS n p (Prm.J n)) (Prm.toTopQ n (Prm.inQC n p Uin) x y) := by
    intro x y
    unfold eS
    rw [ite_eq_right (lt_irrefl _)]
    exact DyC.denC_toQC _
  have hUc : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      Matrix.unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have hnorm : ‖cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU i j
  have htop : cm (Prm.toTopQ n (Prm.inQC n p Uin)) -
      Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix
        (Prm.topEquiv n) (Prm.topEquiv n) := by
    ext i j; rfl
  have hUe : ‖cm (Prm.toTopQ n (Prm.inQC n p Uin)) -
      Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.τ₀ n p * (1 / 17) ^ Prm.J n := by
    rw [htop]
    exact ((norm_submatrix_le _ (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans
      hnorm).trans h.htol17
  obtain ⟨c1, c2, c3, c4⟩ := ChainC.chain_circuit_pos (Kf := Kf n) hτ₀ h.hτ1 zs (Prm.J n) hJ
    h.hstep heS (fun l hl => lvW_all n p hl) (Prm.toTopQ n (Prm.inQC n p Uin)) hden _ hUc hUe
  exact ⟨c1, c2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (ChainC.chain_size _ _ _ _ _ _ _ _ _)) _), c3, c4⟩

/-- At every level the child dimension is at most `255/256` of the parent (`256 * d_child ≤ 255 * d_parent`). -/
theorem shrink {l : ℕ} (hl : l < Prm.J n) :
    256 * dimR (Prm.d₀ n) (Prm.s n) l ≤ 255 * dimR (Prm.d₀ n) (Prm.s n) (l + 1) := by
  obtain ⟨h256, hs⟩ := (Prm.ok n 0).hstep l hl
  have e : dimR (Prm.d₀ n) (Prm.s n) (l + 1) = dimR (Prm.d₀ n) (Prm.s n) l + Prm.s n (l + 1) := rfl
  omega

/-- **The cubes of the dimensions sum geometrically**: `∑_{l<i} d_{l+1}³ + 86 d_0³ ≤ 86 d_i³`. -/
theorem sum_cube_le : ∀ i ≤ Prm.J n,
    ∑ l ∈ Finset.range i, dimR (Prm.d₀ n) (Prm.s n) (l + 1) ^ 3 +
      86 * dimR (Prm.d₀ n) (Prm.s n) 0 ^ 3 ≤ 86 * dimR (Prm.d₀ n) (Prm.s n) i ^ 3
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := sum_cube_le i (by omega)
    have hsh := shrink n (l := i) (by omega)
    have hc : (256 * dimR (Prm.d₀ n) (Prm.s n) i) ^ 3 ≤
        (255 * dimR (Prm.d₀ n) (Prm.s n) (i + 1)) ^ 3 := Nat.pow_le_pow_left hsh 3
    rw [mul_pow, mul_pow] at hc
    norm_num at hc
    rw [Finset.sum_range_succ]
    omega

/-- The eliminated indices sum to `d_i - d_0`. -/
theorem sum_s_eq : ∀ i, ∑ l ∈ Finset.range i, Prm.s n (l + 1) + dimR (Prm.d₀ n) (Prm.s n) 0 =
    dimR (Prm.d₀ n) (Prm.s n) i
  | 0 => by simp
  | i + 1 => by
    rw [Finset.sum_range_succ, show dimR (Prm.d₀ n) (Prm.s n) (i + 1) =
      dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) from rfl, ← sum_s_eq i]
    ring

/-- **The sum over the levels** in `history_circuit` is at most `415552 N³ + 38 N (2 + L m + e_*)`.
The second term grows with `L m`, which is linear in `p` (see `history_gates_table`). -/
theorem history_sum_le :
    ∑ l ∈ Finset.range (Prm.J n), (604 * (dimR (Prm.d₀ n) (Prm.s n) (l + 1) + 1) ^ 3 +
      38 * Prm.s n (l + 1) * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) ≤
      415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) := by
  have h := Prm.ok n p
  have hpos : ∀ l, 1 ≤ dimR (Prm.d₀ n) (Prm.s n) l := dimR_pos (Prm.s n) h.hd0
  have h8 : ∀ l ∈ Finset.range (Prm.J n), (dimR (Prm.d₀ n) (Prm.s n) (l + 1) + 1) ^ 3 ≤
      8 * dimR (Prm.d₀ n) (Prm.s n) (l + 1) ^ 3 := fun l _ => by
    have := hpos (l + 1)
    calc (dimR (Prm.d₀ n) (Prm.s n) (l + 1) + 1) ^ 3 ≤ (2 * dimR (Prm.d₀ n) (Prm.s n) (l + 1)) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
      _ = 8 * dimR (Prm.d₀ n) (Prm.s n) (l + 1) ^ 3 := by ring
  have hc := sum_cube_le n (Prm.J n) le_rfl
  have hs := sum_s_eq n (Prm.J n)
  have htop : dimR (Prm.d₀ n) (Prm.s n) (Prm.J n) = 2 ^ n := Prm.dimR_top n
  rw [Finset.sum_add_distrib]
  have e1 : ∑ l ∈ Finset.range (Prm.J n), 604 * (dimR (Prm.d₀ n) (Prm.s n) (l + 1) + 1) ^ 3 ≤
      604 * (8 * ∑ l ∈ Finset.range (Prm.J n), dimR (Prm.d₀ n) (Prm.s n) (l + 1) ^ 3) := by
    rw [← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h8
  have e2 : ∑ l ∈ Finset.range (Prm.J n), 38 * Prm.s n (l + 1) *
      (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) =
      38 * (∑ l ∈ Finset.range (Prm.J n), Prm.s n (l + 1)) *
        (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [htop] at hc hs
  have e3 : ∑ l ∈ Finset.range (Prm.J n), Prm.s n (l + 1) ≤ 2 ^ n := by omega
  have e4 : ∑ l ∈ Finset.range (Prm.J n), dimR (Prm.d₀ n) (Prm.s n) (l + 1) ^ 3 ≤
      86 * (2 ^ n) ^ 3 := by omega
  rw [e2]
  have e5 : 38 * (∑ l ∈ Finset.range (Prm.J n), Prm.s n (l + 1)) *
      (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) ≤
      38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e3)
  have e6 : 604 * (8 * ∑ l ∈ Finset.range (Prm.J n), dimR (Prm.d₀ n) (Prm.s n) (l + 1) ^ 3) ≤
      415552 * (2 ^ n) ^ 3 := by omega
  omega

/-- **The gates of the history circuit**: at most `2 + 32 Wh² (415552 N³ + 38 N (2 + L m + e_*))`.
At fixed accuracy this is `O(N³ n²)`; at fixed `n` the second term grows like `p³`, and the whole
bound is `O(N² (N + p) (n + p)²)` (`history_gates_table`). -/
theorem history_gates (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤ 2 + 32 * Wh n p ^ 2 *
      (415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) :=
  (history_circuit n p hJ U Uin hU (fun _ => 0)).2.1.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (history_sum_le n p)) _)

/-- An explicit linear bound on the word length: `Wh ≤ 11182 (n + p + 1)`. -/
theorem Wh_le : Wh n p ≤ 11182 * (n + p + 1) := by
  have hD := Prm.D_le' n p
  have hl := Prm.lam_le' n p
  have hJ := Prm.J_le n
  have hL := Prm.L_le' n p
  have hE : estar (Prm.L n p) ≤ 2 * Prm.L n p + 1 :=
    clog_le (Nat.lt_two_pow_self.le)
  have hm : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  have hz : Nat.clog 2 (2 + Prm.L n p * fieldDeg n) ≤ Prm.L n p + fieldDeg n + 1 := by
    apply clog_le
    have h1 : Prm.L n p < 2 ^ Prm.L n p := Nat.lt_two_pow_self
    have h2 : fieldDeg n < 2 ^ fieldDeg n := Nat.lt_two_pow_self
    have h3 : Prm.L n p * fieldDeg n + 1 ≤ 2 ^ Prm.L n p * 2 ^ fieldDeg n := by
      have h5 := Nat.mul_le_mul_left (Prm.L n p) h2.le
      have h6 : 1 ≤ 2 ^ fieldDeg n := Nat.one_le_two_pow
      calc Prm.L n p * fieldDeg n + 1 ≤ Prm.L n p * 2 ^ fieldDeg n + 2 ^ fieldDeg n := by omega
        _ = (Prm.L n p + 1) * 2 ^ fieldDeg n := by ring
        _ ≤ 2 ^ Prm.L n p * 2 ^ fieldDeg n := Nat.mul_le_mul_right _ h1
    have h4 : 1 ≤ 2 ^ Prm.L n p * 2 ^ fieldDeg n := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 2 + Prm.L n p * fieldDeg n ≤ 2 * (2 ^ Prm.L n p * 2 ^ fieldDeg n) := by omega
      _ = 2 ^ (Prm.L n p + fieldDeg n + 1) := by ring
  unfold Wh eP tP Prm.Dτ Prm.inExp
  omega

/-- **The history circuit within the bound of Eq. (A.9).** Its gate count is at most
`C N² (N + p + 1) (n + p + 1)²` with `C = 32 · 437440 · 11182² + 2`, the form of the manuscript's
arbitrary-accuracy bound `O(N² (N + log(1/ε)) log²(N/ε))` for `p = ⌈log₂(1/ε)⌉`. -/
theorem history_gates_table (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤
      (32 * 437440 * 11182 ^ 2 + 2) * ((2 ^ n) ^ 2 * (2 ^ n + p + 1) * (n + p + 1) ^ 2) := by
  have hg := history_gates n p hJ U Uin hU
  set N := 2 ^ n with hNdef
  set X := n + p + 1 with hX
  have hnN : n + 1 ≤ N := Nat.lt_two_pow_self
  have hN1 : 1 ≤ N := by omega
  have hW := Wh_le n p
  have hL := Prm.L_le' n p
  have hE : estar (Prm.L n p) ≤ 2 * Prm.L n p + 1 := clog_le (Nat.lt_two_pow_self.le)
  have hm : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  -- the inner sum
  have hLm : Prm.L n p * fieldDeg n ≤ 191 * X * N := by
    calc Prm.L n p * fieldDeg n ≤ (191 * X) * N :=
          Nat.mul_le_mul (by omega) (le_trans hm hnN)
      _ = _ := by ring
  have hXN : X ≤ N + p + 1 := by omega
  have hin : 1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1 ≤ 576 * X * N := by
    have : X * 1 ≤ X * N := Nat.mul_le_mul_left _ hN1
    nlinarith
  have hI : 415552 * N ^ 3 + 38 * N * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) ≤
      437440 * (N ^ 2 * (N + p + 1)) := by
    have h1 : 38 * N * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) ≤
        38 * N * (576 * X * N) := Nat.mul_le_mul_left _ hin
    have h2 : 38 * N * (576 * X * N) ≤ 21888 * (N ^ 2 * (N + p + 1)) := by
      have : N ^ 2 * X ≤ N ^ 2 * (N + p + 1) := Nat.mul_le_mul_left _ hXN
      nlinarith
    have h3 : 415552 * N ^ 3 ≤ 415552 * (N ^ 2 * (N + p + 1)) := by
      have : N ^ 3 = N ^ 2 * N := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have hW2 : Wh n p ^ 2 ≤ 11182 ^ 2 * X ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hW 2
  have hY : 1 ≤ N ^ 2 * (N + p + 1) * X ^ 2 := by
    apply Nat.one_le_iff_ne_zero.2; positivity
  calc _ ≤ 2 + 32 * Wh n p ^ 2 * (415552 * N ^ 3 +
        38 * N * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) := hg
    _ ≤ 2 + 32 * (11182 ^ 2 * X ^ 2) * (437440 * (N ^ 2 * (N + p + 1))) :=
        Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hW2) hI) _
    _ = 2 + (32 * 437440 * 11182 ^ 2) * (N ^ 2 * (N + p + 1) * X ^ 2) := by ring
    _ ≤ _ := by nlinarith

end PrmB

end Bin

end Refined

end LinearQuerySynthesis
