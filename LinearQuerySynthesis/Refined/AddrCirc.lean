/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrRange

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# Every value of the program of the refined oracle bit lies in range

For an admissible input and every address, every entry of `AddrP.prog` lies in the range of
`Wh`-bit two's complement and meets its precondition (`prog_allIn`), so the compiled circuit holds
every value of the run (`prog_circuit`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrP

open SLC XC Exec Bin ChainC

section Transfer

theorem allIn_transfer {W : ℕ} {xs : List XE} {t : ℕ} (hok : XLetsOK xs t) {F G : ℕ → ℤ}
    (h : ∀ u < t + xs.length, F u = G u) (hall : ∀ y ∈ xs, y.AllIn W F ∧ y.Pre F) :
    ∀ y ∈ xs, y.AllIn W G ∧ y.Pre G := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hv := hok j hj
  have hu : ∀ u < t + j, F u = G u := fun u hu => h u (by omega)
  exact ⟨XE.allIn_congr hv hu (hall _ hy).1, XE.pre_congr hv hu (hall _ hy).2⟩

end Transfer

section Ranges

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem dec_allIn (hA : Adm n p Uin) :
    ∀ y ∈ decP n p, y.AllIn (PrmB.Wh n p) (G n p Uin a) ∧ y.Pre (G n p Uin a) := by
  obtain ⟨h1, h2, -, -⟩ := dec_parts a hA (radOK n p)
  exact allIn_transfer (mixP_ok (fun k hk => show KM n p + k < KM n p + AN n p by omega) _)
    (fun u hu => (h1 u (by
      have e := decP_length n p
      unfold decP at e
      rw [e] at hu
      exact hu)).symm) h2

theorem hW2 (n p : ℕ) : (2 : ℤ) < 2 ^ (PrmB.Wh n p - 1) := by
  have := K₁_le_Wh n p
  have : (2 : ℤ) ^ 2 ≤ 2 ^ (PrmB.Wh n p - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem inRange01 {W : ℕ} {x : ℤ} (hW : (2 : ℤ) < 2 ^ (W - 1)) (h : x = 0 ∨ x = 1) :
    InRange W x := by
  rcases h with rfl | rfl <;> constructor <;> linarith

theorem qb01 (hA : Adm n p Uin) {k : ℕ} (hk : k < AN n p) :
    G n p Uin a (qb n p k) = 0 ∨ G n p Uin a (qb n p k) = 1 := by
  rw [G_qb a hA (radOK n p) hk]
  have := Nat.mod_lt (Nv n p a / (rads n p).prod / 2 ^ k) (show 0 < 2 by norm_num)
  omega

theorem or01 (hA : Adm n p Uin) {k : ℕ} (hk : k < AN n p) :
    G n p Uin a (oV n p + k) = 0 ∨ G n p Uin a (oV n p + k) = 1 := by
  rw [G_or a hA (radOK n p) k hk]; split_ifs <;> simp

theorem val_allIn (hA : Adm n p Uin) :
    ∀ y ∈ valP n p, y.AllIn (PrmB.Wh n p) (G n p Uin a) ∧ y.Pre (G n p Uin a) := by
  have hA1 := AN_pos n p
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  rw [valP_length] at hk
  simp only [valP, List.getElem_ofFn]
  refine ⟨?_, by unfold valEnt; split_ifs <;> trivial⟩
  unfold valEnt
  split_ifs with h0 h1
  · exact inRange01 (hW2 n p) (qb01 a hA (by omega))
  · exact (orV_spec (hW2 n p) (or01 a hA (by omega)) (qb01 a hA h1)).2
  · have hv := or01 a hA (k := AN n p - 1) (by omega)
    refine ⟨inRange01 (hW2 n p) (Or.inr rfl), inRange01 (hW2 n p) hv, ?_⟩
    simp only [WExp.eval]
    rcases hv with h | h <;> rw [h]
    · exact inRange01 (hW2 n p) (Or.inr rfl)
    · exact inRange01 (hW2 n p) (Or.inl rfl)

/-- The words of the top matrix lie in range. -/
theorem matIn_range (hA : Adm n p Uin) (q : ℕ) :
    InRange (PrmB.Wh n p) (matIn (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)) (PrmB.eS n p (Prm.J n))
      (Mtop n p Uin) q) := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨-, -, -, -, hden, Uc, hUc, hUe⟩ := chain_at n p U Uin hU (fun _ => 0)
  have h := Prm.ok n p
  have hUc1 : ‖Uc‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hUc
  have hτ : Prm.τ₀ n p * (1 / 17 : ℝ) ^ Prm.J n ≤ 1 / 16 := by
    have h1 : ((1 : ℝ) / 17) ^ Prm.J n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : 0 ≤ Prm.τ₀ n p := by rw [show Prm.τ₀ n p = (1 / 2 : ℝ) ^ Prm.Dτ n p from rfl]; positivity
    nlinarith [h.hτ1]
  have hM : ‖cm (Mtop n p Uin)‖ ≤ 17 / 16 := by
    have := norm_sub_norm_le (cm (Mtop n p Uin)) Uc
    linarith
  have hb := matIn_abs (Mtop n p Uin) hden hM q
  have heS : PrmB.eS n p (Prm.J n) = Prm.inExp n p := by
    unfold PrmB.eS; rw [ite_eq_right (lt_irrefl _)]
  rw [heS] at hb ⊢
  have hW := Wh_ge n p
  have h2 : (2 : ℤ) ^ (Prm.inExp n p + 1) < 2 ^ (PrmB.Wh n p - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by unfold Prm.inExp; omega)
  rw [abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

theorem digit_range (hA : Adm n p Uin) {f : ℕ} (hf : f < FD n p) :
    InRange (PrmB.Wh n p) (G n p Uin a (dg n p f)) := by
  obtain ⟨h1, h2⟩ := radOK n p f hf
  rw [G_dg a hA (radOK n p) hf, Dig.getD_digitsOf _ _ _ hf]
  have hlt := Nat.mod_lt (DivC.Nf (Dig.radF (rads n p)) (Nv n p a) f) (show 0 < Dig.radF (rads n p) f
    by omega)
  have : ((DivC.Nf (Dig.radF (rads n p)) (Nv n p a) f % Dig.radF (rads n p) f : ℕ) : ℤ) <
      2 ^ (PrmB.Wh n p - 1) := by
    have : (DivC.Nf (Dig.radF (rads n p)) (Nv n p a) f % Dig.radF (rads n p) f : ℕ) <
        2 ^ (PrmB.Wh n p - 1) := by omega
    exact_mod_cast this
  exact ⟨by have : (0 : ℤ) < 2 ^ (PrmB.Wh n p - 1) := by positivity
            have := Nat.cast_nonneg (α := ℤ) (DivC.Nf (Dig.radF (rads n p)) (Nv n p a) f %
              Dig.radF (rads n p) f)
            linarith, this⟩

theorem ad_allIn (hA : Adm n p Uin) :
    ∀ y ∈ adP n p (Mtop n p Uin), y.AllIn (PrmB.Wh n p) (G n p Uin a) ∧ y.Pre (G n p Uin a) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
  rw [adP_length] at hq
  simp only [adP, List.getElem_ofFn]
  refine ⟨?_, by unfold adEnt; split_ifs <;> trivial⟩
  unfold adEnt
  split_ifs with h
  · show InRange _ _
    have h0 : 0 < 1 + Prm.L n p * fieldDeg n := by omega
    have hl : q / (1 + Prm.L n p * fieldDeg n) < Prm.J n :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    have hf := lbase_add n p (l := q / (1 + Prm.L n p * fieldDeg n) + 1) (Nat.le_add_left 1 _)
      (Nat.succ_le_of_lt hl) (gq_lt n p (q % (1 + Prm.L n p * fieldDeg n)))
    exact digit_range a hA (by rw [FD_eq]; omega)
  · exact matIn_range hA _

theorem chain_allIn (hA : Adm n p Uin) :
    ∀ y ∈ (chainP n p).map (XE.shift (oA n p)),
      y.AllIn (PrmB.Wh n p) (G n p Uin a) ∧ y.Pre (G n p Uin a) := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨c1, -, c3, -, -⟩ := chain_at n p U Uin hU (zsv n p a)
  have hA' : Adm n p Uin := ⟨U, hU⟩
  have hG := G_chain a hA' (radOK n p)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hv := c1 j hj
  have hu : ∀ u < nCh n p + j, CV n p Uin a u = G n p Uin a (u + oA n p) := fun u hu => by
    rw [Nat.add_comm, hG u (by omega)]
  exact ⟨XE.allIn_shift (XE.allIn_congr hv hu (c3 _ hx).1),
    XE.pre_shift (XE.pre_congr hv hu (c3 _ hx).2)⟩

end Ranges

section Standing

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The label of the encoder register of level `i + 1` of the address. -/
abbrev ρv (n p : ℕ) (a : Fin (PrmB.width n p) → ZMod 2) (i : ℕ) : ℕ :=
  (Enum.equiv (encY (n := n) (p := p) (Nv n p a) i (enc_lt' (Nv n p a) i)).1 : ℕ)

/-- The position words of the selection of level `i + 1` along the history of the address. -/
noncomputable abbrev ptv (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (PrmB.width n p) → ZMod 2) (i u : ℕ) : ℤ :=
  SelC.posT (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1)) (PrmB.eS n p (i + 1))
    (onePassSelBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)))
    (onePassMeshBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) (Prm.s n (i + 1)))
    ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv finSumFinEquiv)
    (StageC.vrOf (PrmB.eS n p (i + 1)) ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv
      finSumFinEquiv))
    (StageC.viOf (PrmB.eS n p (i + 1)) ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv
      finSumFinEquiv)) u

theorem ρv_lt (i : ℕ) :
    ρv n p a i < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p :=
  (Enum.equiv (encY (n := n) (p := p) (Nv n p a) i (enc_lt' (Nv n p a) i)).1).isLt

/-- **The standing hypotheses of the permutation block of level `i + 1`** along the history of the
address. -/
theorem blkH_at (hA : Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    BlkH n p (G n p Uin a) i (ρv n p a i) (ptv n p Uin a i) ((2 : ℤ) ^ Prm.K₁ n p) := by
  have h := Prm.ok n p
  have hd := h.hDmax (i + 1) (by omega)
  have hdim : dimR (Prm.d₀ n) (Prm.s n) (i + 1) = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) :=
    rfl
  have hK' := h.hK'
  have hK := h.hK
  have h2n : 2 * 2 ^ n ≤ 2 ^ Prm.K₁ n p := by
    have : 2 * 2 ^ n ≤ 2 * (Prm.L n p + 1) * 2 ^ n := by
      have := Nat.one_le_two_pow (n := n); nlinarith
    omega
  have hcast : ∀ x : ℕ, x ≤ 2 ^ Prm.K₁ n p → (x : ℤ) ≤ (2 : ℤ) ^ Prm.K₁ n p := fun x hx => by
    exact_mod_cast hx
  refine ⟨?_, ?_, fun u hu => ⟨G_pos a hA (radOK n p) hi hu, ?_, ?_⟩, ?_, ?_, hX_perm n p, ?_, ?_⟩
  · unfold pρ
    have hf := lbase_add n p (l := i + 1) (by omega) (by omega)
      (j := Prm.L n p * fieldDeg n + 15) (by omega)
    rw [G_dg a hA (radOK n p) (by rw [FD_eq]; omega), digits_label _ hi]
  · have := ρv_lt a i
    have : ρv n p a i < 2 ^ Prm.K₁ n p := by omega
    exact_mod_cast this
  · exact (SelC.posT_bounds u).1
  · have hb := (SelC.posT_bounds (k := dimR (Prm.d₀ n) (Prm.s n) i) (s := Prm.s n (i + 1))
      (e := PrmB.eS n p (i + 1)) (bs := onePassSelBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)))
      (b := onePassMeshBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) (Prm.s n (i + 1)))
      (V' := (Mh n p Uin a (i + 1)).submatrix finSumFinEquiv finSumFinEquiv)
      (vr := StageC.vrOf (PrmB.eS n p (i + 1)) ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv
        finSumFinEquiv))
      (vi := StageC.viOf (PrmB.eS n p (i + 1)) ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv
        finSumFinEquiv)) u).2
    have : dimR (Prm.d₀ n) (Prm.s n) i + u < 2 ^ Prm.K₁ n p := by omega
    have h3 : ((dimR (Prm.d₀ n) (Prm.s n) i + u : ℕ) : ℤ) < (2 : ℤ) ^ Prm.K₁ n p := by
      exact_mod_cast this
    push_cast at h3
    exact lt_of_le_of_lt hb h3
  · intro b hb
    have hKM : Prm.K₁ n p ≤ KM n p := Nat.le_add_right _ _
    exact G_bit01 a (show b < KM n p + AN n p by omega)
  · exact_mod_cast Nat.one_le_two_pow
  · exact hcast _ (by omega)
  · exact hcast _ (Nat.lt_two_pow_self).le

theorem par_bound {K : ℕ} {G : ℕ → ℤ} (hmask : ∀ b < K, G b = 0 ∨ G b = 1) (x : ℤ) :
    0 ≤ ∑ b ∈ Finset.range K, (x / 2 ^ b % 2) * G b ∧
      ∑ b ∈ Finset.range K, (x / 2 ^ b % 2) * G b ≤ K := by
  have := sum_bound (f := fun b => (x / 2 ^ b % 2) * G b) (B := 1) K fun b hb => by
    have h0 := Int.emod_nonneg (x / 2 ^ b) (show (2 : ℤ) ≠ 0 by norm_num)
    have h1 := Int.emod_lt_of_pos (x / 2 ^ b) (show (0 : ℤ) < 2 by norm_num)
    rcases hmask b hb with h | h <;> rw [h] <;> constructor <;> nlinarith
  simpa using this

/-- The level digit and the tag digit of the address. -/
abbrev jdv (n p : ℕ) (a : Fin (PrmB.width n p) → ZMod 2) : ℕ :=
  Nv n p a / PrmB.cRTop n p / 2 ^ n / 8 % (Prm.J n + 1)

abbrev kdv (n p : ℕ) (a : Fin (PrmB.width n p) → ZMod 2) : ℕ :=
  Nv n p a / PrmB.cRTop n p / 2 ^ n % 8

/-- **The standing hypotheses of the selection** at the address. -/
theorem finH_at (hA : Adm n p Uin) :
    FinH n p (G n p Uin a) (jdv n p a) (kdv n p a)
      (fun i => G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 3)))
      (fun i => G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 4))) := by
  have hKM : Prm.K₁ n p ≤ KM n p := Nat.le_add_right _ _
  have hmask : ∀ b < Prm.K₁ n p, G n p Uin a b = 0 ∨ G n p Uin a b = 1 := fun b hb =>
    G_bit01 a (show b < KM n p + AN n p by omega)
  refine ⟨?_, Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)), ?_, Nat.mod_lt _ (by norm_num), ?_,
    fun i hi => ⟨rfl, ?_⟩, fun i hi => ⟨rfl, ?_⟩, hX_fin n p⟩
  · rw [G_dg a hA (radOK n p) (by rw [FD_eq]; omega), digits_tag]; rfl
  · rw [G_dg a hA (radOK n p) (by rw [FD_eq]; omega), digits_tag]; rfl
  · rw [G_valid a hA (radOK n p)]; split_ifs <;> simp
  · rw [((blk_par hA hi (blkH_at a hA hi)).1).1]; exact par_bound hmask _
  · rw [((blk_par hA hi (blkH_at a hA hi)).2).1]; exact par_bound hmask _

theorem perm_allIn (hA : Adm n p Uin) :
    ∀ y ∈ permP n p, y.AllIn (PrmB.Wh n p) (G n p Uin a) ∧ y.Pre (G n p Uin a) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
  rw [permP_length] at hq
  simp only [permP, List.getElem_ofFn]
  have hB : 0 < Bsz n := by unfold Bsz; omega
  have hi : q / Bsz n < Prm.J n := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm _ _))
  refine ⟨blk_allIn hA hi (blkH_at a hA hi) (Nat.mod_lt _ hB), ?_⟩
  unfold pbEnt; simp only []; split_ifs <;> trivial

theorem fin_allIn (hA : Adm n p Uin) :
    ∀ y ∈ finP n p, y.AllIn (PrmB.Wh n p) (G n p Uin a) ∧ y.Pre (G n p Uin a) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
  rw [finP_length] at hq
  simp only [finP, List.getElem_ofFn]
  refine ⟨(fin_vals hA (finH_at a hA)).2.2.2 q hq, ?_⟩
  unfold finEnt; simp only []; split_ifs <;> trivial

/-- **Every entry of the program lies in range and meets its precondition.** -/
theorem prog_allIn (hA : Adm n p Uin) :
    ∀ y ∈ prog n p (Mtop n p Uin), y.AllIn (PrmB.Wh n p) (G n p Uin a) ∧ y.Pre (G n p Uin a) := by
  intro y hy
  simp only [prog, List.mem_append] at hy
  rcases hy with h | h | h | h | h | h
  · exact dec_allIn a hA y h
  · exact val_allIn a hA y h
  · exact ad_allIn a hA y h
  · exact chain_allIn a hA y h
  · exact perm_allIn a hA y h
  · exact fin_allIn a hA y h

theorem inp_range (u : ℕ) : InRange (PrmB.Wh n p) (inp n p a u) := by
  unfold inp
  split_ifs with h
  · have := ZMod.val_lt (a ⟨u, h⟩)
    have h2 : ((a ⟨u, h⟩).val : ℤ) < 2 := by exact_mod_cast this
    have h0 : (0 : ℤ) ≤ (a ⟨u, h⟩).val := Nat.cast_nonneg _
    have := hW2 n p
    constructor <;> linarith
  · exact inRange_zero

/-- **The Boolean circuit of the program**, on the address bits as words: well formed, at most
`2 + 32 Wh² · size` gates, and every word holds the value of the run. -/
theorem prog_circuit (hA : Adm n p Uin) :
    WF (nIn n p * PrmB.Wh n p)
        (xwcirc (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))) ∧
      (∀ u < nIn n p + (prog n p (Mtop n p Uin)).length,
        Holds (run (inBits (PrmB.Wh n p) (nIn n p) (inp n p a)) (nIn n p * PrmB.Wh n p)
            (xwcirc (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))))
          (xwout (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))
            (xletsReg (nIn n p) (prog n p (Mtop n p Uin)) u)) (PrmB.Wh n p) (G n p Uin a u)) ∧
      (xwcirc (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))).length ≤
        2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (prog n p (Mtop n p Uin)) := by
  have hW1 : 1 ≤ PrmB.Wh n p := by have := Wh_ge n p; omega
  exact xletCirc_of_fix hW1 (prog_ok' hA) (fun u hu => (G_inp a hu).symm)
    (fun u hu => by rw [G_inp a hu]; exact inp_range a u) (G_fix a hA) (prog_allIn a hA)

end Standing

end AddrP

end Refined

end LinearQuerySynthesis
