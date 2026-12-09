/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrProg

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The values of the program of the refined oracle bit

The value of the program `AddrP.prog` at an address `a` is its run `G` on the address bits. For an
admissible input (within `2^{-800(n+p+1)}` of a unitary):

* `G_bit`: the number bits; `G_dg`, `G_qb`: the digits of the number in the register radices and
  the bits of the last quotient (by the uniqueness of fixed points, from `DivC.mix_parts`);
* `G_valid`: the validity bit is `[v < 8 (J + 1) 2^n c_R]`;
* `G_chain`: the chain block holds the values `chV` of the chain on the history `zOf v`;
* `G_pos`: the position words of the one-pass selection of every level along the history.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrP

open SLC XC Exec Bin ChainC

section Values

variable (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- An admissible input: within `2^{-800(n+p+1)}` of a unitary, entrywise. -/
def Adm : Prop := ∃ U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ, ∀ i j,
  ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
    (1 / 2 : ℝ) ^ (800 * (n + p + 1))

/-- The input words: the address bits. -/
def inp (t : ℕ) : ℤ := if h : t < nIn n p then ((a ⟨t, h⟩).val : ℤ) else 0

/-- **The values of the program at the address `a`**: its run on the address bits. -/
noncomputable def G : ℕ → ℤ := xletsEval (prog n p (Mtop n p Uin)) (inp n p a) (nIn n p)

/-- The number of the address. -/
abbrev Nv : ℕ := AddrS.numOf n p a

/-- The history of the address: the grid points of its encoder registers. -/
abbrev zsv : ℕ → BGrid (Prm.L n p) (fieldDeg n) :=
  AddrS.zOf (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n)
    (Nv n p a)

/-- The values of the chain along the history of the address. -/
noncomputable abbrev CV : ℕ → ℤ :=
  chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
    (PrmB.eS n p) (Prm.J n) (Mtop n p Uin) (zsv n p a)

variable {n p Uin}

theorem prog_ok' (hA : Adm n p Uin) : XLetsOK (prog n p (Mtop n p Uin)) (nIn n p) := by
  obtain ⟨U, hU⟩ := hA
  exact prog_ok n p _ (chain_at n p U Uin hU (fun _ => 0)).1

theorem G_fix (hA : Adm n p Uin) : XIsFix (prog n p (Mtop n p Uin)) (G n p Uin a) (nIn n p) :=
  fix_xletsEval _ _ _ (prog_ok' hA)

theorem G_inp {t : ℕ} (ht : t < nIn n p) : G n p Uin a t = inp n p a t :=
  xletsEval_lt _ _ _ ht

theorem bitsNat_bit {K : ℕ} (w : Fin K → ZMod 2) {k : ℕ} (hk : k < K) :
    bitsNat w / 2 ^ k % 2 = (w ⟨k, hk⟩).val := by
  have h := natBits_apply K (bitsNat w) ⟨k, hk⟩
  rw [natBits_bitsNat, Nat.mod_eq_of_lt (bitsNat_lt w)] at h
  exact h.symm

/-- The number bits. -/
theorem G_bit {k : ℕ} (hk : k < AN n p) :
    G n p Uin a (KM n p + k) = ((Nv n p a / 2 ^ k % 2 : ℕ) : ℤ) := by
  have e : nIn n p = KM n p + AN n p := rfl
  rw [G_inp a (show KM n p + k < KM n p + AN n p by omega), inp,
    dite_eq_left (show KM n p + k < nIn n p by omega)]
  unfold Nv AddrS.numOf
  rw [bitsNat_bit _ hk]
  rfl

theorem G_mask {b : ℕ} (hb : b < KM n p) :
    G n p Uin a b = ((a ⟨b, by show b < KM n p + AN n p; omega⟩).val : ℤ) := by
  have e : nIn n p = KM n p + AN n p := rfl
  rw [G_inp a (show b < KM n p + AN n p by omega), inp, dite_eq_left (show b < nIn n p by omega)]

theorem G_bit01 {t : ℕ} (ht : t < nIn n p) : G n p Uin a t = 0 ∨ G n p Uin a t = 1 := by
  rw [G_inp a ht, inp, dite_eq_left ht]
  have := ZMod.val_lt (a ⟨t, ht⟩)
  have h2 : ((a ⟨t, ht⟩).val : ℤ) < 2 := by exact_mod_cast this
  have h0 : (0 : ℤ) ≤ (a ⟨t, ht⟩).val := Nat.cast_nonneg _
  omega

end Values

section Decoder

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The radix bounds of the decoder. -/
def RadOK (n p : ℕ) : Prop :=
  ∀ f < FD n p, 1 ≤ Dig.radF (rads n p) f ∧ 2 * Dig.radF (rads n p) f < 2 ^ (PrmB.Wh n p - 1)

/-- The values of the decoder. -/
noncomputable def Fdec (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (PrmB.width n p) → ZMod 2) (t : ℕ) : ℤ :=
  if t < nIn n p then G n p Uin a t
  else DivC.mixV (AN n p) (Dig.radF (rads n p)) (Nv n p a) (t - nIn n p)

/-- **The decoder block**: the run agrees with the values of the decoder, which are a fixed point
in range. -/
theorem dec_parts (hA : Adm n p Uin) (hR : RadOK n p) :
    (∀ t < oV n p, G n p Uin a t = Fdec n p Uin a t) ∧
      (∀ y ∈ decP n p, y.AllIn (PrmB.Wh n p) (Fdec n p Uin a) ∧ y.Pre (Fdec n p Uin a)) ∧
      (∀ f < FD n p, Fdec n p Uin a (dg n p f) =
        ((DivC.Nf (Dig.radF (rads n p)) (Nv n p a) f % Dig.radF (rads n p) f : ℕ) : ℤ)) ∧
      (∀ k < AN n p, Fdec n p Uin a (qb n p k) =
        ((DivC.Nf (Dig.radF (rads n p)) (Nv n p a) (FD n p) / 2 ^ k % 2 : ℕ) : ℤ)) := by
  have hA1 := AN_pos n p
  have hN : Nv n p a < 2 ^ AN n p := bitsNat_lt _
  have hbp : ∀ k < AN n p, KM n p + k < nIn n p := fun k hk => by show _ < KM n p + AN n p; omega
  have hb : ∀ k < AN n p, Fdec n p Uin a (KM n p + k) = ((Nv n p a / 2 ^ k % 2 : ℕ) : ℤ) := by
    intro k hk
    rw [Fdec, ite_eq_left (hbp k hk), G_bit a hk]
  have hv : ∀ q < 3 * AN n p * FD n p, Fdec n p Uin a (nIn n p + q) =
      DivC.mixV (AN n p) (Dig.radF (rads n p)) (Nv n p a) q := by
    intro q _
    rw [Fdec, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  obtain ⟨ok, fix, all, dig, quo⟩ := DivC.mix_parts (W := PrmB.Wh n p) hA1 hN hbp hb (FD n p) hR hv
  have hfixG : XIsFix (decP n p) (G n p Uin a) (nIn n p) :=
    (xIsFix_append.1 (G_fix a hA)).1
  have huniq := fix_unique ok fix hfixG fun u hu => by rw [Fdec, ite_eq_left hu]
  refine ⟨fun t ht => (huniq t (by rw [DivC.mixP_length]; unfold oV at ht; exact ht)).symm,
    all, fun f hf => dig f hf, fun k hk => quo k hk⟩

/-- **The digits of the address.** -/
theorem G_dg (hA : Adm n p Uin) (hR : RadOK n p) {f : ℕ} (hf : f < FD n p) :
    G n p Uin a (dg n p f) = ((Dig.digitsOf (rads n p) (Nv n p a)).getD f 0 : ℕ) := by
  obtain ⟨h1, -, h3, -⟩ := dec_parts a hA hR
  rw [h1 _ (dg_lt n p hf), h3 f hf, Dig.getD_digitsOf _ _ _ hf]

/-- **The bits of the last quotient** `⌊v / ∏ R⌋`. -/
theorem G_qb (hA : Adm n p Uin) (hR : RadOK n p) {k : ℕ} (hk : k < AN n p) :
    G n p Uin a (qb n p k) = ((Nv n p a / (rads n p).prod / 2 ^ k % 2 : ℕ) : ℤ) := by
  obtain ⟨h1, -, -, h4⟩ := dec_parts a hA hR
  rw [h1 _ (qb_lt n p hk), h4 k hk, Dig.Nf_prod]

end Decoder

section DigitFields

variable (n p : ℕ)

theorem rads_prod : (rads n p).prod = PrmB.cRTop n p * (2 ^ n * (8 * (Prm.J n + 1))) := by
  rw [rads, List.prod_append, Dig.regRads_prod]
  simp [PrmB.cRTop]

theorem digits_reg (N : ℕ) {f : ℕ} (hf : f < fU n p) :
    (Dig.digitsOf (rads n p) N).getD f 0 = (Dig.digitsOf (regR n p) N).getD f 0 := by
  rw [rads, Dig.digitsOf_append, List.getD_append _ _ _ _ (by rw [Dig.digitsOf_length]; exact hf)]

theorem digits_tag (N : ℕ) (c : ℕ) :
    (Dig.digitsOf (rads n p) N).getD (fU n p + c) 0 =
      [N / PrmB.cRTop n p % 2 ^ n, N / PrmB.cRTop n p / 2 ^ n % 8,
        N / PrmB.cRTop n p / 2 ^ n / 8 % (Prm.J n + 1)].getD c 0 := by
  rw [rads, Dig.digitsOf_append, List.getD_append_right _ _ _ _
      (by rw [Dig.digitsOf_length]; unfold fU; omega),
    Dig.digitsOf_length, show fU n p + c - (regR n p).length = c by unfold fU; omega,
    Dig.regRads_prod]
  rfl

variable {n p}

/-- The encoder register of level `i + 1` of the number `N`. -/
abbrev encY (N i : ℕ) (h : N % Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p)
    (Prm.Q n p) (Prm.d₀ n) (Prm.s n) (i + 1) / Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)
    (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) i <
      Enum.card (AddrS.ERg (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n)
        (Prm.s n) i)) :
    AddrS.ERg (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) i :=
  Enum.equiv.symm ⟨_, h⟩

theorem enc_lt' (N i : ℕ) :
    N % Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n)
      (i + 1) / Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n)
      (Prm.s n) i <
      Enum.card (AddrS.ERg (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n)
        (Prm.s n) i) :=
  AddrS.enc_lt (AddrS.cRB_pos' n p (i + 1)) N

/-- **The digits of the encoder register of level `i + 1`** in the digits of the address. -/
theorem digits_encAt (N : ℕ) {i : ℕ} (hi : i < Prm.J n) {j : ℕ}
    (hj : j < Prm.L n p * fieldDeg n + 16) :
    (Dig.digitsOf (rads n p) N).getD (lbase n p (i + 1) + j) 0 =
      ((Dig.encD (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p)
        (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1))).digs (encY N i (enc_lt' N i))).getD j 0 := by
  have hlt := lbase_add n p (l := i + 1) (by omega) (by omega) hj
  rw [digits_reg n p N hlt, Dig.digits_prefix (i := i + 1) (j := Prm.J n) (by omega) N
    (by rw [Dig.regRads_length]; unfold lbase at hlt ⊢; rw [Nat.add_sub_cancel] at *;
        rw [Nat.succ_mul]; omega)]
  have e : lbase n p (i + 1) = (Dig.regRads (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p)
      (Prm.Q n p) (Prm.d₀ n) (Prm.s n) i).length := by
    rw [Dig.regRads_length]; unfold lbase; rw [Nat.add_sub_cancel]
  rw [e]
  exact Dig.digits_enc i N (enc_lt' N i) j

theorem zOf_eq (N : ℕ) (i : ℕ) :
    AddrS.zOf (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) N
      (i + 1) = (encY (n := n) (p := p) N i (enc_lt' N i)).2.1.1.1 := by
  simp only [AddrS.zOf, enc_lt' N i, ↓reduceDIte]

/-- **The grid words of the history** are digits of the address. -/
theorem digits_grid (N : ℕ) {i : ℕ} (hi : i < Prm.J n) {r : ℕ}
    (hr : r < 1 + Prm.L n p * fieldDeg n) :
    (((Dig.digitsOf (rads n p) N).getD (lbase n p (i + 1) + gq n p r) 0 : ℕ) : ℤ) =
      PhaseC.gridWord (AddrS.zOf (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p)
        (Prm.d₀ n) (Prm.s n) N (i + 1)) r := by
  rw [digits_encAt N hi (gq_lt n p r), zOf_eq]
  set y := encY N i (enc_lt' N i)
  unfold gq PhaseC.gridWord
  by_cases h0 : r = 0
  · rw [ite_eq_left h0, ite_eq_left h0, Dig.encD_z0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have h1 : r - 1 < Prm.L n p * fieldDeg n := by omega
    rw [dite_eq_left h1]
    have := Dig.encD_grid y ⟨(r - 1) / fieldDeg n, PhaseC.dec_lt h1⟩
      ⟨(r - 1) % fieldDeg n, PhaseC.dec_mod h1⟩
    simp only at this
    rw [this]

/-- The label of the encoder register of level `i + 1` is a digit of the address. -/
theorem digits_label (N : ℕ) {i : ℕ} (hi : i < Prm.J n) :
    (Dig.digitsOf (rads n p) N).getD (lbase n p (i + 1) + (Prm.L n p * fieldDeg n + 15)) 0 =
      (Enum.equiv (encY (n := n) (p := p) N i (enc_lt' N i)).1 : ℕ) := by
  rw [digits_encAt N hi (by omega), Dig.encD_x]

end DigitFields

section Blocks

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem fix_parts (hA : Adm n p Uin) :
    XIsFix (valP n p) (G n p Uin a) (oV n p) ∧ XIsFix (adP n p (Mtop n p Uin)) (G n p Uin a) (oA n p) ∧
      XIsFix ((chainP n p).map (XE.shift (oA n p))) (G n p Uin a) (oA n p + nCh n p) ∧
      XIsFix (permP n p) (G n p Uin a) (oP n p) ∧ XIsFix (finP n p) (G n p Uin a) (oR n p) := by
  have h := G_fix a hA
  unfold prog at h
  obtain ⟨-, h⟩ := xIsFix_append.1 h
  rw [decP_length] at h
  obtain ⟨h1, h⟩ := xIsFix_append.1 h
  rw [valP_length] at h
  obtain ⟨h2, h⟩ := xIsFix_append.1 h
  rw [adP_length] at h
  obtain ⟨h3, h⟩ := xIsFix_append.1 h
  rw [List.length_map] at h
  obtain ⟨h4, h5⟩ := xIsFix_append.1 h
  rw [permP_length] at h5
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · exact h2
  · exact h3
  · exact h4

/-- The disjunction of the quotient bits `0, …, k`. -/
theorem G_or (hA : Adm n p Uin) (hR : RadOK n p) : ∀ k < AN n p,
    G n p Uin a (oV n p + k) =
      if ∀ j ≤ k, Nv n p a / (rads n p).prod / 2 ^ j % 2 = 0 then 0 else 1 := by
  have hfix := (fix_parts a hA).1
  have hW2 : (2 : ℤ) < 2 ^ (PrmB.Wh n p - 1) := by
    have := hR 0 (by rw [FD_eq]; omega)
    have h1 := this.1
    have h2 := this.2
    have : (2 : ℕ) < 2 ^ (PrmB.Wh n p - 1) := by omega
    exact_mod_cast this
  set N' := Nv n p a / (rads n p).prod with hN'
  intro k
  induction k with
  | zero =>
    intro hk
    have e := hfix 0 (by rw [valP_length]; omega)
    simp only [valP, List.getElem_ofFn] at e
    rw [e]
    simp only [valEnt, ite_true, XE.eval, WExp.eval]
    rw [G_qb a hA hR hk]
    by_cases H : N' / 2 ^ 0 % 2 = 0
    · rw [ite_eq_left (fun j hj => by obtain rfl : j = 0 := (by omega); exact H), H]; rfl
    · rw [ite_eq_right (fun H' => H (H' 0 le_rfl))]
      have : N' / 2 ^ 0 % 2 = 1 := by omega
      rw [this]; rfl
  | succ k ih =>
    intro hk
    have e := hfix (k + 1) (by rw [valP_length]; omega)
    simp only [valP, List.getElem_ofFn] at e
    rw [e]
    simp only [valEnt, show k + 1 ≠ 0 by omega, ite_false, show k + 1 < AN n p from hk, ite_true,
      XE.eval, Nat.add_sub_cancel]
    have hprev := ih (by omega)
    have hb := G_qb a hA hR hk
    have hb01 : G n p Uin a (qb n p (k + 1)) = 0 ∨ G n p Uin a (qb n p (k + 1)) = 1 := by
      rw [hb]; have := Nat.mod_lt (N' / 2 ^ (k + 1)) (show 0 < 2 by norm_num)
      omega
    have hp01 : G n p Uin a (oV n p + k) = 0 ∨ G n p Uin a (oV n p + k) = 1 := by
      rw [hprev]; split_ifs <;> simp
    rw [(orV_spec hW2 hp01 hb01).1, hprev, hb]
    have hiff : (∀ j ≤ k + 1, N' / 2 ^ j % 2 = 0) ↔
        (∀ j ≤ k, N' / 2 ^ j % 2 = 0) ∧ N' / 2 ^ (k + 1) % 2 = 0 :=
      ⟨fun H => ⟨fun j hj => H j (by omega), H (k + 1) le_rfl⟩,
        fun H j hj => by
          rcases Nat.lt_or_ge j (k + 1) with h | h
          · exact H.1 j (by omega)
          · obtain rfl : j = k + 1 := by omega
            exact H.2⟩
    by_cases h1 : ∀ j ≤ k, N' / 2 ^ j % 2 = 0
    · rw [ite_eq_left h1]
      by_cases h2 : N' / 2 ^ (k + 1) % 2 = 0
      · rw [ite_eq_left ⟨rfl, by rw [h2]; rfl⟩, ite_eq_left (hiff.2 ⟨h1, h2⟩)]
      · rw [ite_eq_right (fun H => h2 (by exact_mod_cast H.2)),
          ite_eq_right (fun H => h2 (hiff.1 H).2)]
    · rw [ite_eq_right h1, ite_eq_right (fun H => by norm_num at H),
        ite_eq_right (fun H => h1 (hiff.1 H).1)]

theorem zero_of_bits {x A : ℕ} (hx : x < 2 ^ A) (h : ∀ j < A, x / 2 ^ j % 2 = 0) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.lt_or_ge j A with hj | hj
  · simp [h j hj]
  · have : x / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj))
    simp [this]

/-- **The validity bit**: `1` exactly when the last quotient is `0`. -/
theorem G_valid (hA : Adm n p Uin) (hR : RadOK n p) :
    G n p Uin a (oV n p + AN n p) = if Nv n p a / (rads n p).prod = 0 then 1 else 0 := by
  have hA1 := AN_pos n p
  have hfix := (fix_parts a hA).1
  have e := hfix (AN n p) (by rw [valP_length]; omega)
  simp only [valP, List.getElem_ofFn] at e
  rw [e]
  simp only [valEnt, show AN n p ≠ 0 by omega, ite_false, lt_irrefl, XE.eval, WExp.eval]
  rw [G_or a hA hR (AN n p - 1) (by omega)]
  have hN : Nv n p a / (rads n p).prod < 2 ^ AN n p :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (bitsNat_lt _)
  by_cases h : Nv n p a / (rads n p).prod = 0
  · rw [ite_eq_left (fun j _ => by rw [h]; simp), ite_eq_left h]; norm_num
  · rw [ite_eq_right (fun H => h (zero_of_bits hN fun j hj => H j (by omega))), ite_eq_right h]
    norm_num

end Blocks

section ChainVals

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- **The inputs of the chain** are the grid words of the history and the words of the top
matrix. -/
theorem G_adP (hA : Adm n p Uin) (hR : RadOK n p) {q : ℕ} (hq : q < nCh n p) :
    G n p Uin a (oA n p + q) = chIn (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (PrmB.eS n p)
      (Prm.J n) (Mtop n p Uin) (zsv n p a) q := by
  have e := (fix_parts a hA).2.1 q (by rw [adP_length]; exact hq)
  simp only [adP, List.getElem_ofFn] at e
  rw [e, adEnt, chIn]
  split_ifs with h
  · simp only [XE.eval, WExp.eval]
    have h0 : 0 < 1 + Prm.L n p * fieldDeg n := by omega
    have hl : q / (1 + Prm.L n p * fieldDeg n) < Prm.J n :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    have hr : q % (1 + Prm.L n p * fieldDeg n) < 1 + Prm.L n p * fieldDeg n := Nat.mod_lt _ h0
    have hf := lbase_add n p (l := q / (1 + Prm.L n p * fieldDeg n) + 1) (Nat.le_add_left 1 _)
      (Nat.succ_le_of_lt hl) (gq_lt n p (q % (1 + Prm.L n p * fieldDeg n)))
    rw [G_dg a hA hR (by rw [FD_eq]; omega), digits_grid _ hl hr]
    rfl
  · rfl

/-- **The chain block holds the values of the chain along the history of the address.** -/
theorem G_chain (hA : Adm n p Uin) (hR : RadOK n p) :
    ∀ t < nCh n p + (chainP n p).length, G n p Uin a (oA n p + t) = CV n p Uin a t := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨c1, c2, -, c4, -⟩ := chain_at n p U Uin hU (zsv n p a)
  have hA' : Adm n p Uin := ⟨U, hU⟩
  set H : ℕ → ℤ := fun t => if t < oA n p then G n p Uin a t else CV n p Uin a (t - oA n p) with hH
  have hHs : (fun u => H (u + oA n p)) = CV n p Uin a := by
    funext u
    simp only [hH, show ¬ (u + oA n p < oA n p) by omega, ite_false, Nat.add_sub_cancel]
  have hfixH : XIsFix ((chainP n p).map (XE.shift (oA n p))) H (oA n p + nCh n p) := by
    have := xIsFix_map_shift (F := H) (t := nCh n p) (b := oA n p) (by rw [hHs]; exact c2)
    rwa [Nat.add_comm] at this
  have hok : XLetsOK ((chainP n p).map (XE.shift (oA n p))) (oA n p + nCh n p) := by
    have := xLetsOK_map_shift (b := oA n p) c1
    rwa [Nat.add_comm] at this
  have hagree : ∀ u < oA n p + nCh n p, H u = G n p Uin a u := by
    intro u hu
    by_cases h : u < oA n p
    · simp only [hH, h, ite_true]
    · simp only [hH, h, ite_false]
      obtain ⟨q, rfl⟩ : ∃ q, u = oA n p + q := ⟨u - oA n p, by omega⟩
      rw [Nat.add_sub_cancel_left]
      exact (c4 q (by omega)).symm.trans (G_adP a hA' hR (by omega)).symm
  have huniq := fix_unique hok hfixH (fix_parts a hA').2.2.1 hagree
  intro t ht
  have := huniq (oA n p + t) (by rw [List.length_map]; omega)
  rw [← this]
  simp only [hH, show ¬ (oA n p + t < oA n p) by omega, ite_false, Nat.add_sub_cancel_left]

/-- The matrix of level `l` along the history of the address. -/
noncomputable abbrev Mh (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (PrmB.width n p) → ZMod 2) (l : ℕ) : Mat (Prm.d₀ n) (Prm.s n) l :=
  AddrS.histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (zsv n p a)
    (Prm.J n) (Mtop n p Uin) l

/-- **The position words of the selection of level `i + 1`** along the history of the address. -/
theorem G_pos (hA : Adm n p Uin) (hR : RadOK n p) {i u : ℕ} (hi : i < Prm.J n)
    (hu : u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) :
    G n p Uin a (pPos n p i u) =
      SelC.posT (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1)) (PrmB.eS n p (i + 1))
        (onePassSelBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)))
        (onePassMeshBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) (Prm.s n (i + 1)))
        ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv finSumFinEquiv)
        (StageC.vrOf (PrmB.eS n p (i + 1)) ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv
          finSumFinEquiv))
        (StageC.viOf (PrmB.eS n p (i + 1)) ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv
          finSumFinEquiv)) u := by
  have h1 := selPos_lt (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) i hu
  have h2 := bL_frame (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) (by omega)
  have h3 := chP_succ_length (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
    (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) i
  unfold pPos
  rw [G_chain a hA hR _ (by unfold nCh chainP; omega), CV,
    AddrS.chV_desc _ _ _ _ _ _ _ _ _ _ _ _ (by omega), AddrS.chV_sel i _ _ hu]

end ChainVals

section PermBlock

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

open WExp

theorem pbEnt_eq (n p i : ℕ) :
    (∀ r < Nm n, pbEnt n p i r = if r < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then
      .e (eqE (PrmB.Wh n p) (.var (pρ n p (i + 1))) (.cst r)) else .e (.cst 0)) ∧
    (∀ u < Nm n, pbEnt n p i (Nm n + u) =
      if u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then
      .e (eqE (PrmB.Wh n p) (.var (pPos n p i u)) (.var (pρ n p (i + 1)))) else .e (.cst 0)) ∧
    pbEnt n p i (2 * Nm n) = .e (sumF (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1))
      fun u => .var (oP n p + i * Bsz n + u)) ∧
    pbEnt n p i (2 * Nm n + 1) =
      .e (.add (sumF (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1))
          fun u => .mul (.cst u) (.var (oP n p + i * Bsz n + Nm n + u)))
        (.mul (.sub (.cst 1) (.var (oP n p + i * Bsz n + 2 * Nm n))) (.var (pρ n p (i + 1))))) ∧
    pbEnt n p i (2 * Nm n + 2) =
      .e (.add (sumF (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1))
          fun u => .mul (.var (oP n p + i * Bsz n + u)) (.var (pPos n p i u)))
        (.mul (.sub (.cst 1) (.var (oP n p + i * Bsz n + 2 * Nm n))) (.var (pρ n p (i + 1))))) ∧
    pbEnt n p i (2 * Nm n + 3) = .e (sumF (Prm.K₁ n p) fun b =>
      .mul (bitE (.var (oP n p + i * Bsz n + 2 * Nm n + 1)) b) (.var b)) ∧
    pbEnt n p i (2 * Nm n + 4) = .e (sumF (Prm.K₁ n p) fun b =>
      .mul (bitE (.var (oP n p + i * Bsz n + 2 * Nm n + 2)) b) (.var b)) := by
  refine ⟨fun r hr => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold pbEnt <;> simp only []
  · rw [ite_eq_left hr]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_true]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_true]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_true]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_true]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end PermBlock

end AddrP

end Refined

end LinearQuerySynthesis
