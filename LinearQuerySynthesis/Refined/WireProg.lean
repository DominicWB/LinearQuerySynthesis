/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireOracle
import LinearQuerySynthesis.Refined.AddrMainT
import LinearQuerySynthesis.Refined.CoefWf

/-!
# The first stage of the classical compiler on wire addresses

The let-program reads one word per address bit of `Bin.OW.oracleBitWire` (`width n p r` bits). As
the address holds every field in binary, the decoding is a weighted sum of bits per field (`fldE`):

1. the depth, the kind, the column index and the offset, and the validity bit `[depth ≤ J]`
   (`decP`);
2. the grid words of the levels `1, …, J` read from the history blocks of the address, followed by
   the words of the top matrix (hard-wired constants), as the inputs of the chain of levels (`adP`),
   and the chain itself (`AddrP.chainP`), which computes the matrices of all levels along the
   history `OW.zAt a` of the address.

* `WireP.prog`, `prog_ok`; `WireP.G`: the run at the address bits;
* `G_decE`: the decoded words; **`G_chain`**: the chain block holds the values `CV` of the chain
  along the history of the address;
* `prog_allIn`, **`prog_circuit`**: every value is in range at the word length `W_h` of the levels,
  and the compiled circuit holds the run.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireP

open SLC SLC.WExp XC Exec Bin ChainC

/-! ### The program -/

section Prog

variable (n p r : ℕ)

/-- The number of input words, one per address bit. -/
abbrev nIn : ℕ := OW.width n p r

/-- The number on the `K` input words from `o`, the lowest first. -/
def fldE (o K : ℕ) : WExp := sumF K fun i => .mul (.cst (2 ^ i)) (.var (o + i))

/-- The decoded words: depth, kind, column index, offset, and `[depth ≤ J]`. -/
def decEnt (u : ℕ) : XE :=
  if u = 0 then .e (fldE (OW.pJ n p r) (OW.jW n))
  else if u = 1 then .e (fldE (OW.pC n p r) 3)
  else if u = 2 then .e (fldE (OW.pX n p r) (Prm.K₁ n p))
  else if u = 3 then .e (fldE (OW.pO n p r) (Prm.qQ n p))
  else .e (geZ (PrmB.Wh n p) (.sub (.cst (Prm.J n)) (.var (nIn n p r))))

/-- **The decoder.** -/
def decP : List XE := List.ofFn fun u : Fin 5 => decEnt n p r u

/-- The start of the inputs of the chain. -/
abbrev oA : ℕ := nIn n p r + 5

/-- The number of grid words of a level. -/
abbrev nZ : ℕ := 1 + Prm.L n p * fieldDeg n

/-- Grid word `t` of level `l`: the degree register, then the coordinate registers. -/
def gwE (l t : ℕ) : WExp :=
  if t = 0 then fldE (OW.blk n p r l) (estar (Prm.L n p))
  else fldE (OW.blk n p r l + OW.regOff n p ((t - 1) / fieldDeg n) ((t - 1) % fieldDeg n))
    (eu (Prm.L n p) ((t - 1) / fieldDeg n + 1))

/-- Entry `q` of the inputs of the chain. -/
def adEnt (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) (q : ℕ) : XE :=
  if q < Prm.J n * nZ n p then .e (gwE n p r (q / nZ n p + 1) (q % nZ n p))
  else .e (.cst (matIn (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)) (PrmB.eS n p (Prm.J n)) M
    (q - Prm.J n * nZ n p)))

/-- **The inputs of the chain.** -/
def adP (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) : List XE :=
  List.ofFn fun q : Fin (AddrP.nCh n p) => adEnt n p r M q

/-- **The first stage on wire addresses** for the top matrix `M`. -/
def prog (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) : List XE :=
  decP n p r ++ (adP n p r M ++ (AddrP.chainP n p).map (XE.shift (oA n p r)))

theorem decP_length : (decP n p r).length = 5 := List.length_ofFn

theorem adP_length (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    (adP n p r M).length = AddrP.nCh n p := List.length_ofFn

theorem prog_length (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    (prog n p r M).length = 5 + (AddrP.nCh n p + (AddrP.chainP n p).length) := by
  simp only [prog, List.length_append, List.length_map, decP_length, adP_length]

theorem nZ_pos : 0 < nZ n p := by unfold nZ; omega

/-! ### Well-formedness -/

theorem fldE_vars {o K t : ℕ} (h : o + K ≤ t) : (fldE o K).VarsLt t :=
  sumF_varsLt _ _ fun i hi => ⟨trivial, show o + i < t by omega⟩

theorem width_eq : OW.width n p r = OW.pH n p r + Prm.J n * OW.gW n p := by
  unfold OW.width OW.pH OW.pLb OW.pO OW.pA OW.pM OW.pX OW.pC OW.pJ OW.locW
  ring

/-- The grid registers of a level lie in the address. -/
theorem gw_fits {l t : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ Prm.J n) (ht : t < nZ n p) :
    (if t = 0 then OW.blk n p r l + estar (Prm.L n p)
      else OW.blk n p r l + OW.regOff n p ((t - 1) / fieldDeg n) ((t - 1) % fieldDeg n) +
        eu (Prm.L n p) ((t - 1) / fieldDeg n + 1)) ≤ nIn n p r := by
  have hw := width_eq n p r
  have hblk : OW.blk n p r l + OW.gW n p ≤ nIn n p r := by
    unfold OW.blk nIn
    rw [hw]
    have : (Prm.J n - l) * OW.gW n p + OW.gW n p ≤ Prm.J n * OW.gW n p := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  split_ifs with h0
  · have : estar (Prm.L n p) ≤ OW.gW n p := by unfold OW.gW bgridBits; omega
    omega
  · have hm : 0 < fieldDeg n := by
      rcases Nat.eq_zero_or_pos (fieldDeg n) with h | h
      · unfold nZ at ht; rw [h, Nat.mul_zero] at ht; omega
      · exact h
    have hu : (t - 1) / fieldDeg n < Prm.L n p := by
      apply Nat.div_lt_of_lt_mul; unfold nZ at ht; rw [Nat.mul_comm]; omega
    have he : 0 < eu (Prm.L n p) ((t - 1) / fieldDeg n + 1) := by unfold eu; omega
    have h1 := OW.regOff_add_lt (n := n) (p := p) hu ((t - 1) % fieldDeg n) (Nat.mod_lt _ hm)
      (t := eu (Prm.L n p) ((t - 1) / fieldDeg n + 1) - 1) (by omega)
    omega

theorem gwE_vars {l t : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ Prm.J n) (ht : t < nZ n p) {t' : ℕ}
    (h : nIn n p r ≤ t') : (gwE n p r l t).VarsLt t' := by
  have := gw_fits n p r hl hlJ ht
  unfold gwE
  split_ifs with h0
  · rw [ite_eq_left h0] at this; exact fldE_vars (by omega)
  · rw [ite_eq_right h0] at this; exact fldE_vars (by omega)

theorem decP_ok : XLetsOK (decP n p r) (nIn n p r) := by
  have hw := width_eq n p r
  refine xLetsOK_ofFn.2 fun u => ?_
  have hu := u.2
  unfold decEnt
  split_ifs with h0 h1 h2 h3
  · exact fldE_vars (by unfold nIn OW.width OW.pJ; omega)
  · exact fldE_vars (by unfold nIn OW.width OW.pC OW.pJ; omega)
  · exact fldE_vars (by unfold nIn OW.width OW.pX OW.pC OW.pJ OW.locW; omega)
  · exact fldE_vars (by unfold nIn OW.width OW.pO OW.pA OW.pM OW.pX OW.pC OW.pJ OW.locW; omega)
  · exact ⟨trivial, ⟨trivial, show nIn n p r < nIn n p r + u by omega⟩⟩

theorem adP_ok (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) : XLetsOK (adP n p r M) (oA n p r) := by
  refine xLetsOK_ofFn.2 fun q => ?_
  unfold adEnt
  split_ifs with h
  · have hz := nZ_pos n p
    have hl : (q : ℕ) / nZ n p < Prm.J n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    exact gwE_vars n p r (Nat.le_add_left 1 _) (Nat.succ_le_of_lt hl) (Nat.mod_lt _ hz)
      (by unfold oA; omega)
  · trivial

/-- **The first stage reads earlier variables only.** -/
theorem prog_ok (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n))
    (hch : XLetsOK (AddrP.chainP n p) (AddrP.nCh n p)) : XLetsOK (prog n p r M) (nIn n p r) := by
  unfold prog
  refine xLetsOK_append.2 ⟨decP_ok n p r, ?_⟩
  rw [decP_length]
  refine xLetsOK_append.2 ⟨adP_ok n p r M, ?_⟩
  rw [adP_length]
  have := xLetsOK_map_shift (b := oA n p r) hch
  rw [Nat.add_comm] at this
  exact this

end Prog

/-! ### The values -/

section Values

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The input words: the address bits. -/
def inp (t : ℕ) : ℤ := if h : t < nIn n p r then ((a ⟨t, h⟩).val : ℤ) else 0

/-- **The values of the first stage at the address `a`**: its run on the address bits. -/
noncomputable def G : ℕ → ℤ :=
  xletsEval (prog n p r (AddrP.Mtop n p Uin)) (inp n p r a) (nIn n p r)

/-- The values of the chain along the history of the address. -/
noncomputable abbrev CV : ℕ → ℤ :=
  chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
    (PrmB.eS n p) (Prm.J n) (AddrP.Mtop n p Uin) (OW.zAt a)

/-- The matrix of level `l` along the history of the address. -/
noncomputable abbrev Mh (l : ℕ) : Mat (Prm.d₀ n) (Prm.s n) l :=
  AddrS.histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (OW.zAt a)
    (Prm.J n) (AddrP.Mtop n p Uin) l

variable {n p r Uin}

theorem prog_ok' (hA : AddrP.Adm n p Uin) :
    XLetsOK (prog n p r (AddrP.Mtop n p Uin)) (nIn n p r) := by
  obtain ⟨U, hU⟩ := hA
  exact prog_ok n p r _ (AddrP.chain_at n p U Uin hU (fun _ => 0)).1

theorem G_fix (hA : AddrP.Adm n p Uin) :
    XIsFix (prog n p r (AddrP.Mtop n p Uin)) (G n p r Uin a) (nIn n p r) :=
  fix_xletsEval _ _ _ (prog_ok' hA)

theorem G_inp {t : ℕ} (ht : t < nIn n p r) : G n p r Uin a t = inp n p r a t :=
  xletsEval_lt _ _ _ ht

theorem G_bit {t : ℕ} (ht : t < nIn n p r) :
    G n p r Uin a t = ((OW.bitAt a t).val : ℤ) := by
  rw [G_inp a ht, inp, dite_eq_left ht, OW.bitAt, dite_eq_left ht]

theorem G_bit01 {t : ℕ} (ht : t < nIn n p r) : G n p r Uin a t = 0 ∨ G n p r Uin a t = 1 := by
  rw [G_inp a ht, inp, dite_eq_left ht]
  have := ZMod.val_lt (a ⟨t, ht⟩)
  have h2 : ((a ⟨t, ht⟩).val : ℤ) < 2 := by exact_mod_cast this
  have h0 : (0 : ℤ) ≤ (a ⟨t, ht⟩).val := Nat.cast_nonneg _
  omega

/-- **A field of the address**: the weighted sum of its bits is the field value. -/
theorem fldE_eval {o K : ℕ} (hoK : o + K ≤ nIn n p r) :
    (fldE o K).eval (G n p r Uin a) = (OW.fieldV a o K : ℤ) := by
  unfold fldE OW.fieldV
  rw [sumF_eval, bitsNat_eq_sum, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (WExp.mul (.cst (2 ^ i)) (.var (o + i))).eval
      (G n p r Uin a)) K]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WExp.eval]
  rw [G_bit a (by omega)]
  push_cast
  ring

theorem fix_parts (hA : AddrP.Adm n p Uin) :
    XIsFix (decP n p r) (G n p r Uin a) (nIn n p r) ∧
      XIsFix (adP n p r (AddrP.Mtop n p Uin)) (G n p r Uin a) (nIn n p r + 5) ∧
      XIsFix ((AddrP.chainP n p).map (XE.shift (oA n p r))) (G n p r Uin a)
        (oA n p r + AddrP.nCh n p) := by
  have h := G_fix a hA
  unfold prog at h
  obtain ⟨h1, h⟩ := xIsFix_append.1 h
  rw [decP_length] at h
  obtain ⟨h2, h3⟩ := xIsFix_append.1 h
  rw [adP_length] at h3
  exact ⟨h1, h2, h3⟩

theorem G_decE (hA : AddrP.Adm n p Uin) {u : ℕ} (hu : u < 5) :
    G n p r Uin a (nIn n p r + u) = (decEnt n p r u).eval (G n p r Uin a) :=
  ((fix_parts a hA).1).ofFn ⟨u, hu⟩

theorem fit_pJ : OW.pJ n p r + OW.jW n ≤ nIn n p r := by
  unfold nIn OW.width OW.pJ; omega
theorem fit_pC : OW.pC n p r + 3 ≤ nIn n p r := by
  unfold nIn OW.width OW.pC OW.pJ; omega
theorem fit_pX : OW.pX n p r + Prm.K₁ n p ≤ nIn n p r := by
  unfold nIn OW.width OW.pX OW.pC OW.pJ OW.locW; omega
theorem fit_pO : OW.pO n p r + Prm.qQ n p ≤ nIn n p r := by
  unfold nIn OW.width OW.pO OW.pA OW.pM OW.pX OW.pC OW.pJ OW.locW; omega

/-- The depth word. -/
theorem G_depth (hA : AddrP.Adm n p Uin) : G n p r Uin a (nIn n p r) = (OW.depthW a : ℤ) := by
  have := G_decE a hA (u := 0) (by norm_num)
  rw [add_zero] at this
  rw [this, decEnt, ite_eq_left rfl]
  exact fldE_eval a fit_pJ

/-- The kind word. -/
theorem G_kind (hA : AddrP.Adm n p Uin) :
    G n p r Uin a (nIn n p r + 1) = ((OW.kindW a : ℕ) : ℤ) := by
  rw [G_decE a hA (by norm_num), decEnt, ite_eq_right (by norm_num), ite_eq_left rfl]
  exact fldE_eval a fit_pC

/-- The column index word. -/
theorem G_X (hA : AddrP.Adm n p Uin) :
    G n p r Uin a (nIn n p r + 2) = (OW.fieldV a (OW.pX n p r) (Prm.K₁ n p) : ℤ) := by
  rw [G_decE a hA (by norm_num), decEnt, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
  exact fldE_eval a fit_pX

/-- The offset word. -/
theorem G_off (hA : AddrP.Adm n p Uin) :
    G n p r Uin a (nIn n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  rw [G_decE a hA (by norm_num), decEnt, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_left rfl]
  exact fldE_eval a fit_pO

theorem depth_lt : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _

theorem J_lt_jW : Prm.J n < 2 ^ OW.jW n := Nat.lt_size_self _

theorem hW2 : (2 : ℤ) < 2 ^ (PrmB.Wh n p - 1) := AddrP.hW2 n p

theorem jW_le : OW.jW n ≤ Prm.J n := by
  unfold OW.jW
  rw [Nat.size_le]
  exact Nat.lt_two_pow_self

/-- The validity word `[depth ≤ J]`. -/
theorem G_valid (hA : AddrP.Adm n p Uin) :
    G n p r Uin a (nIn n p r + 4) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  rw [G_decE a hA (by norm_num), decEnt, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  have hd := depth_lt a
  have hJ := J_lt_jW (n := n)
  have hjw := jW_le (n := n)
  have hW := AddrP.K₁_le_Wh n p
  have hev : (WExp.sub (.cst (Prm.J n)) (.var (nIn n p r))).eval (G n p r Uin a) =
      (Prm.J n : ℤ) - OW.depthW a := by
    simp only [WExp.eval, G_depth a hA]
  have hR : InRange (PrmB.Wh n p) ((WExp.sub (.cst (Prm.J n)) (.var (nIn n p r))).eval
      (G n p r Uin a)) := by
    rw [hev]
    refine CfB.inR2 (K := OW.jW n) ?_ (by omega)
    have h1 : (OW.depthW a : ℤ) < 2 ^ OW.jW n := by exact_mod_cast hd
    have h2 : (Prm.J n : ℤ) < 2 ^ OW.jW n := by exact_mod_cast hJ
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (OW.depthW a),
      Nat.cast_nonneg (α := ℤ) (Prm.J n)]
  by_cases h : OW.depthW a ≤ Prm.J n
  · rw [ite_eq_left h]
    have : (OW.depthW a : ℤ) ≤ Prm.J n := by exact_mod_cast h
    exact AngC.geZ_one hR (by rw [hev]; linarith)
  · rw [ite_eq_right h]
    have : (Prm.J n : ℤ) < OW.depthW a := by exact_mod_cast (not_le.1 h)
    exact AngC.geZ_zero hR (by rw [hev]; linarith)

/-- **The grid words of the history.** -/
theorem gwE_eval {l t : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ Prm.J n) (ht : t < nZ n p) :
    (gwE n p r l t).eval (G n p r Uin a) = PhaseC.gridWord (OW.zAt a l) t := by
  have hf := gw_fits n p r hl hlJ ht
  unfold gwE PhaseC.gridWord
  by_cases h0 : t = 0
  · rw [ite_eq_left h0] at hf
    rw [ite_eq_left h0, ite_eq_left h0, fldE_eval a hf]
    unfold OW.zAt
    simp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (OW.fieldV_lt a _ _)]
  · rw [ite_eq_right h0] at hf
    have hlt : t - 1 < Prm.L n p * fieldDeg n := by unfold nZ at ht; omega
    rw [ite_eq_right h0, ite_eq_right h0, dite_eq_left hlt, fldE_eval a (by omega)]
    unfold OW.zAt
    simp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (OW.fieldV_lt a _ _)]

/-- **The inputs of the chain** are those of the chain along the history of the address. -/
theorem G_adP (hA : AddrP.Adm n p Uin) {q : ℕ} (hq : q < AddrP.nCh n p) :
    G n p r Uin a (oA n p r + q) =
      chIn (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (PrmB.eS n p) (Prm.J n)
        (AddrP.Mtop n p Uin) (OW.zAt a) q := by
  have h := ((fix_parts a hA).2.1).ofFn ⟨q, hq⟩
  simp only at h
  rw [show oA n p r + q = nIn n p r + 5 + q from rfl, h, adEnt, chIn]
  by_cases hJ : q < Prm.J n * nZ n p
  · have hz := nZ_pos n p
    have hl : q / nZ n p < Prm.J n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hJ)
    rw [ite_eq_left hJ, ite_eq_left (show q < Prm.J n * (1 + Prm.L n p * fieldDeg n) from hJ)]
    show (gwE n p r (q / nZ n p + 1) (q % nZ n p)).eval (G n p r Uin a) = _
    rw [gwE_eval a (Nat.le_add_left 1 _) (Nat.succ_le_of_lt hl) (Nat.mod_lt _ hz)]
    rfl
  · rw [ite_eq_right hJ, ite_eq_right (show ¬ q < Prm.J n * (1 + Prm.L n p * fieldDeg n) from hJ)]
    rfl

/-- **The chain block holds the values of the chain along the history of the address.** -/
theorem G_chain (hA : AddrP.Adm n p Uin) :
    ∀ t < AddrP.nCh n p + (AddrP.chainP n p).length,
      G n p r Uin a (oA n p r + t) = CV n p r Uin a t := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨c1, c2, -, c4, -⟩ := AddrP.chain_at n p U Uin hU (OW.zAt a)
  have hA' : AddrP.Adm n p Uin := ⟨U, hU⟩
  set H : ℕ → ℤ := fun t => if t < oA n p r then G n p r Uin a t
    else CV n p r Uin a (t - oA n p r) with hH
  have hHs : (fun u => H (u + oA n p r)) = CV n p r Uin a := by
    funext u
    simp only [hH, show ¬ (u + oA n p r < oA n p r) by omega, ite_false, Nat.add_sub_cancel]
  have hfixH : XIsFix ((AddrP.chainP n p).map (XE.shift (oA n p r))) H
      (oA n p r + AddrP.nCh n p) := by
    have := xIsFix_map_shift (F := H) (t := AddrP.nCh n p) (b := oA n p r) (by rw [hHs]; exact c2)
    rwa [Nat.add_comm] at this
  have hok : XLetsOK ((AddrP.chainP n p).map (XE.shift (oA n p r))) (oA n p r + AddrP.nCh n p) := by
    have := xLetsOK_map_shift (b := oA n p r) c1
    rwa [Nat.add_comm] at this
  have hagree : ∀ u < oA n p r + AddrP.nCh n p, H u = G n p r Uin a u := by
    intro u hu
    by_cases h : u < oA n p r
    · simp only [hH, h, ite_true]
    · simp only [hH, h, ite_false]
      obtain ⟨q, rfl⟩ : ∃ q, u = oA n p r + q := ⟨u - oA n p r, by omega⟩
      rw [Nat.add_sub_cancel_left]
      exact (c4 q (by omega)).symm.trans (G_adP a hA' (by omega)).symm
  have huniq := fix_unique hok hfixH (fix_parts a hA').2.2 hagree
  intro t ht
  have := huniq (oA n p r + t) (by rw [List.length_map]; omega)
  rw [← this]
  simp only [hH, show ¬ (oA n p r + t < oA n p r) by omega, ite_false, Nat.add_sub_cancel_left]

end Values

/-! ### The ranges and the circuit -/

section Ranges

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **A field sum is in range** when its bits are and its width is below the word length. -/
theorem fldE_allIn {W o K : ℕ} {v : ℕ → ℤ} (hK : K < W - 1)
    (hb : ∀ i < K, v (o + i) = 0 ∨ v (o + i) = 1) : (fldE o K).AllIn W v := by
  have hpart : ∀ j ≤ K, 0 ≤ ∑ i ∈ Finset.range j, (WExp.mul (.cst (2 ^ i)) (.var (o + i))).eval v ∧
      ∑ i ∈ Finset.range j, (WExp.mul (.cst (2 ^ i)) (.var (o + i))).eval v ≤ 2 ^ j - 1 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Finset.sum_range_succ]
      have hp : (0 : ℤ) < 2 ^ j := by positivity
      have e2 : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := by ring
      have hv : (WExp.mul (.cst (2 ^ j)) (.var (o + j))).eval v = 2 ^ j * v (o + j) := rfl
      rw [hv, e2]
      rcases hb j (by omega) with h | h <;> rw [h] <;> constructor <;> linarith
  refine sumF_allIn _ _ (fun i hi => ?_) (fun j hj => ?_)
  · have hiK : (2 : ℤ) ^ i ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hi.le
    have hbi : |v (o + i)| ≤ 2 ^ K := by
      rcases hb i hi with h | h
      · rw [h, abs_zero]; positivity
      · rw [h, abs_one]; exact one_le_pow₀ (by norm_num)
    refine ⟨CfB.inR2 (CfB.CIn.absm (CfB.abs_pow2 i) hi.le) hK, CfB.inR2 hbi hK, CfB.inR2 ?_ hK⟩
    simp only [WExp.eval]
    rcases hb i hi with h | h <;> rw [h]
    · simp
    · rw [mul_one, abs_of_pos (by positivity)]; exact hiK
  · obtain ⟨h1, h2⟩ := hpart j hj
    refine CfB.inR2 (K := K) ?_ hK
    rw [abs_of_nonneg h1]
    have : (2 : ℤ) ^ j ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hj
    linarith

theorem estar_le : estar (Prm.L n p) + 2 ≤ PrmB.Wh n p - 1 := by
  have := AddrP.Wh_ge n p
  unfold PrmB.Wh; omega

theorem dec_allIn (hA : AddrP.Adm n p Uin) :
    ∀ y ∈ decP n p r, y.AllIn (PrmB.Wh n p) (G n p r Uin a) ∧ y.Pre (G n p r Uin a) := by
  have hW := AddrP.K₁_le_Wh n p
  have hQ := AddrP.qQ_le_Wh n p
  have hjw := jW_le (n := n)
  intro y hy
  obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hy
  have hu := u.2
  refine ⟨?_, by unfold decEnt; split_ifs <;> trivial⟩
  unfold decEnt
  split_ifs with h0 h1 h2 h3
  · exact fldE_allIn (by omega) fun i hi => G_bit01 a (by have := fit_pJ (n := n) (p := p) (r := r); omega)
  · exact fldE_allIn (by omega) fun i hi => G_bit01 a (by have := fit_pC (n := n) (p := p) (r := r); omega)
  · exact fldE_allIn (by omega) fun i hi => G_bit01 a (by have := fit_pX (n := n) (p := p) (r := r); omega)
  · exact fldE_allIn (by omega) fun i hi => G_bit01 a (by have := fit_pO (n := n) (p := p) (r := r); omega)
  · show (geZ (PrmB.Wh n p) (.sub (.cst (Prm.J n)) (.var (nIn n p r)))).AllIn _ _
    have hd := depth_lt a
    have hJ := J_lt_jW (n := n)
    have hdv : |G n p r Uin a (nIn n p r)| ≤ 2 ^ OW.jW n := by
      rw [G_depth a hA, abs_of_nonneg (by positivity)]
      exact_mod_cast hd.le
    exact (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct (k := OW.jW n)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hJ.le)) (CfB.BV.vr hdv))).allIn
      (by omega)

theorem ad_allIn (hA : AddrP.Adm n p Uin) :
    ∀ y ∈ adP n p r (AddrP.Mtop n p Uin), y.AllIn (PrmB.Wh n p) (G n p r Uin a) ∧
      y.Pre (G n p r Uin a) := by
  intro y hy
  obtain ⟨q, rfl⟩ := List.mem_ofFn.1 hy
  refine ⟨?_, by unfold adEnt; split_ifs <;> trivial⟩
  unfold adEnt
  split_ifs with h
  · have hz := nZ_pos n p
    have hl : (q : ℕ) / nZ n p < Prm.J n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    have hf := gw_fits n p r (l := q / nZ n p + 1) (Nat.le_add_left 1 _) (Nat.succ_le_of_lt hl)
      (Nat.mod_lt (q : ℕ) hz)
    have hes := estar_le (n := n) (p := p)
    show (gwE n p r (q / nZ n p + 1) (q % nZ n p)).AllIn _ _
    unfold gwE
    split_ifs with h0
    · rw [ite_eq_left h0] at hf
      exact fldE_allIn (by omega) fun i hi => G_bit01 a (by omega)
    · rw [ite_eq_right h0] at hf
      have hmod := Nat.mod_lt (q : ℕ) hz
      have hnz : nZ n p = 1 + Prm.L n p * fieldDeg n := rfl
      have hu : ((q : ℕ) % nZ n p - 1) / fieldDeg n < Prm.L n p := by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm]; omega
      have he := eu_le_estar (L := Prm.L n p) (u := ((q : ℕ) % nZ n p - 1) / fieldDeg n + 1)
        (Nat.le_add_left 1 _) (Nat.succ_le_of_lt hu)
      exact fldE_allIn (by omega) fun i hi => G_bit01 a (by omega)
  · exact AddrP.matIn_range hA _

theorem chain_allIn (hA : AddrP.Adm n p Uin) :
    ∀ y ∈ (AddrP.chainP n p).map (XE.shift (oA n p r)),
      y.AllIn (PrmB.Wh n p) (G n p r Uin a) ∧ y.Pre (G n p r Uin a) := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨c1, -, c3, -, -⟩ := AddrP.chain_at n p U Uin hU (OW.zAt a)
  have hA' : AddrP.Adm n p Uin := ⟨U, hU⟩
  have hG := G_chain a hA'
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hv := c1 j hj
  have hu : ∀ u < AddrP.nCh n p + j, CV n p r Uin a u = G n p r Uin a (u + oA n p r) := fun u hu => by
    rw [Nat.add_comm, hG u (by omega)]
  exact ⟨XE.allIn_shift (XE.allIn_congr hv hu (c3 _ hx).1),
    XE.pre_shift (XE.pre_congr hv hu (c3 _ hx).2)⟩

theorem prog_allIn (hA : AddrP.Adm n p Uin) :
    ∀ y ∈ prog n p r (AddrP.Mtop n p Uin), y.AllIn (PrmB.Wh n p) (G n p r Uin a) ∧
      y.Pre (G n p r Uin a) := by
  intro y hy
  simp only [prog, List.mem_append] at hy
  rcases hy with h | h | h
  · exact dec_allIn a hA y h
  · exact ad_allIn a hA y h
  · exact chain_allIn a hA y h

theorem inp_range (u : ℕ) : InRange (PrmB.Wh n p) (inp n p r a u) := by
  unfold inp
  split_ifs with h
  · have := ZMod.val_lt (a ⟨u, h⟩)
    have h2 : ((a ⟨u, h⟩).val : ℤ) < 2 := by exact_mod_cast this
    have h0 : (0 : ℤ) ≤ (a ⟨u, h⟩).val := Nat.cast_nonneg _
    have := hW2 (n := n) (p := p)
    constructor <;> linarith
  · exact inRange_zero

/-- **The Boolean circuit of the first stage**, on the address bits as words: well formed, at
most `2 + 32 W_h² · size` gates, and every word holds the value of the run. -/
theorem prog_circuit (hA : AddrP.Adm n p Uin) :
    WF (nIn n p r * PrmB.Wh n p)
        (xwcirc (PrmB.Wh n p) (nIn n p r) (xletsProg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)))) ∧
      (∀ u < nIn n p r + (prog n p r (AddrP.Mtop n p Uin)).length,
        Holds (run (inBits (PrmB.Wh n p) (nIn n p r) (inp n p r a)) (nIn n p r * PrmB.Wh n p)
            (xwcirc (PrmB.Wh n p) (nIn n p r)
              (xletsProg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)))))
          (xwout (PrmB.Wh n p) (nIn n p r) (xletsProg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)))
            (xletsReg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)) u)) (PrmB.Wh n p)
          (G n p r Uin a u)) ∧
      (xwcirc (PrmB.Wh n p) (nIn n p r)
          (xletsProg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)))).length ≤
        2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (prog n p r (AddrP.Mtop n p Uin)) := by
  have hW1 : 1 ≤ PrmB.Wh n p := by have := AddrP.Wh_ge n p; omega
  exact xletCirc_of_fix hW1 (prog_ok' hA) (fun u hu => (G_inp a hu).symm)
    (fun u hu => by rw [G_inp a hu]; exact inp_range a u) (G_fix a hA) (prog_allIn a hA)

end Ranges

end WireP

end Refined

end LinearQuerySynthesis
