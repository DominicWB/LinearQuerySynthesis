/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrPerm
import LinearQuerySynthesis.Refined.AddrSize

set_option linter.unusedSectionVars false

/-!
# A permutation block at general positions

The permutation block of a level (as `AddrP.pbEnt`), with the label `ρ` read at `pr`, the position
words `pos(u)` read at `pP u`, the mask bits at the variables `0, …, K - 1`, and the block at `ob`:

* `ent`, `blk`: the entries `[ρ = u]`, `[pos(u) = ρ]`, `[ρ < n_l]`, the indices
  `idx₆ = ∑_u u [pos(u) = ρ] + [ρ ≥ n_l] ρ` and `idx₇ = [ρ < n_l] pos(ρ) + [ρ ≥ n_l] ρ`, and the
  two parities `∑_{b < K} bit_b(idx) m_b`;
* `blk_ok`, `size_ent`: the block reads earlier variables; the size of an entry;
* under the standing hypotheses `H` (a fixed point, the label and the position words in `[0, X)`,
  the mask bits in `{0, 1}`, `4 X² < 2^{W-1}`): `idx6`, `idx7`, `par`, `par_bd` and
  **`allIn`**: the values of the block, and every entry lies in range.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace PermG

open SLC XC Exec WExp

/-! ### The block -/

section Def

variable (W Nm nl K ob pr : ℕ) (pP : ℕ → ℕ)

/-- Entry `r` of the permutation block. -/
def ent (r : ℕ) : XE :=
  if r < Nm then
    (if r < nl then .e (eqE W (.var pr) (.cst r)) else .e (.cst 0))
  else if r < 2 * Nm then
    (if r - Nm < nl then .e (eqE W (.var (pP (r - Nm))) (.var pr)) else .e (.cst 0))
  else if r = 2 * Nm then .e (sumF nl fun u => .var (ob + u))
  else if r = 2 * Nm + 1 then
    .e (.add (sumF nl fun u => .mul (.cst u) (.var (ob + Nm + u)))
      (.mul (.sub (.cst 1) (.var (ob + 2 * Nm))) (.var pr)))
  else if r = 2 * Nm + 2 then
    .e (.add (sumF nl fun u => .mul (.var (ob + u)) (.var (pP u)))
      (.mul (.sub (.cst 1) (.var (ob + 2 * Nm))) (.var pr)))
  else if r = 2 * Nm + 3 then
    .e (sumF K fun b => .mul (bitE (.var (ob + 2 * Nm + 1)) b) (.var b))
  else .e (sumF K fun b => .mul (bitE (.var (ob + 2 * Nm + 2)) b) (.var b))

/-- **The permutation block.** -/
def blk : List XE := List.ofFn fun r : Fin (2 * Nm + 5) => ent W Nm nl K ob pr pP r

theorem blk_length : (blk W Nm nl K ob pr pP).length = 2 * Nm + 5 := List.length_ofFn

theorem ent_eq :
    (∀ r < Nm, ent W Nm nl K ob pr pP r =
      if r < nl then .e (eqE W (.var pr) (.cst r)) else .e (.cst 0)) ∧
    (∀ u < Nm, ent W Nm nl K ob pr pP (Nm + u) =
      if u < nl then .e (eqE W (.var (pP u)) (.var pr)) else .e (.cst 0)) ∧
    ent W Nm nl K ob pr pP (2 * Nm) = .e (sumF nl fun u => .var (ob + u)) ∧
    ent W Nm nl K ob pr pP (2 * Nm + 1) =
      .e (.add (sumF nl fun u => .mul (.cst u) (.var (ob + Nm + u)))
        (.mul (.sub (.cst 1) (.var (ob + 2 * Nm))) (.var pr))) ∧
    ent W Nm nl K ob pr pP (2 * Nm + 2) =
      .e (.add (sumF nl fun u => .mul (.var (ob + u)) (.var (pP u)))
        (.mul (.sub (.cst 1) (.var (ob + 2 * Nm))) (.var pr))) ∧
    ent W Nm nl K ob pr pP (2 * Nm + 3) =
      .e (sumF K fun b => .mul (bitE (.var (ob + 2 * Nm + 1)) b) (.var b)) ∧
    ent W Nm nl K ob pr pP (2 * Nm + 4) =
      .e (sumF K fun b => .mul (bitE (.var (ob + 2 * Nm + 2)) b) (.var b)) := by
  refine ⟨fun r hr => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold ent
  · rw [ite_eq_left hr]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The block reads earlier variables.** -/
theorem blk_ok (hnl : nl ≤ Nm) (hpr : pr < ob) (hpP : ∀ u < nl, pP u < ob) (hK : K ≤ ob) :
    XLetsOK (blk W Nm nl K ob pr pP) ob := by
  refine xLetsOK_ofFn.2 fun q => ?_
  have hq := q.2
  unfold ent
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact eqE_varsLt (show pr < _ by omega) trivial
  · trivial
  · exact eqE_varsLt (show pP ((q : ℕ) - Nm) < _ from by have := hpP _ h4; omega)
      (show pr < _ by omega)
  · trivial
  · exact sumF_varsLt _ _ fun u hu => show ob + u < _ by omega
  · exact ⟨sumF_varsLt _ _ fun u hu => ⟨trivial, show _ < _ by omega⟩,
      ⟨trivial, show _ < _ by omega⟩, show _ < _ by omega⟩
  · exact ⟨sumF_varsLt _ _ fun u hu => ⟨show _ < _ by omega,
      show _ < _ by have := hpP u hu; omega⟩, ⟨trivial, show _ < _ by omega⟩,
      show _ < _ by omega⟩
  · exact sumF_varsLt _ _ fun b hb => ⟨bitE_varsLt (show _ < _ by omega) b, show b < _ by omega⟩
  · exact sumF_varsLt _ _ fun b hb => ⟨bitE_varsLt (show _ < _ by omega) b, show b < _ by omega⟩

/-- The size of an entry. -/
theorem size_ent (hnl : nl ≤ Nm) (r : ℕ) :
    (ent W Nm nl K ob pr pP r).size ≤ 3 * Nm + 7 * K + 8 := by
  unfold ent
  by_cases c1 : r < Nm
  · rw [ite_eq_left c1]; split_ifs <;> simp [XE.size, eqE, WExp.size]
  rw [ite_eq_right c1]
  by_cases c2 : r < 2 * Nm
  · rw [ite_eq_left c2]; split_ifs <;> simp [XE.size, eqE, WExp.size]
  rw [ite_eq_right c2]
  by_cases c3 : r = 2 * Nm
  · rw [ite_eq_left c3]; simp only [XE.size]
    rw [DecC.size_sumF_const (c := 0) (fun _ => rfl)]; omega
  rw [ite_eq_right c3]
  by_cases c4 : r = 2 * Nm + 1
  · rw [ite_eq_left c4]; simp only [XE.size, WExp.size]
    rw [DecC.size_sumF_const (c := 2) (fun _ => rfl)]; omega
  rw [ite_eq_right c4]
  by_cases c5 : r = 2 * Nm + 2
  · rw [ite_eq_left c5]; simp only [XE.size, WExp.size]
    rw [DecC.size_sumF_const (c := 1) (fun _ => rfl)]; omega
  rw [ite_eq_right c5]
  have hb : ∀ (x : WExp) (b : ℕ), (mul (bitE x b) (var b)).size = 2 * x.size + 6 := fun x b => by
    simp only [bitE, WExp.size]; ring
  split_ifs
  · simp only [XE.size]
    rw [DecC.size_sumF_const (c := 6) (fun b => by rw [hb]; rfl)]; omega
  · simp only [XE.size]
    rw [DecC.size_sumF_const (c := 6) (fun b => by rw [hb]; rfl)]; omega

theorem blk_size (hnl : nl ≤ Nm) :
    xletsSize (blk W Nm nl K ob pr pP) ≤ (2 * Nm + 5) * (3 * Nm + 7 * K + 8) :=
  xletsSize_ofFn_le fun r => size_ent W Nm nl K ob pr pP hnl r

end Def

/-! ### The values -/

section Vals

/-- **The standing hypotheses of a permutation block**: a fixed point, the label `ρ` and the
position words `pt` in `[0, X)`, the mask bits in `{0, 1}`, and the bounds. -/
structure H (W Nm nl K ob pr : ℕ) (pP : ℕ → ℕ) (G : ℕ → ℤ) (ρ : ℕ) (pt : ℕ → ℤ) (X : ℤ) :
    Prop where
  fix : XIsFix (blk W Nm nl K ob pr pP) G ob
  hnl : nl ≤ Nm
  hρ : G pr = ρ
  hρX : (ρ : ℤ) < X
  hpt : ∀ u < nl, G (pP u) = pt u ∧ 0 ≤ pt u ∧ pt u < X
  hmask : ∀ b < K, G b = 0 ∨ G b = 1
  hX1 : 1 ≤ X
  hX : 4 * X * X < 2 ^ (W - 1)
  hnlX : (nl : ℤ) ≤ X
  hK : (K : ℤ) ≤ X

namespace H

variable {W Nm nl K ob pr : ℕ} {pP : ℕ → ℕ} {G : ℕ → ℤ} {ρ : ℕ} {pt : ℕ → ℤ} {X : ℤ}
  (S : H W Nm nl K ob pr pP G ρ pt X)
include S

theorem fixE {r : ℕ} (hr : r < 2 * Nm + 5) : G (ob + r) = (ent W Nm nl K ob pr pP r).eval G := by
  have := S.fix r (by rw [blk_length]; exact hr)
  simpa only [blk, List.getElem_ofFn] using this

/-- The indicators `[ρ = u]`. -/
theorem eqρ {u : ℕ} (hu : u < nl) :
    G (ob + u) = (if (ρ : ℤ) = u then 1 else 0) ∧ (ent W Nm nl K ob pr pP u).AllIn W G := by
  have hnm : u < Nm := lt_of_lt_of_le hu S.hnl
  have hB : u < 2 * Nm + 5 := by omega
  have he := (ent_eq W Nm nl K ob pr pP).1 u hnm
  rw [ite_eq_left hu] at he
  have hXX : X * X < 2 ^ (W - 1) := by nlinarith [S.hX1, S.hX]
  have hρ0 : (0 : ℤ) ≤ ρ := Nat.cast_nonneg _
  have hu' : (u : ℤ) ≤ X := by
    have h1 := S.hnlX
    have h2 : (u : ℤ) < nl := by exact_mod_cast hu
    linarith
  have hspec := eqE_spec (W := W) (x := .var pr) (y := .cst u) (v := G) (X := X)
    (by show InRange _ _; rw [S.hρ]; exact AddrP.inRange_of hρ0 S.hρX.le (by nlinarith [S.hX1, S.hX]))
    (by show InRange _ _; exact AddrP.inRange_of (Nat.cast_nonneg _) hu' (by nlinarith [S.hX1, S.hX]))
    (by show 0 ≤ G _; rw [S.hρ]; exact hρ0)
    (by show G _ ≤ X; rw [S.hρ]; exact S.hρX.le)
    (by show (0 : ℤ) ≤ u; exact Nat.cast_nonneg _) (by show (u : ℤ) ≤ X; exact hu')
    S.hX1 hXX
  refine ⟨?_, ?_⟩
  · rw [S.fixE hB, he]
    simp only [XE.eval]
    rw [hspec.1]
    simp only [WExp.eval, S.hρ]
  · rw [he]; exact hspec.2

/-- The indicators `[pos(u) = ρ]`. -/
theorem eqpos {u : ℕ} (hu : u < nl) :
    G (ob + (Nm + u)) = (if pt u = ρ then 1 else 0) ∧
      (ent W Nm nl K ob pr pP (Nm + u)).AllIn W G := by
  have hnm : u < Nm := lt_of_lt_of_le hu S.hnl
  have hB : Nm + u < 2 * Nm + 5 := by omega
  have he := (ent_eq W Nm nl K ob pr pP).2.1 u hnm
  rw [ite_eq_left hu] at he
  have hXX : X * X < 2 ^ (W - 1) := by nlinarith [S.hX1, S.hX]
  have hρ0 : (0 : ℤ) ≤ ρ := Nat.cast_nonneg _
  obtain ⟨hp1, hp2, hp3⟩ := S.hpt u hu
  have hspec := eqE_spec (W := W) (x := .var (pP u)) (y := .var pr) (v := G) (X := X)
    (by show InRange _ _; rw [hp1]; exact AddrP.inRange_of hp2 hp3.le (by nlinarith [S.hX1, S.hX]))
    (by show InRange _ _; rw [S.hρ]; exact AddrP.inRange_of hρ0 S.hρX.le (by nlinarith [S.hX1, S.hX]))
    (by show 0 ≤ G _; rw [hp1]; exact hp2)
    (by show G _ ≤ X; rw [hp1]; exact hp3.le)
    (by show 0 ≤ G _; rw [S.hρ]; exact hρ0)
    (by show G _ ≤ X; rw [S.hρ]; exact S.hρX.le)
    S.hX1 hXX
  refine ⟨?_, ?_⟩
  · rw [S.fixE hB, he]
    simp only [XE.eval]
    rw [hspec.1]
    simp only [WExp.eval, S.hρ, hp1]
  · rw [he]; exact hspec.2

/-- The indicator `[ρ < n_l]`. -/
theorem inR :
    G (ob + 2 * Nm) = (if ρ < nl then 1 else 0) ∧ (ent W Nm nl K ob pr pP (2 * Nm)).AllIn W G := by
  have hB : 2 * Nm < 2 * Nm + 5 := by omega
  have he := (ent_eq W Nm nl K ob pr pP).2.2.1
  have hterm : ∀ u < nl, G (ob + u) = if (ρ : ℤ) = u then 1 else 0 := fun u hu => (S.eqρ hu).1
  have hsum : ∀ j ≤ nl, ∑ u ∈ Finset.range j, G (ob + u) =
      ∑ u ∈ Finset.range j, (if ρ = u then (1 : ℤ) else 0) := by
    intro j hj
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hterm u (by have := Finset.mem_range.1 hu; omega)]
    simp only [Nat.cast_inj]
  refine ⟨?_, ?_⟩
  · rw [S.fixE hB, he]
    simp only [XE.eval]
    rw [sumF_eval]
    simp only [WExp.eval]
    rw [hsum _ le_rfl, Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  · rw [he]
    refine sumF_allIn _ _ (fun u hu => ?_) (fun j hj => ?_)
    · show InRange _ _
      rw [hterm u hu]
      split_ifs
      · exact AddrP.inRange_of (X := X) (by norm_num) S.hX1 (by nlinarith [S.hX1, S.hX])
      · exact AddrP.inRange_of (X := X) le_rfl (by linarith [S.hX1]) (by nlinarith [S.hX1, S.hX])
    · simp only [WExp.eval]
      rw [hsum j hj]
      obtain ⟨b1, b2⟩ := AddrP.sum_bound (f := fun u => if ρ = u then (1 : ℤ) else 0) (B := 1) j
        fun u _ => by split_ifs <;> norm_num
      have hjX : (j : ℤ) ≤ X := by
        have h1 := S.hnlX
        have h2 : (j : ℤ) ≤ (nl : ℤ) := by exact_mod_cast hj
        linarith
      exact AddrP.inRange_of (X := X) b1 (by linarith) (by nlinarith [S.hX1, S.hX])

/-- The index `idx₆ = ∑_u u [pos(u) = ρ] + [ρ ≥ n_l] ρ`. -/
theorem idx6 :
    G (ob + (2 * Nm + 1)) =
        (∑ u ∈ Finset.range nl, (u : ℤ) * (if pt u = ρ then 1 else 0)) +
        (if ρ < nl then 0 else (ρ : ℤ)) ∧
      0 ≤ G (ob + (2 * Nm + 1)) ∧ G (ob + (2 * Nm + 1)) ≤ X * X + X ∧
      (ent W Nm nl K ob pr pP (2 * Nm + 1)).AllIn W G := by
  have hB : 2 * Nm + 1 < 2 * Nm + 5 := by omega
  have he := (ent_eq W Nm nl K ob pr pP).2.2.2.1
  have hXW : X * X + X < 2 ^ (W - 1) := by nlinarith [S.hX1, S.hX]
  have hRange : ∀ x : ℤ, 0 ≤ x → x ≤ X * X + X → InRange W x :=
    fun x h0 h1 => AddrP.inRange_of h0 h1 hXW
  have hnlX := S.hnlX
  have hterm : ∀ u < nl, G (ob + Nm + u) = if pt u = ρ then 1 else 0 :=
    fun u hu => by rw [Nat.add_assoc]; exact (S.eqpos hu).1
  have hsum : ∀ j ≤ nl, ∑ u ∈ Finset.range j, (u : ℤ) * G (ob + Nm + u) =
      ∑ u ∈ Finset.range j, (u : ℤ) * (if pt u = ρ then 1 else 0) := by
    intro j hj
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hterm u (by have := Finset.mem_range.1 hu; omega)]
  have hinR := S.inR.1
  have hρ0 : (0 : ℤ) ≤ ρ := Nat.cast_nonneg _
  have hρX := S.hρX
  have hlast : (1 - G (ob + 2 * Nm)) * G pr = if ρ < nl then 0 else (ρ : ℤ) := by
    rw [hinR, S.hρ]; split_ifs <;> ring
  have hbnd : ∀ j ≤ nl, 0 ≤ ∑ u ∈ Finset.range j, (u : ℤ) * (if pt u = ρ then 1 else 0) ∧
      ∑ u ∈ Finset.range j, (u : ℤ) * (if pt u = ρ then 1 else 0) ≤ j * X := by
    intro j hj
    refine AddrP.sum_bound j fun u hu => ?_
    have huX : (u : ℤ) ≤ X := by
      have : (u : ℤ) < (nl : ℤ) := by exact_mod_cast (show u < _ by omega)
      linarith
    have hu0 : (0 : ℤ) ≤ u := Nat.cast_nonneg u
    split_ifs <;> constructor <;> nlinarith
  have hval : G (ob + (2 * Nm + 1)) =
      (∑ u ∈ Finset.range nl, (u : ℤ) * (if pt u = ρ then 1 else 0)) +
      (if ρ < nl then 0 else (ρ : ℤ)) := by
    rw [S.fixE hB, he]
    simp only [XE.eval, WExp.eval]
    rw [sumF_eval]
    simp only [WExp.eval]
    rw [hsum _ le_rfl, hlast]
  obtain ⟨S0, S1⟩ := hbnd _ le_rfl
  have hS : ∑ u ∈ Finset.range nl, (u : ℤ) * (if pt u = ρ then 1 else 0) ≤ X * X := by
    have := mul_le_mul_of_nonneg_right hnlX (show (0 : ℤ) ≤ X by linarith [S.hX1])
    linarith
  have hv0 : 0 ≤ G (ob + (2 * Nm + 1)) := by
    rw [hval]; split_ifs <;> linarith
  have hv1 : G (ob + (2 * Nm + 1)) ≤ X * X + X := by
    rw [hval]; split_ifs <;> linarith
  have hρle : (ρ : ℤ) ≤ X * X + X := by have := mul_self_nonneg X; linarith
  have h1le : (1 : ℤ) ≤ X * X + X := by have := mul_self_nonneg X; linarith [S.hX1]
  refine ⟨hval, hv0, hv1, ?_⟩
  rw [he]
  simp only [XE.AllIn, WExp.AllIn]
  refine ⟨sumF_allIn _ _ (fun u hu => ?_) (fun j hj => ?_), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · have huX : (u : ℤ) ≤ X := by
      have : (u : ℤ) < (nl : ℤ) := by exact_mod_cast hu
      linarith
    have hu0 : (0 : ℤ) ≤ u := Nat.cast_nonneg u
    simp only [WExp.AllIn, WExp.eval]
    rw [hterm u hu]
    refine ⟨hRange _ hu0 (by nlinarith [S.hX1]), ?_, ?_⟩ <;> split_ifs <;>
      exact hRange _ (by positivity) (by nlinarith [S.hX1])
  · simp only [WExp.eval]
    rw [hsum j hj]
    obtain ⟨b1, b2⟩ := hbnd j hj
    have : (j : ℤ) ≤ X := by
      have : (j : ℤ) ≤ (nl : ℤ) := by exact_mod_cast hj
      linarith
    exact hRange _ b1 (by nlinarith [S.hX1])
  · exact hRange 1 (by norm_num) h1le
  · show InRange _ _; rw [hinR]; split_ifs
    · exact hRange 1 (by norm_num) h1le
    · exact hRange 0 le_rfl (by linarith)
  · simp only [WExp.eval]; rw [hinR]; split_ifs
    · exact hRange (1 - 1) (by norm_num) (by linarith)
    · exact hRange (1 - 0) (by norm_num) (by linarith)
  · show InRange _ _; rw [S.hρ]; exact hRange (ρ : ℤ) hρ0 hρle
  · simp only [WExp.eval]; rw [hlast]; split_ifs
    · exact hRange 0 le_rfl (by linarith)
    · exact hRange (ρ : ℤ) hρ0 hρle
  · convert hRange _ hv0 hv1 using 1
    rw [S.fixE hB, he]
    rfl

/-- The index `idx₇ = [ρ < n_l] pos(ρ) + [ρ ≥ n_l] ρ`. -/
theorem idx7 :
    G (ob + (2 * Nm + 2)) = (if ρ < nl then pt ρ else 0) + (if ρ < nl then 0 else (ρ : ℤ)) ∧
      0 ≤ G (ob + (2 * Nm + 2)) ∧ G (ob + (2 * Nm + 2)) ≤ X * X + X ∧
      (ent W Nm nl K ob pr pP (2 * Nm + 2)).AllIn W G := by
  have hB : 2 * Nm + 2 < 2 * Nm + 5 := by omega
  have he := (ent_eq W Nm nl K ob pr pP).2.2.2.2.1
  have hXW : X * X + X < 2 ^ (W - 1) := by nlinarith [S.hX1, S.hX]
  have hRange : ∀ x : ℤ, 0 ≤ x → x ≤ X * X + X → InRange W x :=
    fun x h0 h1 => AddrP.inRange_of h0 h1 hXW
  have hnlX := S.hnlX
  have hXX0 : 0 ≤ X * X := mul_self_nonneg X
  have hterm : ∀ u < nl, G (ob + u) * G (pP u) = if ρ = u then pt u else 0 := by
    intro u hu
    rw [(S.eqρ hu).1, (S.hpt u hu).1]
    simp only [Nat.cast_inj]
    split_ifs <;> ring
  have hsum : ∀ j ≤ nl, ∑ u ∈ Finset.range j, G (ob + u) * G (pP u) =
      ∑ u ∈ Finset.range j, (if ρ = u then pt u else 0) := by
    intro j hj
    exact Finset.sum_congr rfl fun u hu => hterm u (by have := Finset.mem_range.1 hu; omega)
  have hinR := S.inR.1
  have hρ0 : (0 : ℤ) ≤ ρ := Nat.cast_nonneg _
  have hρX := S.hρX
  have hlast : (1 - G (ob + 2 * Nm)) * G pr = if ρ < nl then 0 else (ρ : ℤ) := by
    rw [hinR, S.hρ]; split_ifs <;> ring
  have hbnd : ∀ j ≤ nl, 0 ≤ ∑ u ∈ Finset.range j, (if ρ = u then pt u else 0) ∧
      ∑ u ∈ Finset.range j, (if ρ = u then pt u else 0) ≤ j * X := by
    intro j hj
    refine AddrP.sum_bound j fun u hu => ?_
    obtain ⟨-, h2, h3⟩ := S.hpt u (by omega)
    split_ifs
    · exact ⟨h2, h3.le⟩
    · exact ⟨le_rfl, by linarith [S.hX1]⟩
  have hsumv : ∑ u ∈ Finset.range nl, (if ρ = u then pt u else 0) =
      if ρ < nl then pt ρ else 0 := by
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]
  have hval : G (ob + (2 * Nm + 2)) =
      (if ρ < nl then pt ρ else 0) + (if ρ < nl then 0 else (ρ : ℤ)) := by
    rw [S.fixE hB, he]
    simp only [XE.eval, WExp.eval]
    rw [sumF_eval]
    simp only [WExp.eval]
    rw [hsum _ le_rfl, hsumv, hlast]
  have hρle : (ρ : ℤ) ≤ X * X + X := by linarith
  have h1le : (1 : ℤ) ≤ X * X + X := by linarith [S.hX1]
  have hv0 : 0 ≤ G (ob + (2 * Nm + 2)) := by
    rw [hval]
    split_ifs with h
    · have := (S.hpt ρ h).2.1; linarith
    · linarith
  have hv1 : G (ob + (2 * Nm + 2)) ≤ X * X + X := by
    rw [hval]
    split_ifs with h
    · have := (S.hpt ρ h).2.2; linarith
    · linarith
  refine ⟨hval, hv0, hv1, ?_⟩
  rw [he]
  simp only [XE.AllIn, WExp.AllIn]
  refine ⟨sumF_allIn _ _ (fun u hu => ?_) (fun j hj => ?_), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨hp1, hp2, hp3⟩ := S.hpt u hu
    simp only [WExp.AllIn, WExp.eval]
    have he' := (S.eqρ hu).1
    refine ⟨?_, ?_, ?_⟩
    · show InRange _ _
      rw [he']; split_ifs
      · exact hRange 1 (by norm_num) h1le
      · exact hRange 0 le_rfl (by linarith)
    · show InRange _ _
      rw [hp1]; exact hRange _ hp2 (by linarith)
    · rw [hterm u hu]; split_ifs
      · exact hRange _ hp2 (by linarith)
      · exact hRange 0 le_rfl (by linarith)
  · simp only [WExp.eval]
    rw [hsum j hj]
    obtain ⟨b1, b2⟩ := hbnd j hj
    have : (j : ℤ) ≤ X := by
      have : (j : ℤ) ≤ (nl : ℤ) := by exact_mod_cast hj
      linarith
    have : (j : ℤ) * X ≤ X * X := mul_le_mul_of_nonneg_right this (by linarith [S.hX1])
    exact hRange _ b1 (by linarith)
  · exact hRange 1 (by norm_num) h1le
  · show InRange _ _; rw [hinR]; split_ifs
    · exact hRange 1 (by norm_num) h1le
    · exact hRange 0 le_rfl (by linarith)
  · simp only [WExp.eval]; rw [hinR]; split_ifs
    · exact hRange (1 - 1) (by norm_num) (by linarith)
    · exact hRange (1 - 0) (by norm_num) (by linarith)
  · show InRange _ _; rw [S.hρ]; exact hRange (ρ : ℤ) hρ0 hρle
  · simp only [WExp.eval]; rw [hlast]; split_ifs
    · exact hRange 0 le_rfl (by linarith)
    · exact hRange (ρ : ℤ) hρ0 hρle
  · convert hRange _ hv0 hv1 using 1
    rw [S.fixE hB, he]
    rfl

/-- The parities of the two indices with the mask. -/
theorem par :
    (G (ob + (2 * Nm + 3)) =
        ∑ b ∈ Finset.range K, (G (ob + (2 * Nm + 1)) / 2 ^ b % 2) * G b ∧
      (ent W Nm nl K ob pr pP (2 * Nm + 3)).AllIn W G) ∧
    (G (ob + (2 * Nm + 4)) =
        ∑ b ∈ Finset.range K, (G (ob + (2 * Nm + 2)) / 2 ^ b % 2) * G b ∧
      (ent W Nm nl K ob pr pP (2 * Nm + 4)).AllIn W G) := by
  obtain ⟨-, a0, a1, -⟩ := S.idx6
  obtain ⟨-, c0, c1, -⟩ := S.idx7
  have h6 := AddrP.par_spec (q := ob + (2 * Nm + 1)) S.hX1 S.hX S.hK S.hmask a0 a1
  have h7 := AddrP.par_spec (q := ob + (2 * Nm + 2)) S.hX1 S.hX S.hK S.hmask c0 c1
  have e3 := (ent_eq W Nm nl K ob pr pP).2.2.2.2.2.1
  have e4 := (ent_eq W Nm nl K ob pr pP).2.2.2.2.2.2
  rw [show ob + 2 * Nm + 1 = ob + (2 * Nm + 1) by ring] at e3
  rw [show ob + 2 * Nm + 2 = ob + (2 * Nm + 2) by ring] at e4
  have hB3 : 2 * Nm + 3 < 2 * Nm + 5 := by omega
  have hB4 : 2 * Nm + 4 < 2 * Nm + 5 := by omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [S.fixE hB3, e3]; exact h6.1
  · rw [e3]; exact h6.2
  · rw [S.fixE hB4, e4]; exact h7.1
  · rw [e4]; exact h7.2

/-- A masked parity is in `[0, K]`. -/
theorem msum_bd (q : ℕ) :
    0 ≤ ∑ b ∈ Finset.range K, (G q / 2 ^ b % 2) * G b ∧
      ∑ b ∈ Finset.range K, (G q / 2 ^ b % 2) * G b ≤ K := by
  obtain ⟨b1, b2⟩ := AddrP.sum_bound (f := fun b => (G q / 2 ^ b % 2) * G b) (B := 1) K
    fun b hb => by
      have := Int.emod_nonneg (G q / 2 ^ b) (show (2 : ℤ) ≠ 0 by norm_num)
      have := Int.emod_lt_of_pos (G q / 2 ^ b) (show (0 : ℤ) < 2 by norm_num)
      rcases S.hmask b hb with h | h <;> rw [h] <;> constructor <;> nlinarith
  exact ⟨b1, by simpa using b2⟩

/-- The two parities are in `[0, K]`. -/
theorem par_bd :
    (0 ≤ G (ob + (2 * Nm + 3)) ∧ G (ob + (2 * Nm + 3)) ≤ K) ∧
      (0 ≤ G (ob + (2 * Nm + 4)) ∧ G (ob + (2 * Nm + 4)) ≤ K) := by
  obtain ⟨⟨p6, -⟩, ⟨p7, -⟩⟩ := S.par
  rw [p6, p7]
  exact ⟨S.msum_bd _, S.msum_bd _⟩

/-- **Every entry of the block lies in range.** -/
theorem allIn : ∀ y ∈ blk W Nm nl K ob pr pP, y.AllIn W G ∧ y.Pre G := by
  intro y hy
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy
  refine ⟨?_, ?_⟩
  · have h0 : InRange W 0 := inRange_zero
    have hr := r.2
    rcases Nat.lt_or_ge (r : ℕ) Nm with h1 | h1
    · rw [(ent_eq W Nm nl K ob pr pP).1 r h1]
      split_ifs with h
      · have := (S.eqρ h).2
        rwa [(ent_eq W Nm nl K ob pr pP).1 r h1, ite_eq_left h] at this
      · exact h0
    rcases Nat.lt_or_ge (r : ℕ) (2 * Nm) with h2 | h2
    · obtain ⟨u, hu⟩ : ∃ u, (r : ℕ) = Nm + u := ⟨(r : ℕ) - Nm, by omega⟩
      rw [hu, (ent_eq W Nm nl K ob pr pP).2.1 u (by omega)]
      split_ifs with h
      · have := (S.eqpos h).2
        rwa [(ent_eq W Nm nl K ob pr pP).2.1 u (by omega), ite_eq_left h] at this
      · exact h0
    rcases (show (r : ℕ) = 2 * Nm ∨ (r : ℕ) = 2 * Nm + 1 ∨ (r : ℕ) = 2 * Nm + 2 ∨
        (r : ℕ) = 2 * Nm + 3 ∨ (r : ℕ) = 2 * Nm + 4 by omega) with h | h | h | h | h <;>
      rw [h]
    · exact S.inR.2
    · exact S.idx6.2.2.2
    · exact S.idx7.2.2.2
    · exact S.par.1.2
    · exact S.par.2.2
  · unfold ent; split_ifs <;> trivial

end H

end Vals

end PermG

end Refined

end LinearQuerySynthesis
