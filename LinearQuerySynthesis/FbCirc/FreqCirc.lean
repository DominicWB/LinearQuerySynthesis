/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.DecModel
import LinearQuerySynthesis.FbCirc.TermBit

/-!
# The frequency decoder as a let-program block

`FqC.QPar.Dec pz o`: from the coordinates `z₀, z_1, …, z_L` of a grid point (words `pz, …, pz + L`,
values in `[0, M)`, `M = 2^{K_M}`), the block at position `o` decodes the frequency `w = -z` as
`decodeQ` (`Exec.decodeQ_runF`), in `L` rounds of fixed shape:

* the coordinates of `w` and the first activity flag `[1 ≤ m₀ ≤ L]`, `m₀ = w₀`;
* round `r`: the indicators `[m₀ = r + j]`; the power sums `p_k = w_{k-1} mod P`; Newton's identities
  `N_j = ∑_{i<j} (-1)^{i+j+1} e_i p_{j-i} + j P²`, `e_j = (j^{-1} (N_j mod P)) mod P`; for every label
  `a`, Horner's rule `H_j = (H_{j-1} (a+1) ± e_j) mod P`, the polynomial at degree `m₀ - r`, the root
  test, the not-yet-found flag and the first-root indicator `g_a`; the new flag and the new
  frequency `w - v_a` (`mod M`);
* the membership words `[∑_r g_{r,i} ≥ 1]` and the acceptance word
  `[m₀ ≤ L][∑ coordinates of the last frequency ≤ 0]`.
-/

namespace LinearQuerySynthesis

namespace FqC

open SLC SLC.WExp Exec FbC

/-- The parameters of the decoder block. -/
structure QPar where
  /-- The word size. -/
  W : ℕ
  /-- The labels. -/
  s : ℕ
  /-- The coordinates and rounds. -/
  L : ℕ
  /-- The prime. -/
  P : ℕ
  /-- `M = 2^{K_M}`. -/
  KM : ℕ
  /-- The numerators of the reductions modulo `P` are below `2^A`. -/
  A : ℕ

namespace QPar

variable (R : QPar)

abbrev M : ℕ := 2 ^ R.KM
abbrev tq : ℕ := R.A + Nat.clog 2 R.P
abbrev nS0 : ℕ := R.L + 2
abbrev nC : ℕ := R.L + 4
abbrev oCd : ℕ := 5 * R.L
abbrev oAc : ℕ := 5 * R.L + R.s * (R.L + 4)
abbrev oD : ℕ := 5 * R.L + R.s * (R.L + 4) + 1
abbrev oSt : ℕ := 6 * R.L + R.s * (R.L + 4) + 1
/-- The number of words of a round. -/
def nR : ℕ := 7 * R.L + R.s * (R.L + 4) + 3
theorem nR_eq : R.nR = 7 * R.L + R.s * (R.L + 4) + 3 := rfl
abbrev oFin : ℕ := R.L + 2 + R.L * R.nR
abbrev nQ : ℕ := R.L + 2 + R.L * R.nR + R.s + 1

/-- The base of round `r`. -/
abbrev rb (o r : ℕ) : ℕ := o + R.nS0 + r * R.nR

/-- The state words read by round `r`. -/
def sb (o : ℕ) : ℕ → ℕ
  | 0 => o
  | r + 1 => R.rb o r + R.oSt

/-- The inverse of `j` modulo `P`. -/
def invP (j : ℕ) : ℕ := ((j : ZMod R.P)⁻¹).val

/-- The point of the label `a`. -/
def xa (a : ℕ) : ℕ := (a + 1) % R.P

/-- The coordinate `l` of the frequency of the label `a`. -/
def ca (a l : ℕ) : ℕ := (a + 1) ^ (l + 1) % R.P

/-- The remainder modulo `P` (of a value in `[0, 2^A)`). -/
def modP (e : WExp) : WExp := sub e (mul (cst (R.P : ℤ)) (divE e R.P 0 R.tq))

/-- The remainder modulo `M`. -/
def modM (e : WExp) : WExp := sub e (mul (cst (R.M : ℤ)) (sar e R.KM))

/-- The first words: the coordinates of `w = -z` and the first activity flag. -/
def segE (pz o u : ℕ) : WExp :=
  if u = 0 then R.modM (sub (cst 0) (var pz))
  else if u ≤ R.L then R.modM (sub (cst 0) (var (pz + u)))
  else mul (geZ R.W (sub (var o) (cst 1))) (geZ R.W (sub (cst (R.L : ℤ)) (var o)))

/-- The word `e_i` of the round at `b` (`e_0 = 1`). -/
def eW (b i : ℕ) : WExp := if i = 0 then cst 1 else var (b + 2 * R.L + 3 * (i - 1) + 2)

/-- The word `p_k` of the round at `b`, `k ≥ 1`. -/
def pW (b k : ℕ) : WExp := var (b + R.L + (k - 1))

/-- `N_j = ∑_{i<j} (-1)^{i+j+1} e_i p_{j-i} + j P²`. -/
def newtE (b j : ℕ) : WExp :=
  add (sumE ((List.range j).map fun i =>
      mul (cst ((-1 : ℤ) ^ (i + j + 1))) (mul (R.eW b i) (R.pW b (j - i)))))
    (cst ((j * R.P * R.P : ℕ) : ℤ))

/-- The position of the Horner word `H_{a,j}` (`j ≥ 1`) of the round at `b`. -/
abbrev hP (b a j : ℕ) : ℕ := b + R.oCd + a * R.nC + (j - 1)

/-- The not-yet-found flag before the label `a` (`nf_0 = 1`). -/
def nfW (b a : ℕ) : WExp :=
  if a = 0 then cst 1 else var (b + R.oCd + (a - 1) * R.nC + R.L + 2)

/-- The signed coefficient `(-1)^j e_j` modulo `P`. -/
def sgnE (b j : ℕ) : WExp := if j % 2 = 0 then R.eW b j else sub (cst (R.P : ℤ)) (R.eW b j)

/-- The words of the label `a` in the round `r`. -/
def candE (o r a w : ℕ) : WExp :=
  if w < R.L then
    R.modP (add (mul (if w = 0 then cst 1 else var (R.hP (R.rb o r) a w)) (cst (R.xa a : ℤ)))
      (R.sgnE (R.rb o r) (w + 1)))
  else if w = R.L then
    sumE ((List.range R.L).map fun j => mul (var (R.rb o r + j)) (var (R.hP (R.rb o r) a (j + 1))))
  else if w = R.L + 1 then
    geZ R.W (sub (cst 0) (var (R.rb o r + R.oCd + a * R.nC + R.L)))
  else if w = R.L + 2 then
    mul (R.nfW (R.rb o r) a) (sub (cst 1) (var (R.rb o r + R.oCd + a * R.nC + R.L + 1)))
  else
    mul (var (R.sb o r + R.L + 1))
      (mul (R.nfW (R.rb o r) a) (var (R.rb o r + R.oCd + a * R.nC + R.L + 1)))

/-- The difference `w_l - ∑_a g_a c_{a,l}`. -/
def diffE (o r l : ℕ) : WExp :=
  sub (var (R.sb o r + 1 + l))
    (sumE ((List.range R.s).map fun a =>
      mul (var (R.rb o r + R.oCd + a * R.nC + R.L + 3)) (cst (R.ca a l : ℤ))))

/-- **The words of round `r`.** -/
def rndE (o r v : ℕ) : WExp :=
  if v < R.L then Prm.eqW R.W (var o) (cst ((r + v + 1 : ℕ) : ℤ))
  else if v < 2 * R.L then R.modP (var (R.sb o r + 1 + (v - R.L)))
  else if v < 5 * R.L then
    if (v - 2 * R.L) % 3 = 0 then R.newtE (R.rb o r) ((v - 2 * R.L) / 3 + 1)
    else if (v - 2 * R.L) % 3 = 1 then R.modP (var (R.rb o r + v - 1))
    else R.modP (mul (cst (R.invP ((v - 2 * R.L) / 3 + 1) : ℤ)) (var (R.rb o r + v - 1)))
  else if v < R.oAc then R.candE o r ((v - R.oCd) / R.nC) ((v - R.oCd) % R.nC)
  else if v = R.oAc then mul (var (R.sb o r + R.L + 1)) (sub (cst 1) (R.nfW (R.rb o r) R.s))
  else if v < R.oSt then R.diffE o r (v - R.oD)
  else if v = R.oSt then R.modM (sub (var (R.sb o r)) (var (R.rb o r + R.oAc)))
  else if v < R.oSt + R.L + 1 then R.modM (var (R.rb o r + R.oD + (v - R.oSt - 1)))
  else mul (var (R.rb o r + R.oAc)) (geZ R.W (sub (var o) (cst ((r + 2 : ℕ) : ℤ))))

/-- The final words: membership and acceptance. -/
def finE (o u : ℕ) : WExp :=
  if u < R.s then
    geZ R.W (sub (sumE ((List.range R.L).map fun r =>
      var (R.rb o r + R.oCd + u * R.nC + R.L + 3))) (cst 1))
  else
    mul (geZ R.W (sub (cst (R.L : ℤ)) (var o)))
      (geZ R.W (sub (cst 0) (sumE ((List.range (R.L + 1)).map fun c => var (R.sb o R.L + c)))))

/-- The words of the block. -/
def qE (pz o u : ℕ) : WExp :=
  if u < R.nS0 then R.segE pz o u
  else if u < R.oFin then R.rndE o ((u - R.nS0) / R.nR) ((u - R.nS0) % R.nR)
  else R.finE o (u - R.oFin)

/-- **The decoder block.** -/
def Dec (pz o : ℕ) : List WExp := List.ofFn fun u : Fin R.nQ => R.qE pz o u

theorem Dec_length (pz o : ℕ) : (R.Dec pz o).length = R.nQ := by simp [Dec]

/-! ### The layout -/

/-- `omega` after unfolding the layout of the decoder block. -/
macro "qomega" : tactic => `(tactic| (try simp only [QPar.M, QPar.tq, QPar.nS0, QPar.nC, QPar.oCd,
  QPar.oAc, QPar.oD, QPar.oSt, QPar.oFin, QPar.nQ, QPar.rb, QPar.hP] at *) <;> omega)

theorem rdiv {r v : ℕ} (hv : v < R.nR) : (r * R.nR + v) / R.nR = r ∧ (r * R.nR + v) % R.nR = v := by
  have hn : 0 < R.nR := by rw [nR_eq]; omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem cdiv {a w : ℕ} (hw : w < R.nC) : (a * R.nC + w) / R.nC = a ∧ (a * R.nC + w) % R.nC = w := by
  have hn : 0 < R.nC := by qomega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hw, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]

theorem ndiv {j q : ℕ} (hq : q < 3) : (3 * j + q) / 3 = j ∧ (3 * j + q) % 3 = q := by omega

/-- The rounds lie below the final words. -/
theorem round_le {r : ℕ} (hr : r < R.L) : (r + 1) * R.nR ≤ R.L * R.nR := Nat.mul_le_mul_right _ hr

theorem sb_lt (o : ℕ) : ∀ {r : ℕ}, r ≤ R.L → R.sb o r + R.L + 1 < o + R.nS0 + r * R.nR
  | 0, _ => by simp only [sb]; qomega
  | r + 1, _ => by
    simp only [sb, rb]
    have : (r + 1) * R.nR = r * R.nR + R.nR := by ring
    have := R.nR_eq
    qomega

theorem sb_ge (o : ℕ) : ∀ (r : ℕ), o ≤ R.sb o r
  | 0 => le_rfl
  | r + 1 => by simp only [sb, rb]; qomega


/-! ### Well-formedness -/

theorem modP_vars {e : WExp} {t : ℕ} (h : e.VarsLt t) : (R.modP e).VarsLt t :=
  ⟨h, trivial, varsLt_divE h _ _ _⟩

theorem modM_vars {e : WExp} {t : ℕ} (h : e.VarsLt t) : (R.modM e).VarsLt t := ⟨h, trivial, h⟩

theorem eqW_vars {x y : WExp} {t : ℕ} (hx : x.VarsLt t) (hy : y.VarsLt t) :
    (Prm.eqW R.W x y).VarsLt t := ⟨⟨trivial, hx, hy⟩, trivial, hy, hx⟩

theorem eW_vars {b i t : ℕ} (h : i = 0 ∨ b + 2 * R.L + 3 * (i - 1) + 2 < t) : (R.eW b i).VarsLt t := by
  unfold eW; split_ifs with hi
  · trivial
  · show _ < t; omega

theorem newtE_vars {b j : ℕ} (hj1 : 1 ≤ j) (hjL : j ≤ R.L) :
    (R.newtE b j).VarsLt (b + 2 * R.L + 3 * (j - 1)) := by
  refine ⟨varsLt_sumE _ fun e he => ?_, trivial⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have hi' := List.mem_range.1 hi
  refine ⟨trivial, R.eW_vars (by omega), ?_⟩
  show b + R.L + (j - i - 1) < _
  omega

theorem nfW_vars {b a t : ℕ} (h : a = 0 ∨ b + R.oCd + (a - 1) * R.nC + R.L + 2 < t) :
    (R.nfW b a).VarsLt t := by
  unfold nfW; split_ifs with ha
  · trivial
  · show _ < t; omega

theorem sgnE_vars {b j t : ℕ} (h : j = 0 ∨ b + 2 * R.L + 3 * (j - 1) + 2 < t) : (R.sgnE b j).VarsLt t := by
  unfold sgnE; split_ifs
  · exact R.eW_vars h
  · exact ⟨trivial, R.eW_vars h⟩

/-- `a nC + w < s nC` for `a < s`, `w < nC`. -/
theorem cand_lt {a w : ℕ} (ha : a < R.s) (hw : w < R.nC) : a * R.nC + w < R.s * R.nC := by
  have : (a + 1) * R.nC ≤ R.s * R.nC := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, one_mul] at this; omega

theorem candE_vars {o r a w : ℕ} (hr : r ≤ R.L) (ha : a < R.s) (hw : w < R.nC) :
    (R.candE o r a w).VarsLt (R.rb o r + R.oCd + a * R.nC + w) := by
  have hs := R.sb_lt o hr
  have hc := R.cand_lt ha hw
  have hpa : (a - 1) * R.nC + R.nC = a * R.nC ∨ a = 0 := by
    rcases Nat.eq_zero_or_pos a with h | h
    · right; exact h
    · left; rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  have hnf : ∀ w', R.L + 2 ≤ w' → a = 0 ∨
      R.rb o r + R.oCd + (a - 1) * R.nC + R.L + 2 < R.rb o r + R.oCd + a * R.nC + w' := by
    intro w' hw'
    rcases hpa with h | h
    · right; qomega
    · left; exact h
  unfold candE
  by_cases h1 : w < R.L
  · rw [ite_eq_left h1]
    refine R.modP_vars ⟨⟨?_, trivial⟩, R.sgnE_vars (Or.inr (by qomega))⟩
    by_cases h0 : w = 0
    · rw [ite_eq_left h0]; trivial
    · rw [ite_eq_right h0]; show R.hP (R.rb o r) a w < _; qomega
  · rw [ite_eq_right h1]
    by_cases h2 : w = R.L
    · rw [ite_eq_left h2]
      refine varsLt_sumE _ fun e he => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      have hj' := List.mem_range.1 hj
      exact ⟨show _ < _ by qomega, show R.hP (R.rb o r) a (j + 1) < _ by qomega⟩
    · rw [ite_eq_right h2]
      by_cases h3 : w = R.L + 1
      · rw [ite_eq_left h3]
        exact varsLt_geZ ⟨trivial, show _ < _ by qomega⟩
      · rw [ite_eq_right h3]
        by_cases h4 : w = R.L + 2
        · rw [ite_eq_left h4]
          exact ⟨R.nfW_vars (hnf w (by omega)), trivial, show _ < _ by qomega⟩
        · rw [ite_eq_right h4]
          exact ⟨show _ < _ by qomega, R.nfW_vars (hnf w (by qomega)), show _ < _ by qomega⟩

theorem diffE_vars {o r l : ℕ} (hr : r ≤ R.L) (hl : l < R.L) :
    (R.diffE o r l).VarsLt (R.rb o r + R.oD + l) := by
  have _ := hl  -- not needed by this proof; kept in the statement
  have hs := R.sb_lt o hr
  refine ⟨show _ < _ by qomega, varsLt_sumE _ fun e he => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  have ha' := List.mem_range.1 ha
  have hc := R.cand_lt ha' (show R.L + 3 < R.nC by qomega)
  exact ⟨show _ < _ by qomega, trivial⟩

theorem rndE_vars {o r v : ℕ} (hr : r < R.L) (hv : v < R.nR) :
    (R.rndE o r v).VarsLt (R.rb o r + v) := by
  have hs := R.sb_lt o hr.le
  have hnR := R.nR_eq
  unfold rndE
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact R.eqW_vars (show o < _ by qomega) trivial
  · exact R.modP_vars (show _ < _ by qomega)
  · have e := Nat.div_add_mod (v - 2 * R.L) 3
    have := R.newtE_vars (b := R.rb o r) (j := (v - 2 * R.L) / 3 + 1) (by omega) (by omega)
    exact VarsLt.mono (by rw [Nat.add_sub_cancel]; omega) this
  · exact R.modP_vars (show _ < _ by omega)
  · exact R.modP_vars ⟨trivial, show _ < _ by omega⟩
  · have e := Nat.div_add_mod (v - R.oCd) R.nC
    have hn : 0 < R.nC := by qomega
    have hw := Nat.mod_lt (v - R.oCd) hn
    have ha : (v - R.oCd) / R.nC < R.s := by
      rw [Nat.div_lt_iff_lt_mul hn]; qomega
    have := R.candE_vars (o := o) hr.le ha hw
    refine VarsLt.mono ?_ this
    rw [Nat.mul_comm] at e
    qomega
  · refine ⟨show _ < _ by qomega, trivial, R.nfW_vars ?_⟩
    rcases Nat.eq_zero_or_pos R.s with hs0 | hs0
    · left; exact hs0
    · right
      have : (R.s - 1) * R.nC + R.nC = R.s * R.nC := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs0]
      qomega
  · exact VarsLt.mono (by qomega) (R.diffE_vars (o := o) hr.le (show v - R.oD < R.L by qomega))
  · exact R.modM_vars ⟨show _ < _ by qomega, show _ < _ by qomega⟩
  · exact R.modM_vars (show _ < _ by qomega)
  · exact ⟨show _ < _ by qomega, varsLt_geZ ⟨show o < _ by qomega, trivial⟩⟩

theorem segE_vars {pz o u : ℕ} (hpz : pz + R.L < o) (hu : u < R.nS0) :
    (R.segE pz o u).VarsLt (o + u) := by
  unfold segE
  split_ifs with h1 h2
  · exact R.modM_vars ⟨trivial, show pz < _ by omega⟩
  · exact R.modM_vars ⟨trivial, show pz + u < _ by omega⟩
  · exact ⟨varsLt_geZ ⟨show o < _ by qomega, trivial⟩, varsLt_geZ ⟨trivial, show o < _ by qomega⟩⟩

theorem finE_vars {o u : ℕ} (hu : u < R.s + 1) : (R.finE o u).VarsLt (o + R.oFin + u) := by
  have hL : R.L * R.nR = R.L * R.nR := rfl
  unfold finE
  split_ifs with h1
  · refine varsLt_geZ ⟨varsLt_sumE _ fun e he => ?_, trivial⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
    have hr' := List.mem_range.1 hr
    have h2 := R.round_le hr'
    have hc := R.cand_lt h1 (show R.L + 3 < R.nC by qomega)
    have hnR := R.nR_eq
    rw [Nat.add_mul, one_mul] at h2
    show _ < _
    qomega
  · refine ⟨varsLt_geZ ⟨trivial, show o < _ by qomega⟩,
      varsLt_geZ ⟨trivial, varsLt_sumE _ fun e he => ?_⟩⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    have hc' := List.mem_range.1 hc
    have := R.sb_lt o (r := R.L) le_rfl
    show _ < _
    qomega

/-- **The decoder block reads only earlier words.** -/
theorem Dec_ok {pz o : ℕ} (hpz : pz + R.L < o) : LetsOK (R.Dec pz o) o := by
  refine letsOK_ofFn fun u => ?_
  have hu := u.2
  unfold qE
  split_ifs with h1 h2
  · exact R.segE_vars hpz h1
  · have hn : 0 < R.nR := by rw [nR_eq]; omega
    have e := Nat.div_add_mod ((u : ℕ) - R.nS0) R.nR
    have hv := Nat.mod_lt ((u : ℕ) - R.nS0) hn
    have hr : ((u : ℕ) - R.nS0) / R.nR < R.L := by
      rw [Nat.div_lt_iff_lt_mul hn]; qomega
    refine VarsLt.mono ?_ (R.rndE_vars (o := o) hr hv)
    rw [Nat.mul_comm] at e
    qomega
  · exact VarsLt.mono (by qomega) (R.finE_vars (o := o) (show (u : ℕ) - R.oFin < R.s + 1 by qomega))


end QPar

/-! ### The first root -/

/-- **The first label passing a test**: `find?` on `0, …, s-1`. -/
theorem find_finRange_some {s : ℕ} (t : Fin s → Bool) (a : Fin s) :
    (List.finRange s).find? t = some a ↔ t a = true ∧ ∀ a' : Fin s, (a' : ℕ) < a → t a' = false := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨h1, i, hi, hia, hj⟩
    refine ⟨h1, fun a' ha' => ?_⟩
    have hi' : i = (a : ℕ) := by rw [← hia, List.getElem_finRange]; rfl
    have := hj a' (by omega)
    rw [List.getElem_finRange] at this
    simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, a, by simp, by rw [List.getElem_finRange]; rfl, fun j hj => ?_⟩
    rw [List.getElem_finRange]
    have := h2 ⟨j, by have := a.2; omega⟩ hj
    simp only [Fin.cast_mk]
    simp [this]

theorem find_finRange_none {s : ℕ} (t : Fin s → Bool) :
    (List.finRange s).find? t = none ↔ ∀ a : Fin s, t a = false := by
  rw [List.find?_eq_none]
  constructor
  · intro h a; simpa using h a (List.mem_finRange a)
  · intro h a _; simp [h a]

/-- The not-yet-found products. -/
def nfP (tt : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | a + 1 => nfP tt a * (1 - tt a)

theorem nfP_eq (tt : ℕ → ℤ) (htt : ∀ a, tt a = 0 ∨ tt a = 1) :
    ∀ a, nfP tt a = if ∀ a' < a, tt a' = 0 then 1 else 0
  | 0 => by simp [nfP]
  | a + 1 => by
    rw [nfP, nfP_eq tt htt a]
    by_cases h : ∀ a' < a, tt a' = 0
    · rw [ite_eq_left h]
      rcases htt a with h' | h'
      · rw [ite_eq_left (fun a' ha' => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha' with h'' | h''
          · exact h a' h''
          · rw [h'']; exact h')]
        rw [h']; ring
      · rw [ite_eq_right (fun hh => by have := hh a (by omega); omega)]
        rw [h']; ring
    · rw [ite_eq_right h, ite_eq_right (fun hh => h fun a' ha' => hh a' (by omega))]; ring

/-- **The first-root indicators**: `nf_a t_a` marks the first passing label, and the last
not-yet-found product is `[no label passes]`. -/
theorem first_root {s : ℕ} (tt : ℕ → ℤ) (t : Fin s → Bool)
    (htt : ∀ a (ha : a < s), tt a = if t ⟨a, ha⟩ then 1 else 0) :
    (∀ a (ha : a < s), nfP tt a * tt a =
      if (List.finRange s).find? t = some ⟨a, ha⟩ then 1 else 0) ∧
    nfP tt s = if (List.finRange s).find? t = none then 1 else 0 := by
  set tt' : ℕ → ℤ := fun a => if a < s then tt a else 0 with htt'
  have h01 : ∀ a, tt' a = 0 ∨ tt' a = 1 := fun a => by
    simp only [htt']
    split_ifs with h
    · rw [htt a h]; split_ifs <;> simp
    · left; rfl
  have hn : ∀ a ≤ s, nfP tt a = nfP tt' a := by
    intro a
    induction a with
    | zero => intro; rfl
    | succ a ih =>
      intro ha
      rw [nfP, nfP, ih (by omega)]
      simp only [htt', ite_eq_left (show a < s by omega)]
  constructor
  · intro a ha
    rw [hn a ha.le, nfP_eq tt' h01]
    have hta : tt a = tt' a := by simp only [htt', ite_eq_left ha]
    by_cases hf : (List.finRange s).find? t = some ⟨a, ha⟩
    · rw [ite_eq_left hf]
      obtain ⟨h1, h2⟩ := (find_finRange_some t _).1 hf
      rw [ite_eq_left (fun a' ha' => by
        simp only [htt', ite_eq_left (show a' < s by omega)]
        rw [htt a' (by omega), h2 ⟨a', by omega⟩ ha']; rfl)]
      rw [hta]; simp only [htt', ite_eq_left ha]; rw [htt a ha, h1]; simp
    · rw [ite_eq_right hf]
      by_cases hall : ∀ a' < a, tt' a' = 0
      · rw [ite_eq_left hall, one_mul, hta]
        simp only [htt', ite_eq_left ha]
        rw [htt a ha]
        split_ifs with h1
        · exfalso
          apply hf
          refine (find_finRange_some t _).2 ⟨h1, fun a' ha' => ?_⟩
          have := hall a' ha'
          simp only [htt', ite_eq_left (show (a' : ℕ) < s by omega)] at this
          rw [htt a' (by omega)] at this
          revert this; cases t a' <;> simp
        · rfl
      · rw [ite_eq_right hall, zero_mul]
  · rw [hn s le_rfl, nfP_eq tt' h01]
    by_cases hf : (List.finRange s).find? t = none
    · rw [ite_eq_left hf]
      have h2 := (find_finRange_none t).1 hf
      rw [ite_eq_left (fun a' ha' => by
        simp only [htt', ite_eq_left ha']
        rw [htt a' ha', h2 ⟨a', ha'⟩]; rfl)]
    · rw [ite_eq_right hf]
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hf
      obtain ⟨h1, -⟩ := (find_finRange_some t _).1 ha
      rw [ite_eq_right (fun hh => by
        have := hh a a.2
        simp only [htt', ite_eq_left a.2] at this
        rw [htt a a.2] at this
        simp [h1] at this)]

namespace QPar

variable (R : QPar)

/-! ### The values -/

/-- **The inputs of the decoder block**: a fixed point, the coordinates of the grid point in
`[0, M)`, and the sizes of the numbers. -/
structure QIn (pz o : ℕ) (G : ℕ → ℤ) : Prop where
  fix : IsFix (R.Dec pz o) G o
  hz : ∀ c ≤ R.L, 0 ≤ G (pz + c) ∧ G (pz + c) < R.M
  hP : 2 ≤ R.P
  hPM : R.P ≤ R.M
  hA1 : (R.L + 2) * R.M ≤ 2 ^ R.A
  hA2 : (2 * R.L + 2) * R.P * R.P ≤ 2 ^ R.A
  hW : 2 * R.A + Nat.clog 2 R.P + 4 < R.W - 1

namespace QIn

variable {R} {pz o : ℕ} {G : ℕ → ℤ} (S : R.QIn pz o G)
include S

theorem atQ {u : ℕ} (hu : u < R.nQ) : G (o + u) = (R.qE pz o u).eval G := by
  have := S.fix.ofFn ⟨u, hu⟩
  simpa using this

theorem atS {u : ℕ} (hu : u < R.nS0) : G (o + u) = (R.segE pz o u).eval G := by
  rw [S.atQ (by qomega), qE, ite_eq_left hu]

theorem atR {r v : ℕ} (hr : r < R.L) (hv : v < R.nR) :
    G (R.rb o r + v) = (R.rndE o r v).eval G := by
  have h := R.round_le hr
  have hnR := R.nR_eq
  rw [Nat.add_mul, one_mul] at h
  have e : R.rb o r + v = o + (R.nS0 + (r * R.nR + v)) := by qomega
  rw [e, S.atQ (by qomega), qE, ite_eq_right (by qomega), ite_eq_left (by qomega),
    show R.nS0 + (r * R.nR + v) - R.nS0 = r * R.nR + v by omega, (R.rdiv hv).1, (R.rdiv hv).2]

theorem atF {u : ℕ} (hu : u < R.s + 1) : G (o + R.oFin + u) = (R.finE o u).eval G := by
  rw [show o + R.oFin + u = o + (R.oFin + u) by omega, S.atQ (by qomega), qE, ite_eq_right (by qomega),
    ite_eq_right (by qomega), show R.oFin + u - R.oFin = u by omega]

theorem P_pos : 0 < R.P := by have := S.hP; omega

theorem pow_A_lt : (2 : ℤ) ^ (R.A + 2) ≤ 2 ^ (R.W - 1) := by
  have := S.hW
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem inR {x : ℤ} (h : x.natAbs ≤ 2 ^ (R.A + 1)) : InRange R.W x := by
  have h1 := S.pow_A_lt
  have h2 : ((2 ^ (R.A + 1) : ℕ) : ℤ) * 2 = 2 ^ (R.A + 2) := by push_cast; ring
  have h3 : |x| ≤ ((2 ^ (R.A + 1) : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have h4 : (0 : ℤ) < ((2 ^ (R.A + 1) : ℕ) : ℤ) := by positivity
  constructor <;> [have := neg_abs_le x; have := le_abs_self x] <;> linarith

theorem modP_val (e : WExp) (h0 : 0 ≤ e.eval G) (h1 : e.eval G < 2 ^ R.A) :
    (R.modP e).eval G = e.eval G % R.P := by
  have hP := S.P_pos
  have ht : R.P * 2 ^ R.A ≤ 2 ^ R.tq := by
    rw [tq, pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) _)
  simp only [modP, eval]
  rw [eval_divE G e hP (by simpa using h0) (by simpa using h1) ht, Int.emod_def]

omit S in
theorem modM_val (e : WExp) : (R.modM e).eval G = e.eval G % R.M := by
  simp only [modM, eval]
  rw [Int.emod_def]; push_cast; ring

end QIn

end QPar

end FqC

end LinearQuerySynthesis
