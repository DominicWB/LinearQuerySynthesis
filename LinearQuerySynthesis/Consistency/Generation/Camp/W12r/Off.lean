import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.FirstLt

set_option autoImplicit false

/-!
# The chain layout offsets of the first stage at index width `vA2` (Theorem A.2)

The numeric part of `LvT.ChFit`: along the chain of levels `J - 1, …, 0` from the chain offset `oA`, the six
offsets that the counted level compares with `2^Z` (`LvT.ChFit`, `LvT.LvFit`, `LvT.StFit` of the package):

* `c + sh i`, `c + inC (i + 1) + len i` (the chain);
* `c' + nZ`, `c' + oB` at `c' = c + sh i` (the level);
* `c'' + nW`, `c'' + oA + oG` at `c'' = c' + oB` (the stage).

`ChOffR` is that conjunction, recursively along the chain, exactly as in `LvT.ChFit` with the environment
bounds dropped.

* `chOffR_of_sum` (generic): the offsets at `c` hold below `2^Z` as soon as `c` plus the sum of all eight layout
 numbers of the levels below `i` is below `2^Z`;
* `lvLen_le` (entry 57, `lvLen`): `≤ 2^(194 vA2)`, from the package's static bound of `lvRE` at `T = vA2` with
 atom bounds `caQF` (checked by `decide`, as `lvRE_st_ok` for entries `0 … 45`);
* `offSum_cut_le`: the eight layout numbers of a level (`lvRE` entries 44, 45, 57, 13, 42, 12, 41, 31) sum to at
 most `8 · 2^(196 vA2)`;
* **`chOff_A2`**: the chain offsets of the first stage (`chCut n p`, from `oA = OW.width + 5`) are below
 `2^(208 vA2)`, for every `n, p`;
* `chOff_A2_le`: the same at every width `Z ≥ 208 vA2`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12r

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 Gen.PrmC W12f

/-- **The chain layout offsets** below `2^Z`: the numeric part of `LvT.ChFit` (same recursion, same offsets). -/
def ChOffR (C : LvT.ChEnvs) (Z : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | i + 1, c => c + C.sh i < 2 ^ Z ∧ c + C.inC (i + 1) + C.len i < 2 ^ Z ∧
      c + C.sh i + (C.lv i).nZ < 2 ^ Z ∧ c + C.sh i + (C.lv i).oB < 2 ^ Z ∧
      c + C.sh i + (C.lv i).oB + (C.lv i).st.nW < 2 ^ Z ∧
      c + C.sh i + (C.lv i).oB + (C.lv i).st.oA + (C.lv i).st.oG < 2 ^ Z ∧
      ChOffR C Z i (c + C.inC (i + 1) + C.len i)

/-- The eight layout numbers of level `l`. -/
def offSum (C : LvT.ChEnvs) (l : ℕ) : ℕ :=
  C.sh l + C.inC (l + 1) + C.len l + (C.lv l).nZ + (C.lv l).oB + (C.lv l).st.nW + (C.lv l).st.oA +
    (C.lv l).st.oG

/-- **The offsets from the sum of the layout numbers** (generic chain). -/
theorem chOffR_of_sum (C : LvT.ChEnvs) (Z : ℕ) :
    ∀ i c, c + ∑ l ∈ Finset.range i, offSum C l < 2 ^ Z → ChOffR C Z i c
  | 0, _, _ => trivial
  | i + 1, c, h => by
    rw [Finset.sum_range_succ] at h
    unfold offSum at h
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, chOffR_of_sum C Z i _ ?_⟩
    unfold offSum
    omega

/-- A larger width keeps the offsets. -/
theorem ChOffR.mono {C : LvT.ChEnvs} {Z Z' : ℕ} (hZ : Z ≤ Z') : ∀ i c, ChOffR C Z i c → ChOffR C Z' i c
  | 0, _, _ => trivial
  | i + 1, c, h => by
    have hp : 2 ^ Z ≤ 2 ^ Z' := Nat.pow_le_pow_right (by norm_num) hZ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ChOffR.mono hZ i _ h7⟩

/-! ### Entry 57 (`lvLen`) at `T = vA2` -/

/-- The static bound of entry `57` (`lvLen`): exponential, degree `≤ 1`, coefficient `≤ 194`. -/
theorem lvRE57_st_ok : ((lvRE.getD 57 (.lit 0)).st caQF).2.2.2 ≤ 1 ∧
    ((lvRE.getD 57 (.lit 0)).st caQF).2.2.1 ≤ 194 := by
  decide

/-- **Entry `57` of level `i` (the length `lvLen` of its program) is below `2^(194 vA2)`.** -/
theorem lvLen_le (n p : ℕ) {i : ℕ} (hi : i < Prm.J n) :
    (lvRE.map (AE.eval (aMr n p i))).getD 57 0 ≤ 2 ^ (194 * vA2 n p) := by
  have hv := v_pos n p
  have hm := AE.sound hv (atomsQF n p hi) (lvRE.getD 57 (.lit 0))
  obtain ⟨hd, hc⟩ := lvRE57_st_ok
  have h2 := hm.2 (by unfold AE.dInf; omega)
  have h3 : ((lvRE.getD 57 (.lit 0)).st caQF).2.2.1 * vA2 n p ^ ((lvRE.getD 57 (.lit 0)).st caQF).2.2.2 ≤
      194 * vA2 n p := by
    refine Nat.mul_le_mul hc ?_
    calc vA2 n p ^ ((lvRE.getD 57 (.lit 0)).st caQF).2.2.2 ≤ vA2 n p ^ 1 := Nat.pow_le_pow_right hv hd
      _ = vA2 n p := pow_one _
  rw [getD_map_lit]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) h3)

/-- `lvLen n p i` is entry `57` (`lvRE_val`). -/
theorem lvLen_eq (n p i : ℕ) : (lvRE.map (AE.eval (aMr n p i))).getD 57 0 = lvLen n p i := by
  rw [lvRE_val]; rfl

/-! ### The layout numbers of a level of the cut chain -/

/-- **The eight layout numbers of level `l < J` sum to at most `8 · 2^(196 vA2)`.** -/
theorem offSum_cut_le (n p : ℕ) {l : ℕ} (hl : l < Prm.J n) :
    offSum (chCut n p) l ≤ 8 * 2 ^ (196 * vA2 n p) := by
  have g : ∀ j, j < 46 ∨ j = 57 →
      ((lvDs n p).getD l ([], (0, 0), [])).1.getD j 0 ≤ 2 ^ (196 * vA2 n p) := by
    intro j hj
    rw [lvDs_get n p hl]
    rcases hj with hj | rfl
    · exact lvg_le n p hl hj
    · exact (lvLen_le n p hl).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e : offSum (chCut n p) l =
      ((lvDs n p).getD l ([], (0, 0), [])).1.getD 44 0 + ((lvDs n p).getD l ([], (0, 0), [])).1.getD 45 0 +
        ((lvDs n p).getD l ([], (0, 0), [])).1.getD 57 0 + ((lvDs n p).getD l ([], (0, 0), [])).1.getD 13 0 +
        ((lvDs n p).getD l ([], (0, 0), [])).1.getD 42 0 + ((lvDs n p).getD l ([], (0, 0), [])).1.getD 12 0 +
        ((lvDs n p).getD l ([], (0, 0), [])).1.getD 41 0 + ((lvDs n p).getD l ([], (0, 0), [])).1.getD 31 0 := by
    simp only [offSum, chCut, chEnvsOf, lvEnvsOf, Nat.add_sub_cancel]
  rw [e]
  have a1 := g 44 (by omega); have a2 := g 45 (by omega); have a3 := g 57 (by omega)
  have a4 := g 13 (by omega); have a5 := g 42 (by omega); have a6 := g 12 (by omega)
  have a7 := g 41 (by omega); have a8 := g 31 (by omega)
  omega

/-! ### The offsets of the first stage at index width `vA2` -/

/-- **The chain offsets of the first stage of Theorem A.2 are below `2^(208 vA2)`**: from the chain offset
`oA = OW.width + 5 ≤ 2^(71 vA2) + 5` and `J ≤ 180 n` levels of layout numbers `≤ 8 · 2^(196 vA2)` each. -/
theorem chOff_A2 (n p : ℕ) :
    ChOffR (chCut n p) (208 * vA2 n p) (Prm.J n) (WireP.oA n p (RS.rCh n p)) := by
  apply chOffR_of_sum
  set v := vA2 n p with hvdef
  set X := 2 ^ (196 * v) with hX
  have hv : 1 ≤ v := v_pos n p
  have hs : ∑ l ∈ Finset.range (Prm.J n), offSum (chCut n p) l ≤ Prm.J n * (8 * X) := by
    have h := Finset.sum_le_card_nsmul (Finset.range (Prm.J n)) (offSum (chCut n p)) (8 * X)
      (fun l hl => offSum_cut_le n p (Finset.mem_range.1 hl))
    rwa [Finset.card_range, smul_eq_mul] at h
  have hw : OW.width n p (RS.rCh n p) ≤ 2 ^ (71 * v) := width_v n p
  have h71 : 2 ^ (71 * v) ≤ X := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJ : Prm.J n ≤ 180 * n := Prm.J_le n
  have hnv : n ≤ v := n_le_v n p
  have h2v : v < 2 ^ v := Nat.lt_two_pow_self
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have hJX : Prm.J n * (8 * X) ≤ 1440 * (2 ^ v * X) := by
    calc Prm.J n * (8 * X) ≤ (180 * 2 ^ v) * (8 * X) := Nat.mul_le_mul_right _ (by omega)
      _ = 1440 * (2 ^ v * X) := by ring
  have hXY : X ≤ 2 ^ v * X := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  have hpow : 2048 * (2 ^ v * X) ≤ 2 ^ (208 * v) := by
    calc 2048 * (2 ^ v * X) = 2 ^ (11 + v + 196 * v) := by rw [hX, pow_add, pow_add]; norm_num; ring
      _ ≤ 2 ^ (208 * v) := Nat.pow_le_pow_right (by norm_num) (by omega)
  show OW.width n p (RS.rCh n p) + 5 + _ < _
  omega

/-- **The chain offsets at every width `Z ≥ 208 vA2`.** -/
theorem chOff_A2_le (n p Z : ℕ) (hZ : 208 * vA2 n p ≤ Z) :
    ChOffR (chCut n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) :=
  ChOffR.mono hZ _ _ (chOff_A2 n p)

/-- **The premise of `GenOfV2W` for Theorem A.2** (index width `Zw = vA2`), with `c = 208`. -/
theorem chOff_A2_premise :
    ∃ c : ℕ, ∀ n p, ChOffR (chCut n p) (c * vA2 n p) (Prm.J n) (WireP.oA n p (RS.rCh n p)) :=
  ⟨208, chOff_A2⟩

end W12r

end IBC

end LinearQuerySynthesis

