import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Code

set_option autoImplicit false

/-!
# The arithmetic of the constant program

* `Tst A W`: the level where the ladder stops (`A < 2^(2^T)` or `W ≤ 2^T`), and its bounds;
* `chunk x L u`: the `u`-th `L`-bit chunk of `x`, and the split identities;
* the bits of `c mod 2^M` and of a small `c` beyond its length (two's complement);
* the package's constant gates `natG W x` as a map over `range W`, and their tape.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC RandomSubcubic

/-! ## The stopping level of the ladder -/

theorem tst_ex (A W : ℕ) : ∃ t, A < 2 ^ (2 ^ t) ∨ W ≤ 2 ^ t := ⟨W, Or.inr Nat.lt_two_pow_self.le⟩

/-- **The stopping level**: the least `t` with `A < 2^(2^t)` or `W ≤ 2^t`. -/
def Tst (A W : ℕ) : ℕ := Nat.find (tst_ex A W)

theorem tst_spec (A W : ℕ) : A < 2 ^ (2 ^ Tst A W) ∨ W ≤ 2 ^ Tst A W := Nat.find_spec (tst_ex A W)

theorem tst_min {A W t : ℕ} (h : t < Tst A W) : 2 ^ (2 ^ t) ≤ A ∧ 2 ^ t < W := by
  have := Nat.find_min (tst_ex A W) h
  rw [not_or, not_lt, not_le] at this
  exact this

theorem tst_le_sizeW (A W : ℕ) : Tst A W ≤ W.size := by
  rcases Nat.eq_zero_or_pos (Tst A W) with h | h
  · omega
  · have := (tst_min (A := A) (W := W) (t := Tst A W - 1) (by omega)).2
    have := Nat.lt_size.2 this.le
    omega

theorem tst_le_sizeB (A W : ℕ) : Tst A W ≤ A.size.size := by
  rcases Nat.eq_zero_or_pos (Tst A W) with h | h
  · omega
  · have h1 := (tst_min (A := A) (W := W) (t := Tst A W - 1) (by omega)).1
    have h2 := Nat.lt_size.2 h1
    have := Nat.lt_size.2 h2.le
    omega

theorem size_le_self (n : ℕ) : n.size ≤ n  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Exec.size_le_self', *]

theorem tst_le_W (A W : ℕ) : Tst A W ≤ W := (tst_le_sizeW A W).trans (size_le_self W)

theorem pow_tst_le_B (A W : ℕ) : 2 ^ Tst A W ≤ 2 * A.size + 1 := by
  rcases Nat.eq_zero_or_pos (Tst A W) with h | h
  · rw [h]; omega
  · have h1 := (tst_min (A := A) (W := W) (t := Tst A W - 1) (by omega)).1
    have h2 := Nat.lt_size.2 h1
    have e : 2 ^ Tst A W = 2 * 2 ^ (Tst A W - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

theorem pow_tst_le_W (A W : ℕ) : 2 ^ Tst A W ≤ 2 * W + 1 := by
  rcases Nat.eq_zero_or_pos (Tst A W) with h | h
  · rw [h]; omega
  · have h1 := (tst_min (A := A) (W := W) (t := Tst A W - 1) (by omega)).2
    have e : 2 ^ Tst A W = 2 * 2 ^ (Tst A W - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-! ## Chunks -/

/-- The `u`-th chunk of `L` bits of `x`. -/
def chunk (x L u : ℕ) : ℕ := x / 2 ^ (u * L) % 2 ^ L

theorem chunk_lo (x L u : ℕ) : chunk x (2 * L) u % 2 ^ L = chunk x L (2 * u) := by
  unfold chunk
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : L ≤ 2 * L))]
  congr 2; ring

theorem chunk_hi (x L u : ℕ) : chunk x (2 * L) u / 2 ^ L = chunk x L (2 * u + 1) := by
  unfold chunk
  rw [show 2 ^ (2 * L) = 2 ^ L * 2 ^ L by rw [two_mul, pow_add], Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

theorem chunk_top (x L : ℕ) (h : x < 2 ^ L) : chunk x L 0 = x := by
  simp [chunk, Nat.mod_eq_of_lt h]

theorem chunk_lt (x L u : ℕ) : chunk x L u < 2 ^ L := Nat.mod_lt _ (by positivity)

theorem chunk_one (x u : ℕ) : chunk x 1 u = x / 2 ^ u % 2 := by simp [chunk]

/-! ## Bits of integers -/

theorem bit_emod (c : ℤ) {M j : ℕ} (hj : j < M) :
    (((c % 2 ^ M).toNat / 2 ^ j % 2 : ℕ) : ℤ) = c / 2 ^ j % 2  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.SLC.bit_emod, *]

theorem bit_high (c : ℤ) {L j : ℕ} (hc : c.natAbs < 2 ^ L) (hj : L ≤ j) :
    c / 2 ^ j % 2 = if c < 0 then 1 else 0 := by
  have h1 : c.natAbs < 2 ^ j := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hj)
  have h2 : (c.natAbs : ℤ) < 2 ^ j := by exact_mod_cast h1
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  split
  · next h =>
    have e : c / 2 ^ j = -1 := by
      have a1 : -1 ≤ c / 2 ^ j := (Int.le_ediv_iff_mul_le hp).2 (by omega)
      have a2 : c / 2 ^ j < 0 := (Int.ediv_lt_iff_lt_mul hp).2 (by omega)
      omega
    rw [e]; rfl
  · next h =>
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl

/-! ## The constant gates -/

/-- Gate `j` of the constant `x`. -/
def cg (x j : ℕ) : Gt := .const ((x / 2 ^ j % 2 : ℕ) : ZMod 2)

theorem natG_eq : ∀ (W x : ℕ), natG W x = (List.range W).map (cg x)
  | 0, _ => rfl
  | W + 1, x => by
    rw [natG, natG_eq W (x / 2), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [cg]
    · apply List.map_congr_left
      intro j _
      simp only [cg, Function.comp, Nat.div_div_eq_div_mul, pow_succ']

theorem reloc_cg (σ : ℕ → ℕ) (x j : ℕ) : (cg x j).reloc σ = cg x j := rfl

theorem tape_cg_succ (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) (x j : ℕ) :
    tapeOf e v kr B tab ((List.range (j + 1)).map (cg x)) =
      tapeOf e v kr B tab ((List.range j).map (cg x)) ++
        (if e then bitsN 3 (x / 2 ^ j % 2) ++ (bitsN v 0 ++ bitsN v 0) else []) := by
  cases e
  · rfl
  · simp only [tapeOf, ite_true, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.flatMap_append, reloc_cg]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Kill.gateBits, cg,
      ProductSerial.fields, ZMod.val_natCast, Nat.mod_mod]

theorem tape_nil (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) (x : ℕ) :
    tapeOf e v kr B tab ((List.range 0).map (cg x)) = [] := by
  cases e <;> rfl

end CstW12a

end IBC

end LinearQuerySynthesis
