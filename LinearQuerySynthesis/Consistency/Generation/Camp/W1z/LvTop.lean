import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Reloc
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.GenStmts

set_option autoImplicit false

/-!
**`LvQSpec g T`**: one program `Q` (depending on `g`, `T` only), from level `i` in register `0` and `n`, `p` in
registers `9`, `10`, writes level `i`'s seven environments into the blocks from `g` (zero or holding level
`i + 1` before), its eight offsets into registers `1, …, 8`, keeps the arrays outside the blocks and the tape,
within `K · BdG n p`: a time free of register and array indices.

**`genLv_of_Q`**: `(∀ T ≥ 1, ∀ g ≥ 4, LvQSpec g T) → GenLv`. The loader at base `b` copies `n`, `p` into registers
`b + 9`, `b + 10` and runs `Q` shifted by `b` (`Reloc.lean`, `triple_sh`): time `(3 · size b + 1) K · BdG`
plus the two copies, within `K' · BdG · cB Zi` since `size b ≤ Zi`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- The blocks from `g` are zero or hold level `i + 1`. -/
def BlkPre (g T n p i : ℕ) (s : St) : Prop :=
  (∀ A, g ≤ A → A < g + 7 * (2 + 2 * T) → ∀ j, s.arr A j = 0) ∨
    (i + 1 < Prm.J n ∧ ∀ κ < 7, EnvAt s (g + κ * (2 + 2 * T)) T (W1k.lvEnv n p (i + 1) κ))

/-- **The level loader at register base `0`.** -/
def LvQSpec (g T : ℕ) : Prop :=
  ∃ (Q : Prog) (K : ℕ), ∀ (n p i : ℕ), i < Prm.J n →
    Triple (fun s => s.reg 0 = i ∧ s.reg 9 = n ∧ s.reg 10 = p ∧ BlkPre g T n p i s) Q
      (fun s s' => (∀ κ < 7, EnvAt s' (g + κ * (2 + 2 * T)) T (W1k.lvEnv n p i κ)) ∧
        (∀ j < 8, s'.reg (1 + j) = (W1k.lvNum n p i j : ℤ)) ∧
        (∀ A, (A < g ∨ g + 7 * (2 + 2 * T) ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out)
      (K * W1jB.BdG n p)

theorem le_BdG (n p : ℕ) : n + p + 1 ≤ W1jB.BdG n p := by
  unfold W1jB.BdG
  have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : n + p + 1 ≤ (n + p + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : 1 ≤ vA2 n p ^ 2 := Nat.one_le_pow _ _ (by unfold vA2; omega)
  have : 1 * (n + p + 1) * 1 ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  omega

theorem cost_fin {X bs K B C Zi n p : ℕ} (hq : X ≤ (3 * bs + 1) * (K * B)) (hbs : bs ≤ Zi)
    (hB : n + p + 1 ≤ B) (hC : 3 * Zi + 4 ≤ C) :
    (n + 1) + (Zi + n + 1) + ((p + 2) + (Zi + p + 1)) + X ≤ (3 * K + 8) * B * C := by
  have hq' : (3 * bs + 1) * (K * B) ≤ (3 * Zi + 1) * (K * B) := Nat.mul_le_mul_right _ (by omega)
  have hm1 : (3 * Zi + 1) * (K * B) ≤ K * B * C := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hBC : B + C ≤ 2 * (B * C) := by nlinarith
  have e : (3 * K + 8) * B * C = 3 * (K * B * C) + 8 * (B * C) := by ring
  rw [e]
  omega

/-- **The level loader from the program at base `0`.** -/
theorem genLv_of_Q (hQ : ∀ T, 1 ≤ T → ∀ g, 4 ≤ g → LvQSpec g T) : W1jB.GenLv := by
  intro T hT g hg
  obtain ⟨Q, K, hQ⟩ := hQ T hT g hg
  refine ⟨fun b _ => .seq (.ins (.mov (.reg (b + 9)) (.reg 0)))
    (.seq (.ins (.mov (.reg (b + 10)) (.reg 1))) (Prog.sh b Q)), 3 * K + 8, ?_⟩
  intro b a Zi hb ha _ _ hZ n p i hi s ⟨h0, h1, hbi, hblk⟩
  -- the two copies
  set s1 := s.setReg (b + 9) (s.reg 0) with hs1
  set s2 := s1.setReg (b + 10) (s1.reg 1) with hs2
  have r1 : s1.reg 1 = p := by rw [hs1]; simp [St.setReg, h1]
  have e2 : s2.reg (b + 9) = n := by
    rw [hs2]; simp [St.setReg, hs1, h0]
  have e3 : s2.reg (b + 10) = p := by rw [hs2]; simp [St.setReg, r1]
  have e1 : s2.reg b = i := by
    rw [hs2]; simp [St.setReg, hs1, hbi]
  have e4 : ∀ j < b, s2.reg j = s.reg j := by
    intro j hj
    rw [hs2]; simp only [St.setReg]
    rw [Function.update_of_ne (by omega), hs1]; simp only [St.setReg]
    rw [Function.update_of_ne (by omega)]
  have ea : s2.arr = s.arr := rfl
  have eo : s2.out = s.out := rfl
  -- the shifted program
  have hpre : (St.view b s2).reg 0 = i ∧ (St.view b s2).reg 9 = n ∧ (St.view b s2).reg 10 = p ∧
      BlkPre g T n p i (St.view b s2) := by
    refine ⟨by simpa using e1, by rw [view_reg, show 9 + b = b + 9 by omega]; exact e2,
      by rw [view_reg, show 10 + b = b + 10 by omega]; exact e3, ?_⟩
    rcases hblk with hz | ⟨hJ, hE⟩
    · exact Or.inl fun A h1 h2 j => by rw [view_arr, ea]; exact hz A h1 h2 j
    · refine Or.inr ⟨hJ, fun κ hκ => ?_⟩
      have := hE κ hκ
      exact ⟨fun j => by rw [view_arr, ea]; exact this.1 j, fun j => by rw [view_arr, ea]; exact this.2.1 j,
        fun t ht j => by rw [view_arr, ea]; exact this.2.2.1 t ht j, this.2.2.2⟩
  obtain ⟨⟨⟨q1, q2, q3, q4⟩, q5⟩, q6⟩ := triple_sh (hQ n p i hi) b s2 hpre
  have hrun : ((Prog.seq (.ins (.mov (.reg (b + 9)) (.reg 0)))
      (.seq (.ins (.mov (.reg (b + 10)) (.reg 1))) (Prog.sh b Q))).run s).val = ((Prog.sh b Q).run s2).val := rfl
  set s3 := ((Prog.sh b Q).run s2).val with hs3
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro κ hκ
    rw [hrun]
    have := q1 κ hκ
    exact ⟨fun j => this.1 j, fun j => this.2.1 j, fun t ht j => this.2.2.1 t ht j, this.2.2.2⟩
  · intro j hj
    rw [hrun]
    have := q2 j hj
    rw [view_reg, show 1 + j + b = b + 1 + j by omega] at this
    exact this
  · intro j hj
    rw [hrun, q5 j hj, e4 j hj]
  · intro A _ hA
    rw [hrun]
    have := q3 A hA
    rw [view_arr, view_arr] at this
    rw [this, ea]
  · rw [hrun]; have := q4; rw [view_out, view_out] at this; rw [this, eo]
  · -- the time
    have hc : ((Prog.seq (.ins (.mov (.reg (b + 9)) (.reg 0)))
        (.seq (.ins (.mov (.reg (b + 10)) (.reg 1))) (Prog.sh b Q))).run s).cost =
        (acc 0 (s.reg 0) + acc (b + 9) (s.reg 0)) + ((acc 1 (s1.reg 1) + acc (b + 10) (s1.reg 1)) +
          ((Prog.sh b Q).run s2).cost) := rfl
    rw [hc, h0, r1]
    have hbZ : b < 2 ^ Zi := by omega
    have hb9 : b + 10 < 2 ^ Zi := by omega
    have hsb : b.size ≤ Zi := Nat.size_le.2 hbZ
    have a1 : acc 0 (n : ℤ) ≤ n + 1 := by
      unfold acc; simp only [Int.natAbs_natCast]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := n)); simp; omega
    have a2 : acc (b + 9) (n : ℤ) ≤ Zi + n + 1 := by
      unfold acc; simp only [Int.natAbs_natCast]
      have := Nat.size_le.2 (show b + 9 < 2 ^ Zi by omega)
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := n)); omega
    have a3 : acc 1 (p : ℤ) ≤ p + 2 := by
      unfold acc; simp only [Int.natAbs_natCast]
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := p)); have : (1 : ℕ).size = 1 := by decide
      omega
    have a4 : acc (b + 10) (p : ℤ) ≤ Zi + p + 1 := by
      unfold acc; simp only [Int.natAbs_natCast]
      have := Nat.size_le.2 hb9
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := p)); omega
    have hcB : 3 * Zi + 4 ≤ cB Zi := by unfold cB; nlinarith
    have hfin := cost_fin q6 hsb (le_BdG n p) hcB
    omega

end W1z

end IBC

end LinearQuerySynthesis

