import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Kit

set_option autoImplicit false

/-!
One lemma per block of `numsP` (`blkCL` … `blkHL`): the values it leaves, the registers it keeps, the arrays,
the tape and the time `|block| (3 (Zr + D + 1) + cB D)`, for natural inputs below `2^D` (one bound per block).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB

/-- Close a side goal of a block without unfolding definitions. -/
macro "blkf" : tactic => `(tactic| first | exact True.intro | omega | (norm_cast; omega))

/-- Close a cast identity. -/
macro "fcN" : tactic => `(tactic| first | (push_cast; ring) | push_cast | norm_cast)

/-! ### Blocks with their destinations -/

/-- The destination registers of a block. -/
def dests : List Ins → List ℕ
  | [] => []
  | .op _ (.reg d) _ _ :: is => d :: dests is
  | .mov (.reg d) _ :: is => d :: dests is
  | _ :: is => dests is

theorem regsAfter_frame : ∀ (is : List Ins) (f : ℕ → ℤ) (r : ℕ), r ∉ dests is → regsAfter is f r = f r
  | [], _, _, _ => rfl
  | .op _ (.reg d) _ _ :: is, f, r, h => by
    simp only [dests, List.mem_cons, not_or] at h
    simp only [regsAfter, insR]
    rw [regsAfter_frame is _ r h.2, Function.update_of_ne h.1]
  | .op _ (.idx _ _) _ _ :: is, f, r, h => regsAfter_frame is f r h
  | .mov (.reg d) _ :: is, f, r, h => by
    simp only [dests, List.mem_cons, not_or] at h
    simp only [regsAfter, insR]
    rw [regsAfter_frame is _ r h.2, Function.update_of_ne h.1]
  | .mov (.idx _ _) _ :: is, f, r, h => regsAfter_frame is f r h
  | .emit _ _ :: is, f, r, h => regsAfter_frame is f r h

theorem blk_run {Zr D : ℕ} {is : List Ins} {s : St} (h : BlkOK Zr D is s.reg) :
    ((Prog.block is).run s).val.reg = regsAfter is s.reg ∧
    (∀ r, r ∉ dests is → ((Prog.block is).run s).val.reg r = s.reg r) ∧
    ((Prog.block is).run s).val.arr = s.arr ∧ ((Prog.block is).run s).val.out = s.out ∧
    ((Prog.block is).run s).cost ≤ is.length * (3 * (Zr + D + 1) + cB D) := by
  obtain ⟨e, c⟩ := block_spec is s h
  rw [e]
  exact ⟨rfl, fun r hr => regsAfter_frame is s.reg r hr, rfl, rfl, c⟩

/-- The arrays, the tape and the time of a block. -/
def BlkEnd (Zr D : ℕ) (P : Prog) (k : ℕ) (s : St) : Prop :=
  (P.run s).val.arr = s.arr ∧ (P.run s).val.out = s.out ∧ (P.run s).cost ≤ k * (3 * (Zr + D + 1) + cB D)

/-! ### Block C: `N²`, the round count `W`, the input `J + 1` -/

def blkCL (b : ℕ) : List Ins :=
  [opR .mul (b + 6) (.reg (b + 5)) (.reg (b + 5)),
   opR .add (b + 7) (.reg 0) (.reg 1), opR .add (b + 7) (.reg (b + 7)) (.imm 1),
   opR .mul (b + 7) (.reg (b + 7)) (.imm 4), opR .add (b + 7) (.reg (b + 7)) (.imm 64),
   opR .add (b + 23) (.reg (b + 1)) (.imm 1)]

theorem blkC_run (b Zr D n p J P : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hP1 : 1 ≤ P) (hPP : P * P < 2 ^ D)
    (hW : (n + p + 1) * 4 + 64 < 2 ^ D) (hJ1 : J + 1 < 2 ^ D) (s : St) (h0 : s.reg 0 = n) (h1 : s.reg 1 = p)
    (hJ : s.reg (b + 1) = J) (h5 : s.reg (b + 5) = P) :
    ((Prog.block (blkCL b)).run s).val.reg (b + 6) = ((P * P : ℕ) : ℤ) ∧
    ((Prog.block (blkCL b)).run s).val.reg (b + 7) = (((n + p + 1) * 4 + 64 : ℕ) : ℤ) ∧
    ((Prog.block (blkCL b)).run s).val.reg (b + 23) = ((J + 1 : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 23 → ((Prog.block (blkCL b)).run s).val.reg r = s.reg r) ∧
    BlkEnd Zr D (Prog.block (blkCL b)) 6 s := by
  have hPq : P ≤ P * P := Nat.le_mul_of_pos_left _ hP1
  have hB : BlkOK Zr D (blkCL b) s.reg := by
    simp (disch := omega) only [blkCL, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, h0, h1, hJ, h5, Op.app]
    repeat' apply And.intro
    all_goals blkf
  obtain ⟨e, F, a, o, c⟩ := blk_run hB
  refine ⟨?_, ?_, ?_, fun r h1 h2 h3 => F r (by simp [dests, blkCL]; omega), a, o, by simpa [blkCL] using c⟩
  all_goals (rw [e]; simp (disch := omega) only [blkCL, regsAfter, insR, aV, Function.update_self,
    Function.update_of_ne, h0, h1, hJ, h5, Op.app]; try fcN)

/-! ### Block D: `L`, `m`, the input `2L + 1` -/

def blkDL (b : ℕ) : List Ins :=
  [opR .add (b + 9) (.reg 1) (.imm 10), opR .add (b + 9) (.reg (b + 9)) (.reg (b + 8)),
   opR .div (b + 9) (.reg (b + 9)) (.imm 2),
   opR .monus (b + 10) (.reg 0) (.imm 1), opR .add (b + 10) (.reg (b + 10)) (.imm 1),
   opR .add (b + 23) (.reg (b + 9)) (.reg (b + 9)), opR .add (b + 23) (.reg (b + 23)) (.imm 1)]

theorem blkD_run (b Zr D n p c : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hV : p + n + c + 12 < 2 ^ D)
    (s : St) (h0 : s.reg 0 = n) (h1 : s.reg 1 = p) (h8 : s.reg (b + 8) = c) :
    ((Prog.block (blkDL b)).run s).val.reg (b + 9) = (((p + 10 + c) / 2 : ℕ) : ℤ) ∧
    ((Prog.block (blkDL b)).run s).val.reg (b + 10) = ((n - 1 + 1 : ℕ) : ℤ) ∧
    ((Prog.block (blkDL b)).run s).val.reg (b + 23) = ((2 * ((p + 10 + c) / 2) + 1 : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 9 → r ≠ b + 10 → r ≠ b + 23 → ((Prog.block (blkDL b)).run s).val.reg r = s.reg r) ∧
    BlkEnd Zr D (Prog.block (blkDL b)) 7 s := by
  have hdiv : ((p : ℤ) + 10 + (c : ℤ)) / 2 = (((p + 10 + c) / 2 : ℕ) : ℤ) := by omega
  have hmon : max ((n : ℤ) - 1) 0 = ((n - 1 : ℕ) : ℤ) := by rw [max_def]; split_ifs <;> omega
  have hB : BlkOK Zr D (blkDL b) s.reg := by
    simp (disch := omega) only [blkDL, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, h0, h1, h8, Op.app, hdiv, hmon]
    repeat' apply And.intro
    all_goals blkf
  obtain ⟨e, F, a, o, c⟩ := blk_run hB
  refine ⟨?_, ?_, ?_, fun r h1 h2 h3 => F r (by simp [dests, blkDL]; omega), a, o, by simpa [blkDL] using c⟩
  all_goals (rw [e]; simp (disch := omega) only [blkDL, regsAfter, insR, aV, Function.update_self,
    Function.update_of_ne, h0, h1, h8, Op.app, hdiv, hmon]; try fcN)

/-! ### Block E: the input `2 (L + 1) P + L` -/

def blkEL (b : ℕ) : List Ins :=
  [opR .add (b + 23) (.reg (b + 9)) (.imm 1), opR .mul (b + 23) (.reg (b + 23)) (.reg (b + 5)),
   opR .add (b + 23) (.reg (b + 23)) (.reg (b + 23)), opR .add (b + 23) (.reg (b + 23)) (.reg (b + 9))]

theorem blkE_run (b Zr D L P : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hP1 : 1 ≤ P) (hV : 2 * ((L + 1) * P) + L < 2 ^ D)
    (s : St) (h9 : s.reg (b + 9) = L) (h5 : s.reg (b + 5) = P) :
    ((Prog.block (blkEL b)).run s).val.reg (b + 23) = ((2 * (L + 1) * P + L : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 23 → ((Prog.block (blkEL b)).run s).val.reg r = s.reg r) ∧
    BlkEnd Zr D (Prog.block (blkEL b)) 4 s := by
  have hLP : L + 1 ≤ (L + 1) * P := Nat.le_mul_of_pos_right _ hP1
  have hPL : P ≤ (L + 1) * P := Nat.le_mul_of_pos_left _ (by omega)
  have hB : BlkOK Zr D (blkEL b) s.reg := by
    simp (disch := omega) only [blkEL, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, h9, h5, Op.app]
    repeat' apply And.intro
    all_goals blkf
  obtain ⟨e, F, a, o, c⟩ := blk_run hB
  refine ⟨?_, fun r h1 => F r (by simp [dests, blkEL]; omega), a, o, by simpa [blkEL] using c⟩
  rw [e]; simp (disch := omega) only [blkEL, regsAfter, insR, aV, Function.update_self,
    Function.update_of_ne, h9, h5, Op.app]; try fcN

/-! ### Block F: `D`, `q_Q`, the input `q_Q + 1` -/

def blkFL (b : ℕ) : List Ins :=
  [opR .add (b + 13) (.reg 1) (.imm 9), opR .add (b + 13) (.reg (b + 13)) (.reg (b + 8)),
   opR .add (b + 13) (.reg (b + 13)) (.imm 85),
   opR .add (b + 14) (.reg (b + 13)) (.reg (b + 13)), opR .add (b + 14) (.reg (b + 14)) (.reg (b + 12)),
   opR .add (b + 14) (.reg (b + 14)) (.imm 3), opR .add (b + 23) (.reg (b + 14)) (.imm 1)]

theorem blkF_run (b Zr D p c K : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hV : 2 * (p + 9 + c + 85) + K + 4 < 2 ^ D)
    (s : St) (h1 : s.reg 1 = p) (h8 : s.reg (b + 8) = c) (h12 : s.reg (b + 12) = K) :
    ((Prog.block (blkFL b)).run s).val.reg (b + 13) = ((p + 9 + c + 85 : ℕ) : ℤ) ∧
    ((Prog.block (blkFL b)).run s).val.reg (b + 14) = ((2 * (p + 9 + c + 85) + K + 3 : ℕ) : ℤ) ∧
    ((Prog.block (blkFL b)).run s).val.reg (b + 23) = ((2 * (p + 9 + c + 85) + K + 3 + 1 : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 13 → r ≠ b + 14 → r ≠ b + 23 → ((Prog.block (blkFL b)).run s).val.reg r = s.reg r) ∧
    BlkEnd Zr D (Prog.block (blkFL b)) 7 s := by
  have hB : BlkOK Zr D (blkFL b) s.reg := by
    simp (disch := omega) only [blkFL, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, h1, h8, h12, Op.app]
    repeat' apply And.intro
    all_goals blkf
  obtain ⟨e, F, a, o, c⟩ := blk_run hB
  refine ⟨?_, ?_, ?_, fun r h1 h2 h3 => F r (by simp [dests, blkFL]; omega), a, o, by simpa [blkFL] using c⟩
  all_goals (rw [e]; simp (disch := omega) only [blkFL, regsAfter, insR, aV, Function.update_self,
    Function.update_of_ne, h1, h8, h12, Op.app]; try fcN)

/-! ### Block G: the input `16384 (n + p + 1)` -/

def blkGL (b : ℕ) : List Ins :=
  [opR .add (b + 23) (.reg 0) (.reg 1), opR .add (b + 23) (.reg (b + 23)) (.imm 1),
   opR .mul (b + 23) (.reg (b + 23)) (.imm 16384)]

theorem blkG_run (b Zr D n p : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hV : (n + p + 1) * 16384 < 2 ^ D)
    (s : St) (h0 : s.reg 0 = n) (h1 : s.reg 1 = p) :
    ((Prog.block (blkGL b)).run s).val.reg (b + 23) = (((n + p + 1) * 16384 : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 23 → ((Prog.block (blkGL b)).run s).val.reg r = s.reg r) ∧
    BlkEnd Zr D (Prog.block (blkGL b)) 3 s := by
  have hB : BlkOK Zr D (blkGL b) s.reg := by
    simp only [blkGL, BlkOK, InsOK, AOK, insR, aV, Function.update_self, h0, h1, Op.app]
    repeat' apply And.intro
    all_goals blkf
  obtain ⟨e, F, a, o, c⟩ := blk_run hB
  refine ⟨?_, fun r h1 => F r (by simp [dests, blkGL]; omega), a, o, by simpa [blkGL] using c⟩
  rw [e]; simp only [blkGL, regsAfter, insR, aV, Function.update_self, h0, h1, Op.app]; try fcN

/-! ### Block H: `r`, `p_H`, `n_Z`, `J n_Z`, `n_Ch`, `2N²`, `2N² - 1` -/

def blkH1L (b : ℕ) : List Ins :=
  [opR .add (b + 16) (.reg (b + 16)) (.reg (b + 16)), opR .add (b + 16) (.reg (b + 16)) (.reg 1),
   opR .add (b + 16) (.reg (b + 16)) (.imm 97),
   opR .mul (b + 17) (.reg (b + 12)) (.imm 5), opR .mul (b + 27) (.reg (b + 14)) (.imm 3),
   opR .add (b + 17) (.reg (b + 17)) (.reg (b + 27))]
def blkH2L (b : ℕ) : List Ins :=
  [opR .add (b + 17) (.reg (b + 17)) (.reg (b + 8)),
   opR .add (b + 17) (.reg (b + 17)) (.reg (b + 13)), opR .add (b + 17) (.reg (b + 17)) (.reg (b + 15)),
   opR .mul (b + 27) (.reg (b + 16)) (.imm 4), opR .add (b + 17) (.reg (b + 17)) (.reg (b + 27)),
   opR .add (b + 17) (.reg (b + 17)) (.imm 16)]
def blkH3L (b : ℕ) : List Ins :=
  [opR .mul (b + 19) (.reg (b + 9)) (.reg (b + 10)), opR .add (b + 19) (.reg (b + 19)) (.imm 1),
   opR .mul (b + 20) (.reg (b + 1)) (.reg (b + 19)),
   opR .add (b + 36) (.reg (b + 6)) (.reg (b + 6)), opR .add (b + 21) (.reg (b + 36)) (.reg (b + 20)),
   opR .sub (b + 35) (.reg (b + 36)) (.imm 1)]

def blkHL (b : ℕ) : List Ins := blkH1L b ++ blkH2L b ++ blkH3L b

theorem block_append (l1 l2 : List Ins) (s : St) :
    ((Prog.block (l1 ++ l2)).run s).val = ((Prog.block l2).run ((Prog.block l1).run s).val).val ∧
    ((Prog.block (l1 ++ l2)).run s).cost = ((Prog.block l1).run s).cost +
      ((Prog.block l2).run ((Prog.block l1).run s).val).cost := by
  induction l1 generalizing s with
  | nil => exact ⟨rfl, by show ((Prog.block l2).run s).cost = 0 + ((Prog.block l2).run s).cost; omega⟩
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := ih ((Prog.ins j).run s).val
    refine ⟨h1, ?_⟩
    show ((Prog.ins j).run s).cost + ((Prog.block (l ++ l2)).run ((Prog.ins j).run s).val).cost =
      (((Prog.ins j).run s).cost + ((Prog.block l).run ((Prog.ins j).run s).val).cost) + _
    rw [h2]
    show _ = _ + _ + ((Prog.block l2).run ((Prog.block l).run ((Prog.ins j).run s).val).val).cost
    omega

theorem blkH1_run (b Zr DD rc p K q : ℕ) (hb : b + 64 ≤ 2 ^ Zr)
    (hV : K * 5 + q * 3 + (rc + rc + p + 97) < 2 ^ DD)
    (s : St) (h16 : s.reg (b + 16) = rc) (h1 : s.reg 1 = p) (h12 : s.reg (b + 12) = K) (h14 : s.reg (b + 14) = q) :
    ((Prog.block (blkH1L b)).run s).val.reg (b + 16) = ((rc + rc + p + 97 : ℕ) : ℤ) ∧
    ((Prog.block (blkH1L b)).run s).val.reg (b + 17) = ((K * 5 + q * 3 : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 16 → r ≠ b + 17 → r ≠ b + 27 → ((Prog.block (blkH1L b)).run s).val.reg r = s.reg r) ∧
    BlkEnd Zr DD (Prog.block (blkH1L b)) 6 s := by
  have hB : BlkOK Zr DD (blkH1L b) s.reg := by
    simp (disch := omega) only [blkH1L, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, h16, h1, h12, h14, Op.app]
    repeat' apply And.intro
    all_goals blkf
  obtain ⟨e, F, a, o, c⟩ := blk_run hB
  refine ⟨?_, ?_, fun r h1 h2 h3 => F r (by simp [dests, blkH1L]; omega), a, o, by simpa [blkH1L] using c⟩
  all_goals (rw [e]; simp (disch := omega) only [blkH1L, regsAfter, insR, aV, Function.update_self,
    Function.update_of_ne, h16, h1, h12, h14, Op.app]; try fcN)

theorem blkH2_run (b Zr DD r0 c D Kh A : ℕ) (hb : b + 64 ≤ 2 ^ Zr)
    (hV : A + c + D + Kh + r0 * 4 + 16 < 2 ^ DD)
    (s : St) (h17 : s.reg (b + 17) = A) (h8 : s.reg (b + 8) = c) (h13 : s.reg (b + 13) = D)
    (h15 : s.reg (b + 15) = Kh) (h16 : s.reg (b + 16) = r0) :
    ((Prog.block (blkH2L b)).run s).val.reg (b + 17) = ((A + c + D + Kh + r0 * 4 + 16 : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 17 → r ≠ b + 27 → ((Prog.block (blkH2L b)).run s).val.reg r = s.reg r) ∧
    BlkEnd Zr DD (Prog.block (blkH2L b)) 6 s := by
  have hB : BlkOK Zr DD (blkH2L b) s.reg := by
    simp (disch := omega) only [blkH2L, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, h17, h8, h13, h15, h16, Op.app]
    repeat' apply And.intro
    all_goals blkf
  obtain ⟨e, F, a, o, c⟩ := blk_run hB
  refine ⟨?_, fun r h1 h2 => F r (by simp [dests, blkH2L]; omega), a, o, by simpa [blkH2L] using c⟩
  rw [e]; simp (disch := omega) only [blkH2L, regsAfter, insR, aV, Function.update_self,
    Function.update_of_ne, h17, h8, h13, h15, h16, Op.app]; try fcN

theorem blkH3_run (b Zr DD L m J NN : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hNN1 : 1 ≤ NN) (hS : L + m + J < 2 ^ DD)
    (hV : (L * m + 1) + J * (L * m + 1) + (NN + NN) < 2 ^ DD)
    (s : St) (h9 : s.reg (b + 9) = L) (h10 : s.reg (b + 10) = m) (hJ : s.reg (b + 1) = J)
    (h6 : s.reg (b + 6) = NN) :
    ((Prog.block (blkH3L b)).run s).val.reg (b + 19) = ((L * m + 1 : ℕ) : ℤ) ∧
    ((Prog.block (blkH3L b)).run s).val.reg (b + 20) = ((J * (L * m + 1) : ℕ) : ℤ) ∧
    ((Prog.block (blkH3L b)).run s).val.reg (b + 21) = ((NN + NN + J * (L * m + 1) : ℕ) : ℤ) ∧
    ((Prog.block (blkH3L b)).run s).val.reg (b + 35) = ((2 * NN - 1 : ℕ) : ℤ) ∧
    ((Prog.block (blkH3L b)).run s).val.reg (b + 36) = ((2 * NN : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 19 → r ≠ b + 20 → r ≠ b + 36 → r ≠ b + 21 → r ≠ b + 35 →
      ((Prog.block (blkH3L b)).run s).val.reg r = s.reg r) ∧
    BlkEnd Zr DD (Prog.block (blkH3L b)) 6 s := by
  have hsub : (NN : ℤ) + (NN : ℤ) - 1 = ((2 * NN - 1 : ℕ) : ℤ) := by omega
  have hB : BlkOK Zr DD (blkH3L b) s.reg := by
    simp (disch := omega) only [blkH3L, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, h9, h10, hJ, h6, Op.app, hsub]
    repeat' apply And.intro
    all_goals blkf
  obtain ⟨e, F, a, o, c⟩ := blk_run hB
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 h5 => F r (by simp [dests, blkH3L]; omega), a, o,
    by simpa [blkH3L] using c⟩
  all_goals (rw [e]; simp (disch := omega) only [blkH3L, regsAfter, insR, aV, Function.update_self,
    Function.update_of_ne, h9, h10, hJ, h6, Op.app, hsub]; try fcN)

theorem blkH_run (b Zr DD rc p K q c D Kh L m J NN : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hNN1 : 1 ≤ NN)
    (hS : L + m + J < 2 ^ DD)
    (hV : K * 5 + q * 3 + c + D + Kh + (rc + rc + p + 97) * 4 + 16 + (L * m + 1) + J * (L * m + 1) +
      (NN + NN) < 2 ^ DD)
    (s : St) (h16 : s.reg (b + 16) = rc) (h1 : s.reg 1 = p) (h12 : s.reg (b + 12) = K)
    (h14 : s.reg (b + 14) = q) (h8 : s.reg (b + 8) = c) (h13 : s.reg (b + 13) = D) (h15 : s.reg (b + 15) = Kh)
    (h9 : s.reg (b + 9) = L) (h10 : s.reg (b + 10) = m) (hJ : s.reg (b + 1) = J) (h6 : s.reg (b + 6) = NN) :
    ((Prog.block (blkHL b)).run s).val.reg (b + 17) =
      ((K * 5 + q * 3 + c + D + Kh + (rc + rc + p + 97) * 4 + 16 : ℕ) : ℤ) ∧
    ((Prog.block (blkHL b)).run s).val.reg (b + 19) = ((L * m + 1 : ℕ) : ℤ) ∧
    ((Prog.block (blkHL b)).run s).val.reg (b + 20) = ((J * (L * m + 1) : ℕ) : ℤ) ∧
    ((Prog.block (blkHL b)).run s).val.reg (b + 21) = ((NN + NN + J * (L * m + 1) : ℕ) : ℤ) ∧
    ((Prog.block (blkHL b)).run s).val.reg (b + 35) = ((2 * NN - 1 : ℕ) : ℤ) ∧
    ((Prog.block (blkHL b)).run s).val.reg (b + 36) = ((2 * NN : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 16 → r ≠ b + 17 → r ≠ b + 27 → r ≠ b + 19 → r ≠ b + 20 → r ≠ b + 36 → r ≠ b + 21 →
      r ≠ b + 35 → ((Prog.block (blkHL b)).run s).val.reg r = s.reg r) ∧
    BlkEnd Zr DD (Prog.block (blkHL b)) 18 s := by
  obtain ⟨p1, p2, p3, a1, o1, c1⟩ := blkH1_run b Zr DD rc p K q hb (by omega) s h16 h1 h12 h14
  obtain ⟨t1, ht1⟩ : ∃ x : St, x = ((Prog.block (blkH1L b)).run s).val := ⟨_, rfl⟩
  rw [← ht1] at p1 p2 p3 a1 o1
  obtain ⟨q1, q2, a2, o2, c2⟩ := blkH2_run b Zr DD (rc + rc + p + 97) c D Kh (K * 5 + q * 3) hb (by omega) t1 p2
    (by rw [p3 _ (by omega) (by omega) (by omega), h8]) (by rw [p3 _ (by omega) (by omega) (by omega), h13])
    (by rw [p3 _ (by omega) (by omega) (by omega), h15]) p1
  obtain ⟨t2, ht2⟩ : ∃ x : St, x = ((Prog.block (blkH2L b)).run t1).val := ⟨_, rfl⟩
  rw [← ht2] at q1 q2 a2 o2
  have k2 : ∀ r, r ≠ b + 16 → r ≠ b + 17 → r ≠ b + 27 → t2.reg r = s.reg r := fun r h1 h2 h3 => by
    rw [q2 r h2 h3, p3 r h1 h2 h3]
  obtain ⟨w1, w2, w3, w4, w5, w6, a3, o3, c3⟩ := blkH3_run b Zr DD L m J NN hb hNN1 hS (by omega) t2
    (by rw [k2 _ (by omega) (by omega) (by omega), h9]) (by rw [k2 _ (by omega) (by omega) (by omega), h10])
    (by rw [k2 _ (by omega) (by omega) (by omega), hJ]) (by rw [k2 _ (by omega) (by omega) (by omega), h6])
  obtain ⟨t3, ht3⟩ : ∃ x : St, x = ((Prog.block (blkH3L b)).run t2).val := ⟨_, rfl⟩
  rw [← ht3] at w1 w2 w3 w4 w5 w6 a3 o3
  obtain ⟨e12, c12⟩ := block_append (blkH1L b ++ blkH2L b) (blkH3L b) s
  obtain ⟨e1, c1'⟩ := block_append (blkH1L b) (blkH2L b) s
  have hval : ((Prog.block (blkHL b)).run s).val = t3 := by
    show ((Prog.block (blkH1L b ++ blkH2L b ++ blkH3L b)).run s).val = t3
    rw [e12, e1, ← ht1, ← ht2, ← ht3]
  have hc : ((Prog.block (blkHL b)).run s).cost ≤ 18 * (3 * (Zr + DD + 1) + cB DD) := by
    show ((Prog.block (blkH1L b ++ blkH2L b ++ blkH3L b)).run s).cost ≤ _
    rw [c12, c1', e1, ← ht1, ← ht2]
    omega
  rw [hval]
  refine ⟨?_, w1, w2, w3, w4, w5, fun r h1 h2 h3 h4 h5 h6 h7 h8 => ?_, ?_, ?_, hc⟩
  · rw [w6 _ (by omega) (by omega) (by omega) (by omega) (by omega), q1]
  · rw [w6 r h4 h5 h6 h7 h8, k2 r h1 h2 h3]
  · rw [hval, a3, a2, a1]
  · rw [hval, o3, o2, o1]

end W1gb

end IBC

end LinearQuerySynthesis

