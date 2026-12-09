import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.NumBlk
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Vals
import LinearQuerySynthesis.Refined.ParamX

set_option autoImplicit false

/-!
**`numsP_spec`**: from `n, p` in registers `0, 1`, the program `numsP b` leaves `J`, `N²`, the round count
`W = 4 (n + p + 1) + 64`, `L`, `m`, `e*`, `q_Q`, `p_H` (at `r = rCh n p`), `n_Z`, `J n_Z`, `n_Ch`, `2N² - 1` and
`2N²` in its registers (`NumsR`), keeps every register below `b`, the arrays and the tape, within the explicit
time `cNums Zr n p` (the schedule `schedP` and doubling `dblS`, five ceiling logarithms of `W` rounds and 45
straight-line operations, every value below `2^W`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB Refined Refined.GenS Refined.Bin

theorem numsP_eq (b : ℕ) : numsP b = Prog.seqs
    [schedP b (b + 1) (b + 2) (b + 3) (b + 4), .ins (.mov (.reg (b + 5)) (.imm 1)), dblS (b + 5),
     Prog.block (blkCL b), clogS (b + 23) (b + 8) (b + 24) (b + 25) (b + 26) (b + 7), Prog.block (blkDL b), clogS (b + 23) (b + 11) (b + 24) (b + 25) (b + 26) (b + 7), Prog.block (blkEL b),
     clogS (b + 23) (b + 12) (b + 24) (b + 25) (b + 26) (b + 7), Prog.block (blkFL b), clogS (b + 23) (b + 15) (b + 24) (b + 25) (b + 26) (b + 7), Prog.block (blkGL b), clogS (b + 23) (b + 16) (b + 24) (b + 25) (b + 26) (b + 7),
     Prog.block (blkHL b)] := rfl

theorem seqs_val (P : Prog) (Ps : List Prog) (s : St) :
    ((Prog.seqs (P :: Ps)).run s).val = ((Prog.seqs Ps).run (P.run s).val).val  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.CstW12a.seqs_val, *]
theorem seqs_cost (P : Prog) (Ps : List Prog) (s : St) :
    ((Prog.seqs (P :: Ps)).run s).cost = (P.run s).cost + ((Prog.seqs Ps).run (P.run s).val).cost  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.CstW12a.seqs_cost, *]

/-! ### The registers after the numbers -/

/-- **The registers after the numbers.** -/
structure NumsR (b n p : ℕ) (s : St) : Prop where
  rJ : s.reg (b + 1) = (Prm.J n : ℤ)
  rNN : s.reg (b + 6) = ((2 ^ n * 2 ^ n : ℕ) : ℤ)
  rW : s.reg (b + 7) = (((n + p + 1) * 4 + 64 : ℕ) : ℤ)
  rL : s.reg (b + 9) = (Prm.L n p : ℤ)
  rm : s.reg (b + 10) = (fieldDeg n : ℤ)
  res : s.reg (b + 11) = (estar (Prm.L n p) : ℤ)
  rq : s.reg (b + 14) = (Prm.qQ n p : ℤ)
  rpH : s.reg (b + 17) = (OW.pH n p (RS.rCh n p) : ℤ)
  rnZ : s.reg (b + 19) = (WireP.nZ n p : ℤ)
  rJnZ : s.reg (b + 20) = ((Prm.J n * WireP.nZ n p : ℕ) : ℤ)
  rnCh : s.reg (b + 21) = (AddrP.nCh n p : ℤ)
  rM : s.reg (b + 35) = ((2 * (2 ^ n * 2 ^ n) - 1 : ℕ) : ℤ)
  r2N : s.reg (b + 36) = ((2 * (2 ^ n * 2 ^ n) : ℕ) : ℤ)

/-- The round count and value width of the numbers. -/
def dN (n p : ℕ) : ℕ := (n + p + 1) * 4 + 64

/-- **The time of the numbers.** -/
def cNums (Zr n p : ℕ) : ℕ :=
  (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zr + n + 11)) + (Zr + 4) +
    ((Zr + dN n p + 2) + n * (cB (dN n p) + 3 * (Zr + dN n p + 1) + cB (dN n p))) +
    45 * (3 * (Zr + dN n p + 1) + cB (dN n p)) +
    5 * (3 * (Zr + dN n p + 3) + dN n p * (5 * cB (dN n p) + 12 * (Zr + dN n p + 1)))


/-- **One ceiling logarithm of the numbers**: input in `b + 23`, rounds in `b + 7`, result in `kr`. -/
theorem clogN_run (b Zr D kr X Wv : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hk1 : b + 8 ≤ kr) (hk2 : kr ≤ b + 16)
    (hXD : 2 * X + 2 ≤ 2 ^ D) (hWD : Wv < 2 ^ D) (hXW : X ≤ 2 ^ Wv) (s : St) (hX : s.reg (b + 23) = X)
    (hW : s.reg (b + 7) = Wv) :
    ((clogS (b + 23) kr (b + 24) (b + 25) (b + 26) (b + 7)).run s).val.reg kr = (Nat.clog 2 X : ℤ) ∧
    (∀ r, r ≠ kr → r ≠ b + 24 → r ≠ b + 25 → r ≠ b + 26 →
      ((clogS (b + 23) kr (b + 24) (b + 25) (b + 26) (b + 7)).run s).val.reg r = s.reg r) ∧
    ((clogS (b + 23) kr (b + 24) (b + 25) (b + 26) (b + 7)).run s).val.arr = s.arr ∧
    ((clogS (b + 23) kr (b + 24) (b + 25) (b + 26) (b + 7)).run s).val.out = s.out ∧
    ((clogS (b + 23) kr (b + 24) (b + 25) (b + 26) (b + 7)).run s).cost ≤
      3 * (Zr + D + 3) + Wv * (5 * cB D + 12 * (Zr + D + 1)) := by
  have hcl : Nat.clog 2 X ≤ Wv := Nat.clog_le_of_le_pow hXW
  have hZ : b + 26 < 2 ^ Zr := by omega
  have hkZ : kr < 2 ^ Zr := by omega
  exact clogS_spec (b + 23) kr (b + 24) (b + 25) (b + 26) (b + 7) Zr D (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hkZ (by omega) (by omega) (by omega) (by omega) X Wv hXD hWD hcl s hX hW

/-- The first seven parts of `numsP` (schedule, `2^n`, block C, `c_J`, block D, `e*`). -/
def numsAL (b : ℕ) : List Prog :=
  [schedP b (b + 1) (b + 2) (b + 3) (b + 4), .ins (.mov (.reg (b + 5)) (.imm 1)), dblS (b + 5),
   Prog.block (blkCL b), clogS (b + 23) (b + 8) (b + 24) (b + 25) (b + 26) (b + 7), Prog.block (blkDL b),
   clogS (b + 23) (b + 11) (b + 24) (b + 25) (b + 26) (b + 7)]

/-- The last seven parts of `numsP` (block E, `K₁`, block F, `K_h`, block G, `rc`, block H). -/
def numsBL (b : ℕ) : List Prog :=
  [Prog.block (blkEL b), clogS (b + 23) (b + 12) (b + 24) (b + 25) (b + 26) (b + 7), Prog.block (blkFL b),
   clogS (b + 23) (b + 15) (b + 24) (b + 25) (b + 26) (b + 7), Prog.block (blkGL b),
   clogS (b + 23) (b + 16) (b + 24) (b + 25) (b + 26) (b + 7), Prog.block (blkHL b)]

theorem numsP_split (b : ℕ) : numsP b = Prog.seqs (numsAL b ++ numsBL b) := rfl

theorem seqs_append (l1 l2 : List Prog) (s : St) :
    ((Prog.seqs (l1 ++ l2)).run s).val = ((Prog.seqs l2).run ((Prog.seqs l1).run s).val).val ∧
    ((Prog.seqs (l1 ++ l2)).run s).cost = ((Prog.seqs l1).run s).cost +
      ((Prog.seqs l2).run ((Prog.seqs l1).run s).val).cost := by
  induction l1 generalizing s with
  | nil => exact ⟨rfl, by show ((Prog.seqs l2).run s).cost = 0 + ((Prog.seqs l2).run s).cost; omega⟩
  | cons P l ih =>
    obtain ⟨h1, h2⟩ := ih (P.run s).val
    refine ⟨h1, ?_⟩
    show (P.run s).cost + ((Prog.seqs (l ++ l2)).run (P.run s).val).cost =
      ((P.run s).cost + ((Prog.seqs l).run (P.run s).val).cost) + _
    rw [h2]
    show _ = _ + _ + ((Prog.seqs l2).run ((Prog.seqs l).run (P.run s).val).val).cost
    omega

/-- The registers after the first seven parts. -/
structure NumsA (b n p : ℕ) (s : St) : Prop where
  rJ : s.reg (b + 1) = (Prm.J n : ℤ)
  rP : s.reg (b + 5) = ((2 ^ n : ℕ) : ℤ)
  rNN : s.reg (b + 6) = ((2 ^ n * 2 ^ n : ℕ) : ℤ)
  rW : s.reg (b + 7) = (dN n p : ℤ)
  rc : s.reg (b + 8) = (Prm.cJ n : ℤ)
  rL : s.reg (b + 9) = (Prm.L n p : ℤ)
  rm : s.reg (b + 10) = (fieldDeg n : ℤ)
  res : s.reg (b + 11) = (estar (Prm.L n p) : ℤ)

/-- The time of one block operation and of one ceiling logarithm of the numbers. -/
def cOp (Zr n p : ℕ) : ℕ := 3 * (Zr + dN n p + 1) + cB (dN n p)
def cLg (Zr n p : ℕ) : ℕ := 3 * (Zr + dN n p + 3) + dN n p * (5 * cB (dN n p) + 12 * (Zr + dN n p + 1))

/-- The time of the first seven parts. -/
def cNumsA (Zr n p : ℕ) : ℕ :=
  (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zr + n + 11)) + (Zr + 4) +
    ((Zr + dN n p + 2) + n * (cB (dN n p) + 3 * (Zr + dN n p + 1) + cB (dN n p))) + 13 * cOp Zr n p +
    2 * cLg Zr n p

/-- The time of the last seven parts. -/
def cNumsB (Zr n p : ℕ) : ℕ := 32 * cOp Zr n p + 3 * cLg Zr n p

theorem cNums_split (Zr n p : ℕ) : cNumsA Zr n p + cNumsB Zr n p = cNums Zr n p := by
  unfold cNumsA cNumsB cNums cOp cLg; ring

theorem numsA_spec (b Zr n p : ℕ) (hb8 : 8 ≤ b) (hb : b + 64 ≤ 2 ^ Zr) (s : St) (h0 : s.reg 0 = n)
    (h1 : s.reg 1 = p) :
    NumsA b n p ((Prog.seqs (numsAL b)).run s).val ∧
    (∀ r, r < b → ((Prog.seqs (numsAL b)).run s).val.reg r = s.reg r) ∧
    ((Prog.seqs (numsAL b)).run s).val.arr = s.arr ∧ ((Prog.seqs (numsAL b)).run s).val.out = s.out ∧
    ((Prog.seqs (numsAL b)).run s).cost ≤ cNumsA Zr n p := by
  obtain ⟨DN, hDN⟩ : ∃ DN, DN = dN n p := ⟨_, rfl⟩
  have hDN' : DN = (n + p + 1) * 4 + 64 := hDN
  obtain ⟨J, hJe⟩ : ∃ J, J = Prm.J n := ⟨_, rfl⟩
  obtain ⟨c, hce⟩ : ∃ c, c = Nat.clog 2 (J + 1) := ⟨_, rfl⟩
  obtain ⟨L, hLe⟩ : ∃ L, L = (p + 10 + c) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hme⟩ : ∃ m, m = n - 1 + 1 := ⟨_, rfl⟩
  obtain ⟨P, hPe⟩ : ∃ P, P = 2 ^ n := ⟨_, rfl⟩
  have ec : c = Prm.cJ n := by rw [hce, hJe]; rfl
  have eL : L = Prm.L n p := by rw [hLe, ec]; rfl
  have em : m = fieldDeg n := by rw [hme]; unfold fieldDeg; rw [Nat.max_def]; split_ifs <;> omega
  have hJ : J ≤ 180 * (n + p + 1) := hJe ▸ GateX.J_le n p
  have hL : L ≤ 191 * (n + p + 1) := eL ▸ GateX.L_le n p
  have hc : c ≤ J + 1 := hce ▸ clog_le_self _
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (n + p + 1) := ⟨_, rfl⟩
  have hBt : n + p + 1 < t := by rw [ht]; exact Nat.lt_two_pow_self
  have ht1 : 1 ≤ t := by omega
  have hPt : P ≤ t := by rw [ht, hPe]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP1 : 1 ≤ P := by rw [hPe]; exact Nat.one_le_two_pow
  have hPP : P * P ≤ t * t := Nat.mul_le_mul hPt hPt
  have htt : t ≤ t * t := Nat.le_mul_of_pos_right t ht1
  have httt : t * t ≤ t * t * t := Nat.le_mul_of_pos_right _ ht1
  have hbig : 2 ^ 20 * (t * t * t) < 2 ^ DN := by
    have e : 2 ^ DN = 2 ^ 64 * (t * t * t * t) := by rw [hDN', pow_add, pow_mul, ← ht]; ring
    have : t * t * t ≤ t * t * t * t := Nat.le_mul_of_pos_right _ ht1
    have : 1 ≤ t * t * t := by omega
    rw [e]; omega
  have hDNl : DN < 2 ^ DN := Nat.lt_two_pow_self
  -- step 1: the schedule
  obtain ⟨a1, -, -, a4, a5, a6, a7⟩ := schedP_spec n b (b + 1) (b + 2) (b + 3) (b + 4) Zr (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) s h0
  obtain ⟨s1, hs1⟩ : ∃ x : St, x = ((schedP b (b + 1) (b + 2) (b + 3) (b + 4)).run s).val := ⟨_, rfl⟩
  rw [← hs1, ← hJe] at a1
  rw [← hs1] at a4 a5 a6
  -- step 2: `x := 1`
  obtain ⟨s2, hs2⟩ : ∃ x : St, x = ((Prog.ins (.mov (.reg (b + 5)) (.imm 1))).run s1).val := ⟨_, rfl⟩
  have F2 : ∀ r, r ≠ b + 5 → s2.reg r = s1.reg r := by
    intro r hr; rw [hs2]; show Function.update s1.reg (b + 5) 1 r = _; rw [Function.update_of_ne hr]
  have r2_5 : s2.reg (b + 5) = 1 := by rw [hs2]; show Function.update s1.reg (b + 5) 1 (b + 5) = _; simp
  have c2 : ((Prog.ins (.mov (.reg (b + 5)) (.imm 1))).run s1).cost ≤ Zr + 4 := by
    show (1 : ℤ).natAbs.size + 1 + acc (b + 5) 1 ≤ _
    have : acc (b + 5) (1 : ℤ) ≤ Zr + 1 + 1 := acc_le (Z := 1) (by omega) (by simp)
    have : (1 : ℤ).natAbs.size + 1 = 2 := by decide
    omega
  -- step 3: `2^n`
  have h2n1 : 2 ^ (n + 1) < 2 ^ DN := by
    have : 2 ^ (n + 1) ≤ t := by rw [ht]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨d1, d2, d3, d4, d5⟩ := dblS_spec n (b + 5) Zr DN (by omega) (by positivity) h2n1 (by omega) s2
    (by rw [F2 _ (by omega), a4 _ (by omega) (by omega) (by omega) (by omega) (by omega), h0]) r2_5
  obtain ⟨s3, hs3⟩ : ∃ x : St, x = ((dblS (b + 5)).run s2).val := ⟨_, rfl⟩
  rw [← hs3, ← hPe] at d1
  rw [← hs3] at d2 d3 d4
  have F3 : ∀ r, (r < b ∨ b + 5 < r) → s3.reg r = s.reg r := fun r hr => by
    rw [d2 r (by omega), F2 r (by omega), a4 r (by omega) (by omega) (by omega) (by omega) (by omega)]
  -- step 4: block C
  have g3_0 : s3.reg 0 = n := by rw [F3 _ (by omega), h0]
  have g3_1 : s3.reg 1 = p := by rw [F3 _ (by omega), h1]
  have g3_J : s3.reg (b + 1) = J := by rw [d2 _ (by omega), F2 _ (by omega), a1]
  obtain ⟨C1, C2, C3, C4, a4r, o4r, c4⟩ := blkC_run b Zr DN n p J P hb hP1 (by omega) (by omega) (by omega) s3
    g3_0 g3_1 g3_J d1
  obtain ⟨s4, hs4⟩ : ∃ x : St, x = ((Prog.block (blkCL b)).run s3).val := ⟨_, rfl⟩
  rw [← hs4] at C1 C2 C3 C4 a4r o4r
  rw [← hDN'] at C2
  -- step 5: c_J
  obtain ⟨f51, f52, f53, f54, f55⟩ := clogN_run b Zr DN (b + 8) (J + 1) DN hb (by omega) (by omega) (by omega)
    hDNl (by omega) s4 C3 C2
  obtain ⟨s5, hs5⟩ : ∃ x : St, x = ((clogS (b + 23) (b + 8) (b + 24) (b + 25) (b + 26) (b + 7)).run s4).val :=
    ⟨_, rfl⟩
  rw [← hs5, ← hce] at f51
  rw [← hs5] at f52 f53 f54
  -- step 6: block D
  have k5 : ∀ r, (r < b ∨ (b + 5 < r ∧ r ≠ b + 6 ∧ r ≠ b + 7 ∧ r ≠ b + 8 ∧ r < b + 23)) → s5.reg r = s.reg r :=
    fun r hr => by rw [f52 r (by omega) (by omega) (by omega) (by omega), C4 r (by omega) (by omega) (by omega),
      F3 r (by omega)]
  obtain ⟨D1, D2, D3, D4, a6r, o6r, c6⟩ := blkD_run b Zr DN n p c hb (by omega) s5
    (by rw [k5 _ (by omega), h0]) (by rw [k5 _ (by omega), h1]) f51
  obtain ⟨s6, hs6⟩ : ∃ x : St, x = ((Prog.block (blkDL b)).run s5).val := ⟨_, rfl⟩
  rw [← hs6] at D1 D2 D3 D4 a6r o6r
  rw [← hLe] at D1 D3
  rw [← hme] at D2
  -- step 7: e*
  obtain ⟨f71, f72, f73, f74, f75⟩ := clogN_run b Zr DN (b + 11) (2 * L + 1) DN hb (by omega) (by omega)
    (by omega) hDNl (by omega) s6 D3 (by rw [D4 _ (by omega) (by omega) (by omega), f52 _ (by omega) (by omega)
      (by omega) (by omega), C2])
  obtain ⟨s7, hs7⟩ : ∃ x : St, x = ((clogS (b + 23) (b + 11) (b + 24) (b + 25) (b + 26) (b + 7)).run s6).val :=
    ⟨_, rfl⟩
  rw [← hs7] at f71 f72 f73 f74
  have k7 : ∀ r, r < b + 9 → s7.reg r = s5.reg r := fun r hr => by
    rw [f72 r (by omega) (by omega) (by omega) (by omega), D4 r (by omega) (by omega) (by omega)]
  have hval : ((Prog.seqs (numsAL b)).run s).val = s7 := by
    rw [numsAL, seqs_val, ← hs1, seqs_val, ← hs2, seqs_val, ← hs3, seqs_val, ← hs4, seqs_val, ← hs5, seqs_val,
      ← hs6, seqs_val, ← hs7]
    rfl
  rw [hval]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [k7 _ (by omega), f52 _ (by omega) (by omega) (by omega) (by omega), C4 _ (by omega) (by omega) (by omega),
      g3_J, hJe]
  · rw [k7 _ (by omega), f52 _ (by omega) (by omega) (by omega) (by omega), C4 _ (by omega) (by omega) (by omega),
      d1, hPe]
  · rw [k7 _ (by omega), f52 _ (by omega) (by omega) (by omega) (by omega), C1, hPe]
  · rw [k7 _ (by omega), f52 _ (by omega) (by omega) (by omega) (by omega), C2, hDN]
  · rw [k7 _ (by omega), f51, ec]
  · rw [f72 _ (by omega) (by omega) (by omega) (by omega), D1, eL]
  · rw [f72 _ (by omega) (by omega) (by omega) (by omega), D2, em]
  · rw [f71, eL]; rfl
  · rw [k7 _ (by omega), k5 _ (by omega)]
  · rw [f73, a6r, f53, a4r, d3, hs2]; exact a5
  · rw [f74, o6r, f54, o4r, d4, hs2]; exact a6
  · rw [numsAL, seqs_cost, ← hs1, seqs_cost, ← hs2, seqs_cost, ← hs3, seqs_cost, ← hs4, seqs_cost, ← hs5,
      seqs_cost, ← hs6, seqs_cost, ← hs7]
    have z : ((Prog.seqs []).run s7).cost = 0 := rfl
    unfold cNumsA cOp cLg
    rw [← hDN, z]
    omega

theorem numsB_spec (b Zr n p : ℕ) (hb8 : 8 ≤ b) (hb : b + 64 ≤ 2 ^ Zr) (s7 : St) (hA : NumsA b n p s7)
    (h0 : s7.reg 0 = n) (h1 : s7.reg 1 = p) :
    NumsR b n p ((Prog.seqs (numsBL b)).run s7).val ∧
    (∀ r, r < b → ((Prog.seqs (numsBL b)).run s7).val.reg r = s7.reg r) ∧
    ((Prog.seqs (numsBL b)).run s7).val.arr = s7.arr ∧ ((Prog.seqs (numsBL b)).run s7).val.out = s7.out ∧
    ((Prog.seqs (numsBL b)).run s7).cost ≤ cNumsB Zr n p := by
  obtain ⟨DN, hDN⟩ : ∃ DN, DN = dN n p := ⟨_, rfl⟩
  have hDN' : DN = (n + p + 1) * 4 + 64 := hDN
  obtain ⟨J, hJe⟩ : ∃ J, J = Prm.J n := ⟨_, rfl⟩
  obtain ⟨c, hce⟩ : ∃ c, c = Prm.cJ n := ⟨_, rfl⟩
  obtain ⟨L, hLe⟩ : ∃ L, L = Prm.L n p := ⟨_, rfl⟩
  obtain ⟨m, hme⟩ : ∃ m, m = fieldDeg n := ⟨_, rfl⟩
  obtain ⟨P, hPe⟩ : ∃ P, P = 2 ^ n := ⟨_, rfl⟩
  obtain ⟨K, hKe⟩ : ∃ K, K = Nat.clog 2 (2 * (L + 1) * P + L) := ⟨_, rfl⟩
  obtain ⟨D, hDe⟩ : ∃ D, D = p + 9 + c + 85 := ⟨_, rfl⟩
  obtain ⟨q, hqe⟩ : ∃ q, q = 2 * D + K + 3 := ⟨_, rfl⟩
  obtain ⟨Kh, hKhe⟩ : ∃ Kh, Kh = Nat.clog 2 (q + 1) := ⟨_, rfl⟩
  obtain ⟨rc, hrce⟩ : ∃ rc, rc = Nat.clog 2 ((n + p + 1) * 16384) := ⟨_, rfl⟩
  have eK : K = Prm.K₁ n p := by rw [hKe, hPe, hLe]; rfl
  have eD : D = Prm.D n p := by rw [hDe, hce]; unfold Prm.D; omega
  have eq : q = Prm.qQ n p := by rw [hqe, eD, eK]; unfold Prm.qQ; omega
  have eKh : Kh = Prm.Kh n p := by rw [hKhe, eq]; rfl
  have er : rc + rc + p + 97 = RS.rCh n p := by
    rw [hrce]; show _ = p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)); rw [Nat.mul_comm 16384]; omega
  have hJ : J ≤ 180 * (n + p + 1) := hJe ▸ GateX.J_le n p
  have hL : L ≤ 191 * (n + p + 1) := hLe ▸ GateX.L_le n p
  have hm : m ≤ n + p + 1 := hme ▸ GateX.m_le n p
  have hK : K ≤ 195 * (n + p + 1) := eK ▸ GateX.K₁_le n p
  have hD : D ≤ 275 * (n + p + 1) := eD ▸ GateX.D_le n p
  have hq : q ≤ 748 * (n + p + 1) := eq ▸ GateX.qQ_le n p
  have hKh : Kh ≤ 748 * (n + p + 1) := eKh ▸ GateX.Kh_le n p
  have hc : c ≤ J + 1 := by rw [hce, hJe]; exact clog_le_self _
  have hrc : rc ≤ (n + p + 1) * 16384 := hrce ▸ clog_le_self _
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (n + p + 1) := ⟨_, rfl⟩
  have hBt : n + p + 1 < t := by rw [ht]; exact Nat.lt_two_pow_self
  have ht1 : 1 ≤ t := by omega
  have hPt : P ≤ t := by rw [ht, hPe]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP1 : 1 ≤ P := by rw [hPe]; exact Nat.one_le_two_pow
  have hPP : P * P ≤ t * t := Nat.mul_le_mul hPt hPt
  have hPP1 : 1 ≤ P * P := Nat.mul_le_mul hP1 hP1
  have htt : t ≤ t * t := Nat.le_mul_of_pos_right t ht1
  have httt : t * t ≤ t * t * t := Nat.le_mul_of_pos_right _ ht1
  have hbig : 2 ^ 20 * (t * t * t) < 2 ^ DN := by
    have e : 2 ^ DN = 2 ^ 64 * (t * t * t * t) := by rw [hDN', pow_add, pow_mul, ← ht]; ring
    have : t * t * t ≤ t * t * t * t := Nat.le_mul_of_pos_right _ ht1
    have : 1 ≤ t * t * t := by omega
    rw [e]; omega
  have hDNl : DN < 2 ^ DN := Nat.lt_two_pow_self
  have hLP : (L + 1) * P ≤ 192 * (t * t) := by
    have := Nat.mul_le_mul (show L + 1 ≤ 192 * t by omega) hPt
    calc (L + 1) * P ≤ 192 * t * t := this
      _ = 192 * (t * t) := by ring
  have hLP2 : 2 * (L + 1) * P = 2 * ((L + 1) * P) := by ring
  have hLm : L * m ≤ 191 * (t * t) := by
    have := Nat.mul_le_mul (show L ≤ 191 * t by omega) (show m ≤ t by omega)
    calc L * m ≤ 191 * t * t := this
      _ = 191 * (t * t) := by ring
  have hJnZ : J * (L * m + 1) ≤ 34560 * (t * t * t) := by
    have := Nat.mul_le_mul (show J ≤ 180 * t by omega) (show L * m + 1 ≤ 192 * (t * t) by omega)
    calc J * (L * m + 1) ≤ 180 * t * (192 * (t * t)) := this
      _ = 34560 * (t * t * t) := by ring
  have A1 : s7.reg (b + 1) = J := by rw [hA.rJ, hJe]
  have A5 : s7.reg (b + 5) = P := by rw [hA.rP, hPe]
  have A6 : s7.reg (b + 6) = ((P * P : ℕ) : ℤ) := by rw [hA.rNN, hPe]
  have A7 : s7.reg (b + 7) = DN := by rw [hA.rW, hDN]
  have A8 : s7.reg (b + 8) = c := by rw [hA.rc, hce]
  have A9 : s7.reg (b + 9) = L := by rw [hA.rL, hLe]
  have A10 : s7.reg (b + 10) = m := by rw [hA.rm, hme]
  -- step 8: block E
  obtain ⟨E1, E2, a8r, o8r, c8⟩ := blkE_run b Zr DN L P hb hP1 (by omega) s7 A9 A5
  obtain ⟨s8, hs8⟩ : ∃ x : St, x = ((Prog.block (blkEL b)).run s7).val := ⟨_, rfl⟩
  rw [← hs8] at E1 E2 a8r o8r
  have g8_7 : s8.reg (b + 7) = DN := by rw [E2 _ (by omega), A7]
  -- step 9: K₁
  obtain ⟨f91, f92, f93, f94, f95⟩ := clogN_run b Zr DN (b + 12) (2 * (L + 1) * P + L) DN hb (by omega) (by omega)
    (by omega) hDNl (by omega) s8 E1 g8_7
  obtain ⟨s9, hs9⟩ : ∃ x : St, x = ((clogS (b + 23) (b + 12) (b + 24) (b + 25) (b + 26) (b + 7)).run s8).val :=
    ⟨_, rfl⟩
  rw [← hs9, ← hKe] at f91
  rw [← hs9] at f92 f93 f94
  -- step 10: block F
  have k9 : ∀ r, (r < b + 23 ∧ r ≠ b + 12) → s9.reg r = s7.reg r :=
    fun r hr => by rw [f92 r (by omega) (by omega) (by omega) (by omega), E2 r (by omega)]
  obtain ⟨G1, G2, G3, G4, a10r, o10r, c10⟩ := blkF_run b Zr DN p c K hb (by omega) s9
    (by rw [k9 _ (by omega), h1]) (by rw [k9 _ (by omega), A8]) f91
  obtain ⟨s10, hs10⟩ : ∃ x : St, x = ((Prog.block (blkFL b)).run s9).val := ⟨_, rfl⟩
  rw [← hs10] at G1 G2 G3 G4 a10r o10r
  rw [← hDe] at G1 G2 G3
  rw [show 2 * D + K + 3 = q from hqe.symm] at G2 G3
  -- step 11: K_h
  obtain ⟨f111, f112, f113, f114, f115⟩ := clogN_run b Zr DN (b + 15) (q + 1) DN hb (by omega) (by omega)
    (by omega) hDNl (by omega) s10 G3 (by rw [G4 _ (by omega) (by omega) (by omega), k9 _ (by omega), A7])
  obtain ⟨s11, hs11⟩ : ∃ x : St, x = ((clogS (b + 23) (b + 15) (b + 24) (b + 25) (b + 26) (b + 7)).run s10).val :=
    ⟨_, rfl⟩
  rw [← hs11, ← hKhe] at f111
  rw [← hs11] at f112 f113 f114
  -- step 12: block G
  have k11 : ∀ r, (r < b + 23 ∧ r ≠ b + 12 ∧ r ≠ b + 13 ∧ r ≠ b + 14 ∧ r ≠ b + 15) → s11.reg r = s7.reg r :=
    fun r hr => by
      rw [f112 r (by omega) (by omega) (by omega) (by omega), G4 r (by omega) (by omega) (by omega), k9 r (by omega)]
  obtain ⟨H1, H2, a12r, o12r, c12⟩ := blkG_run b Zr DN n p hb (by omega) s11
    (by rw [k11 _ (by omega), h0]) (by rw [k11 _ (by omega), h1])
  obtain ⟨s12, hs12⟩ : ∃ x : St, x = ((Prog.block (blkGL b)).run s11).val := ⟨_, rfl⟩
  rw [← hs12] at H1 H2 a12r o12r
  have g12_7 : s12.reg (b + 7) = DN := by rw [H2 _ (by omega), k11 _ (by omega), A7]
  -- step 13: the logarithm of `rCh`
  obtain ⟨f131, f132, f133, f134, f135⟩ := clogN_run b Zr DN (b + 16) ((n + p + 1) * 16384) DN hb (by omega)
    (by omega) (by omega) hDNl (by omega) s12 H1 g12_7
  obtain ⟨s13, hs13⟩ : ∃ x : St, x = ((clogS (b + 23) (b + 16) (b + 24) (b + 25) (b + 26) (b + 7)).run s12).val :=
    ⟨_, rfl⟩
  rw [← hs13, ← hrce] at f131
  rw [← hs13] at f132 f133 f134
  -- step 14: block H
  have k13 : ∀ r, (r < b + 16 ∧ r ≠ b + 12 ∧ r ≠ b + 13 ∧ r ≠ b + 14 ∧ r ≠ b + 15) → s13.reg r = s7.reg r :=
    fun r hr => by rw [f132 r (by omega) (by omega) (by omega) (by omega), H2 r (by omega), k11 r (by omega)]
  have g13_12 : s13.reg (b + 12) = K := by
    rw [f132 _ (by omega) (by omega) (by omega) (by omega), H2 _ (by omega), f112 _ (by omega) (by omega)
      (by omega) (by omega), G4 _ (by omega) (by omega) (by omega), f91]
  have g13_14 : s13.reg (b + 14) = q := by
    rw [f132 _ (by omega) (by omega) (by omega) (by omega), H2 _ (by omega), f112 _ (by omega) (by omega)
      (by omega) (by omega), G2]
  have g13_13 : s13.reg (b + 13) = D := by
    rw [f132 _ (by omega) (by omega) (by omega) (by omega), H2 _ (by omega), f112 _ (by omega) (by omega)
      (by omega) (by omega), G1]
  have g13_15 : s13.reg (b + 15) = Kh := by rw [f132 _ (by omega) (by omega) (by omega) (by omega), H2 _ (by omega), f111]
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, a14r, o14r, c14⟩ := blkH_run b Zr DN rc p K q c D Kh L m J (P * P) hb hPP1
    (by omega) (by omega) s13 f131 (by rw [k13 _ (by omega), h1]) g13_12 g13_14 (by rw [k13 _ (by omega), A8])
    g13_13 g13_15 (by rw [k13 _ (by omega), A9]) (by rw [k13 _ (by omega), A10]) (by rw [k13 _ (by omega), A1])
    (by rw [k13 _ (by omega), A6])
  obtain ⟨s14, hs14⟩ : ∃ x : St, x = ((Prog.block (blkHL b)).run s13).val := ⟨_, rfl⟩
  rw [← hs14] at I1 I2 I3 I4 I5 I6 I7 a14r o14r
  have hval : ((Prog.seqs (numsBL b)).run s7).val = s14 := by
    rw [numsBL, seqs_val, ← hs8, seqs_val, ← hs9, seqs_val, ← hs10, seqs_val, ← hs11, seqs_val, ← hs12, seqs_val,
      ← hs13, seqs_val, ← hs14]
    rfl
  have k14 : ∀ r, (r < b + 16 ∧ r ≠ b + 12 ∧ r ≠ b + 13 ∧ r ≠ b + 14 ∧ r ≠ b + 15) → s14.reg r = s7.reg r :=
    fun r hr => by
      rw [I7 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), k13 r hr]
  rw [hval]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [k14 _ (by omega), hA.rJ]
  · rw [k14 _ (by omega), hA.rNN]
  · rw [k14 _ (by omega), hA.rW]; rfl
  · rw [k14 _ (by omega), hA.rL]
  · rw [k14 _ (by omega), hA.rm]
  · rw [k14 _ (by omega), hA.res]
  · rw [I7 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g13_14, eq]
  · rw [I1, er, pH_eq, ← eK, ← eq, ← hce, ← eD, ← eKh]; push_cast; ring
  · rw [I2]; show _ = ((1 + Prm.L n p * fieldDeg n : ℕ) : ℤ); rw [← hLe, ← hme]; push_cast; ring
  · rw [I3]; show _ = ((Prm.J n * (1 + Prm.L n p * fieldDeg n) : ℕ) : ℤ); rw [← hLe, ← hme, ← hJe]; push_cast; ring
  · rw [I4, nCh_eq, ← hLe, ← hme, ← hJe, ← hPe]; push_cast; ring
  · rw [I5, hPe]
  · rw [I6, hPe]
  · rw [k14 _ (by omega)]
  · rw [a14r, f133, a12r, f113, a10r, f93, a8r]
  · rw [o14r, f134, o12r, f114, o10r, f94, o8r]
  · rw [numsBL, seqs_cost, ← hs8, seqs_cost, ← hs9, seqs_cost, ← hs10, seqs_cost, ← hs11, seqs_cost, ← hs12,
      seqs_cost, ← hs13, seqs_cost, ← hs14]
    have z : ((Prog.seqs []).run s14).cost = 0 := rfl
    unfold cNumsB cOp cLg
    rw [← hDN, z]
    omega

theorem numsP_spec (b Zr n p : ℕ) (hb8 : 8 ≤ b) (hb : b + 64 ≤ 2 ^ Zr) (s : St) (h0 : s.reg 0 = n)
    (h1 : s.reg 1 = p) :
    NumsR b n p ((numsP b).run s).val ∧ (∀ r, r < b → ((numsP b).run s).val.reg r = s.reg r) ∧
    ((numsP b).run s).val.arr = s.arr ∧ ((numsP b).run s).val.out = s.out ∧
    ((numsP b).run s).cost ≤ cNums Zr n p := by
  obtain ⟨A1, A2, A3, A4, A5⟩ := numsA_spec b Zr n p hb8 hb s h0 h1
  obtain ⟨B1, B2, B3, B4, B5⟩ := numsB_spec b Zr n p hb8 hb _ A1 (by rw [A2 0 (by omega), h0])
    (by rw [A2 1 (by omega), h1])
  obtain ⟨e1, e2⟩ := seqs_append (numsAL b) (numsBL b) s
  rw [numsP_split, e1, e2]
  refine ⟨B1, fun r hr => by rw [B2 r hr, A2 r hr], by rw [B3, A3], by rw [B4, A4], ?_⟩
  rw [← cNums_split]
  omega

end W1gb

end IBC

end LinearQuerySynthesis

