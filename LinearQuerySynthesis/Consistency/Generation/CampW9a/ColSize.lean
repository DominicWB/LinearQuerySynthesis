import LinearQuerySynthesis.Refined.GenAsm
import LinearQuerySynthesis.Consistency.Generation.CampW9c.CoefAWf
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.ExactSize
import LinearQuerySynthesis.Refined.WireColZ
import LinearQuerySynthesis.Refined.ChanW
import LinearQuerySynthesis.Refined.WireProg

/-! Supporting definitions and lemmas (`insCost_le_sq'`, `progCost_le_sq_length'`, `xletsComp_length_size'`, `xwcirc_length_le_size'`, `phE_size_le`, `sgE_size_le_K1`, ...). -/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

/-!  ### The compiled circuit of a let-program -/

namespace XC

open SLC

/-- **One compiled instruction at a word length `W ≥ 1` costs at most `32 W²` gates.** -/
theorem insCost_le_sq' (W : ℕ) (hW : 1 ≤ W) (ins : XIns) : insCost W ins ≤ 32 * W ^ 2 := by
  have hWW : W ≤ W ^ 2 := by nlinarith
  rcases ins with (c | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, c⟩) | ⟨i, j⟩ | i
  · simp only [insCost]; omega
  · simp only [insCost]; omega
  · simp only [insCost]; omega
  · have hm := mulCostAux_le W W 0
    have e : 6 * W * W = 6 * W ^ 2 := by ring
    simp only [insCost]; omega
  · simp only [insCost]; omega
  · have e : W * (8 * W + 5) = 8 * W ^ 2 + 5 * W := by ring
    simp only [insCost]; omega
  · have hm : (W + 1) / 2 ≤ W := by omega
    have h1 : (W + 1) / 2 * (9 * ((W + 1) / 2) + 21) ≤ W * (9 * W + 21) :=
      Nat.mul_le_mul hm (by omega)
    have e : W * (9 * W + 21) = 9 * W ^ 2 + 21 * W := by ring
    simp only [insCost]; omega

/-- A compiled program at a word length `W ≥ 1` costs at most `32 W²` gates per instruction. -/
theorem progCost_le_sq_length' (W : ℕ) (hW : 1 ≤ W) :
    ∀ prog : List XIns, progCost W prog ≤ 32 * W ^ 2 * prog.length
  | [] => by simp [progCost]
  | ins :: is => by
    have h1 := insCost_le_sq' W hW ins
    have h2 := progCost_le_sq_length' W hW is
    simp only [progCost, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    rw [Nat.mul_succ]
    omega

/-- A compiled let-program has one instruction per node. -/
theorem xletsComp_length_size' : ∀ (xs : List XE) (env : ℕ → ℕ) (t k : ℕ),
    (xletsComp xs env t k).1.length = xletsSize xs
  := by
    solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.GenX.xletsComp_length, *]

/--
 **The circuit of a let-program of size `S` at a word length `W ≥ 1` has at most `2 + 32 W² S`
gates** (`XC.xwcirc_length_le_size` proof).
-/
theorem xwcirc_length_le_size' (W nIn : ℕ) (xs : List XE) (hW : 1 ≤ W) :
    (xwcirc W nIn (xletsProg nIn xs)).length ≤ 2 + 32 * W ^ 2 * xletsSize xs := by
  rw [xwcirc_length]
  have h := progCost_le_sq_length' W hW (xletsProg nIn xs)
  have hl : (xletsProg nIn xs).length = xletsSize xs := xletsComp_length_size' xs id nIn nIn
  rw [hl] at h
  omega

end XC

/-! ### The amplitude-coefficient block -/

namespace CfA

open SLC SLC.WExp XC Exec

variable (W q r Kh : ℕ)

theorem phE_size_le (px py o u : ℕ) : (phE W q r px py o u).size ≤ 20 := by
  by_cases h0 : u = 0
  · simp [phE, h0, XE.size, WExp.size]
  by_cases h1 : u = 1
  · simp [phE, h1, XE.size, WExp.size, geZ]
  by_cases h2 : u = 2
  · simp [phE, h2, XE.size, WExp.size]
  by_cases h3 : u = 3
  · simp [phE, h3, XE.size, WExp.size]
  by_cases h4 : u = 4
  · simp [phE, h4, XE.size]
  by_cases h5 : u = 5
  · simp [phE, h5, XE.size]
  by_cases h6 : u = 6
  · simp [phE, h6, XE.size, WExp.size, geZ]
  by_cases h7 : u = 7
  · simp [phE, h7, XE.size, WExp.size]
  by_cases h8 : u = 8
  · simp [phE, h8, XE.size, WExp.size]
  by_cases h9 : u = 9
  · simp [phE, h9, XE.size]
  by_cases h10 : u = 10
  · simp [phE, h10, XE.size]
  by_cases h11 : u = 11
  · simp [phE, h11, XE.size, WExp.size, geZ]
  · simp [phE, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, XE.size, WExp.size]

theorem sgE_size_le_K1 (o u : ℕ) : (sgE W q o u).size ≤ 5  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.CfA.sgE_size_le, *]


/-- **The size of the amplitude-coefficient block**: `43 q + 7 K_h + 28 r + 438` (the flag words
of `CfB.Coef`, thirteen phase words of size at most `20`, eight sign words, the parity). -/
theorem CoefA_size_K1 (pd px py pm o : ℕ) :
    xletsSize (CoefA W q r Kh pd px py pm o) ≤ 43 * q + 7 * Kh + 28 * r + 438 := by
  unfold CoefA
  simp only [xletsSize_append, xletsSize_ofFn]
  have h1 : ∑ u : Fin (nF q), (CfB.flE W q r pd o u).size ≤ 43 * q + 91 := CfB.flE_sum W q r pd o
  have h2 : ∑ u : Fin 13, (phE W q r px py o u).size ≤ 13 * 20 := by
    calc _ ≤ ∑ _u : Fin 13, 20 := Finset.sum_le_sum fun u _ => phE_size_le W q r px py o u
      _ = _ := by simp
  have h3 : ∑ u : Fin 8, (sgE W q o u).size ≤ 8 * 5 := by
    calc _ ≤ ∑ _u : Fin 8, 5 := Finset.sum_le_sum fun u _ => sgE_size_le_K1 W q o u
      _ = _ := by simp
  have h4 : xletsSize [parE q r Kh pm o] = 7 * Kh + 28 * r + 47 := by
    simp only [xletsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact _root_.LinearQuerySynthesis.Refined.CfA.parE_size q r Kh pm o
  omega

end CfA

end Refined

/-! ### The column-word block -/

namespace ClA

open SLC SLC.WExp Exec FbC ClC Refined Refined.XC

variable (C : CPar) (q r β Kh : ℕ)

theorem parE_size (o u : ℕ) : (parE C q o u).size ≤ 7 * C.K₁ + 14 * q + 30 := by
  have b1 := TmC.TPar.size_bitDot (C.sP o 0) 0 C.K₁
  have b2 := TmC.TPar.size_bitDot (C.sP o 1) C.K₁ (q + 1)
  have b3 := TmC.TPar.size_bitDot (C.sP o 3) (C.K₁ + (q + 1)) (q + 1)
  have c2 := TmC.TPar.size_bitDot (C.sP o 7) C.K₁ (q + 1)
  have c3 := TmC.TPar.size_bitDot (C.sP o 9) (C.K₁ + (q + 1)) (q + 1)
  unfold parE
  split_ifs
  · simp only [WExp.size]; omega
  · simp only [WExp.size]; omega

/-- **The size of the column-word block with amplitude-coefficient records**: the prefix of
`ClC.CPar.Col` (`letsSize_pre'`), two amplitude-coefficient blocks, two parities. -/
theorem ColA_size (pq pρ pκ pW pB o : ℕ) :
    xletsSize (ColA C q r β Kh pq pρ pκ pW pB o) ≤
      14 * C.nPre + 2 * (C.L * C.s) * (4 * C.s + 2) + 2 * (C.L * C.k) * (4 * C.s + 2) +
        13 * (3 * C.D + 10) + 2 * (43 * q + 7 * Kh + 28 * r + 438) +
        2 * (7 * C.K₁ + 14 * q + 30) := by
  unfold ColA
  simp only [xletsSize_append, TmW.xletsSize_map_e', xletsSize_ofFn]
  have h0 := C.letsSize_pre' pq pρ pκ pW pB o
  have h1 := CfA.CoefA_size_K1 C.W q r Kh (C.sP o 3) (C.sP o 4) (C.sP o 5) (C.K₁ + ClW.KR q β)
    (oC1 C o)
  have h2 := CfA.CoefA_size_K1 C.W q r Kh (C.sP o 9) (C.sP o 10) (C.sP o 11) (C.K₁ + ClW.KR q β)
    (oC2 C q o)
  have h3 : ∑ u : Fin 2, (XE.e (parE C q o u)).size ≤ 2 * (7 * C.K₁ + 14 * q + 30) := by
    calc _ ≤ ∑ _u : Fin 2, (7 * C.K₁ + 14 * q + 30) :=
          Finset.sum_le_sum fun u _ => parE_size C q o u
      _ = _ := by simp
  omega

end ClA

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin WireC

/-! ### The size of the program -/

section Size

variable (n p r : ℕ)

/-- The size bound of the block of level `i + 1`. -/
def blkAB (i : ℕ) : ℕ :=
  14 * (cP n p r 0 i).nPre + 2 * (Prm.L n p * AddrC.sL n i) * (4 * AddrC.sL n i + 2) +
    2 * (Prm.L n p * AddrC.kL n i) * (4 * AddrC.sL n i + 2) + 13 * (3 * (cP n p r 0 i).D + 10) +
    2 * (43 * Prm.qQ n p + 7 * Prm.Kh n p + 28 * r + 438) +
    2 * (7 * Prm.K₁ n p + 14 * Prm.qQ n p + 30) + 6 + 64

theorem size_selA (W i : ℕ) : (selE n p r W i).size ≤ 64 := by
  simp only [selE, kd1, kd2, DecC.size_eqE, WExp.size]
  omega

theorem xletsSize_blkW (W i : ℕ) : xletsSize (blkW n p r W i) ≤ blkAB n p r i := by
  unfold blkW
  rw [xletsSize_append, xletsSize_append]
  have h1 := ClA.ColA_size (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (pq n p r) (pρ n p r i) (KMc n p r + 2) (WireC.pW n p r i) (pB n p r i) (oCo n p r i)
  have h3 : xletsSize [XE.e (vxE n p r W i), XE.e (rhoE n p r i)] ≤ 6 := by
    simp [xletsSize, XE.size, vxE, rhoE, geZ, WExp.size]
  have h4 : xletsSize [XE.e (selE n p r W i)] ≤ 64 := by
    have := size_selA n p r W i
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have e2 : 14 * (cP n p r W i).nPre + 2 * ((cP n p r W i).L * (cP n p r W i).s) *
      (4 * (cP n p r W i).s + 2) +
      2 * ((cP n p r W i).L * (cP n p r W i).k) * (4 * (cP n p r W i).s + 2) +
      13 * (3 * (cP n p r W i).D + 10) +
      2 * (43 * Prm.qQ n p + 7 * Prm.Kh n p + 28 * r + 438) +
      2 * (7 * (cP n p r W i).K₁ + 14 * Prm.qQ n p + 30) + 6 + 64 = blkAB n p r i := rfl
  omega

theorem xletsSize_blksW (W : ℕ) :
    ∀ j, xletsSize (blksW n p r W j) ≤ ∑ i ∈ Finset.range j, blkAB n p r i
  | 0 => by simp [blksW, xletsSize]
  | j + 1 => by
    rw [blksW, xletsSize_append, Finset.sum_range_succ]
    have := xletsSize_blksW W j
    have := xletsSize_blkW n p r W j
    omega

/-- **The size of the program of the new column stage.** -/
theorem progCA_size :
    xletsSize (progCA n p r) ≤
      (3 * Prm.K₁ n p + 1) + 5 + ∑ i ∈ Finset.range (Prm.J n), blkAB n p r i + (Prm.J n + 2) := by
  unfold progCA
  rw [xletsSize_append, xletsSize_append]
  have h0 : xletsSize [XE.e (preN n p r), XE.e (preQ n p r)] = (3 * Prm.K₁ n p + 1) + 5 := by
    have e : preN n p r = WireP.fldE (KMc n p r + 5) (Prm.K₁ n p) := rfl
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e,
      WireM.fldE_size, preQ, WExp.size]
    omega
  have h1 := xletsSize_blksW n p r (WWA n p r) (Prm.J n)
  have h2 : xletsSize [XE.e (finE n p r)] = Prm.J n + 2 := by
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, finE,
      WExp.size]
    rw [DecC.size_sumF_const (c := 0) (fun _ => rfl)]
    ring
  omega

end Size

/-! ### The envelopes -/

section Envelope

variable (n p r : ℕ)

/-- `dimR` is `d₀` plus the eliminated counts. -/
theorem dimR_eq_sum (d₀ : ℕ) (s : ℕ → ℕ) :
    ∀ m, dimR d₀ s m = d₀ + ∑ i ∈ Finset.range m, s (i + 1)
  | 0 => by simp [dimR]
  | m + 1 => by rw [dimR, dimR_eq_sum d₀ s m, Finset.sum_range_succ]; ring

/-- **The eliminated counts telescope**: `Σ_{i<J} s_{i+1} = N - d₀ ≤ N`. -/
theorem sum_sL_le : ∑ i ∈ Finset.range (Prm.J n), AddrC.sL n i ≤ 2 ^ n := by
  have h := dimR_eq_sum (Prm.d₀ n) (Prm.s n) (Prm.J n)
  rw [Prm.dimR_top] at h
  simp only [AddrC.sL]
  omega

/-- **One level costs at most `5000 V N (s + 1)`**, `V = U + r`, `N = 2^n`, `s = s_{i+1}`. -/
theorem blkAB_le {i : ℕ} (hi : i < Prm.J n) :
    blkAB n p r i ≤ 5000 * (WireM.V n p r * 2 ^ n * AddrC.sL n i) +
      5000 * (WireM.V n p r * 2 ^ n) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hks : AddrC.kL n i + AddrC.sL n i ≤ 2 ^ n := AddrR.kL_le n hi
  have hK : AddrC.eK n p ≤ WireM.V n p r := by show estar (Prm.L n p) ≤ _; omega
  set V := WireM.V n p r with hVdef
  set N := 2 ^ n with hNdef
  set s := AddrC.sL n i with hsdef
  set k := AddrC.kL n i with hkdef
  set L := Prm.L n p with hLdef
  have hk : k ≤ N := by omega
  have hs : s ≤ N := by omega
  have hL' : L ≤ V := by omega
  have hV1 : 1 ≤ V := by omega
  -- the products
  have p1 : s * s ≤ V * N * s := by
    calc s * s ≤ N * s := Nat.mul_le_mul_right _ hs
      _ ≤ V * N * s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have p2 : s * k ≤ V * N * s := by
    calc s * k = k * s := Nat.mul_comm _ _
      _ ≤ N * s := Nat.mul_le_mul_right _ hk
      _ ≤ V * N * s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have p3 : s * AddrC.eK n p ≤ V * N * s := by
    calc s * AddrC.eK n p = AddrC.eK n p * s := Nat.mul_comm _ _
      _ ≤ V * s := Nat.mul_le_mul_right _ hK
      _ ≤ V * N * s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)
  have p4 : L * s ≤ V * N * s := by
    calc L * s ≤ V * s := Nat.mul_le_mul_right _ hL'
      _ ≤ V * N * s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)
  have p5 : L * k ≤ V * N := Nat.mul_le_mul hL' hk
  have p6 : L * s * s ≤ V * N * s := Nat.mul_le_mul (Nat.mul_le_mul hL' hs) le_rfl
  have p7 : L * k * s ≤ V * N * s := Nat.mul_le_mul p5 le_rfl
  have p8 : k ≤ V * N := le_trans hk (Nat.le_mul_of_pos_left _ (by omega))
  have p9 : s ≤ V * N * s := Nat.le_mul_of_pos_left _ (by positivity)
  have p10 : V ≤ V * N := Nat.le_mul_of_pos_right _ hN
  have e1 : 2 * (L * s) * (4 * s + 2) = 8 * (L * s * s) + 4 * (L * s) := by ring
  have e2 : 2 * (L * k) * (4 * s + 2) = 8 * (L * k * s) + 4 * (L * k) := by ring
  have e3 : (L + 1) * k = L * k + k := by ring
  have e4 : s * (6 * AddrC.eK n p + 2) = 6 * (s * AddrC.eK n p) + 2 * s := by ring
  unfold blkAB
  simp only [ClC.CPar.nPre, ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE, ClC.CPar.oF, ClC.CPar.oP,
    ClC.CPar.oM, ClC.CPar.oG, ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ, ClC.CPar.oCs, ClC.CPar.oDs,
    ClC.CPar.nA, ClC.CPar.d, ClC.CPar.D, ClC.CPar.nZ, cP]
  rw [← hsdef, ← hkdef, ← hLdef, e1, e2, e3, e4]
  omega

/-- **The program of the new column stage has size at most `5000 V N (N + J) + 4 V + J`.** -/
theorem progCA_size_le :
    xletsSize (progCA n p r) ≤
      5000 * (WireM.V n p r * 2 ^ n * 2 ^ n) + 5000 * (WireM.V n p r * 2 ^ n * Prm.J n) +
        4 * WireM.V n p r + Prm.J n := by
  have h0 := progCA_size n p r
  have h1 : ∑ i ∈ Finset.range (Prm.J n), blkAB n p r i ≤
      ∑ i ∈ Finset.range (Prm.J n), (5000 * (WireM.V n p r * 2 ^ n * AddrC.sL n i) +
        5000 * (WireM.V n p r * 2 ^ n)) :=
    Finset.sum_le_sum fun i hi => blkAB_le n p r (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, smul_eq_mul] at h1
  have h2 := sum_sL_le n
  have h3 : WireM.V n p r * 2 ^ n * ∑ i ∈ Finset.range (Prm.J n), AddrC.sL n i ≤
      WireM.V n p r * 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ h2
  have h4 : Prm.J n * (5000 * (WireM.V n p r * 2 ^ n)) =
      5000 * (WireM.V n p r * 2 ^ n * Prm.J n) := by ring
  have hVb := WireM.V_big n p r
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  omega

/-- **The word length of the new column stage is at most `1000 V`** (linear: no
`(prec + 3)(b_B + 1)`). -/
theorem WWA_le : WWA n p r ≤ 1000 * WireM.V n p r := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hjw := WireP.jW_le (n := n)
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hK2 := K2w_le n p r
  unfold WWA VW
  simp only [AW, eScW]
  omega

/-- `V ≤ 49250 (n + p + 1)` at the channel precision `rCh`. -/
theorem V_ch_le : WireM.V n p (RS.rCh n p) ≤ 49250 * (n + p + 1) := by
  have hV : WireM.V n p (RS.rCh n p) = GateX.U n p + RS.rCh n p := rfl
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hc : Nat.clog 2 (16384 * (n + p + 1)) ≤ 16384 * (n + p + 1) :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hr : RS.rCh n p = p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) := rfl
  omega

end Envelope

/-! ### The table form -/

/--
 From a word length `O(n + p + 1)` and a program size `O(N² (N + p))` to `S_{A.2}` (as
`UC3.table_of`, with the constant of the word length as a parameter).
-/
theorem table_of' {n p W S G cW c : ℕ} (hW : W ≤ cW * (n + p + 1))
    (hG : G ≤ 2 + 32 * W ^ 2 * S) (hS : S ≤ c * ((2 ^ n * 2 ^ n) * (2 ^ n + p))) :
    G ≤ (32 * cW ^ 2 * c + 2) * ((2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2) := by
  have hW2 : W ^ 2 ≤ cW ^ 2 * (n + p + 1) ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hW 2
  generalize hY : (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 = Y
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have h1 : 32 * W ^ 2 * S ≤ (32 * cW ^ 2 * c) * Y := by
    calc 32 * W ^ 2 * S ≤ 32 * (cW ^ 2 * (n + p + 1) ^ 2) *
          (c * ((2 ^ n * 2 ^ n) * (2 ^ n + p))) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW2) hS
      _ = (32 * cW ^ 2 * c) * ((2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2) := by ring
      _ = (32 * cW ^ 2 * c) * Y := by rw [hY]
  rw [Nat.add_mul]
  omega

/-- The program size at `rCh` in the form `c N² (N + p)`. -/
theorem progCA_size_ch (n p : ℕ) :
    xletsSize (progCA n p (RS.rCh n p)) ≤ 100000000000 * ((2 ^ n * 2 ^ n) * (2 ^ n + p)) := by
  have h0 := progCA_size_le n p (RS.rCh n p)
  have hV := V_ch_le n p
  have hJ : Prm.J n ≤ 180 * n := Prm.J_le n
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  set N := 2 ^ n with hN
  set V := WireM.V n p (RS.rCh n p) with hVd
  have hN1 : 1 ≤ N := by omega
  have hVN : V ≤ 49250 * (N + p) := by omega
  have hJN : Prm.J n ≤ 180 * N := by omega
  have a1 : V * N * N ≤ 49250 * (N * N * (N + p)) := by
    calc V * N * N ≤ (49250 * (N + p)) * N * N := by gcongr
      _ = 49250 * (N * N * (N + p)) := by ring
  have a2 : V * N * Prm.J n ≤ 180 * 49250 * (N * N * (N + p)) := by
    calc V * N * Prm.J n ≤ (49250 * (N + p)) * N * (180 * N) := by gcongr
      _ = 180 * 49250 * (N * N * (N + p)) := by ring
  have a3 : N + p ≤ N * N * (N + p) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have a4 : N ≤ N * N * (N + p) :=
    le_trans (by omega : N ≤ N + p) a3
  omega

/-- The word length at `rCh` in the form `c (n + p + 1)`. -/
theorem WWA_ch (n p : ℕ) : WWA n p (RS.rCh n p) ≤ 49250000 * (n + p + 1) := by
  have h1 := WWA_le n p (RS.rCh n p)
  have h2 := V_ch_le n p
  omega

/-- The explicit constant of the column stage's table bound. -/
def KC : ℕ := 32 * 49250000 ^ 2 * 100000000000 + 2

/-- **The column stage in table form, pointwise with an explicit constant, for every `n`**
(stronger than the target `WireBA.colSlotA_table`: no `1 ≤ n`, the constant explicit):
`(circCA n p (rCh n p)).length ≤ KC · N² (N + p) (n + p + 1)²`. -/
theorem circCA_length_le_ch (n p : ℕ) :
    (circCA n p (RS.rCh n p)).length ≤ KC * ((2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2) := by
  have hW1 : 1 ≤ WWA n p (RS.rCh n p) := by unfold WWA; omega
  exact table_of' (WWA_ch n p)
    (XC.xwcirc_length_le_size' _ _ _ hW1) (progCA_size_ch n p)

end WireCA

end Refined

end LinearQuerySynthesis

