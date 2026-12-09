import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RowsValue
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR
open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin OracleRecords RecordRoot RecursiveSchedule RecordDispatchStage BodyTwin

attribute [-instance] Refined.instEnumPiFin
noncomputable section

structure Inputs where
  C₀ : ℕ
  n : ℕ
  p : ℕ
  i : ℕ
  b : ℕ

namespace Inputs
abbrev C (x : Inputs) := final x.C₀ x.n x.p
abbrev U (x : Inputs) := AssembledBit.W x.C
abbrev width (x : Inputs) := RecordRowKinds.W x.C x.i (SubcubicFile.rowQ x.n x.p)
abbrev dm (x : Inputs) := cfgPairs x.C x.i
abbrev nums (x : Inputs) := encL (rowNums x.C₀ x.n x.p x.i)
abbrev reg (x : Inputs) := (List.range x.U).map fun i => 2 + x.U + i
abbrev args (x : Inputs) := partArgs x.C₀ x.n x.p x.i x.b
abbrev e30 (x : Inputs) (aN : ℕ) : List ℤ := x.args ++ [(x.nums.length : ℤ), ((aN + x.nums.length : ℕ) : ℤ), (aN : ℤ)]
abbrev e31 (x : Inputs) (aN : ℕ) : List ℤ := x.e30 aN ++ [((2 + x.U : ℕ) : ℤ)]
abbrev e34 (x : Inputs) (aN aR : ℕ) : List ℤ :=
  x.e31 aN ++ [((encL x.reg).length : ℤ), ((aR + (encL x.reg).length : ℕ) : ℤ), (aR : ℤ)]
abbrev e35 (x : Inputs) (aN aR : ℕ) : List ℤ := x.e34 aN aR ++ [((aN + 2 : ℕ) : ℤ)]
abbrev e36 (x : Inputs) (aN aR : ℕ) : List ℤ := x.e35 aN aR ++ [((x.C.L + 2 : ℕ) : ℤ)]
abbrev Q1 (x : Inputs) (aN : ℕ) (m : Mem) : Prop := True ∧ HeapAt m aN x.nums
abbrev Q2 (x : Inputs) (aN aR : ℕ) (m : Mem) : Prop := x.Q1 aN m ∧ HeapAt m aR (encL x.reg)

theorem suffix (x : Inputs) {aN : ℕ} {m : Mem} (h : HeapAt m aN x.nums) :
    HeapAt m (aN + 2) (encL x.dm) := by
  have h' : HeapAt m aN (encL [x.width, RecordRowKinds.A x.C] ++ encL x.dm) := by
    simpa only [nums, rowNums, encL, List.map_append, dm, cfgPairs, pairs, C, width] using h
  exact TW5.heapAt_drop h'

theorem nums2 (x : Inputs) : 2 ≤ x.nums.length := by change 2 ≤ (List.map _ (([x.width, RecordRowKinds.A x.C] : List ℕ) ++ x.dm)).length; simp only [List.length_map,List.length_append,List.length_cons,List.length_nil]; omega

theorem reg_length (x : Inputs) : x.reg.length = x.U := by simp [reg]

theorem reg_real (x : Inputs) (hReg : regPins_eq_statement) :
    x.reg = RecordRowKinds.regPins x.C (exponent x.C₀ x.n x.p) x.i :=
  (hReg _ _ _).symm
end Inputs

abbrev fixed {k : ℕ} (T : LProg) (ys : List ℤ) (Q : Mem → Prop) (u : List ℤ) (W B : ℕ) :=
  IsTwin T k (fun xs m => xs = ys ∧ Q m) (fun _ _ => u) (fun _ => W) (fun _ => B)

theorem pre_spec (x : Inputs) {TN TA rest : LProg} {N A R B : ℕ} {out : List ℤ}
    (hn : fixed (k := 27) TN x.args (fun _ => True) x.nums N B)
    (ha : fixed (k := 3) TA [((2 + x.U : ℕ) : ℤ), (1 : ℤ), (x.U : ℤ)] (fun _ => True) (encL x.reg) A B)
    (hlen : (2+x.U).size ≤ B) (hcnt : (x.C.L+2).size ≤ B) (hlit : 1 ≤ B)
    (hr : ∀ aN aR, fixed (k := 36) rest (x.e36 aN aR) (x.Q2 aN aR) out R B) :
    fixed (k := 27) (pre27 TN TA rest) x.args (fun _ => True) out (8*N + 8*A + R + 23) B := by
  unfold pre27
  refine mono_K (mat_K (xs₀ := x.args) (Wb := 1+(8*A+(1+(1+R))+10)) (show x.args.length = 27 from rfl)
    (stableH_const True) x.e30 hn (fun _ => rfl) ?_) (by omega) le_rfl
  intro aN
  refine bind_K (xs₀ := x.e30 aN) (k := 30) .add (a := .lit 2) (b := .var 19)
    (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((2 + x.U : ℕ) : ℤ)) (by rfl)
    (fun Z hZ => fitN le_rfl (hlen.trans hZ)) rfl ?_
  have hat : fixed (k := 31) (affC TA) (x.e31 aN) (x.Q1 aN) (encL x.reg) A B := by
    apply callP ha rfl (by simp [Atom.WS])
    · rintro ys rfl
      rfl
    · intro m hm
      trivial
    · exact le_rfl
    · intro Z hZ a h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      have hpow : 2^1 ≤ 2^Z := Nat.pow_le_pow_right (by decide) (hlit.trans hZ)
      rcases h with rfl | rfl | rfl <;> simp [Atom.Lit]
      omega
  refine mat_K (xs₀ := x.e31 aN) (show (x.e31 aN).length = 31 from rfl)
    (stableH_and (stableH_const True) (stableH_heapAt _ _)) (x.e34 aN) hat (fun _ => rfl) ?_
  intro aR
  refine bind_KM (k := 34) (xs₀ := x.e34 aN aR) .add (a := .var 29) (b := .lit 2)
    (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((aN+2 : ℕ) : ℤ)) (by rfl)
    (fun Z m hq hZ hm => ?_) rfl ?_
  · have h1 := hq.1.2.1
    have h2 := hm.2.2.2
    have h3 := x.nums2
    rw [natAbs_nat]
    omega
  · exact bind_K (k := 35) (xs₀ := x.e35 aN aR) .add (a := .var 3) (b := .lit 2)
      (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((x.C.L+2 : ℕ) : ℤ)) (by rfl)
      (fun Z hZ => fitN le_rfl (hcnt.trans hZ)) rfl (hr aN aR)
end
end LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR
