import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Code

set_option autoImplicit false

/-!
# Machine toolkit for the constant program

State updates, the run of each instruction shorthand (by definition), a uniform charge `U R V` per
instruction whose names have size `≤ R` and operands size `≤ V`, footprints (`kR`, `kA`, `kO`: a register,
an array, the tape never written), and the indexed loop rule `iter_idx` (a charge per round index).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC

/-! ## States -/

@[simp] theorem sR_self (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).reg r = x  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, *]
theorem sR_ne (s : St) {r j : ℕ} (x : ℤ) (h : j ≠ r) : (s.setReg r x).reg j = s.reg j  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, *]
@[simp] theorem sR_arr (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).arr = s.arr  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, *]
@[simp] theorem sR_out (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).out = s.out  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, *]
@[simp] theorem sA_reg : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr
@[simp] theorem sA_out : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr
theorem sA_self_ne (s : St) (A : ℕ) {i j : ℕ} (x : ℤ) (h : j ≠ i) :
    (s.setArr A i x).arr A j = s.arr A j := by
  simp [St.setArr, Function.update_of_ne h]
@[simp] theorem sA_self : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self :=
  @_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self

/-! ## Runs of the shorthands -/

theorem mvR_run (d x : ℕ) (s : St) :
    (mvR d x).run s = ⟨s.setReg d (s.reg x), acc x (s.reg x) + acc d (s.reg x)⟩ := rfl
theorem mvI_run (d : ℕ) (k : ℤ) (s : St) :
    (mvI d k).run s = ⟨s.setReg d k, (k.natAbs.size + 1) + acc d k⟩ := rfl
theorem opR_run (o : Op) (d x y : ℕ) (s : St) :
    (opR o d x y).run s = ⟨s.setReg d (o.app (s.reg x) (s.reg y)),
      acc x (s.reg x) + acc y (s.reg y) + cI (s.reg x) (s.reg y) + acc d (o.app (s.reg x) (s.reg y))⟩ := rfl
theorem opI_run (o : Op) (d x : ℕ) (k : ℤ) (s : St) :
    (opI o d x k).run s = ⟨s.setReg d (o.app (s.reg x) k),
      acc x (s.reg x) + (k.natAbs.size + 1) + cI (s.reg x) k + acc d (o.app (s.reg x) k)⟩ := rfl
theorem opIR_run (o : Op) (d : ℕ) (k : ℤ) (y : ℕ) (s : St) :
    (opIR o d k y).run s = ⟨s.setReg d (o.app k (s.reg y)),
      (k.natAbs.size + 1) + acc y (s.reg y) + cI k (s.reg y) + acc d (o.app k (s.reg y))⟩ := rfl
theorem rdA_run (d A r : ℕ) (s : St) :
    (rdA d A r).run s = ⟨s.setReg d (s.arr A (s.reg r).toNat),
      acc r (s.reg r) + (A.size + acc (s.reg r).toNat (s.arr A (s.reg r).toNat)) +
        acc d (s.arr A (s.reg r).toNat)⟩ := rfl
theorem wrA_run (A r x : ℕ) (s : St) :
    (wrA A r x).run s = ⟨s.setArr A (s.reg r).toNat (s.reg x),
      acc x (s.reg x) + (acc r (s.reg r) + (A.size + acc (s.reg r).toNat (s.reg x)))⟩ := rfl

theorem seqs_val (p : Prog) (ps : List Prog) (s : St) :
    ((Prog.seqs (p :: ps)).run s).val = ((Prog.seqs ps).run (p.run s).val).val := rfl
theorem seqs_cost (p : Prog) (ps : List Prog) (s : St) :
    ((Prog.seqs (p :: ps)).run s).cost = (p.run s).cost + ((Prog.seqs ps).run (p.run s).val).cost := rfl
@[simp] theorem seqs_nil_val (s : St) : ((Prog.seqs []).run s).val = s := rfl
@[simp] theorem seqs_nil_cost (s : St) : ((Prog.seqs []).run s).cost = 0 := rfl

theorem ite_pos (g : ℕ) (p q : Prog) (s : St) (h : s.reg g ≠ 0) :
    (Prog.ite (.reg g) p q).run s = ⟨(p.run s).val, acc g (s.reg g) + 1 + (p.run s).cost⟩ :=
  run_ite_pos (.reg g) p q s h

theorem ite_neg (g : ℕ) (p q : Prog) (s : St) (h : s.reg g = 0) :
    (Prog.ite (.reg g) p q).run s = ⟨(q.run s).val, acc g (s.reg g) + 1 + (q.run s).cost⟩ :=
  run_ite_neg (.reg g) p q s (by simpa [Arg.val] using h)

theorem rep_val (n : ℕ) (p : Prog) (s : St) :
    ((Prog.rep (.reg n) p).run s).val = (iter p.run (cN (s.reg n).toNat 1) (s.reg n).toNat s).val := rfl
theorem rep_cost (n : ℕ) (p : Prog) (s : St) :
    ((Prog.rep (.reg n) p).run s).cost =
      acc n (s.reg n) + 1 + (iter p.run (cN (s.reg n).toNat 1) (s.reg n).toNat s).cost := rfl

/-! ## Charges -/

/-- The uniform charge of one instruction (names of size `≤ R`, operands of size `≤ V`). -/
def U (R V : ℕ) : ℕ := 16 * (R + V + 1) ^ 2

theorem U_mono {R R' V V' : ℕ} (h1 : R ≤ R') (h2 : V ≤ V') : U R V ≤ U R' V' := by
  unfold U; gcongr

theorem op_le (o : Op) (x y : ℤ) : (o.app x y).natAbs ≤ (x.natAbs + 1) * (y.natAbs + 1) := by
  have hx := Nat.zero_le x.natAbs
  have hy := Nat.zero_le y.natAbs
  cases o with
  | add => have := Int.natAbs_add_le x y; simp only [Op.app]; nlinarith
  | sub => have := Int.natAbs_sub_le x y; simp only [Op.app]; nlinarith
  | mul => simp only [Op.app, Int.natAbs_mul]; nlinarith
  | div => have := Int.natAbs_ediv_le_natAbs x y; simp only [Op.app]; nlinarith
  | mod =>
    simp only [Op.app]
    by_cases h0 : y = 0
    · subst h0; simp only [Int.emod_zero]; nlinarith
    · have h1 := Int.emod_nonneg x h0
      have h2 := Int.emod_lt x h0
      have : (x % y).natAbs < y.natAbs := by omega
      nlinarith
  | monus =>
    simp only [Op.app]
    have := Int.natAbs_sub_le x y
    rcases le_total (x - y) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]; nlinarith
  | lt =>
    simp only [Op.app]; split
    · simp only [Int.natAbs_one]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    · simp only [Int.natAbs_zero]; exact Nat.zero_le _
  | le =>
    simp only [Op.app]; split
    · simp only [Int.natAbs_one]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    · simp only [Int.natAbs_zero]; exact Nat.zero_le _
  | eq =>
    simp only [Op.app]; split
    · simp only [Int.natAbs_one]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    · simp only [Int.natAbs_zero]; exact Nat.zero_le _

theorem op_size (o : Op) (x y : ℤ) :
    (o.app x y).natAbs.size ≤ x.natAbs.size + y.natAbs.size + 1 := by
  apply Nat.size_le.2
  have h1 : x.natAbs + 1 ≤ 2 ^ x.natAbs.size := Nat.lt_size_self _
  have h2 : y.natAbs + 1 ≤ 2 ^ y.natAbs.size := Nat.lt_size_self _
  have h3 := op_le o x y
  have h4 : (x.natAbs + 1) * (y.natAbs + 1) ≤ 2 ^ x.natAbs.size * 2 ^ y.natAbs.size := Nat.mul_le_mul h1 h2
  rw [pow_succ, pow_add]
  have : 0 < 2 ^ x.natAbs.size * 2 ^ y.natAbs.size := by positivity
  omega

theorem toNat_size_le (z : ℤ) : z.toNat.size ≤ z.natAbs.size := Nat.size_le_size (by omega)

section Costs

variable {R V : ℕ} {s : St}

theorem mvR_cost {d x : ℕ} (hd : d.size ≤ R) (hx : x.size ≤ R) (hv : (s.reg x).natAbs.size ≤ V) :
    ((mvR d x).run s).cost ≤ U R V := by
  rw [mvR_run]; simp only [acc, U]; nlinarith

theorem mvI_cost {d : ℕ} {k : ℤ} (hd : d.size ≤ R) (hk : k.natAbs.size ≤ V) :
    ((mvI d k).run s).cost ≤ U R V := by
  rw [mvI_run]; simp only [acc, U]; nlinarith

theorem opR_cost {o : Op} {d x y : ℕ} (hd : d.size ≤ R) (hx : x.size ≤ R) (hy : y.size ≤ R)
    (hvx : (s.reg x).natAbs.size ≤ V) (hvy : (s.reg y).natAbs.size ≤ V) : ((opR o d x y).run s).cost ≤ U R V := by
  rw [opR_run]
  have := op_size o (s.reg x) (s.reg y)
  simp only [acc, U, cI, cN]; nlinarith

theorem opI_cost {o : Op} {d x : ℕ} {k : ℤ} (hd : d.size ≤ R) (hx : x.size ≤ R)
    (hvx : (s.reg x).natAbs.size ≤ V) (hk : k.natAbs.size ≤ V) : ((opI o d x k).run s).cost ≤ U R V := by
  rw [opI_run]
  have := op_size o (s.reg x) k
  simp only [acc, U, cI, cN]; nlinarith

theorem opIR_cost {o : Op} {d y : ℕ} {k : ℤ} (hd : d.size ≤ R) (hy : y.size ≤ R)
    (hk : k.natAbs.size ≤ V) (hvy : (s.reg y).natAbs.size ≤ V) : ((opIR o d k y).run s).cost ≤ U R V := by
  rw [opIR_run]
  have := op_size o k (s.reg y)
  simp only [acc, U, cI, cN]; nlinarith

theorem rdA_cost {d A r : ℕ} (hd : d.size ≤ R) (hA : A.size ≤ R) (hr : r.size ≤ R)
    (hvr : (s.reg r).natAbs.size ≤ V) (hv : (s.arr A (s.reg r).toNat).natAbs.size ≤ V) :
    ((rdA d A r).run s).cost ≤ U R V := by
  rw [rdA_run]
  have := toNat_size_le (s.reg r)
  simp only [acc, U]; nlinarith

theorem wrA_cost {A r x : ℕ} (hA : A.size ≤ R) (hr : r.size ≤ R) (hx : x.size ≤ R)
    (hvr : (s.reg r).natAbs.size ≤ V) (hvx : (s.reg x).natAbs.size ≤ V) :
    ((wrA A r x).run s).cost ≤ U R V := by
  rw [wrA_run]
  have := toNat_size_le (s.reg r)
  simp only [acc, U]; nlinarith

theorem acc_le_U {g : ℕ} (hg : g.size ≤ R) (hv : (s.reg g).natAbs.size ≤ V) : acc g (s.reg g) + 1 ≤ U R V := by
  simp only [acc, U]; nlinarith

theorem cN_le_U {n : ℕ} (hn : n.size ≤ V) : cN n 1 ≤ U R V := by
  simp only [cN, U, Nat.size_one]
  calc 4 * (n.size + 1 + 1) ^ 2 ≤ 4 * (2 * (R + V + 1)) ^ 2 := by gcongr; omega
    _ = 16 * (R + V + 1) ^ 2 := by ring

end Costs

/-! ## Footprints -/

/-- `P` never writes register `j`. -/
def kR (j : ℕ) : Prog → Prop
  | .ins (.mov (.reg d) _) => d ≠ j
  | .ins (.mov (.idx _ _) _) => True
  | .ins (.op _ (.reg d) _ _) => d ≠ j
  | .ins (.op _ (.idx _ _) _ _) => True
  | .ins (.emit _ _) => True
  | .skip => True
  | .seq p q => kR j p ∧ kR j q
  | .ite _ p q => kR j p ∧ kR j q
  | .rep _ p => kR j p

/-- `P` never writes array `A`. -/
def kA (A : ℕ) : Prog → Prop
  | .ins (.mov (.reg _) _) => True
  | .ins (.mov (.idx B _) _) => B ≠ A
  | .ins (.op _ (.reg _) _ _) => True
  | .ins (.op _ (.idx B _) _ _) => B ≠ A
  | .ins (.emit _ _) => True
  | .skip => True
  | .seq p q => kA A p ∧ kA A q
  | .ite _ p q => kA A p ∧ kA A q
  | .rep _ p => kA A p

/-- `P` never writes the tape. -/
def kO : Prog → Prop
  | .ins (.emit _ _) => False
  | .ins (.mov _ _) => True
  | .ins (.op _ _ _ _) => True
  | .skip => True
  | .seq p q => kO p ∧ kO q
  | .ite _ p q => kO p ∧ kO q
  | .rep _ p => kO p

theorem iter_keep (f : St → Cnt St) (c : ℕ) (Q : St → Prop) (h : ∀ s, Q s → Q (f s).val) :
    ∀ (m : ℕ) (s : St), Q s → Q (iter f c m s).val
  | 0, _, hs => hs
  | m + 1, s, hs => iter_keep f c Q h m _ (h s hs)

theorem run_kR (j : ℕ) : ∀ (P : Prog), kR j P → ∀ s, (P.run s).val.reg j = s.reg j
  | .ins (.mov (.reg d) x), h, s => sR_ne s _ (Ne.symm h)
  | .ins (.mov (.idx _ _) _), _, _ => rfl
  | .ins (.op o (.reg d) x y), h, s => sR_ne s _ (Ne.symm h)
  | .ins (.op _ (.idx _ _) _ _), _, _ => rfl
  | .ins (.emit _ _), _, _ => rfl
  | .skip, _, _ => rfl
  | .seq p q, h, s => by rw [run_seq_val, run_kR j q h.2, run_kR j p h.1]
  | .ite c p q, h, s => by
    simp only [Prog.run]; split
    · exact run_kR j p h.1 s
    · exact run_kR j q h.2 s
  | .rep k p, h, s => by
    rw [run_rep_val]
    exact iter_keep _ _ (fun t => t.reg j = s.reg j) (fun t ht => (run_kR j p h t).trans ht) _ _ rfl

theorem run_kA (A : ℕ) : ∀ (P : Prog), kA A P → ∀ s, (P.run s).val.arr A = s.arr A
  | .ins (.mov (.reg _) _), _, _ => rfl
  | .ins (.mov (.idx B r) x), h, s => _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other s _ _ (Ne.symm h)
  | .ins (.op _ (.reg _) _ _), _, _ => rfl
  | .ins (.op o (.idx B r) x y), h, s => _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other s _ _ (Ne.symm h)
  | .ins (.emit _ _), _, _ => rfl
  | .skip, _, _ => rfl
  | .seq p q, h, s => by rw [run_seq_val, run_kA A q h.2, run_kA A p h.1]
  | .ite c p q, h, s => by
    simp only [Prog.run]; split
    · exact run_kA A p h.1 s
    · exact run_kA A q h.2 s
  | .rep k p, h, s => by
    rw [run_rep_val]
    exact iter_keep _ _ (fun t => t.arr A = s.arr A) (fun t ht => (run_kA A p h t).trans ht) _ _ rfl

theorem run_kO : ∀ (P : Prog), kO P → ∀ s, (P.run s).val.out = s.out
  | .ins (.mov (.reg _) _), _, _ => rfl
  | .ins (.mov (.idx _ _) _), _, _ => rfl
  | .ins (.op _ (.reg _) _ _), _, _ => rfl
  | .ins (.op _ (.idx _ _) _ _), _, _ => rfl
  | .ins (.emit _ _), h, _ => h.elim
  | .skip, _, _ => rfl
  | .seq p q, h, s => by rw [run_seq_val, run_kO q h.2, run_kO p h.1]
  | .ite c p q, h, s => by
    simp only [Prog.run]; split
    · exact run_kO p h.1 s
    · exact run_kO q h.2 s
  | .rep k p, h, s => by
    rw [run_rep_val]
    exact iter_keep _ _ (fun t => t.out = s.out) (fun t ht => (run_kO p h t).trans ht) _ _ rfl

/-! ## Loops -/

/-- **The indexed loop rule**: round `j` (counted from `i`) keeps the invariant at a charge `g j`. -/
theorem iter_idx (f : St → Cnt St) (c : ℕ) (I : ℕ → St → Prop) (g : ℕ → ℕ) :
    ∀ (m i : ℕ) (s : St), I i s →
      (∀ j t, i ≤ j → j < i + m → I j t → I (j + 1) (f t).val ∧ (f t).cost ≤ g j) →
      I (i + m) (iter f c m s).val ∧ (iter f c m s).cost ≤ ∑ j ∈ Finset.range m, (c + g (i + j))
  | 0, i, s, hs, _ => ⟨by rw [Nat.add_zero]; exact hs, by simp [iter]⟩
  | m + 1, i, s, hs, h => by
    obtain ⟨h1, h2⟩ := h i s le_rfl (by omega) hs
    obtain ⟨i1, i2⟩ := iter_idx f c I g m (i + 1) _ h1 (fun j t hj1 hj2 ht => h j t (by omega) (by omega) ht)
    refine ⟨by rw [iter_succ_val, show i + (m + 1) = i + 1 + m by omega]; exact i1, ?_⟩
    rw [iter_succ_cost, Finset.sum_range_succ']
    have e : ∑ j ∈ Finset.range m, (c + g (i + (j + 1))) = ∑ j ∈ Finset.range m, (c + g (i + 1 + j)) :=
      Finset.sum_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega]
    rw [e]
    have h0 : g (i + 0) = g i := by rw [Nat.add_zero]
    omega

theorem sum_const_le (m c X : ℕ) : ∑ _j ∈ Finset.range m, (c + X) = m * (c + X) := by
  simp [Finset.sum_const, Finset.card_range]

theorem sum_ite_le (m T X : ℕ) :
    ∑ j ∈ Finset.range m, (if j ≤ T then X else 0) ≤ (T + 1) * X := by
  rw [← Finset.sum_filter]
  calc ∑ j ∈ (Finset.range m).filter (· ≤ T), X ≤ ∑ j ∈ Finset.range (T + 1), X := by
        apply Finset.sum_le_sum_of_subset
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        omega
    _ = (T + 1) * X := by simp

theorem sum_two_pow_lt (n : ℕ) : ∑ j ∈ Finset.range n, 2 ^ j < 2 ^ n  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Exec.sum_two_pow_lt, *]

end CstW12a

end IBC

end LinearQuerySynthesis
