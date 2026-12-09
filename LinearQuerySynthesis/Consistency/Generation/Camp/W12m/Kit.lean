import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Gen.Asm
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.SchedB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEvalStmt
import LinearQuerySynthesis.Gen.AERefl

set_option autoImplicit false

/-!
* `HT`: a time-bounded triple on one state predicate, with `HT.seq`, `HT.mono`, `HT.of_triple`;
* **`rep_spec`**: a counted loop from an invariant indexed by the iterations done, explicit time;
* **`wrRegs_spec`**: registers `d, …, d + m - 1` into cells `0, …, m - 1` of an array;
* **`powW_spec`**: the table `AsmT.powL len` (`2^i` by doubling) into an array;
* **`clrW_spec`**: cells `0, …, len - 1` of an array set to zero;
* **`movR_spec`**, **`rdA_spec`**, **`wrA_spec`**: one move, one read and one write of a cell.

Every time is explicit (no hidden constant).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12m

open Exec Gen W1jB

/-! ### State lemmas -/

theorem itT {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]
theorem itF {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by simp [h]


@[simp] theorem setReg_reg_self : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same


@[simp] theorem setReg_arr : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr
@[simp] theorem setReg_out : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out
@[simp] theorem setArr_reg : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr
@[simp] theorem setArr_out : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr

theorem setArr_arr_self (s : St) (A i : ℕ) (x : ℤ) (j : ℕ) :
    (s.setArr A i x).arr A j = if j = i then x else s.arr A j := by
  simp only [St.setArr, Function.update_self]
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h, itF h]


/-! ### Triples on one state predicate -/

/-- From every state meeting `pre`, `P` reaches a state meeting `post` within `c`. -/
def HT (pre : St → Prop) (P : Prog) (post : St → Prop) (c : ℕ) : Prop :=
  ∀ s, pre s → post (P.run s).val ∧ (P.run s).cost ≤ c

theorem HT.seq {pre mid post : St → Prop} {P Q : Prog} {c₁ c₂ : ℕ} (h₁ : HT pre P mid c₁)
    (h₂ : HT mid Q post c₂) : HT pre (.seq P Q) post (c₁ + c₂) := by
  intro s hs
  obtain ⟨a1, a2⟩ := h₁ s hs
  obtain ⟨b1, b2⟩ := h₂ _ a1
  exact ⟨b1, by rw [run_seq_cost]; omega⟩

theorem HT.mono {pre pre' post post' : St → Prop} {P : Prog} {c c' : ℕ} (h : HT pre P post c)
    (hpre : ∀ s, pre' s → pre s) (hpost : ∀ s, post s → post' s) (hc : c ≤ c') : HT pre' P post' c' :=
  fun s hs => ⟨hpost _ (h s (hpre s hs)).1, (h s (hpre s hs)).2.trans hc⟩

theorem HT.of_triple {pre : St → Prop} {P : Prog} {post : St → St → Prop} {c : ℕ}
    (h : Triple pre P post c) {pre' post' : St → Prop} (hpre : ∀ s, pre' s → pre s)
    (hpost : ∀ s s', pre' s → post s s' → post' s') : HT pre' P post' c :=
  fun s hs => ⟨hpost s _ hs (h s (hpre s hs)).1, (h s (hpre s hs)).2⟩

theorem HT.of_fun {pre post : St → Prop} {P : Prog} {c : ℕ}
    (h : ∀ s, pre s → post (P.run s).val ∧ (P.run s).cost ≤ c) : HT pre P post c := h

theorem HT.skip {pre : St → Prop} : HT pre .skip pre 0 := fun _ hs => ⟨hs, le_rfl⟩

/-! ### Charges -/

theorem size_lt' {x Z : ℕ} (h : x < 2 ^ Z) : x.size ≤ Z  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Dense.size_le_of_lt, *]

theorem natAbs_cast_lt {m D : ℕ} (h : m < 2 ^ D) : ((m : ℤ)).natAbs < 2 ^ D  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1y.natAbs_cast_lt, *]

theorem one_lt_two_pow' {Z : ℕ} (h : 1 ≤ Z) : 1 < 2 ^ Z  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.one_lt_two_pow, *]

/-! ### Single instructions -/



theorem run_movAR (A jr r : ℕ) (s : St) :
    (Prog.ins (.mov (.idx A jr) (.reg r))).run s =
      ⟨s.setArr A (s.reg jr).toNat (s.reg r),
        acc r (s.reg r) + (acc jr (s.reg jr) + (A.size + acc (s.reg jr).toNat (s.reg r)))⟩ := rfl

theorem run_movAI (A jr : ℕ) (k : ℤ) (s : St) :
    (Prog.ins (.mov (.idx A jr) (.imm k))).run s =
      ⟨s.setArr A (s.reg jr).toNat k,
        k.natAbs.size + 1 + (acc jr (s.reg jr) + (A.size + acc (s.reg jr).toNat k))⟩ := rfl

theorem run_movRA (d A jr : ℕ) (s : St) :
    (Prog.ins (.mov (.reg d) (.idx A jr))).run s =
      ⟨s.setReg d (s.arr A (s.reg jr).toNat),
        acc jr (s.reg jr) + (A.size + acc (s.reg jr).toNat (s.arr A (s.reg jr).toNat)) +
          acc d (s.arr A (s.reg jr).toNat)⟩ := rfl



/-- **One move between registers.** -/
theorem movR_spec (d r Zi D : ℕ) (hd : d < 2 ^ Zi) (hr : r < 2 ^ Zi) (s : St) (hv : (s.reg r).natAbs < 2 ^ D) :
    ((Prog.ins (.mov (.reg d) (.reg r))).run s).val = s.setReg d (s.reg r) ∧
      ((Prog.ins (.mov (.reg d) (.reg r))).run s).cost ≤ 2 * (Zi + D + 1) := by
  rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR]
  refine ⟨rfl, ?_⟩
  have := acc_le hr hv; have := acc_le hd hv
  dsimp only; omega

/-- **One literal into a register.** -/
theorem movI_spec (d : ℕ) (k : ℤ) (Zi D : ℕ) (hd : d < 2 ^ Zi) (hk : k.natAbs < 2 ^ D) (s : St) :
    ((Prog.ins (.mov (.reg d) (.imm k))).run s).val = s.setReg d k ∧
      ((Prog.ins (.mov (.reg d) (.imm k))).run s).cost ≤ 2 * (Zi + D + 1) := by
  rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_movI]
  refine ⟨rfl, ?_⟩
  have := acc_le hd hk; have := size_lt' hk
  dsimp only; omega

/-- **One read of a cell into a register.** -/
theorem rdA_spec (d A jr Zi D : ℕ) (hd : d < 2 ^ Zi) (hA : A < 2 ^ Zi) (hjr : jr < 2 ^ Zi) (s : St) (i : ℕ)
    (hi : s.reg jr = (i : ℤ)) (hiZ : i < 2 ^ Zi) (hv : (s.arr A i).natAbs < 2 ^ D) :
    ((Prog.ins (.mov (.reg d) (.idx A jr))).run s).val = s.setReg d (s.arr A i) ∧
      ((Prog.ins (.mov (.reg d) (.idx A jr))).run s).cost ≤ 5 * (Zi + D + 1) := by
  rw [run_movRA]
  have hti : (s.reg jr).toNat = i := by rw [hi]; simp
  rw [hti]
  refine ⟨rfl, ?_⟩
  have := acc_le hjr (natAbs_cast_lt hiZ)
  have := size_lt' hA
  have := acc_le hiZ hv
  have := acc_le hd hv
  dsimp only; rw [hi]; omega

/-- **One write of a register into a cell.** -/
theorem wrA_spec (A jr r Zi D : ℕ) (hA : A < 2 ^ Zi) (hjr : jr < 2 ^ Zi) (hr : r < 2 ^ Zi) (s : St) (i : ℕ)
    (hi : s.reg jr = (i : ℤ)) (hiZ : i < 2 ^ Zi) (hv : (s.reg r).natAbs < 2 ^ D) :
    ((Prog.ins (.mov (.idx A jr) (.reg r))).run s).val = s.setArr A i (s.reg r) ∧
      ((Prog.ins (.mov (.idx A jr) (.reg r))).run s).cost ≤ 5 * (Zi + D + 1) := by
  rw [run_movAR]
  have hti : (s.reg jr).toNat = i := by rw [hi]; simp
  rw [hti]
  refine ⟨rfl, ?_⟩
  have := acc_le hr hv
  have := acc_le hjr (natAbs_cast_lt hiZ)
  have := size_lt' hA
  have := acc_le hiZ hv
  dsimp only; rw [hi]; omega

/-! ### The counted loop -/

/-- **The counted loop** with an invariant indexed by the iterations done. -/
theorem rep_spec (cnt : ℕ) (body : Prog) (len Zi cE : ℕ) (I : ℕ → St → Prop)
    (hcnt : cnt < 2 ^ Zi) (hlen : len < 2 ^ Zi) (hZ : 1 ≤ Zi)
    (hbody : ∀ k < len, ∀ s, I k s → I (k + 1) (body.run s).val ∧ (body.run s).cost ≤ cE)
    (s : St) (hs : I 0 s) (hc : s.reg cnt = len) :
    I len ((Prog.rep (.reg cnt) body).run s).val ∧
      ((Prog.rep (.reg cnt) body).run s).cost ≤ 2 * Zi + 2 + len * (cB Zi + cE) := by
  let I' : ℕ → St → Prop := fun m t => m ≤ len ∧ I (len - m) t
  have hstep : ∀ m t, I' (m + 1) t → I' m (body.run t).val ∧ (body.run t).cost ≤ cE := by
    intro m t ⟨hm, ht⟩
    obtain ⟨h1, h2⟩ := hbody (len - (m + 1)) (by omega) t ht
    refine ⟨⟨by omega, ?_⟩, h2⟩
    rwa [show len - (m + 1) + 1 = len - m by omega] at h1
  have hI : I' len s := ⟨le_rfl, by rwa [Nat.sub_self]⟩
  have hit := iter_rule body.run (cN len 1) cE I' hstep len s hI
  have hcnt' : (Arg.val s (.reg cnt)).toNat = len := by
    show (s.reg cnt).toNat = len
    rw [hc]; simp
  have hval : ((Prog.rep (.reg cnt) body).run s).val = (iter body.run (cN len 1) len s).val := by
    rw [run_rep_val, hcnt']
  have hcost : ((Prog.rep (.reg cnt) body).run s).cost =
      acc cnt (s.reg cnt) + 1 + (iter body.run (cN len 1) len s).cost := by
    rw [run_rep_cost, hcnt']
    rfl
  obtain ⟨⟨_, hf⟩, hfc⟩ := hit
  rw [Nat.sub_zero] at hf
  refine ⟨by rw [hval]; exact hf, ?_⟩
  rw [hcost, hc]
  have e1 : acc cnt (len : ℤ) ≤ Zi + Zi + 1 := acc_le hcnt (natAbs_cast_lt hlen)
  have e2 : cN len 1 ≤ cB Zi := cN_le_cB hlen (one_lt_two_pow' hZ)
  have e3 : len * (cN len 1 + cE) ≤ len * (cB Zi + cE) := Nat.mul_le_mul le_rfl (by omega)
  omega

/-! ### Registers into an array -/

/-- `wrRegs A jr d m`: register `d + i` into cell `i` of array `A`, `i < m` (index register `jr`). -/
def wrRegs (A jr d : ℕ) : ℕ → Prog
  | 0 => .skip
  | m + 1 => .seq (wrRegs A jr d m) (.seq (.ins (.mov (.reg jr) (.imm m))) (.ins (.mov (.idx A jr) (.reg (d + m)))))

/-- **Registers into an array.** -/
theorem wrRegs_spec (A jr d Zi D : ℕ) (hA : A < 2 ^ Zi) (hjr : jr < 2 ^ Zi) :
    ∀ (m : ℕ) (s : St), (∀ i < m, jr ≠ d + i) → d + m ≤ 2 ^ Zi → m ≤ 2 ^ D → m ≤ 2 ^ Zi →
      (∀ i < m, (s.reg (d + i)).natAbs < 2 ^ D) →
      (∀ i < m, ((wrRegs A jr d m).run s).val.arr A i = s.reg (d + i)) ∧
      (∀ i, m ≤ i → ((wrRegs A jr d m).run s).val.arr A i = s.arr A i) ∧
      (∀ B, B ≠ A → ((wrRegs A jr d m).run s).val.arr B = s.arr B) ∧
      (∀ j, j ≠ jr → ((wrRegs A jr d m).run s).val.reg j = s.reg j) ∧
      ((wrRegs A jr d m).run s).val.out = s.out ∧
      ((wrRegs A jr d m).run s).cost ≤ m * (7 * (Zi + D + 1)) := by
  intro m
  induction m with
  | zero => intro s _ _ _ _ _; simp [wrRegs]
  | succ m ih =>
    intro s hne hdm hmD hmZ hv
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ :=
      ih s (fun i hi => hne i (by omega)) (by omega) (by omega) (by omega) (fun i hi => hv i (by omega))
    set t := ((wrRegs A jr d m).run s).val with ht
    have hmD' : m < 2 ^ D := by omega
    have hmZ' : m < 2 ^ Zi := by omega
    obtain ⟨j1, j2⟩ := movI_spec jr (m : ℤ) Zi D hjr (natAbs_cast_lt hmD') t
    set t1 := t.setReg jr (m : ℤ) with ht1
    have hreg : t1.reg (d + m) = s.reg (d + m) := by
      rw [ht1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm (hne m (by omega))), i4 _ (Ne.symm (hne m (by omega)))]
    obtain ⟨k1, k2⟩ := wrA_spec A jr (d + m) Zi D hA hjr (by omega) t1 m (by rw [ht1]; simp) hmZ'
      (by rw [hreg]; exact hv m (by omega))
    have hval : ((wrRegs A jr d (m + 1)).run s).val = t1.setArr A m (t1.reg (d + m)) := by
      show ((Prog.ins (.mov (.idx A jr) (.reg (d + m)))).run
        ((Prog.ins (.mov (.reg jr) (.imm (m : ℤ)))).run t).val).val = _
      rw [j1, k1]
    have hcost : ((wrRegs A jr d (m + 1)).run s).cost =
        ((wrRegs A jr d m).run s).cost + (((Prog.ins (.mov (.reg jr) (.imm (m : ℤ)))).run t).cost +
          ((Prog.ins (.mov (.idx A jr) (.reg (d + m)))).run t1).cost) := by
      show ((wrRegs A jr d m).run s).cost + (((Prog.ins (.mov (.reg jr) (.imm (m : ℤ)))).run t).cost +
        ((Prog.ins (.mov (.idx A jr) (.reg (d + m)))).run
          ((Prog.ins (.mov (.reg jr) (.imm (m : ℤ)))).run t).val).cost) = _
      rw [j1]
    rw [hval, hcost]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun B hB => ?_, fun j hj => ?_, by simp [ht1, i5], ?_⟩
    · rw [setArr_arr_self, ht1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
      by_cases him : i = m
      · subst him; rw [itT rfl, hreg]
      · rw [itF him]; exact i1 i (by omega)
    · rw [setArr_arr_self, itF (by omega), ht1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; exact i2 i (by omega)
    · rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hB, ht1, setReg_arr]; exact i3 B hB
    · rw [_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, ht1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj]; exact i4 j hj
    · rw [Nat.succ_mul]; omega

/-! ### The table of powers of two -/

/-- One entry: cell `jr` := `v`, `v := 2 v`, `jr := jr + 1`. -/
def powB (A jr v : ℕ) : Prog :=
  .seq (.ins (.mov (.idx A jr) (.reg v)))
    (.seq (.ins (.op .add (.reg v) (.reg v) (.reg v))) (.ins (.op .add (.reg jr) (.reg jr) (.imm 1))))

/-- **The table `AsmT.powL len`** into array `A` (count in register `cnt`). -/
def powW (A jr v cnt : ℕ) : Prog :=
  .seq (.ins (.mov (.reg jr) (.imm 0))) (.seq (.ins (.mov (.reg v) (.imm 1))) (.rep (.reg cnt) (powB A jr v)))

theorem powB_step (A jr v Zi D : ℕ) (hjv : jr ≠ v) (hA : A < 2 ^ Zi) (hjr : jr < 2 ^ Zi) (hv : v < 2 ^ Zi)
    (k : ℕ) (hkZ : k + 1 < 2 ^ Zi) (hkD : k + 1 < D) (t : St) (htj : t.reg jr = (k : ℤ))
    (htv : t.reg v = ((2 ^ k : ℕ) : ℤ)) :
    ((powB A jr v).run t).val =
      ((t.setArr A k ((2 ^ k : ℕ) : ℤ)).setReg v ((2 ^ (k + 1) : ℕ) : ℤ)).setReg jr ((k + 1 : ℕ) : ℤ) ∧
      ((powB A jr v).run t).cost ≤ 12 * (Zi + D + 1) + 2 * cB D := by
  have hpk : 2 ^ k < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpk1 : 2 ^ (k + 1) < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hkD' : k + 1 < 2 ^ D := lt_of_lt_of_le hkD (Nat.lt_two_pow_self).le
  obtain ⟨a1, a2⟩ := wrA_spec A jr v Zi D hA hjr hv t k htj (by omega) (by rw [htv]; exact natAbs_cast_lt hpk)
  set t1 := t.setArr A k (t.reg v) with ht1
  have h1v : t1.reg v = ((2 ^ k : ℕ) : ℤ) := by rw [ht1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, htv]
  have h1j : t1.reg jr = (k : ℤ) := by rw [ht1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, htj]
  have e2 : ((Prog.ins (.op .add (.reg v) (.reg v) (.reg v))).run t1) =
      ⟨t1.setReg v ((2 ^ (k + 1) : ℕ) : ℤ), acc v (t1.reg v) + acc v (t1.reg v) + cI (t1.reg v) (t1.reg v) +
        acc v ((2 ^ (k + 1) : ℕ) : ℤ)⟩ := by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRR]
    have : Op.app .add (t1.reg v) (t1.reg v) = ((2 ^ (k + 1) : ℕ) : ℤ) := by
      show t1.reg v + t1.reg v = _; rw [h1v]; push_cast; ring
    rw [this]
  set t2 := t1.setReg v ((2 ^ (k + 1) : ℕ) : ℤ) with ht2
  have h2j : t2.reg jr = (k : ℤ) := by rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hjv, h1j]
  have e3 : ((Prog.ins (.op .add (.reg jr) (.reg jr) (.imm 1))).run t2) =
      ⟨t2.setReg jr ((k + 1 : ℕ) : ℤ), acc jr (t2.reg jr) + ((1 : ℤ).natAbs.size + 1) + cI (t2.reg jr) 1 +
        acc jr ((k + 1 : ℕ) : ℤ)⟩ := by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRI]
    have : Op.app .add (t2.reg jr) 1 = ((k + 1 : ℕ) : ℤ) := by
      show t2.reg jr + 1 = _; rw [h2j]; push_cast; ring
    rw [this]
  have hval : ((powB A jr v).run t).val = t2.setReg jr ((k + 1 : ℕ) : ℤ) := by
    show ((Prog.ins (.op .add (.reg jr) (.reg jr) (.imm 1))).run
      ((Prog.ins (.op .add (.reg v) (.reg v) (.reg v))).run
        ((Prog.ins (.mov (.idx A jr) (.reg v))).run t).val).val).val = _
    rw [a1, e2, e3]
  have hcost : ((powB A jr v).run t).cost = ((Prog.ins (.mov (.idx A jr) (.reg v))).run t).cost +
      ((acc v (t1.reg v) + acc v (t1.reg v) + cI (t1.reg v) (t1.reg v) + acc v ((2 ^ (k + 1) : ℕ) : ℤ)) +
        (acc jr (t2.reg jr) + ((1 : ℤ).natAbs.size + 1) + cI (t2.reg jr) 1 + acc jr ((k + 1 : ℕ) : ℤ))) := by
    show ((Prog.ins (.mov (.idx A jr) (.reg v))).run t).cost +
      (((Prog.ins (.op .add (.reg v) (.reg v) (.reg v))).run
        ((Prog.ins (.mov (.idx A jr) (.reg v))).run t).val).cost +
      ((Prog.ins (.op .add (.reg jr) (.reg jr) (.imm 1))).run
        ((Prog.ins (.op .add (.reg v) (.reg v) (.reg v))).run
          ((Prog.ins (.mov (.idx A jr) (.reg v))).run t).val).val).cost) = _
    rw [a1, e2, e3]
  refine ⟨by rw [hval, ht2, ht1, htv], ?_⟩
  rw [hcost]
  have b1 : acc v (t1.reg v) ≤ Zi + D + 1 := by rw [h1v]; exact acc_le hv (natAbs_cast_lt hpk)
  have b2 : cI (t1.reg v) (t1.reg v) ≤ cB D := by
    rw [h1v]; exact cI_le_cB (natAbs_cast_lt hpk) (natAbs_cast_lt hpk)
  have b3 : acc v ((2 ^ (k + 1) : ℕ) : ℤ) ≤ Zi + D + 1 := acc_le hv (natAbs_cast_lt hpk1)
  have b4 : acc jr (t2.reg jr) ≤ Zi + D + 1 := by rw [h2j]; exact acc_le hjr (natAbs_cast_lt (by omega))
  have b5 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
  have b6 : cI (t2.reg jr) 1 ≤ cB D := by
    rw [h2j]; exact cI_le_cB (natAbs_cast_lt (by omega)) (by simpa using (by omega : 1 < 2 ^ D))
  have b7 : acc jr ((k + 1 : ℕ) : ℤ) ≤ Zi + D + 1 := acc_le hjr (natAbs_cast_lt hkD')
  omega

/-- **The table of powers of two**: from array `A` zero and `len` in register `cnt`, `AsmT.powL len` in `A`;
registers other than `jr, v`, the other arrays and the tape kept. Values below `2^D` (`len < D`). -/
theorem powW_spec (A jr v cnt Zi D len : ℕ) (hjv : jr ≠ v) (hjc : jr ≠ cnt) (hvc : v ≠ cnt)
    (hA : A < 2 ^ Zi) (hjr : jr < 2 ^ Zi) (hv : v < 2 ^ Zi) (hcnt : cnt < 2 ^ Zi) (hlen : len < 2 ^ Zi)
    (hlD : len < D) (hZ : 1 ≤ Zi) (s : St) (h0 : ∀ i, s.arr A i = 0) (hc : s.reg cnt = len) :
    (∀ i, ((powW A jr v cnt).run s).val.arr A i = (AsmT.powL len).getD i 0) ∧
      (∀ B, B ≠ A → ((powW A jr v cnt).run s).val.arr B = s.arr B) ∧
      (∀ j, j ≠ jr → j ≠ v → ((powW A jr v cnt).run s).val.reg j = s.reg j) ∧
      ((powW A jr v cnt).run s).val.out = s.out ∧
      ((powW A jr v cnt).run s).cost ≤ 4 * (Zi + D + 1) + 2 * Zi + 2 +
        len * (cB Zi + (12 * (Zi + D + 1) + 2 * cB D)) := by
  have hD1 : 1 < 2 ^ D := Nat.one_lt_two_pow_iff.2 (by omega)
  obtain ⟨m1, m1c⟩ := movI_spec jr 0 Zi D hjr (by simp) s
  set s1 := s.setReg jr 0 with hs1
  obtain ⟨m2, m2c⟩ := movI_spec v 1 Zi D hv (by simpa using hD1) s1
  set s2 := s1.setReg v 1 with hs2
  let I : ℕ → St → Prop := fun k t => t.reg jr = (k : ℤ) ∧ t.reg v = ((2 ^ k : ℕ) : ℤ) ∧
    (∀ i, t.arr A i = if i < k then ((2 ^ i : ℕ) : ℤ) else 0) ∧
    (∀ B, B ≠ A → t.arr B = s.arr B) ∧ (∀ j, j ≠ jr → j ≠ v → t.reg j = s.reg j) ∧ t.out = s.out
  have hI0 : I 0 s2 := by
    refine ⟨?_, ?_, fun i => ?_, fun B _ => rfl, fun j h1 h2 => ?_, rfl⟩
    · rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hjv, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [itF (by omega)]; exact h0 i
    · rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h1]
  have hbody : ∀ k < len, ∀ t, I k t → I (k + 1) ((powB A jr v).run t).val ∧
      ((powB A jr v).run t).cost ≤ 12 * (Zi + D + 1) + 2 * cB D := by
    intro k hk t ⟨tj, tv, ta, tb, tr, tou⟩
    obtain ⟨p1, p2⟩ := powB_step A jr v Zi D hjv hA hjr hv k (by omega) (by omega) t tj tv
    refine ⟨?_, p2⟩
    rw [p1]
    refine ⟨by simp, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hjv)]; simp, fun i => ?_, fun B hB => ?_,
      fun j h1 h2 => ?_, by simp [tou]⟩
    · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
      rw [setArr_arr_self, ta i]
      by_cases hik : i = k
      · subst hik; simp
      · rw [itF hik]
        by_cases hi : i < k
        · rw [itT hi, itT (by omega)]
        · rw [itF hi, itF (by omega)]
    · simp only [setReg_arr]; rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hB, tb B hB]
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, tr j h1 h2]
  have hc2 : s2.reg cnt = len := by
    rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hvc), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hjc), hc]
  obtain ⟨⟨_, _, fa, fb, fr, fo⟩, fc⟩ := rep_spec cnt (powB A jr v) len Zi _ I hcnt hlen hZ hbody s2 hI0 hc2
  have hval : ((powW A jr v cnt).run s).val = ((Prog.rep (.reg cnt) (powB A jr v)).run s2).val := by
    show ((Prog.rep (.reg cnt) (powB A jr v)).run
      ((Prog.ins (.mov (.reg v) (.imm 1))).run ((Prog.ins (.mov (.reg jr) (.imm 0))).run s).val).val).val = _
    rw [m1, m2]
  have hcost : ((powW A jr v cnt).run s).cost = ((Prog.ins (.mov (.reg jr) (.imm 0))).run s).cost +
      (((Prog.ins (.mov (.reg v) (.imm 1))).run s1).cost + ((Prog.rep (.reg cnt) (powB A jr v)).run s2).cost) := by
    show ((Prog.ins (.mov (.reg jr) (.imm 0))).run s).cost +
      (((Prog.ins (.mov (.reg v) (.imm 1))).run ((Prog.ins (.mov (.reg jr) (.imm 0))).run s).val).cost +
        ((Prog.rep (.reg cnt) (powB A jr v)).run
          ((Prog.ins (.mov (.reg v) (.imm 1))).run ((Prog.ins (.mov (.reg jr) (.imm 0))).run s).val).val).cost) = _
    rw [m1, m2]
  rw [hval, hcost]
  refine ⟨fun i => ?_, fb, fr, fo, by omega⟩
  rw [fa i]
  by_cases hi : i < len
  · rw [itT hi, AsmT.powL_get hi]; push_cast; rfl
  · rw [itF hi, List.getD_eq_default _ _ (by simp [AsmT.powL]; omega)]

/-! ### Clearing an array -/

/-- One entry: cell `jr` := `0`, `jr := jr + 1`. -/
def clrB (A jr : ℕ) : Prog :=
  .seq (.ins (.mov (.idx A jr) (.imm 0))) (.ins (.op .add (.reg jr) (.reg jr) (.imm 1)))

/-- **Cells `0, …, len - 1` of array `A` set to zero** (count in register `cnt`). -/
def clrW (A jr cnt : ℕ) : Prog := .seq (.ins (.mov (.reg jr) (.imm 0))) (.rep (.reg cnt) (clrB A jr))

theorem clrB_step (A jr Zi : ℕ) (hA : A < 2 ^ Zi) (hjr : jr < 2 ^ Zi) (k : ℕ) (hkZ : k + 1 < 2 ^ Zi)
    (t : St) (htj : t.reg jr = (k : ℤ)) :
    ((clrB A jr).run t).val = (t.setArr A k 0).setReg jr ((k + 1 : ℕ) : ℤ) ∧
      ((clrB A jr).run t).cost ≤ 10 * (Zi + Zi + 1) + cB Zi := by
  have htk : (t.reg jr).toNat = k := by rw [htj]; simp
  have e1 : ((Prog.ins (.mov (.idx A jr) (.imm 0))).run t) =
      ⟨t.setArr A k 0, (0 : ℤ).natAbs.size + 1 + (acc jr (t.reg jr) + (A.size + acc k 0))⟩ := by
    rw [run_movAI, htk]
  set t1 := t.setArr A k 0 with ht1
  have h1j : t1.reg jr = (k : ℤ) := by rw [ht1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, htj]
  have e2 : ((Prog.ins (.op .add (.reg jr) (.reg jr) (.imm 1))).run t1) =
      ⟨t1.setReg jr ((k + 1 : ℕ) : ℤ), acc jr (t1.reg jr) + ((1 : ℤ).natAbs.size + 1) + cI (t1.reg jr) 1 +
        acc jr ((k + 1 : ℕ) : ℤ)⟩ := by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRI]
    have : Op.app .add (t1.reg jr) 1 = ((k + 1 : ℕ) : ℤ) := by
      show t1.reg jr + 1 = _; rw [h1j]; push_cast; ring
    rw [this]
  have hval : ((clrB A jr).run t).val = t1.setReg jr ((k + 1 : ℕ) : ℤ) := by
    show ((Prog.ins (.op .add (.reg jr) (.reg jr) (.imm 1))).run
      ((Prog.ins (.mov (.idx A jr) (.imm 0))).run t).val).val = _
    rw [e1, e2]
  have hcost : ((clrB A jr).run t).cost = ((0 : ℤ).natAbs.size + 1 + (acc jr (t.reg jr) + (A.size + acc k 0))) +
      (acc jr (t1.reg jr) + ((1 : ℤ).natAbs.size + 1) + cI (t1.reg jr) 1 + acc jr ((k + 1 : ℕ) : ℤ)) := by
    show ((Prog.ins (.mov (.idx A jr) (.imm 0))).run t).cost +
      ((Prog.ins (.op .add (.reg jr) (.reg jr) (.imm 1))).run
        ((Prog.ins (.mov (.idx A jr) (.imm 0))).run t).val).cost = _
    rw [e1, e2]
  refine ⟨hval, ?_⟩
  rw [hcost]
  have hk : k < 2 ^ Zi := by omega
  have b0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
  have b1 : acc jr (t.reg jr) ≤ Zi + Zi + 1 := by rw [htj]; exact acc_le hjr (natAbs_cast_lt hk)
  have b2 : A.size ≤ Zi := size_lt' hA
  have b3 : acc k 0 ≤ Zi + Zi + 1 := acc_le hk (by simp)
  have b4 : acc jr (t1.reg jr) ≤ Zi + Zi + 1 := by rw [h1j]; exact acc_le hjr (natAbs_cast_lt hk)
  have b5 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
  have b6 : cI (t1.reg jr) 1 ≤ cB Zi := by
    rw [h1j]; exact cI_le_cB (natAbs_cast_lt hk) (by simpa using (by omega : 1 < 2 ^ Zi))
  have b7 : acc jr ((k + 1 : ℕ) : ℤ) ≤ Zi + Zi + 1 := acc_le hjr (natAbs_cast_lt hkZ)
  omega

/-- **Clearing**: cells `0, …, len - 1` of `A` are zero, the others and the other arrays kept; registers other
than `jr` and the tape kept. -/
theorem clrW_spec (A jr cnt Zi len : ℕ) (hjc : jr ≠ cnt) (hA : A < 2 ^ Zi) (hjr : jr < 2 ^ Zi)
    (hcnt : cnt < 2 ^ Zi) (hlen : len + 1 < 2 ^ Zi) (hZ : 1 ≤ Zi) (s : St) (hc : s.reg cnt = len) :
    (∀ i, ((clrW A jr cnt).run s).val.arr A i = if i < len then 0 else s.arr A i) ∧
      (∀ B, B ≠ A → ((clrW A jr cnt).run s).val.arr B = s.arr B) ∧
      (∀ j, j ≠ jr → ((clrW A jr cnt).run s).val.reg j = s.reg j) ∧
      ((clrW A jr cnt).run s).val.out = s.out ∧
      ((clrW A jr cnt).run s).cost ≤ 2 * (Zi + Zi + 1) + 2 * Zi + 2 +
        len * (cB Zi + (10 * (Zi + Zi + 1) + cB Zi)) := by
  obtain ⟨m1, m1c⟩ := movI_spec jr 0 Zi Zi hjr (by simp) s
  set s1 := s.setReg jr 0 with hs1
  let I : ℕ → St → Prop := fun k t => t.reg jr = (k : ℤ) ∧
    (∀ i, t.arr A i = if i < k then 0 else s.arr A i) ∧
    (∀ B, B ≠ A → t.arr B = s.arr B) ∧ (∀ j, j ≠ jr → t.reg j = s.reg j) ∧ t.out = s.out
  have hI0 : I 0 s1 := ⟨by rw [hs1]; simp, fun i => by rw [itF (by omega)]; rfl, fun B _ => rfl,
    fun j hj => by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj], rfl⟩
  have hbody : ∀ k < len, ∀ t, I k t → I (k + 1) ((clrB A jr).run t).val ∧
      ((clrB A jr).run t).cost ≤ 10 * (Zi + Zi + 1) + cB Zi := by
    intro k hk t ⟨tj, ta, tb, tr, tou⟩
    obtain ⟨p1, p2⟩ := clrB_step A jr Zi hA hjr k (by omega) t tj
    refine ⟨?_, p2⟩
    rw [p1]
    refine ⟨by simp, fun i => ?_, fun B hB => ?_, fun j hj => ?_, by simp [tou]⟩
    · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
      rw [setArr_arr_self, ta i]
      by_cases hik : i = k
      · subst hik; simp
      · rw [itF hik]
        by_cases hi : i < k
        · rw [itT hi, itT (by omega)]
        · rw [itF hi, itF (by omega)]
    · simp only [setReg_arr]; rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hB, tb B hB]
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, tr j hj]
  have hc1 : s1.reg cnt = len := by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hjc), hc]
  obtain ⟨⟨_, fa, fb, fr, fo⟩, fc⟩ := rep_spec cnt (clrB A jr) len Zi _ I hcnt (by omega) hZ hbody s1 hI0 hc1
  have hval : ((clrW A jr cnt).run s).val = ((Prog.rep (.reg cnt) (clrB A jr)).run s1).val := by
    show ((Prog.rep (.reg cnt) (clrB A jr)).run ((Prog.ins (.mov (.reg jr) (.imm 0))).run s).val).val = _
    rw [m1]
  have hcost : ((clrW A jr cnt).run s).cost = ((Prog.ins (.mov (.reg jr) (.imm 0))).run s).cost +
      ((Prog.rep (.reg cnt) (clrB A jr)).run s1).cost := by
    show ((Prog.ins (.mov (.reg jr) (.imm 0))).run s).cost +
      ((Prog.rep (.reg cnt) (clrB A jr)).run ((Prog.ins (.mov (.reg jr) (.imm 0))).run s).val).cost = _
    rw [m1]
  rw [hval, hcost]
  exact ⟨fa, fb, fr, fo, by omega⟩

end W12m

end IBC

end LinearQuerySynthesis

