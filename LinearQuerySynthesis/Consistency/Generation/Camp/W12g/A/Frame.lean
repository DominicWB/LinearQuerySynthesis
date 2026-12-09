import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEMD
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.Loop
--

set_option autoImplicit false

/-!
# Footprints, the frame lemma, renaming and locality

* **Names** (`Prog.regs`, `Prog.arrs`: every register and array a program names; `Prog.wregs`, `Prog.warrs`:
  the registers and arrays it can write).
* **Frame** (`Prog.reg_frame`, `Prog.arr_frame`): a register or an array outside the write footprint is unchanged
  by a run.
* **Renaming** (`Prog.ren fr fa`, `Prog.ren_run`): renaming the registers by `fr` and the arrays by `fa`, injective
  on the names of the program, gives a run on the renamed state with the same values and the same tape output; as
  every name of the renamed program is at most `V` bits longer, its cost is at most the original cost plus `6 V`
  per step (an instruction names at most six registers and arrays; `Prog.steps_le_cost` turns this into a factor
  `1 + 6 V`).
* **Locality** (`Prog.agree`, the case `fr = fa = id`, `V = 0`): two states that agree on the names of a program
  give runs that agree on them, at equal cost, appending the same bits.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen

/-! ### Names and footprints -/

/-- The registers an operand names. -/
def Arg.regs : Arg → List ℕ
  | .imm _ => []
  | .reg r => [r]
  | .idx _ r => [r]

/-- The arrays an operand names. -/
def Arg.arrs : Arg → List ℕ
  | .imm _ => []
  | .reg _ => []
  | .idx A _ => [A]

/-- The registers a destination names. -/
def Dst.regs : Dst → List ℕ
  | .reg r => [r]
  | .idx _ r => [r]

/-- The arrays a destination names (and can write). -/
def Dst.arrs : Dst → List ℕ
  | .reg _ => []
  | .idx A _ => [A]

/-- The registers a destination can write. -/
def Dst.wregs : Dst → List ℕ
  | .reg r => [r]
  | .idx _ _ => []

/-- The registers an instruction names. -/
def Ins.regs : Ins → List ℕ
  | .mov d x => d.regs ++ x.regs
  | .op _ d x y => d.regs ++ (x.regs ++ y.regs)
  | .emit w x => w.regs ++ x.regs

/-- The arrays an instruction names. -/
def Ins.arrs : Ins → List ℕ
  | .mov d x => d.arrs ++ x.arrs
  | .op _ d x y => d.arrs ++ (x.arrs ++ y.arrs)
  | .emit w x => w.arrs ++ x.arrs

/-- The registers an instruction can write. -/
def Ins.wregs : Ins → List ℕ
  | .mov d _ => d.wregs
  | .op _ d _ _ => d.wregs
  | .emit _ _ => []

/-- The arrays an instruction can write. -/
def Ins.warrs : Ins → List ℕ
  | .mov d _ => d.arrs
  | .op _ d _ _ => d.arrs
  | .emit _ _ => []

/-- **The registers a program names.** -/
def Prog.regs : Prog → List ℕ
  | .ins i => i.regs
  | .skip => []
  | .seq p q => p.regs ++ q.regs
  | .ite c p q => c.regs ++ (p.regs ++ q.regs)
  | .rep k p => k.regs ++ p.regs

/-- **The arrays a program names.** -/
def Prog.arrs : Prog → List ℕ
  | .ins i => i.arrs
  | .skip => []
  | .seq p q => p.arrs ++ q.arrs
  | .ite c p q => c.arrs ++ (p.arrs ++ q.arrs)
  | .rep k p => k.arrs ++ p.arrs

/-- **The write footprint on registers.** -/
def Prog.wregs : Prog → List ℕ
  | .ins i => i.wregs
  | .skip => []
  | .seq p q => p.wregs ++ q.wregs
  | .ite _ p q => p.wregs ++ q.wregs
  | .rep _ p => p.wregs

/-- **The write footprint on arrays.** -/
def Prog.warrs : Prog → List ℕ
  | .ins i => i.warrs
  | .skip => []
  | .seq p q => p.warrs ++ q.warrs
  | .ite _ p q => p.warrs ++ q.warrs
  | .rep _ p => p.warrs

/-! ### The frame lemma -/



theorem Ins.reg_frame (i : Ins) (s : St) (r : ℕ) (h : r ∉ i.wregs) : (i.run s).val.reg r = s.reg r := by
  cases i with
  | mov d x =>
    cases d with
    | reg d =>
      have hr : r ≠ d := by simpa [Ins.wregs, Dst.wregs] using h
      simp [Ins.run, Dst.put, St.setReg, Function.update_of_ne hr]
    | idx A j => rfl
  | op o d x y =>
    cases d with
    | reg d =>
      have hr : r ≠ d := by simpa [Ins.wregs, Dst.wregs] using h
      simp [Ins.run, Dst.put, St.setReg, Function.update_of_ne hr]
    | idx A j => rfl
  | emit w x => rfl

theorem Ins.arr_frame (i : Ins) (s : St) (A : ℕ) (h : A ∉ i.warrs) : (i.run s).val.arr A = s.arr A := by
  cases i with
  | mov d x =>
    cases d with
    | reg d => rfl
    | idx B j =>
      have hA : A ≠ B := by simpa [Ins.warrs, Dst.arrs] using h
      simp [Ins.run, Dst.put, St.setArr, Function.update_of_ne hA]
  | op o d x y =>
    cases d with
    | reg d => rfl
    | idx B j =>
      have hA : A ≠ B := by simpa [Ins.warrs, Dst.arrs] using h
      simp [Ins.run, Dst.put, St.setArr, Function.update_of_ne hA]
  | emit w x => rfl

/-- **Frame, registers**: a register outside the write footprint is unchanged. -/
theorem Prog.reg_frame : ∀ (P : Prog) (s : St) (r : ℕ), r ∉ P.wregs → (P.run s).val.reg r = s.reg r
  | .ins i, s, r, h => Ins.reg_frame i s r h
  | .skip, _, _, _ => rfl
  | .seq p q, s, r, h => by
    simp only [Prog.wregs, List.mem_append, not_or] at h
    rw [run_seq_val, Prog.reg_frame q _ r h.2, Prog.reg_frame p s r h.1]
  | .ite c p q, s, r, h => by
    simp only [Prog.wregs, List.mem_append, not_or] at h
    by_cases hc : c.val s ≠ 0
    · rw [run_ite_pos c p q s hc]; exact Prog.reg_frame p s r h.1
    · rw [run_ite_neg c p q s hc]; exact Prog.reg_frame q s r h.2
  | .rep k p, s, r, h => by
    rw [run_rep_val]
    exact _root_.LinearQuerySynthesis.IBC.W1ga.iter_frameW (fun t => t.reg r) p.run _ (fun t => Prog.reg_frame p t r h) _ s

/-- **Frame, arrays**: an array outside the write footprint is unchanged. -/
theorem Prog.arr_frame : ∀ (P : Prog) (s : St) (A : ℕ), A ∉ P.warrs → (P.run s).val.arr A = s.arr A
  | .ins i, s, A, h => Ins.arr_frame i s A h
  | .skip, _, _, _ => rfl
  | .seq p q, s, A, h => by
    simp only [Prog.warrs, List.mem_append, not_or] at h
    rw [run_seq_val, Prog.arr_frame q _ A h.2, Prog.arr_frame p s A h.1]
  | .ite c p q, s, A, h => by
    simp only [Prog.warrs, List.mem_append, not_or] at h
    by_cases hc : c.val s ≠ 0
    · rw [run_ite_pos c p q s hc]; exact Prog.arr_frame p s A h.1
    · rw [run_ite_neg c p q s hc]; exact Prog.arr_frame q s A h.2
  | .rep k p, s, A, h => by
    rw [run_rep_val]
    exact _root_.LinearQuerySynthesis.IBC.W1ga.iter_frameW (fun t => t.arr A) p.run _ (fun t => Prog.arr_frame p t A h) _ s

/-! ### Renaming -/

/-- Renaming of an operand. -/
def Arg.ren (fr fa : ℕ → ℕ) : Arg → Arg
  | .imm k => .imm k
  | .reg r => .reg (fr r)
  | .idx A r => .idx (fa A) (fr r)

/-- Renaming of a destination. -/
def Dst.ren (fr fa : ℕ → ℕ) : Dst → Dst
  | .reg r => .reg (fr r)
  | .idx A r => .idx (fa A) (fr r)

/-- Renaming of an instruction. -/
def Ins.ren (fr fa : ℕ → ℕ) : Ins → Ins
  | .mov d x => .mov (d.ren fr fa) (x.ren fr fa)
  | .op o d x y => .op o (d.ren fr fa) (x.ren fr fa) (y.ren fr fa)
  | .emit w x => .emit (w.ren fr fa) (x.ren fr fa)

/-- **Renaming of a program**: registers by `fr`, arrays by `fa`. -/
def Prog.ren (fr fa : ℕ → ℕ) : Prog → Prog
  | .ins i => .ins (i.ren fr fa)
  | .skip => .skip
  | .seq p q => .seq (p.ren fr fa) (q.ren fr fa)
  | .ite c p q => .ite (c.ren fr fa) (p.ren fr fa) (q.ren fr fa)
  | .rep k p => .rep (k.ren fr fa) (p.ren fr fa)

/-- `t` represents `s` on the registers `rs` and the arrays `as` under the renaming. -/
def RenOn (rs as : List ℕ) (fr fa : ℕ → ℕ) (s t : St) : Prop :=
  (∀ r ∈ rs, t.reg (fr r) = s.reg r) ∧ ∀ A ∈ as, t.arr (fa A) = s.arr A

/-- The hypotheses on a renaming: injective on the names, and each name at most `V` bits longer. -/
structure RenOk (rs as : List ℕ) (fr fa : ℕ → ℕ) (V : ℕ) : Prop where
  injr : ∀ r ∈ rs, ∀ r' ∈ rs, fr r = fr r' → r = r'
  inja : ∀ A ∈ as, ∀ A' ∈ as, fa A = fa A' → A = A'
  sizer : ∀ r ∈ rs, (fr r).size ≤ r.size + V
  sizea : ∀ A ∈ as, (fa A).size ≤ A.size + V

section Ren

variable {rs as : List ℕ} {fr fa : ℕ → ℕ} {V : ℕ}

theorem Arg.ren_run (hok : RenOk rs as fr fa V) (x : Arg) (hr : x.regs ⊆ rs) (ha : x.arrs ⊆ as) {s t : St}
    (h : RenOn rs as fr fa s t) : (x.ren fr fa).val t = x.val s ∧ (x.ren fr fa).cost t ≤ x.cost s + 2 * V := by
  cases x with
  | imm k => exact ⟨rfl, by simp [Arg.ren, Arg.cost]⟩
  | reg r =>
    have hm : r ∈ rs := hr (by simp [Arg.regs])
    have e := h.1 r hm
    have sz := hok.sizer r hm
    refine ⟨by simp [Arg.ren, Arg.val, e], ?_⟩
    simp only [Arg.ren, Arg.cost, acc, e]
    omega
  | idx A r =>
    have hm : r ∈ rs := hr (by simp [Arg.regs])
    have hA : A ∈ as := ha (by simp [Arg.arrs])
    have e := h.1 r hm
    have eA := h.2 A hA
    have sz := hok.sizer r hm
    have szA := hok.sizea A hA
    refine ⟨by simp [Arg.ren, Arg.val, e, eA], ?_⟩
    simp only [Arg.ren, Arg.cost, acc, e, eA]
    omega

theorem Dst.ren_put (hok : RenOk rs as fr fa V) (d : Dst) (hr : d.regs ⊆ rs) (ha : d.arrs ⊆ as) {s t : St}
    (h : RenOn rs as fr fa s t) (x : ℤ) :
    RenOn rs as fr fa (d.put s x) ((d.ren fr fa).put t x) ∧ (d.ren fr fa).cost t x ≤ d.cost s x + 2 * V := by
  cases d with
  | reg r =>
    have hm : r ∈ rs := hr (by simp [Dst.regs])
    have sz := hok.sizer r hm
    refine ⟨⟨fun r' hr' => ?_, fun A hA => h.2 A hA⟩, ?_⟩
    · simp only [Dst.ren, Dst.put, St.setReg, Function.update_apply]
      by_cases e : r' = r
      · subst e; simp
      · have : fr r' ≠ fr r := fun h' => e (hok.injr r' hr' r hm h')
        simp [e, this, h.1 r' hr']
    · simp only [Dst.ren, Dst.cost, acc]
      omega
  | idx A r =>
    have hm : r ∈ rs := hr (by simp [Dst.regs])
    have hA : A ∈ as := ha (by simp [Dst.arrs])
    have e := h.1 r hm
    have eA := h.2 A hA
    have sz := hok.sizer r hm
    have szA := hok.sizea A hA
    refine ⟨⟨fun r' hr' => h.1 r' hr', fun A' hA' => ?_⟩, ?_⟩
    · simp only [Dst.ren, Dst.put, St.setArr, Function.update_apply, e]
      by_cases e' : A' = A
      · subst e'; simp [eA]
      · have : fa A' ≠ fa A := fun h' => e' (hok.inja A' hA' A hA h')
        simp [e', this, h.2 A' hA']
    · simp only [Dst.ren, Dst.cost, acc, e]
      omega

theorem Ins.ren_run (hok : RenOk rs as fr fa V) (i : Ins) (hr : i.regs ⊆ rs) (ha : i.arrs ⊆ as) {s t : St}
    (h : RenOn rs as fr fa s t) :
    RenOn rs as fr fa (i.run s).val ((i.ren fr fa).run t).val ∧
      ((i.ren fr fa).run t).cost ≤ (i.run s).cost + 6 * V ∧
      ∃ w : List Bool, (i.run s).val.out = s.out ++ w ∧ ((i.ren fr fa).run t).val.out = t.out ++ w := by
  cases i with
  | mov d x =>
    simp only [Ins.regs, List.append_subset] at hr
    simp only [Ins.arrs, List.append_subset] at ha
    obtain ⟨v1, c1⟩ := Arg.ren_run hok x hr.2 ha.2 h
    obtain ⟨d1, d2⟩ := Dst.ren_put hok d hr.1 ha.1 h (x.val s)
    simp only [Ins.ren, Ins.run, v1]
    exact ⟨d1, by omega, [], by simp [_root_.LinearQuerySynthesis.IBC.W1ga.put_outW], by simp [_root_.LinearQuerySynthesis.IBC.W1ga.put_outW]⟩
  | op o d x y =>
    simp only [Ins.regs, List.append_subset] at hr
    simp only [Ins.arrs, List.append_subset] at ha
    obtain ⟨v1, c1⟩ := Arg.ren_run hok x hr.2.1 ha.2.1 h
    obtain ⟨v2, c2⟩ := Arg.ren_run hok y hr.2.2 ha.2.2 h
    obtain ⟨d1, d2⟩ := Dst.ren_put hok d hr.1 ha.1 h (o.app (x.val s) (y.val s))
    simp only [Ins.ren, Ins.run, v1, v2]
    exact ⟨d1, by omega, [], by simp [_root_.LinearQuerySynthesis.IBC.W1ga.put_outW], by simp [_root_.LinearQuerySynthesis.IBC.W1ga.put_outW]⟩
  | emit w x =>
    simp only [Ins.regs, List.append_subset] at hr
    simp only [Ins.arrs, List.append_subset] at ha
    obtain ⟨v1, c1⟩ := Arg.ren_run hok w hr.1 ha.1 h
    obtain ⟨v2, c2⟩ := Arg.ren_run hok x hr.2 ha.2 h
    simp only [Ins.ren, Ins.run, v1, v2]
    exact ⟨h, by omega, _, rfl, rfl⟩

theorem iter_ren (f g : St → Cnt St) (c : ℕ) (Rel : St → St → Prop) (stp : St → ℕ) (K : ℕ)
    (hstep : ∀ s t, Rel s t → Rel (f s).val (g t).val ∧ (g t).cost ≤ (f s).cost + K * stp s ∧
      ∃ w : List Bool, (f s).val.out = s.out ++ w ∧ (g t).val.out = t.out ++ w) :
    ∀ m s t, Rel s t → Rel (iter f c m s).val (iter g c m t).val ∧
      (iter g c m t).cost ≤ (iter f c m s).cost + K * iterSteps f stp m s ∧
      ∃ w : List Bool, (iter f c m s).val.out = s.out ++ w ∧ (iter g c m t).val.out = t.out ++ w
  | 0, s, t, h => ⟨h, by simp [iter], [], by simp [iter], by simp [iter]⟩
  | m + 1, s, t, h => by
    obtain ⟨a1, a2, w1, a3, a4⟩ := hstep s t h
    obtain ⟨b1, b2, w2, b3, b4⟩ := iter_ren f g c Rel stp K hstep m _ _ a1
    refine ⟨by rw [iter_succ_val, iter_succ_val]; exact b1, ?_, w1 ++ w2, ?_, ?_⟩
    · rw [iter_succ_cost, iter_succ_cost]
      simp only [iterSteps]
      rw [Nat.mul_add, Nat.mul_add]
      omega
    · rw [iter_succ_val, b3, a3, List.append_assoc]
    · rw [iter_succ_val, b4, a4, List.append_assoc]

/-- **Renaming.** A renaming injective on the names `rs ⊇ P.regs`, `as ⊇ P.arrs`, lengthening every name by at
most `V` bits, maps runs to runs: same values on the names, the same bits appended to the tape, and a cost at most
the original plus `6 V` per step. -/
theorem Prog.ren_run (hok : RenOk rs as fr fa V) : ∀ (P : Prog), P.regs ⊆ rs → P.arrs ⊆ as → ∀ s t,
    RenOn rs as fr fa s t →
    RenOn rs as fr fa (P.run s).val ((P.ren fr fa).run t).val ∧
      ((P.ren fr fa).run t).cost ≤ (P.run s).cost + 6 * V * P.steps s ∧
      ∃ w : List Bool, (P.run s).val.out = s.out ++ w ∧ ((P.ren fr fa).run t).val.out = t.out ++ w
  | .ins i, hr, ha, s, t, h => by
    obtain ⟨a1, a2, a3⟩ := Ins.ren_run hok i hr ha h
    exact ⟨a1, by simp only [Prog.ren, Prog.run, Prog.steps]; omega, a3⟩
  | .skip, _, _, s, t, h => ⟨h, by simp [Prog.ren], [], by simp, by simp [Prog.ren]⟩
  | .seq p q, hr, ha, s, t, h => by
    simp only [Prog.regs, List.append_subset] at hr
    simp only [Prog.arrs, List.append_subset] at ha
    obtain ⟨a1, a2, w1, a3, a4⟩ := Prog.ren_run hok p hr.1 ha.1 s t h
    obtain ⟨b1, b2, w2, b3, b4⟩ := Prog.ren_run hok q hr.2 ha.2 _ _ a1
    refine ⟨b1, ?_, w1 ++ w2, ?_, ?_⟩
    · simp only [Prog.ren, run_seq_cost, Prog.steps]
      rw [Nat.mul_add]
      omega
    · rw [run_seq_val, b3, a3, List.append_assoc]
    · simp only [Prog.ren, run_seq_val]
      rw [b4, a4, List.append_assoc]
  | .ite c p q, hr, ha, s, t, h => by
    simp only [Prog.regs, List.append_subset] at hr
    simp only [Prog.arrs, List.append_subset] at ha
    obtain ⟨v1, c1⟩ := Arg.ren_run hok c hr.1 ha.1 h
    by_cases hc : c.val s ≠ 0
    · have hc' : (c.ren fr fa).val t ≠ 0 := by rw [v1]; exact hc
      obtain ⟨a1, a2, a3⟩ := Prog.ren_run hok p hr.2.1 ha.2.1 s t h
      simp only [Prog.ren]
      rw [run_ite_pos c p q s hc, run_ite_pos _ _ _ t hc']
      refine ⟨a1, ?_, a3⟩
      simp only [Prog.steps, hc, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Nat.mul_add, Nat.mul_one]
      show _ + 1 + _ ≤ _ + 1 + _ + _
      omega
    · have hc' : ¬ (c.ren fr fa).val t ≠ 0 := by rw [v1]; exact hc
      obtain ⟨a1, a2, a3⟩ := Prog.ren_run hok q hr.2.2 ha.2.2 s t h
      simp only [Prog.ren]
      rw [run_ite_neg c p q s hc, run_ite_neg _ _ _ t hc']
      refine ⟨a1, ?_, a3⟩
      simp only [Prog.steps, hc, ↓reduceIte]
      rw [Nat.mul_add, Nat.mul_one]
      show _ + 1 + _ ≤ _ + 1 + _ + _
      omega
  | .rep k p, hr, ha, s, t, h => by
    simp only [Prog.regs, List.append_subset] at hr
    simp only [Prog.arrs, List.append_subset] at ha
    obtain ⟨v1, c1⟩ := Arg.ren_run hok k hr.1 ha.1 h
    obtain ⟨a1, a2, a3⟩ := iter_ren p.run (p.ren fr fa).run (cN (k.val s).toNat 1) (RenOn rs as fr fa)
      p.steps (6 * V) (fun s t h => Prog.ren_run hok p hr.2 ha.2 s t h) (k.val s).toNat s t h
    simp only [Prog.ren]
    refine ⟨?_, ?_, ?_⟩
    · rw [run_rep_val, run_rep_val, v1]; exact a1
    · rw [run_rep_cost, run_rep_cost, v1]
      simp only [Prog.steps]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · rw [run_rep_val, run_rep_val, v1]; exact a3

end Ren

/-! ### Locality -/

theorem Prog.ren_id : ∀ P : Prog, P.ren id id = P
  | .ins i => by cases i with
    | mov d x => cases d <;> cases x <;> rfl
    | op o d x y => cases d <;> cases x <;> cases y <;> rfl
    | emit w x => cases w <;> cases x <;> rfl
  | .skip => rfl
  | .seq p q => by simp only [Prog.ren, Prog.ren_id p, Prog.ren_id q]
  | .ite c p q => by cases c <;> simp only [Prog.ren, Arg.ren, Prog.ren_id p, Prog.ren_id q] <;> rfl
  | .rep k p => by cases k <;> simp only [Prog.ren, Arg.ren, Prog.ren_id p] <;> rfl

/-- Two states agree on the registers `rs` and the arrays `as`. -/
def AgreeOn (rs as : List ℕ) (s t : St) : Prop :=
  (∀ r ∈ rs, s.reg r = t.reg r) ∧ ∀ A ∈ as, s.arr A = t.arr A

theorem renOn_id {rs as : List ℕ} {s t : St} : RenOn rs as id id s t ↔ AgreeOn rs as t s := Iff.rfl

theorem renOk_id (rs as : List ℕ) : RenOk rs as id id 0 :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ => by simp, fun _ _ => by simp⟩

theorem AgreeOn.symm {rs as : List ℕ} {s t : St} (h : AgreeOn rs as s t) : AgreeOn rs as t s :=
  ⟨fun r hr => (h.1 r hr).symm, fun A hA => (h.2 A hA).symm⟩

/-- **Locality**: two states that agree on the names `rs ⊇ P.regs`, `as ⊇ P.arrs` of a program give runs that
agree on them, at equal cost, appending the same bits. -/
theorem Prog.agree (P : Prog) {rs as : List ℕ} (hr : P.regs ⊆ rs) (ha : P.arrs ⊆ as) {s t : St}
    (h : AgreeOn rs as s t) :
    AgreeOn rs as (P.run s).val (P.run t).val ∧ (P.run s).cost = (P.run t).cost ∧
      ∃ w : List Bool, (P.run s).val.out = s.out ++ w ∧ (P.run t).val.out = t.out ++ w := by
  obtain ⟨a1, a2, a3⟩ := Prog.ren_run (renOk_id rs as) P hr ha t s h
  obtain ⟨b1, b2, -⟩ := Prog.ren_run (renOk_id rs as) P hr ha s t h.symm
  rw [Prog.ren_id] at a1 a2 a3 b2
  obtain ⟨w, w1, w2⟩ := a3
  exact ⟨a1, by simp at a2 b2; omega, w, w2, w1⟩

end IBC

end LinearQuerySynthesis

