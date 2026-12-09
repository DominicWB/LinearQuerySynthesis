import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEMD
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.Arr
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.KillAddW
--

set_option autoImplicit false

/-!
# Writing gates, and the two passes

* **`emitG t x y v`**: the three emits of one gate (`ProductSerial.emitGate`): the three-bit tag `t`, then the
  two `v`-bit fields `x`, `y`. `emitG_run` (exact value and cost), `sim_emitG` (`Sim` against the package's
  counted `ProductSerial.emitGate v g []`: the machine writes exactly its bits, at its cost plus the accesses).
* **Gate programs** (`GProg`): machine programs with one more statement, `gate t x y`. A gate program is
  compiled twice: `emitP v` writes every gate with `emitG _ _ _ v`; `countP cnt` only increments the register
  `cnt`. **The two-pass lemma** (`GProg.two_pass`): when the program does not name `cnt` and the width register
  `vr` and has no raw `emit`, the counting run (from `s`) and the writing run (from `t`, agreeing with `s` outside
  `cnt`, `vr`) end in states that still agree outside `cnt`, `vr`; the counting run writes nothing, the writing
  run keeps `vr`; and for one `n`, the counter has grown by `n`, the writing run has appended exactly
  `n (3 + 2 v)` bits, and the counting run costs at most the writing run plus the `n` increments
  (`incC cnt c`). So a generator first counts its gates (to fix the field width `v`), then writes them, and
  the count is the number of gates written. This replaces the design's run-time mode register by two
  compilations of the same gate program (same effect; no test per gate).
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC RandomSubcubic

/-! ### Operands do not see the tape -/

theorem Arg.val_out (x : Arg) (s : St) (o : List Bool) : x.val { s with out := o } = x.val s := by
  cases x <;> rfl

theorem Arg.cost_out (x : Arg) (s : St) (o : List Bool) : x.cost { s with out := o } = x.cost s := by
  cases x <;> rfl

/-! ### One gate -/

/-- **The gate-writing macro**: the three-bit tag `t` and the two `v`-bit fields `x`, `y` of a gate. -/
def emitG (t x y v : Arg) : Prog := Prog.block [.emit (.imm 3) t, .emit v x, .emit v y]

theorem size_three : Nat.size 3 = 2 := by decide

/-- **One gate, exactly**: the bits written and the cost. -/
theorem emitG_run (t x y v : Arg) (s : St) :
    (emitG t x y v).run s = ⟨{ s with out := s.out ++ (bitsN 3 (t.val s).toNat ++
      (bitsN (v.val s).toNat (x.val s).toNat ++ bitsN (v.val s).toNat (y.val s).toNat)) },
      t.cost s + x.cost s + y.cost s + 2 * v.cost s + 2 * (v.val s).toNat + 9⟩ := by
  have t3 : Int.toNat 3 = 3 := rfl
  have n3 : Int.natAbs 3 = 3 := rfl
  refine Cnt.ext' ?_ ?_
  · simp only [emitG, Prog.block, run_seq_val, run_ins, Ins.run, Arg.val, run_skip, val_pure, t3,
      List.append_assoc]
  · simp only [emitG, Prog.block, run_seq_cost, run_ins, Ins.run, Arg.val, Arg.cost, run_skip, cost_pure, t3,
      n3, size_three]
    omega

theorem bitsC_cost_ge : ∀ (w x : ℕ) (tail : List Bool), 3 * w ≤ (ProductSerial.bitsC w x tail).cost
  | 0, _, _ => Nat.zero_le _
  | w + 1, x, tail => by
    have := bitsC_cost_ge w (x / 2) tail
    simp only [ProductSerial.bitsC, ProductSerial.bitsC.pureB, cost_bind, modN_cost, divN_cost, divN_val,
      modN_val]
    omega

theorem emitGate_val (v : ℕ) (g : Gt) : (ProductSerial.emitGate v g []).val = Kill.gateBits v g := by
  simp only [ProductSerial.emitGate, val_bind, Kill.bitsC_val, Kill.gateBits, List.append_nil]

theorem emitGate_cost_ge (v : ℕ) (g : Gt) : 2 * v + 9 ≤ (ProductSerial.emitGate v g []).cost := by
  have a := bitsC_cost_ge v (ProductSerial.fields g).2.2 []
  have b := bitsC_cost_ge v (ProductSerial.fields g).2.1 (ProductSerial.bitsC v (ProductSerial.fields g).2.2 []).val
  have c := bitsC_cost_ge 3 (ProductSerial.fields g).1
    (ProductSerial.bitsC v (ProductSerial.fields g).2.1 (ProductSerial.bitsC v (ProductSerial.fields g).2.2 []).val).val
  simp only [ProductSerial.emitGate, cost_bind]
  omega

/-- **The macro simulates `ProductSerial.emitGate`**: it appends exactly the gate's bits, at the package's
counted cost plus the accesses to its four operands. -/
theorem sim_emitG {pre : St → Prop} (t x y v : Arg) (g : Gt) (vv : ℕ) (hv : ∀ s, pre s → v.val s = vv)
    (ht : ∀ s, pre s → t.val s = ((ProductSerial.fields g).1 : ℤ))
    (hx : ∀ s, pre s → x.val s = ((ProductSerial.fields g).2.1 : ℤ))
    (hy : ∀ s, pre s → y.val s = ((ProductSerial.fields g).2.2 : ℤ)) :
    Sim pre (emitG t x y v) (ProductSerial.emitGate vv g []) (fun r s s' => s' = { s with out := s.out ++ r })
      (fun s => t.cost s + x.cost s + y.cost s + 2 * v.cost s) := by
  intro s hs
  have h1 := emitGate_cost_ge vv g
  rw [emitG_run, emitGate_val, hv s hs, ht s hs, hx s hs, hy s hs]
  constructor
  · simp [Kill.gateBits]
  · simp only [Int.toNat_natCast]
    omega

/-! ### Gate programs and the two passes -/

/-- **A gate program**: a machine program with the statement `gate t x y` (write the gate with tag `t` and
fields `x`, `y`). -/
inductive GProg where
  | ins : Ins → GProg
  | skip : GProg
  | seq : GProg → GProg → GProg
  | ite : Arg → GProg → GProg → GProg
  | rep : Arg → GProg → GProg
  | gate : Arg → Arg → Arg → GProg

/-- **The writing compilation**: every gate written at the field width `v`. -/
def GProg.emitP (v : Arg) : GProg → Prog
  | .ins i => .ins i
  | .skip => .skip
  | .seq p q => .seq (p.emitP v) (q.emitP v)
  | .ite c p q => .ite c (p.emitP v) (q.emitP v)
  | .rep k p => .rep k (p.emitP v)
  | .gate t x y => emitG t x y v

/-- The increment of the gate counter. -/
def incP (cnt : ℕ) : Prog := .ins (.op .add (.reg cnt) (.reg cnt) (.imm 1))

/-- **The counting compilation**: every gate increments the register `cnt`. -/
def GProg.countP (cnt : ℕ) : GProg → Prog
  | .ins i => .ins i
  | .skip => .skip
  | .seq p q => .seq (p.countP cnt) (q.countP cnt)
  | .ite c p q => .ite c (p.countP cnt) (q.countP cnt)
  | .rep k p => .rep k (p.countP cnt)
  | .gate _ _ _ => incP cnt

/-- The registers a gate program names. -/
def GProg.regs : GProg → List ℕ
  | .ins i => i.regs
  | .skip => []
  | .seq p q => p.regs ++ q.regs
  | .ite c p q => c.regs ++ (p.regs ++ q.regs)
  | .rep k p => k.regs ++ p.regs
  | .gate t x y => t.regs ++ (x.regs ++ y.regs)

/-- The arrays a gate program names. -/
def GProg.arrs : GProg → List ℕ
  | .ins i => i.arrs
  | .skip => []
  | .seq p q => p.arrs ++ q.arrs
  | .ite c p q => c.arrs ++ (p.arrs ++ q.arrs)
  | .rep k p => k.arrs ++ p.arrs
  | .gate t x y => t.arrs ++ (x.arrs ++ y.arrs)

/-- An instruction is not a raw `emit`. -/
def Ins.NoEmit : Ins → Prop
  | .emit _ _ => False
  | _ => True

/-- A gate program writes to the tape only by its `gate` statements. -/
def GProg.NoEmit : GProg → Prop
  | .ins i => i.NoEmit
  | .skip => True
  | .seq p q => p.NoEmit ∧ q.NoEmit
  | .ite _ p q => p.NoEmit ∧ q.NoEmit
  | .rep _ p => p.NoEmit
  | .gate _ _ _ => True

/-- Two states agree outside the registers `E` (and on every array). -/
def AgreeOut (E : List ℕ) (s t : St) : Prop := (∀ r, r ∉ E → s.reg r = t.reg r) ∧ s.arr = t.arr

/-- The cost of one increment of the counter register `cnt` at the value `c`. -/
def incC (cnt c : ℕ) : ℕ := acc cnt (c : ℤ) + 2 + cN c 1 + acc cnt ((c + 1 : ℕ) : ℤ)

theorem incC_le {cnt c Z : ℕ} (hc : c + 1 < 2 ^ Z) : incC cnt c ≤ cB Z + 2 * cnt.size + 2 * Z + 4 := by
  have h1 : c.size ≤ Z := Nat.size_le.2 (by omega)
  have h2 : (c + 1).size ≤ Z := Nat.size_le.2 hc
  have h3 : cN c 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [incC, acc, Int.natAbs_natCast]
  omega

theorem Prog.wregs_sub : ∀ P : Prog, P.wregs ⊆ P.regs
  | .ins i => by
    cases i with
    | mov d x => cases d <;> simp [Prog.wregs, Prog.regs, Ins.wregs, Ins.regs, Dst.wregs, Dst.regs]
    | op o d x y => cases d <;> simp [Prog.wregs, Prog.regs, Ins.wregs, Ins.regs, Dst.wregs, Dst.regs]
    | emit w x => simp [Prog.wregs, Ins.wregs]
  | .skip => by simp [Prog.wregs]
  | .seq p q => fun x hx => by
    simp only [Prog.wregs, Prog.regs, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (Prog.wregs_sub p h)
    · exact Or.inr (Prog.wregs_sub q h)
  | .ite c p q => fun x hx => by
    simp only [Prog.wregs, Prog.regs, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inr (Or.inl (Prog.wregs_sub p h))
    · exact Or.inr (Or.inr (Prog.wregs_sub q h))
  | .rep k p => fun x hx => by
    simp only [Prog.wregs, Prog.regs, List.mem_append] at hx ⊢
    exact Or.inr (Prog.wregs_sub p hx)

theorem Prog.warrs_sub : ∀ P : Prog, P.warrs ⊆ P.arrs
  | .ins i => by
    cases i with
    | mov d x => simp [Prog.warrs, Prog.arrs, Ins.warrs, Ins.arrs]
    | op o d x y => simp [Prog.warrs, Prog.arrs, Ins.warrs, Ins.arrs]
    | emit w x => simp [Prog.warrs, Ins.warrs]
  | .skip => by simp [Prog.warrs]
  | .seq p q => fun x hx => by
    simp only [Prog.warrs, Prog.arrs, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (Prog.warrs_sub p h)
    · exact Or.inr (Prog.warrs_sub q h)
  | .ite c p q => fun x hx => by
    simp only [Prog.warrs, Prog.arrs, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inr (Or.inl (Prog.warrs_sub p h))
    · exact Or.inr (Or.inr (Prog.warrs_sub q h))
  | .rep k p => fun x hx => by
    simp only [Prog.warrs, Prog.arrs, List.mem_append] at hx ⊢
    exact Or.inr (Prog.warrs_sub p hx)

/-- **Locality outside a set of registers**: a program that names no register of `E` keeps two states that
agree outside `E` in agreement, at equal cost, appending the same bits. -/
theorem Prog.agree_out (P : Prog) {E : List ℕ} (hE : ∀ r ∈ P.regs, r ∉ E) {s t : St} (h : AgreeOut E s t) :
    AgreeOut E (P.run s).val (P.run t).val ∧ (P.run s).cost = (P.run t).cost ∧
      ∃ w : List Bool, (P.run s).val.out = s.out ++ w ∧ (P.run t).val.out = t.out ++ w := by
  have ha : AgreeOn P.regs P.arrs s t := ⟨fun r hr => h.1 r (hE r hr), fun A _ => by rw [h.2]⟩
  obtain ⟨a1, a2, a3⟩ := Prog.agree P (List.Subset.refl _) (List.Subset.refl _) ha
  refine ⟨⟨fun r hr => ?_, ?_⟩, a2, a3⟩
  · by_cases hm : r ∈ P.regs
    · exact a1.1 r hm
    · have hw : r ∉ P.wregs := fun h' => hm (Prog.wregs_sub P h')
      rw [Prog.reg_frame P s r hw, Prog.reg_frame P t r hw]
      exact h.1 r hr
  · funext A
    by_cases hm : A ∈ P.arrs
    · exact a1.2 A hm
    · have hw : A ∉ P.warrs := fun h' => hm (Prog.warrs_sub P h')
      rw [Prog.arr_frame P s A hw, Prog.arr_frame P t A hw, h.2]

/-- The relation between a counting run (from `s` to `s'`, cost `ca`) and a writing run (from `t` to `t'`, cost
`cb`). -/
def TwoPass (cnt vr : ℕ) (s t s' t' : St) (ca cb : ℕ) : Prop :=
  AgreeOut [cnt, vr] s' t' ∧ s'.out = s.out ∧ t'.reg vr = t.reg vr ∧ 0 ≤ s'.reg cnt ∧
    ∃ n : ℕ, s'.reg cnt = s.reg cnt + n ∧
      (∃ w : List Bool, t'.out = t.out ++ w ∧ w.length = n * (3 + 2 * (t.reg vr).toNat)) ∧
      ca ≤ cb + ∑ i ∈ Finset.range n, incC cnt ((s.reg cnt).toNat + i)

theorem TwoPass.refl {cnt vr : ℕ} {s t : St} (h : AgreeOut [cnt, vr] s t) (h0 : 0 ≤ s.reg cnt) :
    TwoPass cnt vr s t s t 0 0 :=
  ⟨h, rfl, rfl, h0, 0, by simp, ⟨[], by simp, by simp⟩, by simp⟩

theorem TwoPass.trans {cnt vr : ℕ} {s t s₁ t₁ s₂ t₂ : St} {ca cb ca' cb' : ℕ}
    (h₁ : TwoPass cnt vr s t s₁ t₁ ca cb) (h₂ : TwoPass cnt vr s₁ t₁ s₂ t₂ ca' cb') (h0 : 0 ≤ s.reg cnt) :
    TwoPass cnt vr s t s₂ t₂ (ca + ca') (cb + cb') := by
  obtain ⟨a1, a2, a3, a4, n₁, a5, ⟨w₁, a6, a7⟩, a8⟩ := h₁
  obtain ⟨b1, b2, b3, b4, n₂, b5, ⟨w₂, b6, b7⟩, b8⟩ := h₂
  refine ⟨b1, b2.trans a2, b3.trans a3, b4, n₁ + n₂, by rw [b5, a5]; push_cast; ring,
    ⟨w₁ ++ w₂, by rw [b6, a6, List.append_assoc], ?_⟩, ?_⟩
  · rw [List.length_append, a7, b7, a3, Nat.add_mul]
  · have e : (s₁.reg cnt).toNat = (s.reg cnt).toNat + n₁ := by rw [a5]; omega
    rw [e] at b8
    rw [Finset.sum_range_add]
    have : ∑ i ∈ Finset.range n₂, incC cnt ((s.reg cnt).toNat + n₁ + i) =
        ∑ i ∈ Finset.range n₂, incC cnt ((s.reg cnt).toNat + (n₁ + i)) :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]
    omega

theorem TwoPass.add {cnt vr : ℕ} {s t s' t' : St} {ca cb : ℕ} (h : TwoPass cnt vr s t s' t' ca cb) (k : ℕ) :
    TwoPass cnt vr s t s' t' (k + ca) (k + cb) := by
  obtain ⟨a1, a2, a3, a4, n, a5, a6, a7⟩ := h
  exact ⟨a1, a2, a3, a4, n, a5, a6, by omega⟩

theorem iter_two_pass {cnt vr : ℕ} (f g : St → Cnt St) (c : ℕ)
    (hstep : ∀ s t, AgreeOut [cnt, vr] s t → 0 ≤ s.reg cnt → TwoPass cnt vr s t (f s).val (g t).val (f s).cost (g t).cost) :
    ∀ m s t, AgreeOut [cnt, vr] s t → 0 ≤ s.reg cnt →
      TwoPass cnt vr s t (iter f c m s).val (iter g c m t).val (iter f c m s).cost (iter g c m t).cost
  | 0, s, t, h, h0 => by simpa [iter] using TwoPass.refl h h0
  | m + 1, s, t, h, h0 => by
    have a := hstep s t h h0
    have b := iter_two_pass f g c hstep m _ _ a.1 a.2.2.2.1
    rw [iter_succ_val, iter_succ_val, iter_succ_cost, iter_succ_cost, Nat.add_assoc, Nat.add_assoc]
    exact (a.trans b h0).add c

theorem Arg.agree_out {E : List ℕ} (x : Arg) (hx : ∀ r ∈ x.regs, r ∉ E) {s t : St} (h : AgreeOut E s t) :
    x.val s = x.val t ∧ x.cost s = x.cost t := by
  cases x with
  | imm k => exact ⟨rfl, rfl⟩
  | reg r =>
    have := h.1 r (hx r (by simp [Arg.regs]))
    simp [Arg.val, Arg.cost, this]
  | idx A r =>
    have := h.1 r (hx r (by simp [Arg.regs]))
    simp [Arg.val, Arg.cost, this, h.2]

/-- **The two-pass lemma.** -/
theorem GProg.two_pass (cnt vr : ℕ) : ∀ P : GProg, cnt ∉ P.regs → vr ∉ P.regs → P.NoEmit →
    ∀ s t, AgreeOut [cnt, vr] s t → 0 ≤ s.reg cnt →
      TwoPass cnt vr s t ((P.countP cnt).run s).val ((P.emitP (.reg vr)).run t).val
        ((P.countP cnt).run s).cost ((P.emitP (.reg vr)).run t).cost
  | .ins i, hc, hv, hn, s, t, h, h0 => by
    have hE : ∀ r ∈ (Prog.ins i).regs, r ∉ [cnt, vr] := by
      intro r hr hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hc hr
      · exact hv hr
    obtain ⟨a1, a2, w, a3, a4⟩ := Prog.agree_out (.ins i) hE h
    have hw : ∀ u : St, ((Prog.ins i).run u).val.out = u.out := by
      intro u
      cases i with
      | mov d x => exact _root_.LinearQuerySynthesis.IBC.W1ga.put_outW d u _
      | op o d x y => exact _root_.LinearQuerySynthesis.IBC.W1ga.put_outW d u _
      | emit w x => exact absurd hn id
    have hwe : w = [] := by
      have := a3; rw [hw s] at this; simpa using this
    subst hwe
    have hcw : cnt ∉ (Prog.ins i).wregs := fun h' => hc (Prog.wregs_sub _ h')
    have hvw : vr ∉ (Prog.ins i).wregs := fun h' => hv (Prog.wregs_sub _ h')
    refine ⟨a1, hw s, Prog.reg_frame _ t vr hvw, ?_, 0, ?_, ⟨[], by show ((Prog.ins i).run t).val.out = t.out ++ []; exact a4, by simp⟩, ?_⟩
    · show 0 ≤ ((Prog.ins i).run s).val.reg cnt
      rw [Prog.reg_frame _ s cnt hcw]; exact h0
    · show ((Prog.ins i).run s).val.reg cnt = _
      rw [Prog.reg_frame _ s cnt hcw]; simp
    · show ((Prog.ins i).run s).cost ≤ ((Prog.ins i).run t).cost + _
      simp [a2]
  | .skip, _, _, _, s, t, h, h0 => TwoPass.refl h h0
  | .seq p q, hc, hv, hn, s, t, h, h0 => by
    simp only [GProg.regs, List.mem_append, not_or] at hc hv
    have a := GProg.two_pass cnt vr p hc.1 hv.1 hn.1 s t h h0
    have b := GProg.two_pass cnt vr q hc.2 hv.2 hn.2 _ _ a.1 a.2.2.2.1
    simp only [GProg.countP, GProg.emitP, run_seq_val, run_seq_cost]
    exact a.trans b h0
  | .ite c p q, hc, hv, hn, s, t, h, h0 => by
    simp only [GProg.regs, List.mem_append, not_or] at hc hv
    have hE : ∀ r ∈ c.regs, r ∉ [cnt, vr] := by
      intro r hr hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hc.1 hr
      · exact hv.1 hr
    obtain ⟨e1, e2⟩ := Arg.agree_out c hE h
    simp only [GProg.countP, GProg.emitP]
    by_cases hb : c.val s ≠ 0
    · have hb' : c.val t ≠ 0 := by rw [← e1]; exact hb
      rw [run_ite_pos c _ _ s hb, run_ite_pos c _ _ t hb', e2]
      exact (GProg.two_pass cnt vr p hc.2.1 hv.2.1 hn.1 s t h h0).add (c.cost t + 1)
    · have hb' : ¬ c.val t ≠ 0 := by rw [← e1]; exact hb
      rw [run_ite_neg c _ _ s hb, run_ite_neg c _ _ t hb', e2]
      exact (GProg.two_pass cnt vr q hc.2.2 hv.2.2 hn.2 s t h h0).add (c.cost t + 1)
  | .rep k p, hc, hv, hn, s, t, h, h0 => by
    simp only [GProg.regs, List.mem_append, not_or] at hc hv
    have hE : ∀ r ∈ k.regs, r ∉ [cnt, vr] := by
      intro r hr hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hc.1 hr
      · exact hv.1 hr
    obtain ⟨e1, e2⟩ := Arg.agree_out k hE h
    simp only [GProg.countP, GProg.emitP]
    rw [run_rep_val, run_rep_val, run_rep_cost, run_rep_cost, ← e1, e2]
    exact (iter_two_pass _ _ _ (fun s t h h0 => GProg.two_pass cnt vr p hc.2 hv.2 hn s t h h0)
      (k.val s).toNat s t h h0).add (k.cost t + 1)
  | .gate x y z, hc, hv, _, s, t, h, h0 => by
    simp only [GProg.regs, List.mem_append, not_or] at hc hv
    have hcv : ∀ r, r ∉ [cnt, vr] → r ≠ cnt := fun r hr e => hr (by simp [e])
    obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, s.reg cnt = c0 := ⟨(s.reg cnt).toNat, by omega⟩
    have hval : ((GProg.countP cnt (.gate x y z)).run s).val = s.setReg cnt ((c0 + 1 : ℕ) : ℤ) := by
      simp only [GProg.countP, incP, run_ins, Ins.run, Arg.val, Dst.put, Op.app, hc0]
      push_cast; rfl
    have hcost : ((GProg.countP cnt (.gate x y z)).run s).cost = incC cnt c0 := by
      simp only [GProg.countP, incP, run_ins, Ins.run, Arg.val, Arg.cost, Dst.cost, Op.app, hc0, incC, cI]
      have n1 : Int.natAbs 1 = 1 := rfl
      have e : ((c0 : ℤ) + 1) = ((c0 + 1 : ℕ) : ℤ) := by push_cast; rfl
      simp only [n1, Int.natAbs_natCast, e]
      rfl
    have he := emitG_run x y z (.reg vr) t
    simp only [GProg.emitP]
    rw [hval, hcost, he]
    refine ⟨⟨fun r hr => ?_, h.2⟩, rfl, rfl, by simp only [St.setReg, Function.update_self]; omega, 1, ?_,
      ⟨_, rfl, ?_⟩, ?_⟩
    · simp only [St.setReg, Function.update_of_ne (hcv r hr)]
      exact h.1 r hr
    · simp only [St.setReg, Function.update_self, hc0]; push_cast; ring
    · simp only [List.length_append, bitsN_length, Arg.val]; ring
    · simp only [Finset.sum_range_one, Nat.add_zero, hc0, Int.toNat_natCast]
      omega

end IBC

end LinearQuerySynthesis

