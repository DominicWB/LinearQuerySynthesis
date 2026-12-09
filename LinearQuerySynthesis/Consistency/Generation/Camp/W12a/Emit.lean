import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Split

set_option autoImplicit false

/-!  # Phase (4), emission of the `W` constant gates and the word store -/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC

/-! ## Blocks charged by a unit `X` -/

/-- One instruction costs at most `X`. -/
@[irreducible] def IOkX (X : ℕ) (i : Ins) (s : St) : Prop := (i.run s).cost ≤ X

/-- Every executed instruction and test costs at most `X` (no loops). -/
def OkX (X : ℕ) : Prog → St → Prop
  | .ins i, s => IOkX X i s
  | .skip, _ => True
  | .seq p q, s => OkX X p s ∧ OkX X q (p.run s).val
  | .ite c p q, s => c.cost s + 1 ≤ X ∧ (if c.val s ≠ 0 then OkX X p s else OkX X q s)
  | .rep _ _, _ => False

theorem okx_cost {X : ℕ} : ∀ (P : Prog) (s : St), OkX X P s → (P.run s).cost ≤ sz P * X
  | .ins i, s, h => by
    change IOkX X i s at h
    unfold IOkX at h
    show (i.run s).cost ≤ 1 * X
    rw [one_mul]; exact h
  | .skip, s, _ => by simp [sz]
  | .seq p q, s, h => by
    have a := okx_cost p s h.1
    have b := okx_cost q _ h.2
    rw [run_seq_cost]; simp only [sz]; rw [Nat.add_mul]; omega
  | .ite c p q, s, h => by
    obtain ⟨h1, h2⟩ := h
    have hp : sz p * X ≤ max (sz p) (sz q) * X := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hq : sz q * X ≤ max (sz p) (sz q) * X := Nat.mul_le_mul_right _ (le_max_right _ _)
    by_cases hc : c.val s ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h2
      have := okx_cost p s h2
      simp only [Prog.run, sz, ite_eq_left_of_eq_true _ _ (eq_true hc)]; rw [Nat.add_mul, one_mul]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h2
      have := okx_cost q s h2
      simp only [Prog.run, sz, ite_eq_right_of_eq_false _ _ (eq_false hc)]; rw [Nat.add_mul, one_mul]; omega
  | .rep _ _, _, h => h.elim

section OkXIns

variable {R V X : ℕ} {s : St}

theorem okx_mvR (hX : U R V ≤ X) {d x : ℕ} (hd : d.size ≤ R) (hx : x.size ≤ R)
    (hv : (s.reg x).natAbs.size ≤ V) : OkX X (mvR d x) s := by
  change IOkX X _ s; unfold IOkX; exact (mvR_cost hd hx hv).trans hX
theorem okx_opR (hX : U R V ≤ X) {o : Op} {d x y : ℕ} (hd : d.size ≤ R) (hx : x.size ≤ R) (hy : y.size ≤ R)
    (hvx : (s.reg x).natAbs.size ≤ V) (hvy : (s.reg y).natAbs.size ≤ V) : OkX X (opR o d x y) s := by
  change IOkX X _ s; unfold IOkX; exact (opR_cost hd hx hy hvx hvy).trans hX
theorem okx_opI (hX : U R V ≤ X) {o : Op} {d x : ℕ} {k : ℤ} (hd : d.size ≤ R) (hx : x.size ≤ R)
    (hvx : (s.reg x).natAbs.size ≤ V) (hk : k.natAbs.size ≤ V) : OkX X (opI o d x k) s := by
  change IOkX X _ s; unfold IOkX; exact (opI_cost hd hx hvx hk).trans hX
theorem okx_rdA (hX : U R V ≤ X) {d A r : ℕ} (hd : d.size ≤ R) (hA : A.size ≤ R) (hr : r.size ≤ R)
    (hvr : (s.reg r).natAbs.size ≤ V) (hv : (s.arr A (s.reg r).toNat).natAbs.size ≤ V) :
    OkX X (rdA d A r) s := by
  change IOkX X _ s; unfold IOkX; exact (rdA_cost hd hA hr hvr hv).trans hX
theorem okx_wrA (hX : U R V ≤ X) {A r x : ℕ} (hA : A.size ≤ R) (hr : r.size ≤ R) (hx : x.size ≤ R)
    (hvr : (s.reg r).natAbs.size ≤ V) (hvx : (s.reg x).natAbs.size ≤ V) : OkX X (wrA A r x) s := by
  change IOkX X _ s; unfold IOkX; exact (wrA_cost hA hr hx hvr hvx).trans hX
theorem okx_e3 (hX : U R V ≤ X) {r : ℕ} (hr : r.size ≤ R) (hv : (s.reg r).natAbs.size ≤ V) :
    OkX X (.ins (.emit (.imm 3) (.reg r))) s := by
  change IOkX X _ s; unfold IOkX
  refine le_trans ?_ hX
  simp only [Ins.run, Arg.cost, Arg.val, acc, U]
  have : (Int.natAbs 3).size = 2 := by decide
  have : (3 : ℤ).toNat = 3 := rfl
  nlinarith
theorem okx_e0 (hX : U R V + (s.reg 0).toNat ≤ X) (hv : (s.reg 0).natAbs.size ≤ V) :
    OkX X (.ins (.emit (.reg 0) (.imm 0))) s := by
  change IOkX X _ s; unfold IOkX
  refine le_trans ?_ hX
  simp only [Ins.run, Arg.cost, Arg.val, acc, U, Nat.size_zero, Int.natAbs_zero]
  have h1 := Nat.le_self_pow (n := 2) (by norm_num) (R + V + 1)
  omega

theorem okx_emitG {b : ℕ} (hU : U R V ≤ X) (hX : U R V + (s.reg 0).toNat ≤ X) (hb : (b + 28).size ≤ R)
    (hv28 : (s.reg (b + 28)).natAbs.size ≤ V) (hv0 : (s.reg 0).natAbs.size ≤ V) : OkX X (emitG b) s := by
  simp only [OkX, emitG, Prog.seqs]
  exact ⟨okx_e3 hU hb hv28, okx_e0 hX hv0, okx_e0 hX hv0, trivial⟩

end OkXIns

/-! ## The gate tape -/

/-- Gate `j` with the bit `bt j`. -/
def gc (bt : ℕ → ℕ) (j : ℕ) : Gt := .const ((bt j : ℕ) : ZMod 2)

theorem tape_gc_succ (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) (bt : ℕ → ℕ) (j : ℕ) :
    tapeOf e v kr B tab ((List.range (j + 1)).map (gc bt)) =
      tapeOf e v kr B tab ((List.range j).map (gc bt)) ++
        (if e then bitsN 3 (bt j % 2) ++ (bitsN v 0 ++ bitsN v 0) else []) := by
  cases e
  · rfl
  · simp only [tapeOf, ite_true, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.flatMap_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Kill.gateBits, gc, Gt.reloc,
      RandomSubcubic.ProductSerial.fields, ZMod.val_natCast]

theorem emIte_val (b : ℕ) (s : St) : ((Prog.ite (.reg 3) (emitG b) .skip).run s).val =
    { s with out := s.out ++ (if s.reg 3 ≠ 0 then bitsN 3 (s.reg (b + 28)).toNat ++
      (bitsN (s.reg 0).toNat 0 ++ bitsN (s.reg 0).toNat 0) else []) } := by
  by_cases h : s.reg 3 ≠ 0
  · simp [h, emitG, Prog.seqs, Prog.run, Ins.run, Arg.val, List.append_assoc]
  · simp [h, ite_val, Arg.val]

/-! ## The emission loop -/

/-- **The emission invariant** after `j` bits (`s0` the state at entry). -/
def EI (b a k W m v E g : ℕ) (e : Bool) (f bt : ℕ → ℕ) (kr B : ℕ) (tab : ℕ → ℕ) (s0 : St) (j : ℕ) (s : St) :
    Prop :=
  s.reg (b + 25) = (j : ℤ) ∧ s.reg (b + 26) = ((m * W + j : ℕ) : ℤ) ∧ s.reg (b + 27) = ((k + j : ℕ) : ℤ) ∧
    s.out = s0.out ++ tapeOf e v kr B tab ((List.range j).map (gc bt)) ∧
    (∀ j' < j, s.arr 1 (m * W + j') = ((k + j' : ℕ) : ℤ)) ∧
    (∀ y, (y < m * W ∨ m * W + j ≤ y) → s.arr 1 y = s0.arr 1 y) ∧
    s.reg 0 = (v : ℤ) ∧ s.reg 3 = (if e then 1 else 0) ∧ s.reg (b + 12) = (E : ℤ) ∧ s.reg (b + 9) = (g : ℤ) ∧
    (∀ u < E, s.arr (a + 1) u = (f u : ℤ)) ∧ (∀ A, A ≠ 1 → s.arr A = s0.arr A) ∧
    (∀ r < b, s.reg r = s0.reg r)

theorem emit_reg (w x : Arg) (s : St) : ((Prog.ins (.emit w x)).run s).val.reg = s.reg := rfl

set_option hygiene false in
/-- Closes the name and value bounds of one emission instruction. -/
local macro "emclose" : tactic => `(tactic| first
  | (apply nsz; omega)
  | exact le_rfl
  | (simp (disch := omega) only [sR_self, sR_ne, sR_arr, sR_out, sA_reg, h25, h26, h27, h0, h9, h12,
      Int.toNat_natCast, cast_add1, emit_reg]
     first
     | exact le_rfl
     | (apply szN (n := R) _ le_rfl; omega)
     | (simp only [Int.natAbs_one, Int.natAbs_zero, Nat.size_one, Nat.size_zero]; omega)
     | (rw [hD j hjE]; apply szN (n := R) _ le_rfl; have := hf j hjE; omega))
  | (apply szN (n := R) _ le_rfl; omega)
  | (simp only [Int.natAbs_one, Int.natAbs_zero, Nat.size_one, Nat.size_zero]; omega))

/-- **One bit.** -/
theorem em_step {b a R k W m v E g : ℕ} {e : Bool} {f bt : ℕ → ℕ} {kr B : ℕ} {tab : ℕ → ℕ} {s0 : St}
    (hb : b + 30 < 2 ^ R) (ha : a + 2 < 2 ^ R) (hmW : m * W + W < 2 ^ R) (hkW : k + W < 2 ^ R)
    (hE : E < 2 ^ R) (hvR : v < 2 ^ R) (hg : g ≤ 1) (hf : ∀ u < E, f u ≤ 1) (ha2 : 2 ≤ a)
    (hbt : ∀ j < W, bt j = if j < E then f j else g) {j : ℕ} (hj : j < W) {s : St}
    (hI : EI b a k W m v E g e f bt kr B tab s0 j s) :
    EI b a k W m v E g e f bt kr B tab s0 (j + 1) ((emBody b a).run s).val ∧
      ((emBody b a).run s).cost ≤ 11 * (U R R + v) := by
  obtain ⟨h25, h26, h27, hout, hW1, hW2, h0, h3, h12, h9, hD, hA, hlow⟩ := hI
  have hbt1 : bt j ≤ 1 := by
    rw [hbt j hj]
    split
    · exact hf j (by assumption)
    · exact hg
  have hsel : ∀ t : St, t.reg (b + 25) = (j : ℤ) → t.reg (b + 9) = (g : ℤ) →
      (∀ u < E, t.arr (a + 1) u = (f u : ℤ)) →
      (Prog.ite (.reg (b + 15)) (rdA (b + 28) (a + 1) (b + 25)) (mvR (b + 28) (b + 9))).run
        (t.setReg (b + 15) (if (j : ℤ) < (E : ℤ) then 1 else 0)) =
      ⟨t.setReg (b + 15) (if (j : ℤ) < (E : ℤ) then 1 else 0) |>.setReg (b + 28) (bt j),
        acc (b + 15) (if (j : ℤ) < (E : ℤ) then 1 else 0) + 1 +
          (if j < E then acc (b + 25) j + ((a + 1).size + acc j (f j)) + acc (b + 28) (f j)
           else acc (b + 9) g + acc (b + 28) g)⟩ := by
    intro t t25 t9 tD
    by_cases hjE : j < E
    · have c : ((j : ℤ) < (E : ℤ)) := by exact_mod_cast hjE
      rw [ite_pos _ _ _ _ (by simp [c])]
      simp (disch := omega) only [rdA_run, sR_ne, sR_self, t25, Int.toNat_natCast, sR_arr, tD j hjE, c,
        ↓reduceIte, hjE, hbt j hj]
    · have c : ¬ ((j : ℤ) < (E : ℤ)) := by exact_mod_cast hjE
      rw [ite_neg _ _ _ _ (by simp [c])]
      simp (disch := omega) only [mvR_run, sR_ne, sR_self, t9, c, ↓reduceIte, hjE, hbt j hj]
  have hsel' := hsel s h25 h9 hD
  have hbtlt : bt j % 2 = bt j := Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try simp (disch := omega) only [emBody, Prog.seqs, run_seq_val, skip_val, opR_run, opI_run, wrA_run,
    Op.app, h25, h12, hsel', emIte_val, sR_self, sR_ne, sA_reg, sR_arr, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other, h26, h27, h0, h3, h9,
    Int.toNat_natCast, sR_out, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr]
  · push_cast; ring
  · push_cast; ring
  · push_cast; ring
  · rw [hout, tape_gc_succ, hbtlt, List.append_assoc]
    cases e <;> simp
  · intro j' hj'
    rcases Nat.lt_or_ge j' j with h | h
    · rw [sA_self_ne _ _ _ (show m * W + j' ≠ m * W + j by omega)]; exact hW1 j' h
    · rw [show j' = j by omega, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self]
  · intro y hy
    rw [sA_self_ne _ _ _ (show y ≠ m * W + j by omega)]; exact hW2 y (by omega)
  · intro u hu
    exact hD u hu
  · intro A hA1
    rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA1]; exact hA A hA1
  · intro r hr
    simp (disch := omega) only [sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr]
    exact hlow r hr
  · have hU : U R R ≤ U R R + v := Nat.le_add_right _ _
    have hR1 : 1 ≤ R := by
      rcases Nat.eq_zero_or_pos R with h | h
      · subst h; simp at hb
      · exact h
    have hok : OkX (U R R + v) (emBody b a) s := by
      by_cases hjE : j < E <;> cases e <;>
        simp (disch := omega) only [OkX, emBody, Prog.seqs, Arg.val, Arg.cost, opR_run, opI_run, wrA_run, Op.app,
            h25, h12, hsel', emIte_val, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, h26, h27, h0, h3, Int.toNat_natCast, and_true, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, Bool.false_eq_true, sR_out] <;>
        (try simp only [Nat.cast_lt, hjE, ↓reduceIte, one_ne_zero, not_false_eq_true, not_true_eq_false]) <;>
        (repeat' apply And.intro) <;>
        first
        | trivial
        | (apply okx_opR hU <;> emclose)
        | (apply okx_rdA hU <;> emclose)
        | (apply okx_mvR hU <;> emclose)
        | (apply okx_e3 hU <;> emclose)
        | (apply okx_e0 (R := R) (V := R) <;> emclose)
        | (apply okx_wrA hU <;> emclose)
        | (apply okx_opI hU <;> emclose)
        | (refine (acc1_le ?_ ?_).trans hU <;> emclose)
    have hsz : sz (emBody b a) = 11 := rfl
    exact (okx_cost _ s hok).trans (by rw [hsz])

end CstW12a

end IBC

end LinearQuerySynthesis
