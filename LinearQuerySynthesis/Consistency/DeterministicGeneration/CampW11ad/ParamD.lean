import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.K
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Code

set_option autoImplicit false

/-!
# The parameter programs, uncounted

* `neP_pure`, `zeP_pure`: value in register `b`, registers below `b`, arrays and tape kept, cost
 `≤ ob · cB Z + 12 · neSz · (cB Z + size neSz)`;
* `neP_pureW`, `zeP_pureW`: the same with `neSz < 2^(Z+1)`: cost `≤ (ob + 24 neSz) · cB Z`;
* `testP`, `testP_pureW`: the filter of GL, `b:= [t = 1]` for an integer table entry, cost
 `≤ (ob + 24 zeSz + 4) · cB Z`.

Independent of `Lay` and `B2V`: usable by any interpreter that keeps the environment in arrays
`g, g + 1, …` (`EnvAt`) and the loop variables in registers `c, c + 1, …` (`CtxAt`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace F1aD

open Exec Gen

theorem size_le_cB_of {n Z : ℕ} (h : n < 2 ^ (Z + 1)) : n.size ≤ cB Z :=
  (Nat.size_le.2 h).trans (by have := two_Z_le_cB Z; omega)

/--
 **A number template into register `b`, uncounted** (`F1a_NE_szK_at`, the counted evaluation folded
by `NE.cost_le`).
-/
theorem neP_pure {g T L : ℕ} (t : NE) {c b a Z : ℕ} {E : Env} {ctx : List ℕ} (hcb : c + L ≤ b)
    (hga : g + 2 + 2 * T ≤ a) (hL : ctx.length = L) (hba : b + a < 2 ^ Z) (ht : t.Lt E ctx Z) {s : St}
    (henv : EnvAt s g T E) (hc : CtxAt s c ctx) :
    ((TmplM.neP g T L c t b).run s).val.reg b = (t.eval E ctx : ℤ) ∧
      (∀ j < b, ((TmplM.neP g T L c t b).run s).val.reg j = s.reg j) ∧
      ((TmplM.neP g T L c t b).run s).val.arr = s.arr ∧ ((TmplM.neP g T L c t b).run s).val.out = s.out ∧
      ((TmplM.neP g T L c t b).run s).cost ≤ t.ob * cB Z + 12 * neSz t * (cB Z + (neSz t).size) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hcost⟩ := F1a_NE_szK_at g T L t c b a hcb hga Z E ctx hL hba ht s ⟨henv, hc⟩
  rw [NE.evalC_val] at h1
  have hob := NE.cost_le E ctx t ht
  exact ⟨h1, h2, h3, h4, by simp only at hcost; omega⟩

/--  **An integer template into register `b`, uncounted** (`F1a_ZE_szK_at` with `ZE.cost_le`). -/
theorem zeP_pure {g T L : ℕ} (t : ZE) {c b a Z : ℕ} {E : Env} {ctx : List ℕ} (hcb : c + L ≤ b)
    (hga : g + 2 + 2 * T ≤ a) (hL : ctx.length = L) (hba : b + a < 2 ^ Z) (ht : t.Lt E ctx Z) {s : St}
    (henv : EnvAt s g T E) (hc : CtxAt s c ctx) :
    ((TmplM.zeP g T L c t b).run s).val.reg b = t.eval E ctx ∧
      (∀ j < b, ((TmplM.zeP g T L c t b).run s).val.reg j = s.reg j) ∧
      ((TmplM.zeP g T L c t b).run s).val.arr = s.arr ∧ ((TmplM.zeP g T L c t b).run s).val.out = s.out ∧
      ((TmplM.zeP g T L c t b).run s).cost ≤ t.ob * cB Z + 12 * zeSz t * (cB Z + (zeSz t).size) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hcost⟩ := F1a_ZE_szK_at g T L t c b a hcb hga Z E ctx hL hba ht s ⟨henv, hc⟩
  rw [ZE.evalC_val] at h1
  have hob := ZE.cost_le E ctx t ht
  exact ⟨h1, h2, h3, h4, by simp only at hcost; omega⟩

/-- `neP_pure` with the template's size below `2^(Z+1)`: cost `≤ (ob + 24 neSz) · cB Z`. -/
theorem neP_pureW {g T L : ℕ} (t : NE) {c b a Z : ℕ} {E : Env} {ctx : List ℕ} (hcb : c + L ≤ b)
    (hga : g + 2 + 2 * T ≤ a) (hL : ctx.length = L) (hba : b + a < 2 ^ Z) (ht : t.Lt E ctx Z)
    (hsz : neSz t < 2 ^ (Z + 1)) {s : St} (henv : EnvAt s g T E) (hc : CtxAt s c ctx) :
    ((TmplM.neP g T L c t b).run s).val.reg b = (t.eval E ctx : ℤ) ∧
      (∀ j < b, ((TmplM.neP g T L c t b).run s).val.reg j = s.reg j) ∧
      ((TmplM.neP g T L c t b).run s).val.arr = s.arr ∧ ((TmplM.neP g T L c t b).run s).val.out = s.out ∧
      ((TmplM.neP g T L c t b).run s).cost ≤ (t.ob + 24 * neSz t) * cB Z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := neP_pure t hcb hga hL hba ht henv hc
  refine ⟨h1, h2, h3, h4, h5.trans ?_⟩
  have hs := size_le_cB_of hsz
  have : 12 * neSz t * (cB Z + (neSz t).size) ≤ 24 * neSz t * cB Z := by
    calc 12 * neSz t * (cB Z + (neSz t).size) ≤ 12 * neSz t * (cB Z + cB Z) := by gcongr
      _ = 24 * neSz t * cB Z := by ring
  have e : (t.ob + 24 * neSz t) * cB Z = t.ob * cB Z + 24 * neSz t * cB Z := by ring
  omega

/-- `zeP_pure` with the template's size below `2^(Z+1)`: cost `≤ (ob + 24 zeSz) · cB Z`. -/
theorem zeP_pureW {g T L : ℕ} (t : ZE) {c b a Z : ℕ} {E : Env} {ctx : List ℕ} (hcb : c + L ≤ b)
    (hga : g + 2 + 2 * T ≤ a) (hL : ctx.length = L) (hba : b + a < 2 ^ Z) (ht : t.Lt E ctx Z)
    (hsz : zeSz t < 2 ^ (Z + 1)) {s : St} (henv : EnvAt s g T E) (hc : CtxAt s c ctx) :
    ((TmplM.zeP g T L c t b).run s).val.reg b = t.eval E ctx ∧
      (∀ j < b, ((TmplM.zeP g T L c t b).run s).val.reg j = s.reg j) ∧
      ((TmplM.zeP g T L c t b).run s).val.arr = s.arr ∧ ((TmplM.zeP g T L c t b).run s).val.out = s.out ∧
      ((TmplM.zeP g T L c t b).run s).cost ≤ (t.ob + 24 * zeSz t) * cB Z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := zeP_pure t hcb hga hL hba ht henv hc
  refine ⟨h1, h2, h3, h4, h5.trans ?_⟩
  have hs := size_le_cB_of hsz
  have : 12 * zeSz t * (cB Z + (zeSz t).size) ≤ 24 * zeSz t * cB Z := by
    calc 12 * zeSz t * (cB Z + (zeSz t).size) ≤ 12 * zeSz t * (cB Z + cB Z) := by gcongr
      _ = 24 * zeSz t * cB Z := by ring
  have e : (t.ob + 24 * zeSz t) * cB Z = t.ob * cB Z + 24 * zeSz t * cB Z := by ring
  omega

/-! ## The filter of GL -/

/-- **The filter test** `b := [t = 1]`: the integer template into `b`, then one comparison. -/
def testP (g T L c : ℕ) (t : ZE) (b : ℕ) : Prog :=
  .seq (TmplM.zeP g T L c t b) (.ins (.op .eq (.reg b) (.reg b) (.imm 1)))

theorem acc_le_cB {r Z : ℕ} {x : ℤ} (hr : r < 2 ^ Z) (hx : x.natAbs < 2 ^ Z) : acc r x ≤ cB Z := by
  have h1 := Nat.size_le.2 hr
  have h2 := Nat.size_le.2 hx
  have := two_Z_le_cB Z
  unfold acc; omega

/-- **The filter test, uncounted**: `b` holds `1` if the table entry is `1`, else `0`; registers below `b`,
arrays and tape kept; cost `≤ (ob + 24 zeSz + 4) · cB Z`. -/
theorem testP_pureW {g T L : ℕ} (t : ZE) {c b a Z : ℕ} {E : Env} {ctx : List ℕ} (hcb : c + L ≤ b)
    (hga : g + 2 + 2 * T ≤ a) (hL : ctx.length = L) (hba : b + a < 2 ^ Z) (ht : t.Lt E ctx Z)
    (hsz : zeSz t < 2 ^ (Z + 1)) {s : St} (henv : EnvAt s g T E) (hc : CtxAt s c ctx) :
    ((testP g T L c t b).run s).val.reg b = (if t.eval E ctx = 1 then 1 else 0) ∧
      (∀ j < b, ((testP g T L c t b).run s).val.reg j = s.reg j) ∧
      ((testP g T L c t b).run s).val.arr = s.arr ∧ ((testP g T L c t b).run s).val.out = s.out ∧
      ((testP g T L c t b).run s).cost ≤ (t.ob + 24 * zeSz t + 4) * cB Z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := zeP_pureW t hcb hga hL hba ht hsz henv hc
  set s1 := ((TmplM.zeP g T L c t b).run s).val with hs1
  have hv : (t.eval E ctx).natAbs < 2 ^ Z := ZE.lt_root ht
  have hbZ : b < 2 ^ Z := by omega
  have hZ : 1 ≤ Z := by
    rcases Nat.eq_zero_or_pos Z with h | h
    · subst h; simp at hba; omega
    · exact h
  have e1 : ((Prog.ins (.op .eq (.reg b) (.reg b) (.imm 1))).run s1).val =
      s1.setReg b (if t.eval E ctx = 1 then 1 else 0) := by
    simp only [Prog.run, Ins.run, Dst.put, Arg.val, Op.app, h1]
  have hres : (if t.eval E ctx = 1 then (1 : ℤ) else 0).natAbs < 2 ^ Z := by
    have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
    split
    · simpa using this
    · simp
  have c1 : ((Prog.ins (.op .eq (.reg b) (.reg b) (.imm 1))).run s1).cost ≤ 4 * cB Z := by
    simp only [Prog.run, Ins.run, Dst.cost, Arg.cost, Arg.val, Op.app, h1]
    have a1 := acc_le_cB hbZ hv
    have a2 := acc_le_cB hbZ hres
    have hs1' : (Int.natAbs 1).size = 1 := by decide
    have hci : cI (t.eval E ctx) 1 ≤ cB Z := by
      have h2 := Nat.size_le.2 hv
      unfold cI cN cB
      have : (t.eval E ctx).natAbs.size + (Int.natAbs 1).size + 1 ≤ 2 * Z + 1 := by rw [hs1']; omega
      nlinarith
    have := two_Z_le_cB Z
    rw [hs1']
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((Prog.ins _).run ((TmplM.zeP g T L c t b).run s).val).val.reg b = _
    rw [← hs1, e1]; simp [St.setReg]
  · intro j hj
    show ((Prog.ins _).run ((TmplM.zeP g T L c t b).run s).val).val.reg j = _
    rw [← hs1, e1]
    simp only [St.setReg, Function.update_of_ne (Nat.ne_of_lt hj)]
    exact h2 j hj
  · show ((Prog.ins _).run ((TmplM.zeP g T L c t b).run s).val).val.arr = _
    rw [← hs1, e1]; exact h3
  · show ((Prog.ins _).run ((TmplM.zeP g T L c t b).run s).val).val.out = _
    rw [← hs1, e1]; exact h4
  · rw [testP, run_seq_cost, ← hs1]
    have e : (t.ob + 24 * zeSz t + 4) * cB Z = (t.ob + 24 * zeSz t) * cB Z + 4 * cB Z := by ring
    omega

end F1aD

end IBC

end LinearQuerySynthesis
