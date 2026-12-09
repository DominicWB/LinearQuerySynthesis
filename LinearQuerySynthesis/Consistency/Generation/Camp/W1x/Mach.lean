import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Newton

set_option autoImplicit false

/-!
* `Runs P s s' c`: `P` takes `s` to exactly `s'` within `c` (`Runs.seq`, `Runs.mono`, `Runs.skip`).
* One uniform charge per instruction, `iC V Zi = 8 ((V + 1)² cB Zi)`, when every register or array name
  is below `2^Zi` and every value read or written below `2^V` (`op_rr`, `op_ri`, `op_ir`, `mov_rr`,
  `mov_ri`, `mov_ar`); the loop rule `rep_rule` (count in a register).
* The programs: `isqP c` (Newton square root on registers `c … c+6`) and `rtP c A₁ A₂` (the root tables),
  and the integer recurrence `rC` of the half-angle table at scale `2^pr`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1x

open Exec Gen W1jB

/-! ### Exact runs -/

/-- `P` takes `s` to exactly `s'` within `c`. -/
def Runs (P : Prog) (s s' : St) (c : ℕ) : Prop := (P.run s).val = s' ∧ (P.run s).cost ≤ c

theorem Runs.seq {p q : Prog} {s s1 s2 : St} {c1 c2 : ℕ} (h1 : Runs p s s1 c1) (h2 : Runs q s1 s2 c2) :
    Runs (.seq p q) s s2 (c1 + c2) := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  subst a1
  exact ⟨b1, by rw [run_seq_cost]; omega⟩

theorem Runs.mono {P : Prog} {s s' : St} {c c' : ℕ} (h : Runs P s s' c) (hc : c ≤ c') : Runs P s s' c' :=
  ⟨h.1, h.2.trans hc⟩

theorem Runs.skip (s : St) : Runs .skip s s 0 := ⟨rfl, le_rfl⟩

/-! ### The uniform charge of one instruction -/

/-- `(V + 1)² cB Zi`. -/
def iQ (V Zi : ℕ) : ℕ := (V + 1) ^ 2 * cB Zi

/-- **The charge bound of one instruction**: `8 (V + 1)² cB Zi`. -/
def iC (V Zi : ℕ) : ℕ := 8 * iQ V Zi

theorem cB_ge (Zi : ℕ) : 4 ≤ cB Zi ∧ Zi + 1 ≤ cB Zi := by
  unfold cB; constructor <;> nlinarith [Nat.zero_le Zi]

theorem acc_le_Q (V Zi : ℕ) : Zi + V + 1 ≤ iQ V Zi := by
  obtain ⟨h4, h1⟩ := cB_ge Zi
  have h2 : V + 1 ≤ (V + 1) ^ 2 := by nlinarith
  unfold iQ
  nlinarith

theorem iQ_mono {V V' : ℕ} (Zi : ℕ) (h : V ≤ V') : iQ V Zi ≤ iQ V' Zi := by
  unfold iQ
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)

theorem iC_mono {V V' : ℕ} (Zi : ℕ) (h : V ≤ V') : iC V Zi ≤ iC V' Zi := by
  unfold iC; have := iQ_mono Zi h; omega

theorem cI_le_Q {x y : ℤ} {V : ℕ} (Zi : ℕ) (hx : x.natAbs < 2 ^ V) (hy : y.natAbs < 2 ^ V) :
    cI x y ≤ 4 * iQ V Zi := by
  have h1 := Nat.size_le.2 hx
  have h2 := Nat.size_le.2 hy
  obtain ⟨h4, -⟩ := cB_ge Zi
  have h3 : cI x y ≤ 4 * (2 * V + 1) ^ 2 := by
    unfold cI cN
    have : x.natAbs.size + y.natAbs.size + 1 ≤ 2 * V + 1 := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  have h5 : (2 * V + 1) ^ 2 ≤ 4 * (V + 1) ^ 2 := by nlinarith
  unfold iQ
  nlinarith

theorem imm_le_Q {k : ℤ} {V : ℕ} (Zi : ℕ) (hk : k.natAbs < 2 ^ V) : k.natAbs.size + 1 ≤ iQ V Zi := by
  have h1 := Nat.size_le.2 hk
  have := acc_le_Q V Zi
  omega

theorem cN_le_iC {m V : ℕ} (Zi : ℕ) (hm : m < 2 ^ V) : cN m 1 ≤ iC V Zi := by
  have h1 := Nat.size_le.2 hm
  have hs1 : (1 : ℕ).size = 1 := Nat.size_one
  obtain ⟨h4, -⟩ := cB_ge Zi
  unfold cN iC iQ
  rw [hs1]
  have : (m.size + 1 + 1) ^ 2 ≤ (2 * (V + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

theorem acc_le_iC {r m V Zi : ℕ} (hr : r < 2 ^ Zi) (hm : m < 2 ^ V) : acc r m + 1 ≤ iC V Zi := by
  have h1 := acc_le (x := (m : ℤ)) hr (by simpa using hm)
  have := acc_le_Q V Zi
  unfold iC
  omega

/-! ### The instructions -/

theorem op_rr (o : Op) (d a b : ℕ) (s : St) {V Zi : ℕ} (hd : d < 2 ^ Zi) (ha : a < 2 ^ Zi)
    (hb : b < 2 ^ Zi) (hva : (s.reg a).natAbs < 2 ^ V) (hvb : (s.reg b).natAbs < 2 ^ V)
    (hvr : (o.app (s.reg a) (s.reg b)).natAbs < 2 ^ V) :
    Runs (.ins (.op o (.reg d) (.reg a) (.reg b))) s (s.setReg d (o.app (s.reg a) (s.reg b))) (iC V Zi) := by
  refine ⟨rfl, ?_⟩
  show acc a (s.reg a) + acc b (s.reg b) + cI (s.reg a) (s.reg b) + acc d (o.app (s.reg a) (s.reg b)) ≤ _
  have e1 := acc_le ha hva
  have e2 := acc_le hb hvb
  have e3 := acc_le hd hvr
  have e4 := cI_le_Q Zi hva hvb
  have e5 := acc_le_Q V Zi
  unfold iC
  omega

theorem op_ri (o : Op) (d a : ℕ) (k : ℤ) (s : St) {V Zi : ℕ} (hd : d < 2 ^ Zi) (ha : a < 2 ^ Zi)
    (hva : (s.reg a).natAbs < 2 ^ V) (hk : k.natAbs < 2 ^ V) (hvr : (o.app (s.reg a) k).natAbs < 2 ^ V) :
    Runs (.ins (.op o (.reg d) (.reg a) (.imm k))) s (s.setReg d (o.app (s.reg a) k)) (iC V Zi) := by
  refine ⟨rfl, ?_⟩
  show acc a (s.reg a) + (k.natAbs.size + 1) + cI (s.reg a) k + acc d (o.app (s.reg a) k) ≤ _
  have e1 := acc_le ha hva
  have e2 := imm_le_Q Zi hk
  have e3 := acc_le hd hvr
  have e4 := cI_le_Q Zi hva hk
  have e5 := acc_le_Q V Zi
  unfold iC
  omega

theorem op_ir (o : Op) (d : ℕ) (k : ℤ) (b : ℕ) (s : St) {V Zi : ℕ} (hd : d < 2 ^ Zi) (hb : b < 2 ^ Zi)
    (hk : k.natAbs < 2 ^ V) (hvb : (s.reg b).natAbs < 2 ^ V) (hvr : (o.app k (s.reg b)).natAbs < 2 ^ V) :
    Runs (.ins (.op o (.reg d) (.imm k) (.reg b))) s (s.setReg d (o.app k (s.reg b))) (iC V Zi) := by
  refine ⟨rfl, ?_⟩
  show (k.natAbs.size + 1) + acc b (s.reg b) + cI k (s.reg b) + acc d (o.app k (s.reg b)) ≤ _
  have e1 := imm_le_Q Zi hk
  have e2 := acc_le hb hvb
  have e3 := acc_le hd hvr
  have e4 := cI_le_Q Zi hk hvb
  have e5 := acc_le_Q V Zi
  unfold iC
  omega

theorem mov_rr (d a : ℕ) (s : St) {V Zi : ℕ} (hd : d < 2 ^ Zi) (ha : a < 2 ^ Zi)
    (hva : (s.reg a).natAbs < 2 ^ V) :
    Runs (.ins (.mov (.reg d) (.reg a))) s (s.setReg d (s.reg a)) (iC V Zi) := by
  refine ⟨rfl, ?_⟩
  show acc a (s.reg a) + acc d (s.reg a) ≤ _
  have e1 := acc_le ha hva
  have e3 := acc_le hd hva
  have e5 := acc_le_Q V Zi
  unfold iC
  omega

theorem mov_ri (d : ℕ) (k : ℤ) (s : St) {V Zi : ℕ} (hd : d < 2 ^ Zi) (hk : k.natAbs < 2 ^ V) :
    Runs (.ins (.mov (.reg d) (.imm k))) s (s.setReg d k) (iC V Zi) := by
  refine ⟨rfl, ?_⟩
  show (k.natAbs.size + 1) + acc d k ≤ _
  have e1 := imm_le_Q Zi hk
  have e3 := acc_le hd hk
  have e5 := acc_le_Q V Zi
  unfold iC
  omega

theorem mov_ar (A j v : ℕ) (s : St) {V Zi : ℕ} (hA : A < 2 ^ Zi) (hj : j < 2 ^ Zi) (hv : v < 2 ^ Zi)
    (hvj : (s.reg j).natAbs < 2 ^ V) (hvv : (s.reg v).natAbs < 2 ^ V) :
    Runs (.ins (.mov (.idx A j) (.reg v))) s (s.setArr A (s.reg j).toNat (s.reg v)) (iC V Zi) := by
  refine ⟨rfl, ?_⟩
  show acc v (s.reg v) + (acc j (s.reg j) + (A.size + acc (s.reg j).toNat (s.reg v))) ≤ _
  have e1 := acc_le hv hvv
  have e2 := acc_le hj hvj
  have e3 : A.size ≤ Zi := Nat.size_le.2 hA
  have ht : (s.reg j).toNat < 2 ^ V := lt_of_le_of_lt (by omega) hvj
  have e4 := acc_le ht hvv
  have e5 := acc_le_Q V Zi
  unfold iC
  omega

/-! ### The loop rule -/

/-- **The loop with its count in register `r`**: an invariant indexed by the iterations left. -/
theorem rep_rule (r : ℕ) (body : Prog) (s : St) (m : ℕ) (hm : s.reg r = (m : ℤ)) (I : ℕ → St → Prop)
    (B : ℕ) (hstep : ∀ j t, I (j + 1) t → I j (body.run t).val ∧ (body.run t).cost ≤ B) (h0 : I m s) :
    I 0 ((Prog.rep (.reg r) body).run s).val ∧
      ((Prog.rep (.reg r) body).run s).cost ≤ acc r m + 1 + m * (cN m 1 + B) := by
  have hk : (Arg.val s (.reg r)).toNat = m := by
    show (s.reg r).toNat = m
    rw [hm]; simp
  have hit := iter_rule body.run (cN m 1) B I hstep m s h0
  refine ⟨?_, ?_⟩
  · rw [run_rep_val, hk]; exact hit.1
  · rw [run_rep_cost, hk]
    have : Arg.cost s (.reg r) = acc r m := by
      show acc r (s.reg r) = _
      rw [hm]
    rw [this]
    have := hit.2
    omega

/-! ### Reading the state -/

@[simp] theorem setReg_reg (s : St) (r : ℕ) (x : ℤ) (j : ℕ) :
    (s.setReg r x).reg j = if j = r then x else s.reg j := by
  simp only [St.setReg, Function.update_apply]

@[simp] theorem setReg_arr (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).arr = s.arr  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, *]

@[simp] theorem setReg_out (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).out = s.out  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, *]

@[simp] theorem setArr_reg : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr

@[simp] theorem setArr_out : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr

theorem setArr_arr (s : St) (A i : ℕ) (x : ℤ) (B j : ℕ) :
    (s.setArr A i x).arr B j = if B = A ∧ j = i then x else s.arr B j := by
  simp only [St.setArr, Function.update_apply]
  by_cases h1 : B = A
  · subst h1; by_cases h2 : j = i <;> simp [h2]
  · simp [h1]

/-! ### The programs -/

/-- **One Newton step on registers `c … c+6`**: `N` in `c`, `y` in `c+3`; `q = ⌊N/y⌋` (`c+4`),
`t = ⌊(y+q)/2⌋` (`c+5`), `u = y ∸ t` (`c+6`), `y := y - u = min y t`. -/
def isqBody (c : ℕ) : Prog :=
  .seq (.ins (.op .div (.reg (c + 4)) (.reg c) (.reg (c + 3))))
  (.seq (.ins (.op .add (.reg (c + 5)) (.reg (c + 3)) (.reg (c + 4))))
  (.seq (.ins (.op .div (.reg (c + 5)) (.reg (c + 5)) (.imm 2)))
  (.seq (.ins (.op .monus (.reg (c + 6)) (.reg (c + 3)) (.reg (c + 5))))
    (.ins (.op .sub (.reg (c + 3)) (.reg (c + 3)) (.reg (c + 6)))))))

/-- **The Newton square root**: `N, x, k` in `c, c+1, c+2`; `y := x`, then `k` steps; result in `c+3`. -/
def isqP (c : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (c + 3)) (.reg (c + 1)))) (.rep (.reg (c + 2)) (isqBody c))

/-- The body of the root-table loop: from `P = 2^pr` (`c+2`), the step count (`c+3`), `C_j` (`c+4`),
`S_j` (`c+5`) and `j` (`c+6`): `C_{j+1} = ⌊√⌊(P + C_j) P / 2⌋⌋` by `isqP (c+8)` from `x = P`,
`S_{j+1} = ⌊S_j P / (2 C_{j+1})⌋`, written into `A₁[j]`, `A₂[j]`; `j := j + 1`. -/
def rtBody (c A₁ A₂ : ℕ) : Prog := Prog.seqs [
  .ins (.op .add (.reg (c + 8)) (.reg (c + 2)) (.reg (c + 4))),
  .ins (.op .mul (.reg (c + 8)) (.reg (c + 8)) (.reg (c + 2))),
  .ins (.op .div (.reg (c + 8)) (.reg (c + 8)) (.imm 2)),
  .ins (.mov (.reg (c + 9)) (.reg (c + 2))),
  .ins (.mov (.reg (c + 10)) (.reg (c + 3))),
  isqP (c + 8),
  .ins (.mov (.reg (c + 4)) (.reg (c + 11))),
  .ins (.op .add (.reg (c + 12)) (.reg (c + 4)) (.reg (c + 4))),
  .ins (.op .mul (.reg (c + 5)) (.reg (c + 5)) (.reg (c + 2))),
  .ins (.op .div (.reg (c + 5)) (.reg (c + 5)) (.reg (c + 12))),
  .ins (.mov (.idx A₁ (c + 6)) (.reg (c + 4))),
  .ins (.mov (.idx A₂ (c + 6)) (.reg (c + 5))),
  .ins (.op .add (.reg (c + 6)) (.reg (c + 6)) (.imm 1))]

/-- The counting body: `t := ⌊t/2⌋`, `kk := kk + [0 < t]`. -/
def lgBody (c : ℕ) : Prog := Prog.seqs [
  .ins (.op .div (.reg (c + 7)) (.reg (c + 7)) (.imm 2)),
  .ins (.op .lt (.reg (c + 9)) (.imm 0) (.reg (c + 7))),
  .ins (.op .add (.reg (c + 3)) (.reg (c + 3)) (.reg (c + 9)))]

/-- **The root-table writer**: `pr, bb` in `c, c+1`. `P := 2^pr` (`c+2`, `pr` doublings);
`kk := ⌊log₂ (2 pr + 1)⌋ + 2` (`c+3`, `2 pr + 1` halvings); `C := 0`, `S := P`, `j := 0`; then `bb - 1`
times `rtBody`. -/
def rtP (c A₁ A₂ : ℕ) : Prog := Prog.seqs [
  .ins (.mov (.reg (c + 2)) (.imm 1)),
  .rep (.reg c) (.ins (.op .add (.reg (c + 2)) (.reg (c + 2)) (.reg (c + 2)))),
  .ins (.op .add (.reg (c + 7)) (.reg c) (.reg c)),
  .ins (.op .add (.reg (c + 7)) (.reg (c + 7)) (.imm 1)),
  .ins (.mov (.reg (c + 8)) (.reg (c + 7))),
  .ins (.mov (.reg (c + 3)) (.imm 2)),
  .rep (.reg (c + 8)) (lgBody c),
  .ins (.mov (.reg (c + 4)) (.imm 0)),
  .ins (.mov (.reg (c + 5)) (.reg (c + 2))),
  .ins (.mov (.reg (c + 6)) (.imm 0)),
  .ins (.op .monus (.reg (c + 7)) (.reg (c + 1)) (.imm 1)),
  .rep (.reg (c + 7)) (rtBody c A₁ A₂)]

/-- **The half-angle table at scale `P`**: `(C_n, S_n)` with `C_0 = 0`, `S_0 = P`,
`C_{n+1} = ⌊√⌊(P + C_n) P / 2⌋⌋`, `S_{n+1} = ⌊S_n P / (2 C_{n+1})⌋`. -/
def rC (P : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, P)
  | n + 1 => (Nat.sqrt ((P + (rC P n).1) * P / 2),
      (rC P n).2 * P / (2 * Nat.sqrt ((P + (rC P n).1) * P / 2)))

end W1x

end IBC

end LinearQuerySynthesis
