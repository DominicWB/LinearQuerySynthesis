import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.InputWords
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Kit
import LinearQuerySynthesis.Refined.GenCostV

set_option autoImplicit false

/-!
* `matCells_re`, `matCells_im`: cell `2 (i N + j)` of `matCells Uin` is the real numerator of entry `(i, j)`,
  cell `2 (i N + j) + 1` the imaginary one;
* `mwW_getD`: word `q` of `mwW n p Uin` is cell `2q` of `matCells Uin` for `q < N²`, cell `2 (q - N²) + 1`
  for `N² ≤ q < 2N²`, and `0` beyond (`mwW_len`);
* `matBody_spec`: single-iteration body specification (`matLoop_spec` for the full `2N²`-word loop is
  proved downstream in `W1gb/MatL.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB Refined Refined.GenS

/-! ### The cells -/

theorem getD_flatMap_unif {α β : Type} (f : β → List α) (k : ℕ) (d : α) :
    ∀ (l : List β), (∀ x ∈ l, (f x).length = k) → ∀ (i r : ℕ) (hi : i < l.length), r < k →
      (l.flatMap f).getD (i * k + r) d = (f l[i]).getD r d
  | [], _, i, _, hi, _ => absurd hi (by simp)
  | x :: xs, hl, i, r, hi, hr => by
    have hx : (f x).length = k := hl x (by simp)
    rw [List.flatMap_cons]
    rcases i with _ | i
    · rw [List.getD_append _ _ _ _ (by omega)]; simp
    · rw [List.getD_append_right _ _ _ _ (by rw [hx]; nlinarith)]
      have : (i + 1) * k + r - (f x).length = i * k + r := by rw [hx, Nat.add_one_mul]; omega
      rw [this, getD_flatMap_unif f k d xs (fun y hy => hl y (by simp [hy])) i r (by simpa using hi) hr]
      simp

theorem matCells_cell {n E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) (i j : ℕ)
    (hi : i < 2 ^ n) (hj : j < 2 ^ n) (t : ℕ) (ht : t < 2) :
    (matCells Uin).getD (2 * (i * 2 ^ n + j) + t) 0 =
      [(Uin ⟨i, hi⟩ ⟨j, hj⟩).re, (Uin ⟨i, hi⟩ ⟨j, hj⟩).im].getD t 0 := by
  unfold matCells
  have e : 2 * (i * 2 ^ n + j) + t = i * (2 * 2 ^ n) + (j * 2 + t) := by ring
  rw [e, getD_flatMap_unif _ (2 * 2 ^ n) 0 _ (fun x _ => by simp; ring) i _ (by simpa using hi) (by omega),
    getD_flatMap_unif _ 2 0 _ (fun _ _ => rfl) j t (by simpa using hj) ht]
  simp

theorem matCells_re {n E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) (i j : ℕ)
    (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    (matCells Uin).getD (2 * (i * 2 ^ n + j)) 0 = (Uin ⟨i, hi⟩ ⟨j, hj⟩).re := by
  simpa using matCells_cell Uin i j hi hj 0 (by norm_num)

theorem matCells_im {n E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) (i j : ℕ)
    (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    (matCells Uin).getD (2 * (i * 2 ^ n + j) + 1) 0 = (Uin ⟨i, hi⟩ ⟨j, hj⟩).im := by
  simpa using matCells_cell Uin i j hi hj 1 (by norm_num)

/-! ### The words of the top matrix -/


theorem mwW_eq (n p : ℕ) (Uin : UM n p) :
    FirstWT.mwW n p Uin = (List.range (2 * (2 ^ n * 2 ^ n))).map fun q =>
      (PrmC.mwC n Uin (2 ^ n) (2 ^ n * 2 ^ n) q).val := by
  simp only [FirstWT.mwW, PrmC.mwsC, val_bind, mulN_val, addN_val, PrmC.mapC_val0, _root_.LinearQuerySynthesis.Prm.dimR_top]
  congr 1; ring_nf

/-- **Word `q` of the top matrix, from the cells.** -/
theorem mwW_getD (n p : ℕ) (Uin : UM n p) (q : ℕ) (hq : q < 2 * (2 ^ n * 2 ^ n)) :
    (FirstWT.mwW n p Uin).getD q 0 = (matCells Uin).getD
      (if q < 2 ^ n * 2 ^ n then 2 * q else 2 * (q - 2 ^ n * 2 ^ n) + 1) 0 := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [mwW_eq, getD_map_range _ _ hq]
  unfold PrmC.mwC
  by_cases h : q < 2 ^ n * 2 ^ n
  · simp only [val_bind, ltN_val, h, decide_true, ↓reduceIte, divN_val, modN_val, val_pure]
    have ha : q / 2 ^ n < 2 ^ n := Nat.div_lt_of_lt_mul h
    have hb : q % 2 ^ n < 2 ^ n := Nat.mod_lt _ hN
    have e : 2 * q = 2 * (q / 2 ^ n * 2 ^ n + q % 2 ^ n) := by rw [Nat.div_add_mod']
    rw [e, matCells_re Uin _ _ ha hb]
    simp only [PrmC.inEnt, ha, hb, and_self, ↓reduceDIte]
  · simp only [val_bind, ltN_val, h, decide_false, Bool.false_eq_true, ↓reduceIte, subN_val, divN_val,
      modN_val, val_pure]
    have h2 : q - 2 ^ n * 2 ^ n < 2 ^ n * 2 ^ n := by omega
    have ha : (q - 2 ^ n * 2 ^ n) / 2 ^ n < 2 ^ n := Nat.div_lt_of_lt_mul h2
    have hb : (q - 2 ^ n * 2 ^ n) % 2 ^ n < 2 ^ n := Nat.mod_lt _ hN
    have e : 2 * (q - 2 ^ n * 2 ^ n) + 1 =
        2 * ((q - 2 ^ n * 2 ^ n) / 2 ^ n * 2 ^ n + (q - 2 ^ n * 2 ^ n) % 2 ^ n) + 1 := by
      rw [Nat.div_add_mod']
    rw [e, matCells_im Uin _ _ ha hb]
    simp only [PrmC.inEnt, ha, hb, and_self, ↓reduceDIte]

theorem mwW_len (n p : ℕ) (Uin : UM n p) : (FirstWT.mwW n p Uin).length = 2 * (2 ^ n * 2 ^ n) := by
  rw [mwW_eq]; simp

/-- The cells of an admissible input have at most `inExp + 2` bits. -/
theorem matCells_lt (n p : ℕ) (Uin : UM n p) (hA : AddrP.AdmW n p Uin) (c : ℕ) :
    ((matCells Uin).getD c 0).natAbs < 2 ^ (Prm.inExp n p + 2) := by
  have hlt : 2 ^ (Prm.inExp n p + 1) < 2 ^ (Prm.inExp n p + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  by_cases hc : c < 2 * (2 ^ n * 2 ^ n)
  · have hN : 0 < 2 ^ n := Nat.two_pow_pos n
    have hq : c / 2 < 2 ^ n * 2 ^ n := by omega
    have ha : c / 2 / 2 ^ n < 2 ^ n := Nat.div_lt_of_lt_mul hq
    have hb : c / 2 % 2 ^ n < 2 ^ n := Nat.mod_lt _ hN
    have e : c = 2 * (c / 2 / 2 ^ n * 2 ^ n + c / 2 % 2 ^ n) + c % 2 := by
      rw [Nat.div_add_mod']; omega
    have hB := PrmC.inEnt_natAbs_of_admW n p Uin hA (c / 2 / 2 ^ n) (c / 2 % 2 ^ n)
    simp only [PrmC.inEnt, ha, hb, and_self, ↓reduceDIte] at hB
    rw [e, matCells_cell Uin _ _ ha hb _ (Nat.mod_lt _ (by norm_num))]
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> simp <;> omega
  · rw [List.getD_eq_default _ _ (by simp [matCells]; nlinarith)]
    simp

/-! ### The matrix loop -/

theorem block_snoc (l : List Ins) (i : Ins) (s : St) :
    ((Prog.block (l ++ [i])).run s).val = ((Prog.ins i).run ((Prog.block l).run s).val).val ∧
    ((Prog.block (l ++ [i])).run s).cost = ((Prog.block l).run s).cost +
      ((Prog.ins i).run ((Prog.block l).run s).val).cost := by
  induction l generalizing s with
  | nil => exact ⟨rfl, by show ((Prog.ins i).run s).cost + 0 = 0 + (((Prog.ins i).run s).cost + 0); omega⟩
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := ih ((Prog.ins j).run s).val
    refine ⟨h1, ?_⟩
    show ((Prog.ins j).run s).cost + ((Prog.block (l ++ [i])).run ((Prog.ins j).run s).val).cost =
      (((Prog.ins j).run s).cost + ((Prog.block l).run ((Prog.ins j).run s).val).cost) + _
    rw [h2]
    show _ = _ + _ + ((Prog.ins i).run ((Prog.block l).run ((Prog.ins j).run s).val).val).cost
    omega

/-- The four index operations of the matrix body. -/
def matL (b : ℕ) : List Ins :=
  [opR .add (b + 40) (.reg (b + 30)) (.reg (b + 30)), opR .le (b + 41) (.reg (b + 6)) (.reg (b + 30)),
    opR .mul (b + 42) (.reg (b + 41)) (.reg (b + 35)), opR .sub (b + 40) (.reg (b + 40)) (.reg (b + 42))]

theorem matBody_eq (b : ℕ) : matBody b = Prog.block (matL b ++ [.mov (.reg (b + 31)) (.idx 0 (b + 40))]) := rfl

/-- The frame of the matrix loop: everything but the scratch registers and array `g + 4` as in `s0`. -/
def matJ (g b : ℕ) (s0 : St) (s : St) : Prop :=
  (∀ r, r ≠ b + 30 → r ≠ b + 31 → r ≠ b + 40 → r ≠ b + 41 → r ≠ b + 42 → s.reg r = s0.reg r) ∧
    (∀ A, A ≠ g + 4 → s.arr A = s0.arr A) ∧ s.out = s0.out

/-- The source cell of word `k`. -/
def srcW (NN k : ℕ) : ℕ := if k < NN then 2 * k else 2 * (k - NN) + 1

/-- **One word.** -/
theorem matBody_spec (g b Zr Dq Dm NN : ℕ) (hg : 4 ≤ g) (hb : b + 64 ≤ 2 ^ Zr) (hNN : 4 * NN < 2 ^ Dq)
    (s0 : St) (h6 : s0.reg (b + 6) = NN) (h35 : s0.reg (b + 35) = (2 * NN - 1 : ℕ)) (hNN1 : 1 ≤ NN)
    (hm : ∀ c, (s0.arr 0 c).natAbs < 2 ^ Dm) (k : ℕ) (hk : k < 2 * NN) :
    Triple (fun s => matJ g b s0 s ∧ s.reg (b + 30) = k) (matBody b)
      (fun s s' => matJ g b s0 s' ∧ s'.reg (b + 30) = k ∧ s'.reg (b + 31) = s0.arr 0 (srcW NN k) ∧
        s'.arr (g + 4) = s.arr (g + 4))
      (4 * (3 * (Zr + Dq + 1) + cB Dq) + 2 * Zr + 2 * Dq + 2 * Dm + 3) := by
  intro s ⟨⟨hJr, hJa, hJo⟩, hk0⟩
  have r6 : s.reg (b + 6) = NN := by rw [hJr _ (by omega) (by omega) (by omega) (by omega) (by omega), h6]
  have r35 : s.reg (b + 35) = (2 * NN - 1 : ℕ) := by
    rw [hJr _ (by omega) (by omega) (by omega) (by omega) (by omega), h35]
  obtain ⟨c, hc, hc1, hr⟩ : ∃ c : ℕ, c = (if NN ≤ k then 1 else 0) ∧ c ≤ 1 ∧
      2 * k - c * (2 * NN - 1) = srcW NN k := by
    refine ⟨_, rfl, by split_ifs <;> omega, ?_⟩
    unfold srcW; split_ifs <;> omega
  have hle : (if (NN : ℤ) ≤ (k : ℤ) then (1 : ℤ) else 0) = (c : ℤ) := by
    rw [hc]; by_cases h : NN ≤ k
    · simp [h]
    · simp [h]
  have hcm : c * (2 * NN - 1) ≤ 2 * k := by rw [hc]; split_ifs <;> omega
  have hcM : c * (2 * NN - 1) ≤ 2 * NN := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc1 with e | e <;> rw [e] <;> omega
  have hsrc : srcW NN k < 2 * NN := by unfold srcW; split_ifs <;> omega
  have hsub : (k : ℤ) + (k : ℤ) - (c : ℤ) * ((2 * NN - 1 : ℕ) : ℤ) = ((srcW NN k : ℕ) : ℤ) := by
    rw [← hr]; push_cast [hcm]; ring
  have hB : BlkOK Zr Dq (matL b) s.reg := by
    simp (disch := omega) only [matL, BlkOK, InsOK, AOK, insR, aV, Function.update_self,
      Function.update_of_ne, r6, r35, hk0, Op.app, hle, hsub]
    repeat' apply And.intro
    all_goals blkc
  obtain ⟨e1, c1⟩ := block_spec _ s hB
  obtain ⟨e2, c2⟩ := block_snoc (matL b) (.mov (.reg (b + 31)) (.idx 0 (b + 40))) s
  obtain ⟨t, ht⟩ : ∃ t : St, t = { s with reg := regsAfter (matL b) s.reg } := ⟨_, rfl⟩
  have e1' : ((Prog.block (matL b)).run s).val = t := by rw [e1, ht]
  have t40 : t.reg (b + 40) = (srcW NN k : ℤ) := by
    rw [ht]; show regsAfter (matL b) s.reg (b + 40) = _
    simp (disch := omega) only [matL, regsAfter, insR, aV, Function.update_self, Function.update_of_ne, r6, r35,
      hk0, Op.app, hle, hsub]
  have tr : ∀ r, r ≠ b + 40 → r ≠ b + 41 → r ≠ b + 42 → t.reg r = s.reg r := by
    intro r h1 h2 h3; rw [ht]; show regsAfter (matL b) s.reg r = _
    simp (disch := omega) only [matL, regsAfter, insR, Function.update_of_ne]
  have ta : t.arr = s.arr := by rw [ht]
  have tOut : t.out = s.out := by rw [ht]
  have hval : ((matBody b).run s).val = t.setReg (b + 31) (s0.arr 0 (srcW NN k)) := by
    rw [matBody_eq, e2, e1']
    show t.setReg (b + 31) (t.arr 0 (t.reg (b + 40)).toNat) = _
    rw [t40, ta, hJa 0 (by omega)]; simp
  refine ⟨⟨⟨fun r h1 h2 h3 h4 h5 => ?_, fun A hA => ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [hval]; simp only [St.setReg, Function.update_of_ne h2]; rw [tr r h3 h4 h5]; exact hJr r h1 h2 h3 h4 h5
  · rw [hval]; show t.arr A = _; rw [ta]; exact hJa A hA
  · rw [hval]; show t.out = _; rw [tOut]; exact hJo
  · rw [hval]; simp only [St.setReg, Function.update_of_ne (show b + 30 ≠ b + 31 by omega)]
    rw [tr _ (by omega) (by omega) (by omega), hk0]
  · rw [hval]; simp [St.setReg]
  · rw [hval]; show t.arr (g + 4) = _; rw [ta]
  · rw [matBody_eq, c2, e1']
    have c1' : ((Prog.block (matL b)).run s).cost ≤ 4 * (3 * (Zr + Dq + 1) + cB Dq) := by
      simpa [matL] using c1
    show _ + (acc (b + 40) (t.reg (b + 40)) + (Nat.size 0 + acc (t.reg (b + 40)).toNat
      (t.arr 0 (t.reg (b + 40)).toNat)) + acc (b + 31) (t.arr 0 (t.reg (b + 40)).toNat)) ≤ _
    rw [t40, ta, hJa 0 (by omega)]
    simp only [Int.toNat_natCast, Nat.size_zero]
    have a1 : acc (b + 40) (srcW NN k : ℤ) ≤ Zr + Dq + 1 := acc_le (by omega) (by simp; omega)
    have a2 : acc (srcW NN k) (s0.arr 0 (srcW NN k)) ≤ Dq + Dm + 1 := acc_le (by omega) (hm _)
    have a3 : acc (b + 31) (s0.arr 0 (srcW NN k)) ≤ Zr + Dm + 1 := acc_le (by omega) (hm _)
    omega

end W1gb

end IBC

end LinearQuerySynthesis

