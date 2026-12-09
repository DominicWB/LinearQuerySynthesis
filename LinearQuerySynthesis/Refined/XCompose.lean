/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WordX
import LinearQuerySynthesis.FbCirc.Basic

/-!
# Composing extended let-programs

Tools for assembling an extended let-program from blocks, as `FbCirc.Basic` does for
`WExp` programs.

* `XE.shift b`: every variable moved by `b` (`eval_shift`, `varsLt_shift`, `size_shift`,
  `allIn_shift`, `pre_shift`), `XE.VarsLt.mono`, `XE.allIn_congr`, `XE.pre_congr`.
* `xIsFix_append`, `xIsFix_ofFn`, `xIsFix_map_shift`, `xIsFix_congr`: fixed points of
  concatenations, of blocks given by a function, of shifted programs, and their dependence on the
  values below the end of the program.
* `xLetsOK_append`, `xLetsOK_ofFn`, `xLetsOK_map_shift`, and the sizes `xletsSize_append`,
  `xletsSize_ofFn`, `xletsSize_map_shift`.
* **`xletCirc_of_fix`**: the circuit of a let-program holds the values of any fixed point whose
  entries are in range and meet their preconditions.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC

namespace XE

/-- Every variable moved by `b`. -/
def shift (b : ℕ) : XE → XE
  | e x => e (x.shift b)
  | div a c => div (a + b) (c + b)
  | sqrt a => sqrt (a + b)

theorem eval_shift (b : ℕ) (v : ℕ → ℤ) (x : XE) :
    (x.shift b).eval v = x.eval (fun u => v (u + b)) := by
  cases x with
  | e x => exact WExp.eval_shift b v x
  | div a c => rfl
  | sqrt a => rfl

theorem varsLt_shift {b t : ℕ} {x : XE} (h : x.VarsLt t) : (x.shift b).VarsLt (t + b) := by
  cases x with
  | e x => exact WExp.varsLt_shift h
  | div a c =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by omega, by omega⟩
  | sqrt a =>
    have h1 : a < t := h
    show a + b < t + b
    omega

theorem size_shift (b : ℕ) (x : XE) : (x.shift b).size = x.size := by
  cases x with
  | e x => exact WExp.size_shift b x
  | div a c => rfl
  | sqrt a => rfl

theorem allIn_shift {W b : ℕ} {v : ℕ → ℤ} {x : XE} (h : x.AllIn W (fun u => v (u + b))) :
    (x.shift b).AllIn W v := by
  cases x with
  | e x => exact WExp.allIn_shift h
  | div a c => exact h
  | sqrt a => exact h

theorem pre_shift {b : ℕ} {v : ℕ → ℤ} {x : XE} (h : x.Pre (fun u => v (u + b))) :
    (x.shift b).Pre v := by
  cases x with
  | e x => trivial
  | div a c => exact h
  | sqrt a => exact h

theorem VarsLt.mono {t t' : ℕ} (h : t ≤ t') {x : XE} (hx : x.VarsLt t) : x.VarsLt t' := by
  cases x with
  | e x => exact WExp.VarsLt.mono h hx
  | div a c =>
    obtain ⟨h1, h2⟩ := hx
    exact ⟨by omega, by omega⟩
  | sqrt a =>
    have h1 : a < t := hx
    show a < t'
    omega

theorem allIn_congr {W t : ℕ} {x : XE} (h : x.VarsLt t) {v v' : ℕ → ℤ}
    (hv : ∀ u < t, v u = v' u) (ha : x.AllIn W v) : x.AllIn W v' := by
  cases x with
  | e x => exact WExp.allIn_congr h hv ha
  | div a c =>
    obtain ⟨h1, h2⟩ := h
    simp only [AllIn] at ha ⊢
    rwa [← hv a h1, ← hv c h2]
  | sqrt a =>
    have h1 : a < t := h
    simp only [AllIn] at ha ⊢
    rwa [← hv a h1]

theorem pre_congr {t : ℕ} {x : XE} (h : x.VarsLt t) {v v' : ℕ → ℤ}
    (hv : ∀ u < t, v u = v' u) (ha : x.Pre v) : x.Pre v' := by
  cases x with
  | e x => trivial
  | div a c =>
    obtain ⟨h1, h2⟩ := h
    simp only [Pre] at ha ⊢
    rwa [← hv a h1, ← hv c h2]
  | sqrt a =>
    have h1 : a < t := h
    simp only [Pre] at ha ⊢
    rwa [← hv a h1]

end XE

/-! ### Fixed points -/

theorem xIsFix_append {xs ys : List XE} {F : ℕ → ℤ} {t : ℕ} :
    XIsFix (xs ++ ys) F t ↔ XIsFix xs F t ∧ XIsFix ys F (t + xs.length) := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      rwa [List.getElem_append_left hj] at this
    · have := h (xs.length + j) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < xs.length
    · rw [List.getElem_append_left hj']; exact h1 j hj'
    · rw [List.getElem_append_right (by omega)]
      have := h2 (j - xs.length) (by simp at hj; omega)
      rwa [show t + xs.length + (j - xs.length) = t + j by omega] at this

theorem xIsFix_ofFn {n : ℕ} {g : Fin n → XE} {F : ℕ → ℤ} {t : ℕ} :
    XIsFix (List.ofFn g) F t ↔ ∀ p : Fin n, F (t + p) = (g p).eval F := by
  constructor
  · intro h p
    have := h p (by simp)
    simpa using this
  · intro h j hj
    simp only [List.length_ofFn] at hj
    have := h ⟨j, hj⟩
    simpa using this

theorem xIsFix_map_shift {xs : List XE} {F : ℕ → ℤ} {t b : ℕ}
    (h : XIsFix xs (fun u => F (u + b)) t) : XIsFix (xs.map (XE.shift b)) F (t + b) := by
  intro j hj
  simp only [List.length_map] at hj
  have := h j hj
  simp only [List.getElem_map, XE.eval_shift]
  rw [show t + b + j = t + j + b by omega]
  exact this

/-- A fixed point depends only on the values below the end of the program. -/
theorem xIsFix_congr {xs : List XE} {t : ℕ} (hok : XLetsOK xs t) {F F' : ℕ → ℤ}
    (h : ∀ u < t + xs.length, F u = F' u) (hfix : XIsFix xs F t) : XIsFix xs F' t := by
  intro j hj
  rw [← h (t + j) (by omega), hfix j hj]
  exact XE.eval_congr (hok j hj) fun u hu => h u (by omega)

/-! ### Variables, sizes and per-entry conditions -/

theorem xLetsOK_append {xs ys : List XE} {t : ℕ} :
    XLetsOK (xs ++ ys) t ↔ XLetsOK xs t ∧ XLetsOK ys (t + xs.length) := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      rwa [List.getElem_append_left hj] at this
    · have := h (xs.length + j) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < xs.length
    · rw [List.getElem_append_left hj']; exact h1 j hj'
    · rw [List.getElem_append_right (by omega)]
      have := h2 (j - xs.length) (by simp at hj; omega)
      rwa [show t + xs.length + (j - xs.length) = t + j by omega] at this

theorem xLetsOK_ofFn {n : ℕ} {g : Fin n → XE} {t : ℕ} :
    XLetsOK (List.ofFn g) t ↔ ∀ p : Fin n, (g p).VarsLt (t + p) := by
  constructor
  · intro h p
    have := h p (by simp)
    simpa using this
  · intro h j hj
    simp only [List.length_ofFn] at hj
    have := h ⟨j, hj⟩
    simpa using this

/-- A block whose entries read only variables below its start. -/
theorem xLetsOK_ofFn_of_lt {n : ℕ} {g : Fin n → XE} {t : ℕ} (h : ∀ p : Fin n, (g p).VarsLt t) :
    XLetsOK (List.ofFn g) t :=
  xLetsOK_ofFn.2 fun p => XE.VarsLt.mono (Nat.le_add_right _ _) (h p)

theorem xLetsOK_map_shift {xs : List XE} {t b : ℕ} (h : XLetsOK xs t) :
    XLetsOK (xs.map (XE.shift b)) (t + b) := by
  intro j hj
  simp only [List.length_map] at hj
  simp only [List.getElem_map]
  rw [show t + b + j = t + j + b by omega]
  exact XE.varsLt_shift (h j hj)

theorem xletsSize_append (xs ys : List XE) : xletsSize (xs ++ ys) = xletsSize xs + xletsSize ys := by
  simp [xletsSize]

theorem xletsSize_map_shift (xs : List XE) (b : ℕ) :
    xletsSize (xs.map (XE.shift b)) = xletsSize xs := by
  simp only [xletsSize, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => XE.size_shift b x

theorem xletsSize_ofFn {n : ℕ} (g : Fin n → XE) : xletsSize (List.ofFn g) = ∑ p, (g p).size := by
  simp [xletsSize, List.sum_ofFn]

theorem forall_getElem_iff {xs : List XE} {P : XE → Prop} :
    (∀ (j : ℕ) (hj : j < xs.length), P xs[j]) ↔ ∀ x ∈ xs, P x :=
  List.forall_mem_iff_getElem.symm

theorem inBits_agree {W nIn : ℕ} {x y : ℕ → ℤ} (h : ∀ u < nIn, x u = y u) :
    inBits W nIn x = inBits W nIn y := by
  funext t
  unfold inBits
  split_ifs with ht
  · rw [h (t / W) (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at ht))]
  · rfl

/-- **The circuit of a let-program holds the values of a fixed point.** For a let-program whose
entries read earlier variables only, a fixed point `F` whose inputs are in range, and whose entries
lie in the range of `W`-bit two's complement and meet their preconditions, every variable's word
holds its value after running the circuit on the inputs `x` (which agree with `F` below `nIn`). -/
theorem xletCirc_of_fix {W nIn : ℕ} (hW : 1 ≤ W) {xs : List XE} (hok : XLetsOK xs nIn)
    {F x : ℕ → ℤ} (hx : ∀ u < nIn, x u = F u) (hin : ∀ u < nIn, InRange W (F u))
    (hfix : XIsFix xs F nIn) (hall : ∀ y ∈ xs, y.AllIn W F ∧ y.Pre F) :
    WF (nIn * W) (xwcirc W nIn (xletsProg nIn xs)) ∧
      (∀ u < nIn + xs.length,
        Holds (run (inBits W nIn x) (nIn * W) (xwcirc W nIn (xletsProg nIn xs)))
          (xwout W nIn (xletsProg nIn xs) (xletsReg nIn xs u)) W (F u)) ∧
      (xwcirc W nIn (xletsProg nIn xs)).length ≤ 2 + 32 * W ^ 2 * xletsSize xs := by
  have hall' : ∀ (j : ℕ) (hj : j < xs.length), (xs[j]).AllIn W F ∧ (xs[j]).Pre F :=
    forall_getElem_iff.2 hall
  have hlets := xletsIn_of_fix _ _ _ W hfix (fun j hj => (hall' j hj).1)
  have hpre := xletsPre_of_fix _ _ _ hfix (fun j hj => (hall' j hj).2)
  obtain ⟨c1, c2, c3⟩ := xletCirc_spec hW hok F hin hlets hpre
  have hbits : inBits W nIn F = inBits W nIn x := inBits_agree fun u hu => (hx u hu).symm
  have heval := xletsEval_eq_self _ _ _ hfix
  refine ⟨c1, fun u hu => ?_, c3⟩
  have := c2 u hu
  rwa [heval, hbits] at this

end XC

end Refined

end LinearQuerySynthesis
