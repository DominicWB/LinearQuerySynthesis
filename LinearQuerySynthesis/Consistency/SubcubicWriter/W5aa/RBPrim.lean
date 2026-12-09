import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBGen

set_option autoImplicit false

/-! Exact heap effect, work and fit of `tabP`, `borP`, `selP` on lists sitting in the heap. -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q

/-- **A bit list** (every cell, also past the end, is `0` or `1`). -/
def Bits (l : List ℤ) : Prop := ∀ j, 0 ≤ l.getD j 0 ∧ l.getD j 0 ≤ 1

theorem bits_nil : Bits [] := fun j => by simp

theorem bits_map_range {n : ℕ} {f : ℕ → ℤ} (h : ∀ j < n, 0 ≤ f j ∧ f j ≤ 1) :
    Bits ((List.range n).map f) := by
  intro j
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases Nat.lt_or_ge j n with hj | hj
  · rw [List.getElem?_range hj]; simpa using h j hj
  · rw [List.getElem?_eq_none (by simpa using hj)]; simp

theorem bits_tabL (l : List ℤ) (s : ℕ) (v0 v1 e : ℤ) (len : ℕ) : Bits (tabL l s v0 v1 e len) :=
  bits_map_range fun j _ => by unfold tabV; omega

theorem bits_borL (T D : List ℤ) (L : ℕ) : Bits (borL T D L) :=
  bits_map_range fun j _ => by
    cases j with
    | zero => simp [borV]
    | succ j => simp only [borV]; split_ifs <;> omega

theorem bits_selL (T D B : List ℤ) (q : ℤ) (L : ℕ) : Bits (selL T D B q L) :=
  bits_map_range fun j _ => by omega

theorem bits_append {l l' : List ℤ} (h : Bits l) (h' : Bits l') : Bits (l ++ l') := by
  intro j
  rcases Nat.lt_or_ge j l.length with hj | hj
  · rw [getD_append_lt hj]; exact h j
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hj, ← List.getD_eq_getElem?_getD]
    exact h' _

/-! ### The table -/

section Tab

variable {a s len : ℕ} {v0 v1 e : ℤ} {l : List ℤ}

theorem tabBody_run (hl : len ≤ s + l.length) {j : ℕ} (hj : j < len) {m : Mem}
    (hA : HeapAt ⟨[], m.heap⟩ a l) :
    tabBody.run [(a : ℤ), (s : ℤ), v0, v1, e, (len : ℤ), (j : ℤ)] m =
        ⟨m.buf, m.heap ++ [tabV l s v0 v1 e j]⟩ ∧
      tabBody.work [(a : ℤ), (s : ℤ), v0, v1, e, (len : ℤ), (j : ℤ)] m ≤ 11 := by
  by_cases hjs : j < s
  · have h1 : (j : ℤ) < (s : ℤ) := by exact_mod_cast hjs
    by_cases hj0 : j = 0
    · subst hj0
      have h1' : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hjs
      simp only [tabBody, tabTail, LProg.run, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ,
        List.getD_cons_zero, List.cons_append, List.nil_append, Nat.cast_zero, h1', ↓reduceIte, ne_eq,
        one_ne_zero, not_false_eq_true]
      refine ⟨?_, by omega⟩
      simp [tabV, hjs]
    · have h2 : (j : ℤ) ≠ 0 := by exact_mod_cast hj0
      simp only [tabBody, tabTail, LProg.run, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ,
        List.getD_cons_zero, List.cons_append, List.nil_append, h1, h2, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true, not_true_eq_false]
      refine ⟨?_, by omega⟩
      simp [tabV, hjs, hj0]
  · have h1 : ¬ (j : ℤ) < (s : ℤ) := by exact_mod_cast hjs
    have e1 : ((a : ℤ) + ((j : ℤ) - (s : ℤ))).toNat = a + (j - s) := by omega
    have e2 : m.heap.getD (a + (j - s)) 0 = l.getD (j - s) 0 := hA.2 (j - s) (by omega)
    simp only [tabBody, tabTail, LProg.run, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ,
      List.getD_cons_zero, List.cons_append, List.nil_append, h1, ↓reduceIte, ne_eq, not_true_eq_false, e1, e2]
    refine ⟨?_, by omega⟩
    simp [tabV, hjs]

theorem tab_run (hl : len ≤ s + l.length) {m : Mem} (hA : HeapAt m a l) :
    tabP.run [(a : ℤ), (s : ℤ), v0, v1, e, (len : ℤ)] m = ⟨m.buf, m.heap ++ tabL l s v0 v1 e len⟩ ∧
      tabP.work [(a : ℤ), (s : ℤ), v0, v1, e, (len : ℤ)] m ≤ 2 + len * 13 :=
  tabLoop_run (env := [(a : ℤ), (s : ℤ), v0, v1, e, (len : ℤ)]) (body := tabBody) (K := len) (w := 11)
    (Q := fun h => HeapAt ⟨[], h⟩ a l) (F := tabV l s v0 v1 e) (c := .var 5) (by simp) (hmono_heapAt a l)
    (fun j hj m' hq => by simpa using tabBody_run hl hj hq) (m := m) hA

theorem tabBody_fits {Z : ℕ} (hl : len ≤ s + l.length) {j : ℕ} (hj : j < len) {m : Mem}
    (hA : HeapAt ⟨[], m.heap⟩ a l) (hb : Bits l) (hv0 : 0 ≤ v0 ∧ v0 ≤ 1) (hv1 : 0 ≤ v1 ∧ v1 ≤ 1)
    (hZ : 4 ≤ 2 ^ Z) (hroom : m.heap.length + 11 < 2 ^ Z) :
    tabBody.Fits Z [(a : ℤ), (s : ℤ), v0, v1, e, (len : ℤ), (j : ℤ)] m := by
  have hA1 : a + l.length ≤ m.heap.length := hA.1
  by_cases hjs : j < s
  · have h1 : (j : ℤ) < (s : ℤ) := by exact_mod_cast hjs
    by_cases hj0 : j = 0
    · subst hj0
      have h1' : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hjs
      simp only [tabBody, tabTail, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ,
        List.getD_cons_zero, List.cons_append, List.nil_append, Nat.cast_zero, h1', ↓reduceIte, ne_eq,
        one_ne_zero, not_false_eq_true]
      (repeat' apply And.intro) <;> (try split_ifs) <;> omega
    · have h2 : (j : ℤ) ≠ 0 := by exact_mod_cast hj0
      simp only [tabBody, tabTail, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ,
        List.getD_cons_zero, List.cons_append, List.nil_append, h1, h2, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true, not_true_eq_false]
      (repeat' apply And.intro) <;> (try split_ifs) <;> omega
  · have h1 : ¬ (j : ℤ) < (s : ℤ) := by exact_mod_cast hjs
    have e1 : ((a : ℤ) + ((j : ℤ) - (s : ℤ))).toNat = a + (j - s) := by omega
    have e2 : m.heap.getD (a + (j - s)) 0 = l.getD (j - s) 0 := hA.2 (j - s) (by omega)
    have hc := hb (j - s)
    simp only [tabBody, tabTail, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ,
      List.getD_cons_zero, List.cons_append, List.nil_append, h1, ↓reduceIte, ne_eq, not_true_eq_false, e1, e2]
    (repeat' apply And.intro) <;> (try split_ifs) <;> omega

theorem tab_fits {Z : ℕ} (hl : len ≤ s + l.length) {m : Mem} (hA : HeapAt m a l) (hb : Bits l)
    (hv0 : 0 ≤ v0 ∧ v0 ≤ 1) (hv1 : 0 ≤ v1 ∧ v1 ≤ 1) (hZ : 4 ≤ 2 ^ Z)
    (hroom : m.heap.length + (2 + len * 13) < 2 ^ Z) :
    tabP.Fits Z [(a : ℤ), (s : ℤ), v0, v1, e, (len : ℤ)] m :=
  tabLoop_fits (env := [(a : ℤ), (s : ℤ), v0, v1, e, (len : ℤ)]) (body := tabBody) (K := len) (w := 11)
    (Q := fun h => HeapAt ⟨[], h⟩ a l) (F := tabV l s v0 v1 e) (c := .var 5) (by simp) (hmono_heapAt a l)
    (fun j hj m' hq => by simpa using tabBody_run hl hj hq)
    (fun j hj m' hq hZ' => by simpa using tabBody_fits (e := e) hl hj hq hb hv0 hv1 hZ hZ')
    hA (by omega)

end Tab

/-! ### The borrow chain -/

section Bor

variable {aT aD L : ℕ} {T D : List ℤ}

/-- One borrow step. -/
def borG (T D : List ℤ) (i : ℕ) (x : ℤ) : ℤ := if T.getD i 0 < D.getD i 0 + x then 1 else 0

theorem borV_itS (T D : List ℤ) : ∀ j, itS (borG T D) 0 j 0 = borV T D j
  | 0 => rfl
  | j + 1 => by rw [itS_succ, borV_itS T D j, Nat.zero_add]; rfl

theorem borBody_run (hTL : L ≤ T.length) (hDL : L ≤ D.length) {i : ℕ} (hi : i < L) (x a1 a2 : ℤ) {m : Mem}
    (hT : HeapAt ⟨[], m.heap⟩ aT T) (hD : HeapAt ⟨[], m.heap⟩ aD D) :
    borBody.run [(aT : ℤ), (aD : ℤ), (L : ℤ), (i : ℤ), a1, a2, x] m = ⟨m.buf, m.heap ++ [borG T D i x]⟩ ∧
      borBody.work [(aT : ℤ), (aD : ℤ), (L : ℤ), (i : ℤ), a1, a2, x] m ≤ 10 := by
  have e1 : ((aT : ℤ) + (i : ℤ)).toNat = aT + i := by omega
  have e2 : ((aD : ℤ) + (i : ℤ)).toNat = aD + i := by omega
  have e3 : m.heap.getD (aT + i) 0 = T.getD i 0 := hT.2 i (by omega)
  have e4 : m.heap.getD (aD + i) 0 = D.getD i 0 := hD.2 i (by omega)
  simp only [borBody, LProg.run, LProg.work, ev_var, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e1, e2, e3, e4]
  exact ⟨rfl, by omega⟩

theorem bor_run (hTL : L ≤ T.length) (hDL : L ≤ D.length) {m : Mem} (hT : HeapAt m aT T)
    (hD : HeapAt m aD D) :
    borP.run [(aT : ℤ), (aD : ℤ), (L : ℤ)] m = ⟨m.buf, m.heap ++ borL T D L⟩ ∧
      borP.work [(aT : ℤ), (aD : ℤ), (L : ℤ)] m ≤ 4 + L * 16 := by
  obtain ⟨h1, h2⟩ := scan_aux (env := [(aT : ℤ), (aD : ℤ), (L : ℤ)]) (body := borBody) (K := L) (w := 10)
    (Q := fun h => HeapAt ⟨[], h⟩ aT T ∧ HeapAt ⟨[], h⟩ aD D) (G := borG T D)
    (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _))
    (fun i hi x a1 a2 m' hq => by simpa using borBody_run hTL hDL hi x a1 a2 hq.1 hq.2)
    L 0 ⟨m.buf, m.heap ++ [0]⟩ m.heap 0 (by omega) rfl ⟨heapAt_ext hT, heapAt_ext hD⟩
  have er : borP.run [(aT : ℤ), (aD : ℤ), (L : ℤ)] m =
      iterM (stepF [(aT : ℤ), (aD : ℤ), (L : ℤ)] borBody) 0 L ⟨m.buf, m.heap ++ [0]⟩ := rfl
  have ew : borP.work [(aT : ℤ), (aD : ℤ), (L : ℤ)] m = 2 + (2 + iterW (stepF [(aT : ℤ), (aD : ℤ), (L : ℤ)] borBody)
      (fun i m' => (withLast ([(aT : ℤ), (aD : ℤ), (L : ℤ)].length + 1) borBody).work
        ([(aT : ℤ), (aD : ℤ), (L : ℤ)] ++ [(i : ℤ)]) m') 0 L ⟨m.buf, m.heap ++ [0]⟩) := rfl
  refine ⟨?_, by rw [ew]; omega⟩
  rw [er, h1]
  simp only [borL, List.append_assoc, List.singleton_append, List.range_succ_eq_map, List.map_cons,
    List.map_map, Function.comp_def, borV_itS]
  rfl

theorem bor_fits {Z : ℕ} (hTL : L ≤ T.length) (hDL : L ≤ D.length) {m : Mem} (hT : HeapAt m aT T)
    (hD : HeapAt m aD D) (hTb : Bits T) (hDb : Bits D) (hZ : 4 ≤ 2 ^ Z)
    (hroom : m.heap.length + (4 + L * 16) < 2 ^ Z) :
    borP.Fits Z [(aT : ℤ), (aD : ℤ), (L : ℤ)] m := by
  have hf := scan_fits_aux (env := [(aT : ℤ), (aD : ℤ), (L : ℤ)]) (body := borBody) (K := L) (w := 10)
    (Q := fun h => HeapAt ⟨[], h⟩ aT T ∧ HeapAt ⟨[], h⟩ aD D) (G := borG T D) (Z := Z)
    (fun x => 0 ≤ x ∧ x ≤ 1) (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _))
    (fun i hi x a1 a2 m' hq => by simpa using borBody_run hTL hDL hi x a1 a2 hq.1 hq.2)
    (fun i _ x _ => by unfold borG; split_ifs <;> omega)
    (fun i hi x m' h hm hq hx hZ' => by
      have e1 : ((aT : ℤ) + (i : ℤ)).toNat = aT + i := by omega
      have e2 : ((aD : ℤ) + (i : ℤ)).toNat = aD + i := by omega
      have e3 : m'.heap.getD (aT + i) 0 = T.getD i 0 := hq.1.2 i (by omega)
      have e4 : m'.heap.getD (aD + i) 0 = D.getD i 0 := hq.2.2 i (by omega)
      have l1 : aT + T.length ≤ m'.heap.length := hq.1.1
      have l2 : aD + D.length ≤ m'.heap.length := hq.2.1
      have c1 := hTb i
      have c2 := hDb i
      simp only [borBody, LProg.Fits, ev_var, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, e1, e2, e3, e4]
      (repeat' apply And.intro) <;> (try split_ifs) <;> omega)
    L 0 ⟨m.buf, m.heap ++ [0]⟩ m.heap 0 (by omega) rfl ⟨heapAt_ext hT, heapAt_ext hD⟩ (by omega)
    (by simp only [List.length_append, List.length_singleton]; omega)
  exact ⟨show m.heap.length + 1 < 2 ^ Z by omega, hf⟩

end Bor

/-! ### The selection -/

section Sel

variable {aT aD aB L : ℕ} {T D B : List ℤ} {q : ℤ}

theorem selBody_run (hTL : L ≤ T.length) (hDL : L ≤ D.length) (hBL : L ≤ B.length) {j : ℕ} (hj : j < L)
    {m : Mem} (hT : HeapAt ⟨[], m.heap⟩ aT T) (hD : HeapAt ⟨[], m.heap⟩ aD D) (hB : HeapAt ⟨[], m.heap⟩ aB B) :
    selBody.run [(aT : ℤ), (aD : ℤ), (aB : ℤ), q, (L : ℤ), (j : ℤ)] m =
        ⟨m.buf, m.heap ++ [(T.getD j 0 + q * (D.getD j 0 + B.getD j 0)) % 2]⟩ ∧
      selBody.work [(aT : ℤ), (aD : ℤ), (aB : ℤ), q, (L : ℤ), (j : ℤ)] m ≤ 15 := by
  have e1 : ((aT : ℤ) + (j : ℤ)).toNat = aT + j := by omega
  have e2 : ((aD : ℤ) + (j : ℤ)).toNat = aD + j := by omega
  have e3 : ((aB : ℤ) + (j : ℤ)).toNat = aB + j := by omega
  have f1 : m.heap.getD (aT + j) 0 = T.getD j 0 := hT.2 j (by omega)
  have f2 : m.heap.getD (aD + j) 0 = D.getD j 0 := hD.2 j (by omega)
  have f3 : m.heap.getD (aB + j) 0 = B.getD j 0 := hB.2 j (by omega)
  simp only [selBody, LProg.run, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e1, e2, e3, f1, f2, f3]
  exact ⟨trivial, by omega⟩

theorem sel_run (hTL : L ≤ T.length) (hDL : L ≤ D.length) (hBL : L ≤ B.length) {m : Mem}
    (hT : HeapAt m aT T) (hD : HeapAt m aD D) (hB : HeapAt m aB B) :
    selP.run [(aT : ℤ), (aD : ℤ), (aB : ℤ), q, (L : ℤ)] m = ⟨m.buf, m.heap ++ selL T D B q L⟩ ∧
      selP.work [(aT : ℤ), (aD : ℤ), (aB : ℤ), q, (L : ℤ)] m ≤ 2 + L * 17 :=
  tabLoop_run (env := [(aT : ℤ), (aD : ℤ), (aB : ℤ), q, (L : ℤ)]) (body := selBody) (K := L) (w := 15)
    (Q := fun h => HeapAt ⟨[], h⟩ aT T ∧ HeapAt ⟨[], h⟩ aD D ∧ HeapAt ⟨[], h⟩ aB B)
    (F := fun j => (T.getD j 0 + q * (D.getD j 0 + B.getD j 0)) % 2) (c := .var 4) (by simp)
    (hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)))
    (fun j hj m' hq => by simpa using selBody_run hTL hDL hBL hj hq.1 hq.2.1 hq.2.2) (m := m) ⟨hT, hD, hB⟩

theorem sel_fits {Z : ℕ} (hTL : L ≤ T.length) (hDL : L ≤ D.length) (hBL : L ≤ B.length) {m : Mem}
    (hT : HeapAt m aT T) (hD : HeapAt m aD D) (hB : HeapAt m aB B) (hTb : Bits T) (hDb : Bits D)
    (hBb : Bits B) (hq : 0 ≤ q ∧ q ≤ 1) (hZ : 4 ≤ 2 ^ Z) (hroom : m.heap.length + (2 + L * 17) < 2 ^ Z) :
    selP.Fits Z [(aT : ℤ), (aD : ℤ), (aB : ℤ), q, (L : ℤ)] m :=
  tabLoop_fits (env := [(aT : ℤ), (aD : ℤ), (aB : ℤ), q, (L : ℤ)]) (body := selBody) (K := L) (w := 15)
    (Q := fun h => HeapAt ⟨[], h⟩ aT T ∧ HeapAt ⟨[], h⟩ aD D ∧ HeapAt ⟨[], h⟩ aB B)
    (F := fun j => (T.getD j 0 + q * (D.getD j 0 + B.getD j 0)) % 2) (c := .var 4) (by simp)
    (hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)))
    (fun j hj m' hq => by simpa using selBody_run hTL hDL hBL hj hq.1 hq.2.1 hq.2.2)
    (fun j hj m' hq' hZ' => by
      have e1 : ((aT : ℤ) + (j : ℤ)).toNat = aT + j := by omega
      have e2 : ((aD : ℤ) + (j : ℤ)).toNat = aD + j := by omega
      have e3 : ((aB : ℤ) + (j : ℤ)).toNat = aB + j := by omega
      have f1 : m'.heap.getD (aT + j) 0 = T.getD j 0 := hq'.1.2 j (by omega)
      have f2 : m'.heap.getD (aD + j) 0 = D.getD j 0 := hq'.2.1.2 j (by omega)
      have f3 : m'.heap.getD (aB + j) 0 = B.getD j 0 := hq'.2.2.2 j (by omega)
      have l1 : aT + T.length ≤ m'.heap.length := hq'.1.1
      have l2 : aD + D.length ≤ m'.heap.length := hq'.2.1.1
      have l3 : aB + B.length ≤ m'.heap.length := hq'.2.2.1
      have c1 := hTb j
      have c2 := hDb j
      have c3 := hBb j
      have hm : 0 ≤ q * (D.getD j 0 + B.getD j 0) ∧ q * (D.getD j 0 + B.getD j 0) ≤ 2 := by
        obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
        · simp
        · simp only [one_mul]; omega
      simp only [selBody, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, e1, e2, e3, f1, f2, f3]
      (repeat' apply And.intro) <;> omega)
    ⟨hT, hD, hB⟩ (by omega)

end Sel

end W5aa

end LP

end IBC

end LinearQuerySynthesis
