import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgD

set_option autoImplicit false

/-!
* `coefTab q`: the left, right and output coefficients of the scheme, row-major.
* `litT`: a literal template; `termB`: one term `c · x` of a form line, its coefficient read from the
  coefficient table.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit

section Coef

variable {k r : ℕ} (q : Scheme k r)

/-- **The coefficient table**: `qL` at `t k² + i k + j`, `qR` at `r k² + t k² + i k + j`, `qO` at
`2 r k² + (i k + j) r + t`. -/
def coefTab : List ℤ :=
  (List.range r).flatMap (fun t => (List.range k).flatMap (fun i => (List.range k).map (fun j => qL q t i j))) ++
  (List.range r).flatMap (fun t => (List.range k).flatMap (fun i => (List.range k).map (fun j => qR q t i j))) ++
  (List.range k).flatMap (fun i => (List.range k).flatMap (fun j => (List.range r).map (fun t => qO q i j t)))

theorem getD_flatMap_unif {β : Type} (g : ℕ → List β) (n : ℕ) (hn : ∀ a, (g a).length = n) (d : β) :
    ∀ (A i j : ℕ), i < A → j < n → ((List.range A).flatMap g).getD (i * n + j) d = (g i).getD j d
  | 0, i, j, hi, _ => by omega
  | A + 1, i, j, hi, hj => by
    have hl : ((List.range A).flatMap g).length = A * n := by
      rw [List.length_flatMap]; simp [hn]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases h : i < A
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; nlinarith),
        ← List.getD_eq_getElem?_getD, getD_flatMap_unif g n hn d A i j h hj]
    · have : i = A := by omega
      subst this
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl]; omega), hl,
        show i * n + j - i * n = j by omega, ← List.getD_eq_getElem?_getD]

theorem getD_flat3 (A B C : ℕ) (f : ℕ → ℕ → ℕ → ℤ) (a b c : ℕ) (ha : a < A) (hb : b < B) (hc : c < C) :
    ((List.range A).flatMap (fun a => (List.range B).flatMap (fun b => (List.range C).map (fun c => f a b c)))).getD
      (a * (B * C) + (b * C + c)) 0 = f a b c := by
  rw [getD_flatMap_unif _ (B * C) (fun a => by rw [List.length_flatMap]; simp) 0 A a _ ha (by nlinarith),
    getD_flatMap_unif _ C (fun b => by simp) 0 B b c hb hc]
  simp [List.getD_eq_getElem?_getD, hc]

theorem coefTab_L (t i j : ℕ) (ht : t < r) (hi : i < k) (hj : j < k) :
    (coefTab q).getD (t * (k * k) + (i * k + j)) 0 = qL q t i j := by
  unfold coefTab
  have hl : ((List.range r).flatMap (fun t => (List.range k).flatMap (fun i => (List.range k).map
      (fun j => qL q t i j)))).length = r * (k * k) := by rw [List.length_flatMap]; simp [List.length_flatMap]
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; nlinarith),
    ← List.getD_eq_getElem?_getD, getD_flat3 r k k (fun t i j => qL q t i j) t i j ht hi hj]

theorem coefTab_R (t i j : ℕ) (ht : t < r) (hi : i < k) (hj : j < k) :
    (coefTab q).getD (r * (k * k) + (t * (k * k) + (i * k + j))) 0 = qR q t i j := by
  unfold coefTab
  have hl : ((List.range r).flatMap (fun t => (List.range k).flatMap (fun i => (List.range k).map
      (fun j => qL q t i j)))).length = r * (k * k) := by rw [List.length_flatMap]; simp [List.length_flatMap]
  have hl2 : ((List.range r).flatMap (fun t => (List.range k).flatMap (fun i => (List.range k).map
      (fun j => qR q t i j)))).length = r * (k * k) := by rw [List.length_flatMap]; simp [List.length_flatMap]
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl]; omega), hl,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hl2]; nlinarith), ← List.getD_eq_getElem?_getD,
    getD_flat3 r k k (fun t i j => qR q t i j) t i j ht hi hj]

theorem coefTab_O (i j t : ℕ) (hi : i < k) (hj : j < k) (ht : t < r) :
    (coefTab q).getD (2 * (r * (k * k)) + (i * (k * r) + (j * r + t))) 0 = qO q i j t := by
  unfold coefTab
  have hl : ((List.range r).flatMap (fun t => (List.range k).flatMap (fun i => (List.range k).map
      (fun j => qL q t i j))) ++ (List.range r).flatMap (fun t => (List.range k).flatMap (fun i => (List.range k).map
      (fun j => qR q t i j)))).length = 2 * (r * (k * k)) := by
    rw [List.length_append, List.length_flatMap, List.length_flatMap]; simp [List.length_flatMap]; ring
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl]; omega), hl,
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, getD_flat3 k k r (fun i j t => qO q i j t) i j t hi hj ht]

end Coef

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
