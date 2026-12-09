import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBPrim
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5q.AngMath

set_option autoImplicit false

/-!
* `bitsOf L x`: the `L` low bits of `x`; the tables of `tabP` on such lists (`tabL_shift`, `tabL_setb`,
 `tabL_zeros`, `tabL_pow`); the borrow chain and the selection compute `t - d` or `t`
 (`borV_bits`, `selL_bits`).
* `rstep`: one restoring step on numbers (truncated to `L` bits), `iter_lists`: the lists `iterB` pushes
 are the bits of `rstep`; `sqrt_chain`, `div_chain`: the restoring iterations compute `Nat.sqrt` and
 `/`, `%` when nothing is truncated.
* `hStepQ_eq`: expresses `hStepQ` directly via `Nat.sqrt` and integer division.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q

/-! ### Bit lists of naturals -/

/-- **The `L` low bits of `x`**, least significant first. -/
def bitsOf (L x : ℕ) : List ℤ := (List.range L).map fun j => ((x.testBit j).toNat : ℤ)

@[simp] theorem length_bitsOf (L x : ℕ) : (bitsOf L x).length = L := by simp [bitsOf]

theorem getD_bitsOf (L x j : ℕ) :
    (bitsOf L x).getD j 0 = if j < L then ((x.testBit j).toNat : ℤ) else 0 := by
  unfold bitsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < L
  · simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]

theorem testBit_ge {L x j : ℕ} (hx : x < 2 ^ L) (hj : L ≤ j) : x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj))

theorem getD_bitsOf_lt {L x : ℕ} (hx : x < 2 ^ L) (j : ℕ) :
    (bitsOf L x).getD j 0 = ((x.testBit j).toNat : ℤ) := by
  rw [getD_bitsOf]
  split_ifs with h
  · rfl
  · rw [testBit_ge hx (by omega)]; rfl

theorem bits_bitsOf (L x : ℕ) : Bits (bitsOf L x) :=
  bits_map_range fun j _ => by cases x.testBit j <;> simp

theorem bitsOf_congr {L x y : ℕ} (h : ∀ j < L, x.testBit j = y.testBit j) : bitsOf L x = bitsOf L y := by
  unfold bitsOf
  exact List.map_congr_left fun j hj => by rw [h j (List.mem_range.1 hj)]

theorem bitsOf_mod (L x : ℕ) : bitsOf L (x % 2 ^ L) = bitsOf L x :=
  bitsOf_congr fun j hj => by simp [Nat.testBit_mod_two_pow, hj]

theorem bitsOf_succ (n X : ℕ) : bitsOf (n + 1) X = ((X.testBit 0).toNat : ℤ) :: bitsOf n (X / 2) := by
  unfold bitsOf
  rw [List.range_succ_eq_map]
  simp [Nat.testBit_div_two]

theorem bitsOf_eq_map {L : ℕ} {f : ℕ → ℤ} {y : ℕ} (h : ∀ j < L, f j = ((y.testBit j).toNat : ℤ)) :
    (List.range L).map f = bitsOf L y :=
  List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

/-! ### Tables on bit lists -/

theorem tabL_eq_bitsOf {l : List ℤ} {s : ℕ} {v0 v1 e : ℤ} {len y : ℕ}
    (h : ∀ j < len, tabV l s v0 v1 e j = ((y.testBit j).toNat : ℤ)) : tabL l s v0 v1 e len = bitsOf len y :=
  bitsOf_eq_map h

theorem cell_mod (c : Bool) : ((c.toNat : ℤ) + 0) % 2 = (c.toNat : ℤ) := by cases c <;> rfl

/-- **Shift in**: `s` low cells from `low`, then the bits of `x`. -/
theorem tabL_shift {L' x s len low : ℕ} {v0 v1 : ℤ} (hx : x < 2 ^ L') (hlow : low < 2 ^ s)
    (hv : ∀ j < s, (if j = 0 then v0 else v1) = ((low.testBit j).toNat : ℤ)) :
    tabL (bitsOf L' x) s v0 v1 (-1) len = bitsOf len (2 ^ s * x + low) := by
  apply tabL_eq_bitsOf
  intro j _
  unfold tabV
  rw [Nat.testBit_two_pow_mul_add x hlow]
  have he : ¬ ((j : ℤ) = -1) := by omega
  by_cases hjs : j < s
  · rw [ite_eq_left hjs, ite_eq_left hjs, hv j hjs, ite_eq_right he]; exact cell_mod _
  · rw [ite_eq_right hjs, ite_eq_right hjs, getD_bitsOf_lt hx, ite_eq_right he]; exact cell_mod _

/-- **Set bit `b`** of `x < 2^b`. -/
theorem tabL_setb {L x b len : ℕ} (hx : x < 2 ^ b) (hxL : x < 2 ^ L) :
    tabL (bitsOf L x) 0 0 0 (b : ℤ) len = bitsOf len (2 ^ b + x) := by
  apply tabL_eq_bitsOf
  intro j _
  unfold tabV
  rw [ite_eq_right (Nat.not_lt_zero j), Nat.sub_zero, getD_bitsOf_lt hxL]
  rcases lt_trichotomy j b with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h, ite_eq_right (by omega)]; exact cell_mod _
  · subst h; rw [Nat.testBit_two_pow_add_eq, testBit_ge hx le_rfl, ite_eq_left rfl]; rfl
  · have h2 : 2 ^ b + x < 2 ^ j := by
      have : 2 ^ (b + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at this; omega
    rw [testBit_ge hx h.le, Nat.testBit_lt_two_pow h2, ite_eq_right (by omega)]; rfl

theorem tabL_zeros {l : List ℤ} {s len : ℕ} (h : len ≤ s) : tabL l s 0 0 (-1) len = bitsOf len 0 := by
  apply tabL_eq_bitsOf
  intro j hj
  unfold tabV
  have h1 : j < s := by omega
  have h2 : ¬ ((j : ℤ) = -1) := by omega
  rw [ite_eq_left h1, ite_eq_right h2, ite_self]
  simp

theorem tabL_pow {l : List ℤ} {s len b : ℕ} (h : len ≤ s) : tabL l s 0 0 (b : ℤ) len = bitsOf len (2 ^ b) := by
  apply tabL_eq_bitsOf
  intro j hj
  unfold tabV
  have h1 : j < s := by omega
  rw [ite_eq_left h1, ite_self, Nat.testBit_two_pow]
  by_cases hjb : j = b
  · subst hjb; simp
  · have h1 : ¬ ((j : ℤ) = (b : ℤ)) := by exact_mod_cast hjb
    have h2 : ¬ b = j := fun h => hjb h.symm
    rw [ite_eq_right h1]; simp [h2]

/-! ### Borrow chain and selection on bit lists -/

theorem getD_borL (T D : List ℤ) {L j : ℕ} (hj : j ≤ L) : (borL T D L).getD j 0 = borV T D j := by
  unfold borL
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem borV_bits {L t d : ℕ} : ∀ j ≤ L, borV (bitsOf L t) (bitsOf L d) j = if t % 2 ^ j < d % 2 ^ j then 1 else 0
  | 0, _ => by simp [borV, Nat.mod_one]
  | j + 1, hj => by
    have hjL : j < L := by omega
    have ih := borV_bits (L := L) (t := t) (d := d) j (by omega)
    have et := Nat.mod_pow_succ (x := t) (b := 2) (k := j)
    have ed := Nat.mod_pow_succ (x := d) (b := 2) (k := j)
    rw [← Nat.toNat_testBit] at et ed
    simp only [borV, ih, getD_bitsOf, hjL, ↓reduceIte, et, ed]
    have h1 := Nat.mod_lt t (Nat.two_pow_pos j)
    have h2 := Nat.mod_lt d (Nat.two_pow_pos j)
    generalize t % 2 ^ j = a at h1 ⊢
    generalize d % 2 ^ j = c at h2 ⊢
    generalize 2 ^ j = P at h1 h2 ⊢
    cases t.testBit j <;> cases d.testBit j <;> simp <;> split_ifs <;> omega

theorem sub_div_mod {t d P : ℕ} (hP : 0 < P) (h : d ≤ t) :
    (t - d) / P % 2 = (t / P % 2 + d / P % 2 + (if t % P < d % P then 1 else 0)) % 2 := by
  have ht := Nat.div_add_mod t P
  have hd := Nat.div_add_mod d P
  have ha := Nat.mod_lt t hP
  have hc := Nat.mod_lt d hP
  generalize t / P = A at ht ⊢
  generalize t % P = a at ht ha ⊢
  generalize d / P = B at hd ⊢
  generalize d % P = c at hd hc ⊢
  subst ht hd
  have hAB : B ≤ A := by
    by_contra hlt
    have h1 : P * (A + 1) ≤ P * B := Nat.mul_le_mul_left P (by omega)
    have h2 : P * (A + 1) = P * A + P := by ring
    omega
  obtain ⟨k, rfl⟩ : ∃ k, A = B + k := ⟨A - B, by omega⟩
  have e1 : P * (B + k) = P * B + P * k := by ring
  rw [e1] at h
  split_ifs with hac
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at h; omega
      · omega⟩
    have e2 : P * (k' + 1) = P * k' + P := by ring
    have e : P * (B + (k' + 1)) + a - (P * B + c) = P * k' + (P + a - c) := by omega
    rw [e, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    omega
  · have e : P * (B + k) + a - (P * B + c) = P * k + (a - c) := by omega
    rw [e, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    omega

theorem sub_testBit {t d : ℕ} (h : d ≤ t) (j : ℕ) :
    (((t - d).testBit j).toNat : ℤ) =
      (((t.testBit j).toNat : ℤ) + 1 * (((d.testBit j).toNat : ℤ) + (if t % 2 ^ j < d % 2 ^ j then 1 else 0))) % 2 := by
  rw [Nat.toNat_testBit, Nat.toNat_testBit, Nat.toNat_testBit, sub_div_mod (Nat.two_pow_pos j) h]
  split_ifs <;> push_cast <;> omega

/-- **Selection**: the cells of `selP` after the borrow chain of `t` and `d` are the bits of `t - d` when
`d ≤ t`, else of `t`; the selector is the no-borrow bit. -/
theorem selL_bits {L t d : ℕ} (ht : t < 2 ^ L) (hd : d < 2 ^ L) :
    1 - (borL (bitsOf L t) (bitsOf L d) L).getD L 0 = ((if d ≤ t then 1 else 0 : ℕ) : ℤ) ∧
    selL (bitsOf L t) (bitsOf L d) (borL (bitsOf L t) (bitsOf L d) L)
        (1 - (borL (bitsOf L t) (bitsOf L d) L).getD L 0) L =
      bitsOf L (if d ≤ t then t - d else t) := by
  have hq : 1 - (borL (bitsOf L t) (bitsOf L d) L).getD L 0 = ((if d ≤ t then 1 else 0 : ℕ) : ℤ) := by
    rw [getD_borL _ _ le_rfl, borV_bits L le_rfl, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hd]
    split_ifs <;> omega
  refine ⟨hq, ?_⟩
  rw [hq]
  apply bitsOf_eq_map
  intro j hj
  rw [getD_borL _ _ (by omega), borV_bits j (by omega), getD_bitsOf_lt ht, getD_bitsOf_lt hd]
  by_cases hdt : d ≤ t
  · rw [ite_eq_left hdt, ite_eq_left hdt, sub_testBit hdt j]; push_cast; rfl
  · rw [ite_eq_right hdt, ite_eq_right hdt]; push_cast; simp only [zero_mul, add_zero]; exact cell_mod _

/-! ### One restoring step -/

/-- **One restoring step at `L` bits**: shift in the digit `p = M - 1 - i` of `V` (base `2^s`); the trial
is `4 y + 1` (`f = 1`, the square root) or `dv` (`f = 0`, the division). -/
def rstep (L s M V f dv : ℕ) (i : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  ((if (if f = 1 then (2 ^ 2 * st.2 + 1) % 2 ^ L else dv % 2 ^ L) ≤
      (2 ^ s * st.1 + V / 2 ^ (s * (M - 1 - i)) % 2 ^ s) % 2 ^ L then
      (2 ^ s * st.1 + V / 2 ^ (s * (M - 1 - i)) % 2 ^ s) % 2 ^ L -
        (if f = 1 then (2 ^ 2 * st.2 + 1) % 2 ^ L else dv % 2 ^ L)
    else (2 ^ s * st.1 + V / 2 ^ (s * (M - 1 - i)) % 2 ^ s) % 2 ^ L),
   (2 * st.2 + if (if f = 1 then (2 ^ 2 * st.2 + 1) % 2 ^ L else dv % 2 ^ L) ≤
      (2 ^ s * st.1 + V / 2 ^ (s * (M - 1 - i)) % 2 ^ s) % 2 ^ L then 1 else 0) % 2 ^ L)

theorem rstep_lt (L s M V f dv i : ℕ) (st : ℕ × ℕ) :
    (rstep L s M V f dv i st).1 < 2 ^ L ∧ (rstep L s M V f dv i st).2 < 2 ^ L := by
  unfold rstep
  have := Nat.two_pow_pos L
  dsimp only
  refine ⟨?_, Nat.mod_lt _ this⟩
  split_ifs <;> first | exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ this) | exact Nat.mod_lt _ this

/-- The digit cells read by `iterB` are the bits of the digit. -/
theorem digit_bits {n V s p : ℕ} (hV : V < 2 ^ n) (hs : s = 1 ∨ s = 2) :
    ∀ j < s, (if j = 0 then (bitsOf n V).getD (s * p) 0 else (bitsOf n V).getD (s * p + s - 1) 0) =
      (((V / 2 ^ (s * p) % 2 ^ s).testBit j).toNat : ℤ) := by
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hj, Bool.true_and]
  rcases hs with rfl | rfl
  · obtain rfl : j = 0 := by omega
    rw [ite_eq_left rfl, getD_bitsOf_lt hV]; simp
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [ite_eq_left rfl, getD_bitsOf_lt hV]; simp
    · rw [ite_eq_right (by omega), getD_bitsOf_lt hV]
      congr 3; omega

/-- **The lists of one restoring step** are the bits of `rstep`. -/
theorem iter_lists {L s M V f dv n i r y : ℕ} (hs : s = 1 ∨ s = 2) (hf : f = 0 ∨ f = 1) (hV : V < 2 ^ n)
    (hr : r < 2 ^ L) (hy : y < 2 ^ L) (hdv : dv < 2 ^ L) :
    let in0 := (bitsOf n V).getD (s * (M - 1 - i)) 0
    let in1 := (bitsOf n V).getD (s * (M - 1 - i) + s - 1) 0
    let T := tabL (bitsOf L r) s in0 in1 (-1) L
    let Dl := tabL (if f = 1 then bitsOf L y else bitsOf L dv) (f + f) 1 0 (-1) L
    let B := borL T Dl L
    let q := 1 - B.getD L 0
    selL T Dl B q L = bitsOf L (rstep L s M V f dv i (r, y)).1 ∧
      tabL (bitsOf L y) 1 q 0 (-1) L = bitsOf L (rstep L s M V f dv i (r, y)).2 ∧
      0 ≤ q ∧ q ≤ 1 := by
  intro in0 in1 T Dl B q
  have hT : T = bitsOf L ((2 ^ s * r + V / 2 ^ (s * (M - 1 - i)) % 2 ^ s) % 2 ^ L) := by
    rw [bitsOf_mod]
    exact tabL_shift hr (Nat.mod_lt _ (Nat.two_pow_pos s)) (digit_bits hV hs)
  have hD : Dl = bitsOf L (if f = 1 then (2 ^ 2 * y + 1) % 2 ^ L else dv % 2 ^ L) := by
    rcases hf with rfl | rfl
    · show tabL (bitsOf L dv) 0 1 0 (-1) L = _
      rw [ite_eq_right (by omega), bitsOf_mod, tabL_shift hdv (low := 0) (by simp) (fun j hj => by omega)]
      simp
    · show tabL (bitsOf L y) 2 1 0 (-1) L = _
      rw [ite_eq_left rfl, bitsOf_mod]
      refine tabL_shift hy (by norm_num) (fun j hj => ?_)
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
  have ht : (2 ^ s * r + V / 2 ^ (s * (M - 1 - i)) % 2 ^ s) % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
  have hd : (if f = 1 then (2 ^ 2 * y + 1) % 2 ^ L else dv % 2 ^ L) < 2 ^ L := by
    split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos L)
  obtain ⟨hq, hsel⟩ := selL_bits ht hd
  have hq' : q = ((if (if f = 1 then (2 ^ 2 * y + 1) % 2 ^ L else dv % 2 ^ L) ≤
      (2 ^ s * r + V / 2 ^ (s * (M - 1 - i)) % 2 ^ s) % 2 ^ L then 1 else 0 : ℕ) : ℤ) := by
    show 1 - (borL T Dl L).getD L 0 = _
    rw [hT, hD]; exact hq
  refine ⟨?_, ?_, ?_⟩
  · show selL T Dl (borL T Dl L) q L = _
    rw [hq']
    rw [← hq]
    simp only [hT, hD]
    rw [hsel]
    rfl
  · rw [hq']
    unfold rstep
    dsimp only
    rw [bitsOf_mod]
    refine tabL_shift hy (by split_ifs <;> norm_num) (fun j hj => ?_)
    obtain rfl : j = 0 := by omega
    rw [ite_eq_left rfl]
    split_ifs <;> rfl
  · rw [hq']; split_ifs <;> simp

/-! ### The square root -/

theorem sqrt_rstep {L X g : ℕ} (hg : g < 4) (hL : 8 * Nat.sqrt (4 * X + g) + 3 < 2 ^ L) :
    (if (2 ^ 2 * Nat.sqrt X + 1) % 2 ^ L ≤ (2 ^ 2 * (X - Nat.sqrt X * Nat.sqrt X) + g) % 2 ^ L then
        (2 ^ 2 * (X - Nat.sqrt X * Nat.sqrt X) + g) % 2 ^ L - (2 ^ 2 * Nat.sqrt X + 1) % 2 ^ L
      else (2 ^ 2 * (X - Nat.sqrt X * Nat.sqrt X) + g) % 2 ^ L,
     (2 * Nat.sqrt X + if (2 ^ 2 * Nat.sqrt X + 1) % 2 ^ L ≤ (2 ^ 2 * (X - Nat.sqrt X * Nat.sqrt X) + g) % 2 ^ L
        then 1 else 0) % 2 ^ L) =
      (4 * X + g - Nat.sqrt (4 * X + g) * Nat.sqrt (4 * X + g), Nat.sqrt (4 * X + g)) := by
  have h1 := Nat.sqrt_le X
  have h2 := Nat.lt_succ_sqrt X
  generalize hy : Nat.sqrt X = y at h1 h2
  generalize hz : Nat.sqrt (4 * X + g) = z at hL
  have e1 : (y + 1) * (y + 1) = y * y + 2 * y + 1 := by ring
  simp only [Nat.succ_eq_add_one] at h2
  rw [e1] at h2
  have hr : X - y * y ≤ 2 * y := by omega
  have hz2 : 2 * y ≤ z := by
    rw [← hz, Nat.le_sqrt]
    have : 2 * y * (2 * y) = 4 * (y * y) := by ring
    omega
  have ht : 2 ^ 2 * (X - y * y) + g < 2 ^ L := by norm_num; omega
  have hd : 2 ^ 2 * y + 1 < 2 ^ L := by norm_num; omega
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hd]
  norm_num
  split_ifs with hc
  · have hz' : z = 2 * y + 1 := by
      rw [← hz]; symm; rw [Nat.eq_sqrt]
      have e2 : (2 * y + 1) * (2 * y + 1) = 4 * (y * y) + 4 * y + 1 := by ring
      have e3 : (2 * y + 1 + 1) * (2 * y + 1 + 1) = 4 * (y * y) + 8 * y + 4 := by ring
      omega
    subst hz'
    have e2 : (2 * y + 1) * (2 * y + 1) = 4 * (y * y) + 4 * y + 1 := by ring
    have hlt : 2 * y + 1 < 2 ^ L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨?_, rfl⟩
    omega
  · have hz' : z = 2 * y := by
      rw [← hz]; symm; rw [Nat.eq_sqrt]
      have e2 : 2 * y * (2 * y) = 4 * (y * y) := by ring
      have e3 : (2 * y + 1) * (2 * y + 1) = 4 * (y * y) + 4 * y + 1 := by ring
      omega
    subst hz'
    have e2 : 2 * y * (2 * y) = 4 * (y * y) := by ring
    have hlt : 2 * y < 2 ^ L := by omega
    simp only [Nat.add_zero]
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨?_, rfl⟩
    omega

theorem digit_step (V a : ℕ) : V / 2 ^ a = 2 ^ 2 * (V / 2 ^ (a + 2)) + V / 2 ^ a % 2 ^ 2 := by
  have e : V / 2 ^ (a + 2) = V / 2 ^ a / 2 ^ 2 := by rw [Nat.div_div_eq_div_mul, pow_add]
  rw [e]; exact (Nat.div_add_mod _ _).symm

/-- **The square-root iteration**: after `i` steps the state is `(X - √X², √X)` with `X` the top `2 i` bits. -/
theorem sqrt_chain {L M V : ℕ} (hV : V < 2 ^ (2 * M)) (hL : 8 * Nat.sqrt V + 3 < 2 ^ L) (dv : ℕ) :
    ∀ i ≤ M, itF (rstep L 2 M V 1 dv) 0 i (0, 0) =
      (V / 2 ^ (2 * (M - i)) - Nat.sqrt (V / 2 ^ (2 * (M - i))) * Nat.sqrt (V / 2 ^ (2 * (M - i))),
        Nat.sqrt (V / 2 ^ (2 * (M - i))))
  | 0, _ => by simp [itF, Nat.div_eq_of_lt hV]
  | i + 1, hi => by
    rw [itF_succ, sqrt_chain hV hL dv i (by omega), Nat.zero_add]
    have ea : 2 * (M - i) = 2 * (M - 1 - i) + 2 := by omega
    have eb : 2 * (M - (i + 1)) = 2 * (M - 1 - i) := by omega
    have hX := digit_step V (2 * (M - 1 - i))
    rw [ea, eb]
    unfold rstep
    simp only [↓reduceIte]
    have hle : V / 2 ^ (2 * (M - 1 - i)) ≤ V := Nat.div_le_self _ _
    have hsq : Nat.sqrt (V / 2 ^ (2 * (M - 1 - i))) ≤ Nat.sqrt V := Nat.sqrt_le_sqrt hle
    have hg : V / 2 ^ (2 * (M - 1 - i)) % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
    have := sqrt_rstep (L := L) (X := V / 2 ^ (2 * (M - 1 - i) + 2)) hg (by
      rw [show 4 * (V / 2 ^ (2 * (M - 1 - i) + 2)) + V / 2 ^ (2 * (M - 1 - i)) % 2 ^ 2 =
        V / 2 ^ (2 * (M - 1 - i)) by rw [hX]; norm_num]
      omega)
    rw [show 4 * (V / 2 ^ (2 * (M - 1 - i) + 2)) + V / 2 ^ (2 * (M - 1 - i)) % 2 ^ 2 =
      V / 2 ^ (2 * (M - 1 - i)) by rw [hX]; norm_num] at this
    exact this

/-! ### The division -/

theorem div_rstep {L X g D : ℕ} (hg : g < 2) (hD : 0 < D) (hDL : 2 * D ≤ 2 ^ L)
    (hq : (2 * X + g) / D < 2 ^ L) :
    (if D % 2 ^ L ≤ (2 ^ 1 * (X % D) + g) % 2 ^ L then (2 ^ 1 * (X % D) + g) % 2 ^ L - D % 2 ^ L
      else (2 ^ 1 * (X % D) + g) % 2 ^ L,
     (2 * (X / D) + if D % 2 ^ L ≤ (2 ^ 1 * (X % D) + g) % 2 ^ L then 1 else 0) % 2 ^ L) =
      ((2 * X + g) % D, (2 * X + g) / D) := by
  have h1 := Nat.div_add_mod X D
  have h2 := Nat.mod_lt X hD
  generalize X / D = y at h1 hq ⊢
  generalize X % D = r at h1 h2 ⊢
  subst h1
  have ht : 2 ^ 1 * r + g < 2 ^ L := by norm_num; omega
  have hd : D < 2 ^ L := by omega
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hd]
  have e : 2 * (D * y + r) + g = (2 * r + g) + D * (2 * y) := by ring
  norm_num
  split_ifs with hc
  · have hu := (Nat.div_mod_unique hD (a := 2 * (D * y + r) + g) (d := 2 * y + 1) (c := 2 * r + g - D)).2
      ⟨by rw [e]; ring_nf; omega, by omega⟩
    rw [hu.1] at hq
    rw [hu.1, hu.2, Nat.mod_eq_of_lt hq]
    exact ⟨rfl, rfl⟩
  · have hu := (Nat.div_mod_unique hD (a := 2 * (D * y + r) + g) (d := 2 * y) (c := 2 * r + g)).2
      ⟨by rw [e], by omega⟩
    rw [hu.1] at hq
    simp only [Nat.add_zero]
    rw [hu.1, hu.2, Nat.mod_eq_of_lt hq]
    exact ⟨rfl, rfl⟩

/-- **The division iteration**: after `i` steps the state is `(X % D, X / D)`, `X` the top `i` bits. -/
theorem div_chain {L n A D : ℕ} (hA : A < 2 ^ n) (hD : 0 < D) (hDL : 2 * D ≤ 2 ^ L) (hq : A / D < 2 ^ L) :
    ∀ i ≤ n, itF (rstep L 1 n A 0 D) 0 i (0, 0) = (A / 2 ^ (n - i) % D, A / 2 ^ (n - i) / D)
  | 0, _ => by simp [itF, Nat.div_eq_of_lt hA]
  | i + 1, hi => by
    rw [itF_succ, div_chain hA hD hDL hq i (by omega), Nat.zero_add]
    have ea : n - i = n - 1 - i + 1 := by omega
    have eb : n - (i + 1) = n - 1 - i := by omega
    have hX : A / 2 ^ (n - 1 - i) = 2 * (A / 2 ^ (n - 1 - i + 1)) + A / 2 ^ (n - 1 - i) % 2 := by
      have e : A / 2 ^ (n - 1 - i + 1) = A / 2 ^ (n - 1 - i) / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [e]; exact (Nat.div_add_mod _ _).symm
    rw [ea, eb]
    unfold rstep
    simp only [show ¬ (0 = 1) by omega, ↓reduceIte, Nat.one_mul, pow_one]
    have hg : A / 2 ^ (n - 1 - i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hq' : (2 * (A / 2 ^ (n - 1 - i + 1)) + A / 2 ^ (n - 1 - i) % 2) / D < 2 ^ L := by
      rw [← hX]; exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_self _ _)) hq
    have := div_rstep (L := L) (X := A / 2 ^ (n - 1 - i + 1)) hg hD hDL hq'
    rw [← hX] at this
    simpa using this

/-! ### The half-angle step on numbers -/

/-- The radicand of the half-angle step. -/
def radN (b C : ℕ) : ℕ := (2 ^ b + C) * 2 ^ b / 2

theorem radN_lt {b C : ℕ} (hC : C < 2 ^ b) : radN b C < 2 ^ b * 2 ^ b := by
  unfold radN
  have : (2 ^ b + C) * 2 ^ b < 2 * (2 ^ b * 2 ^ b) := by nlinarith [Nat.two_pow_pos b]
  omega

theorem sqrt_radN_lt {b C : ℕ} (hC : C < 2 ^ b) : Nat.sqrt (radN b C) < 2 ^ b :=
  Nat.sqrt_lt.2 (radN_lt hC)

theorem hStepQ_fst_lt {b C S : ℕ} (hC : C < 2 ^ b) : (hStepQ b (C, S)).1 < 2 ^ b := sqrt_radN_lt hC

theorem two_pow_le_sqrt {b C : ℕ} (hb : 1 ≤ b) : 2 ^ b ≤ 2 * Nat.sqrt (radN b C) := by
  obtain ⟨H, hH⟩ : ∃ H, 2 ^ b = 2 * H := ⟨2 ^ (b - 1), by rw [← pow_succ']; congr 1; omega⟩
  have : H ≤ Nat.sqrt (radN b C) := by
    rw [Nat.le_sqrt, radN, hH]
    have e : (2 * H + C) * (2 * H) / 2 = (2 * H + C) * H := by
      rw [show (2 * H + C) * (2 * H) = 2 * ((2 * H + C) * H) by ring]; omega
    rw [e]; nlinarith
  omega

theorem hQ_lt (b : ℕ) : ∀ k, (hQ b k).1 < 2 ^ b ∧ (hQ b k).2 ≤ 2 ^ b
  | 0 => by simp [hQ]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := hQ_lt b k
    refine ⟨hStepQ_fst_lt h1, ?_⟩
    exact (hStepQ_bd (b := b) h1.le h2).2.trans h2

theorem hStepQ_eq (b C S : ℕ) :
    hStepQ b (C, S) = (Nat.sqrt (radN b C), S * 2 ^ b / (Nat.sqrt (radN b C) * 2)) := rfl

end W5aa

end LP

end IBC

end LinearQuerySynthesis
