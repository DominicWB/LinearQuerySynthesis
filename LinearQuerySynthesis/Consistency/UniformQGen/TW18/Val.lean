import LinearQuerySynthesis.Consistency.UniformQGen.TW18.Defs

set_option autoImplicit false

/-!
* `rhoJ_inl_lt`, `rhoJ_iT`, `rhoJ_inr`, `rhoJ_inj`: the wires of reference qubit `j`.
* `encC_setRC`: `setRC r A B`, lowered, on wires `base + i`, is `setOut base A B r`.
* `tab_eq`: the tables `tblC ++ tblG` of the round are `tabOut`.
* `oneOut_eq`: one reference qubit is `[H] ++ setOut ++ roundW ++ setOut`.
* `encC_prefN`: the value of the row is the concatenation of `oneOut` over `j < e_*`.
* `getD_encAB`, `length_encAB`: the coefficient table.
-/

namespace LinearQuerySynthesis

namespace TW18

open IBC IBC.LP TwinRC Elem Elem.GenQ
open Refined Refined.RS Refined.RS.GenA2

/-! ### Lists -/

theorem flatMap_finRange {β : Type*} (n : ℕ) (f : Fin n → List β) :
    (List.finRange n).flatMap f = (List.range n).flatMap fun i => if h : i < n then f ⟨i, h⟩ else [] := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp [i.2]

theorem flatMap_filter {α β : Type*} (l : List α) (P : α → Bool) (f : α → List β) :
    (l.filter P).flatMap f = l.flatMap fun x => if P x then f x else [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : P x
    · simp [hx, ih]
    · simp [hx, ih]

theorem ofFn_eq_range {n : ℕ} (f : Fin n → ℕ) (g : ℕ → ℕ) (h : ∀ i : Fin n, f i = g i) :
    List.ofFn f = (List.range n).map g := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left (fun i _ => h i)

theorem encC_flatMap {α : Type*} (l : List α) (f : α → List (EG ℕ)) :
    encC (l.flatMap f) = l.flatMap fun x => encC (f x) := by
  simp only [encC, List.flatMap_assoc]

theorem emap_flatMap {α W : Type*} (ρ : W → ℕ) (l : List α) (f : α → ECirc W) :
    ECirc.map ρ (l.flatMap f) = l.flatMap fun x => ECirc.map ρ (f x) := by
  simp only [ECirc.map, List.map_flatMap]

theorem emap_xW {W : Type*} (ρ : W → ℕ) (w : W) : ECirc.map ρ (xW w) = xW (ρ w) := rfl

/-! ### The wires of reference qubit `j` -/

section Rho

variable (r L o : ℕ) (j : Fin (estar L))

theorem rhoJ_inl_lt (i : Fin (2 * r + 5)) (hi : (i : ℕ) < 2 * r + 4) :
    rhoJ r L o j (.inl i) = o + (9 * estar L + 1) + i := by
  simp only [rhoJ, ιJQ, dite_eq_left hi]
  show o + (GradG.gW (estar L) + (i : ℕ)) = _
  unfold GradG.gW
  omega

theorem rhoJ_iT : rhoJ r L o j (.inl (CoefG.iT r)) = o + j := by
  have h : ¬ ((CoefG.iT r : Fin (2 * r + 5)) : ℕ) < 2 * r + 4 := by simp [CoefG.iT]
  simp only [rhoJ, ιJQ, dite_eq_right h]
  rfl

theorem rhoJ_inr (k : Fin (CoefG.nW r)) :
    rhoJ r L o j (.inr k) = o + (9 * estar L + 1) + (2 * r + 4) + k := by
  simp only [rhoJ, ιJQ]
  show o + (GradG.gW (estar L) + (2 * r + 4) + (k : ℕ)) = _
  unfold GradG.gW
  omega

theorem ιJQ_inj : Function.Injective (ιJQ r L j) := by
  intro w w' h
  rcases w with i | k <;> rcases w' with i' | k'
  · by_cases hi : (i : ℕ) < 2 * r + 4 <;> by_cases hi' : (i' : ℕ) < 2 * r + 4 <;>
      simp only [ιJQ, hi, hi', dite_eq_left, dite_eq_right, not_false_eq_true, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h
    · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val h))
    · exact congrArg Sum.inl (Fin.ext (by have := i.2; have := i'.2; omega))
  · simp [ιJQ] at h
  · simp [ιJQ] at h
  · simp only [ιJQ, Sum.inr.injEq] at h
    rw [h]

theorem rhoJ_inj : Function.Injective (rhoJ r L o j) := by
  intro w w' h
  have h1 : num (ιJQ r L j w) = num (ιJQ r L j w') := by simp only [rhoJ] at h; omega
  exact ιJQ_inj r L j (Enum.equiv.injective (Fin.ext h1))

end Rho

/-! ### `setRC`, lowered -/

theorem zmod2_eq_one {x : ℕ} (hx : x < 2) : ((x : ℕ) : ZMod 2) = 1 ↔ x = 1 := by
  interval_cases x <;> decide

theorem zbit_eq_one (m i : ℕ) : CoefG.zbit m i = 1 ↔ m / 2 ^ i % 2 = 1 :=
  zmod2_eq_one (Nat.mod_lt _ (by norm_num))

theorem ite01_eq_one (P : Prop) [Decidable P] : ((if P then 1 else 0 : ZMod 2) = 1) ↔ P := by
  by_cases h : P <;> simp [h]

/-- **`setRC r A B`, lowered, on wires `base + i`.** -/
theorem encC_setRC (r base : ℕ) (A B : ℤ) (ρ : CoefG.Wg (RefP.Xq r) r → ℕ)
    (hρ : ∀ i : Fin (2 * r + 5), (i : ℕ) < 2 * r + 4 → ρ (.inl i) = base + i) :
    encC (ECirc.map ρ (RCirc.lower (RefP.setRC r A B))) = setOut base A B r := by
  have e1 : RCirc.lower (RefP.setRC r A B) =
      ((List.finRange (2 * r + 5)).filter fun i => RefP.recSt r A B i = 1).flatMap
        (fun i => xW (Sum.inl i : CoefG.Wg (RefP.Xq r) r)) := by
    simp only [RCirc.lower, RefP.setRC, List.flatMap_map]
    rfl
  rw [e1, emap_flatMap, encC_flatMap, flatMap_filter, flatMap_finRange]
  have hr : List.range (2 * r + 5) = List.range (r + 1) ++ (List.range (r + 1)).map (fun i => r + 1 + i) ++
      [r + 1 + (r + 1), r + 1 + (r + 1) + 1, r + 1 + (r + 1) + 1 + 1] := by
    rw [show 2 * r + 5 = r + 1 + (r + 1) + 1 + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.range_succ, List.range_add]
    simp [List.append_assoc]
  rw [hr, List.flatMap_append, List.flatMap_append, List.flatMap_map]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [setOut, bitsOut, bitsOut]
  simp only [List.append_assoc]
  congr 1
  · apply List.flatMap_congr
    intro i hi
    rw [List.mem_range] at hi
    have h1 : i < 2 * r + 5 := by omega
    rw [dite_eq_left h1]
    simp only [decide_eq_true_eq, emap_xW]
    have hr : RefP.recSt r A B ⟨i, by omega⟩ = CoefG.zbit A.natAbs i := by
      unfold RefP.recSt; rw [ite_eq_left (show i < r + 1 from hi)]
    rw [hr, hρ ⟨i, h1⟩ (by simp; omega)]
    exact if_congr (zbit_eq_one _ _) rfl rfl
  congr 1
  · apply List.flatMap_congr
    intro i hi
    rw [List.mem_range] at hi
    have h1 : r + 1 + i < 2 * r + 5 := by omega
    rw [dite_eq_left h1]
    simp only [decide_eq_true_eq, emap_xW]
    have hr : RefP.recSt r A B ⟨r + 1 + i, by omega⟩ = CoefG.zbit B.natAbs i := by
      unfold RefP.recSt
      rw [ite_eq_right (show ¬ r + 1 + i < r + 1 by omega), ite_eq_left (show r + 1 + i < 2 * r + 2 by omega)]
      congr 1
      show r + 1 + i - (r + 1) = i
      omega
    rw [hr, hρ ⟨r + 1 + i, h1⟩ (by simp; omega)]
    exact if_congr (zbit_eq_one _ _) (by rw [show base + (r + 1 + i) = base + r + 1 + i by omega]) rfl
  · have hA : RefP.recSt r A B ⟨r + 1 + (r + 1), by omega⟩ = if A < 0 then 1 else 0 := by
      unfold RefP.recSt
      rw [ite_eq_right (show ¬ r + 1 + (r + 1) < r + 1 by omega),
        ite_eq_right (show ¬ r + 1 + (r + 1) < 2 * r + 2 by omega),
        ite_eq_left (show r + 1 + (r + 1) = 2 * r + 2 by omega)]
    have hB : RefP.recSt r A B ⟨r + 1 + (r + 1) + 1, by omega⟩ = if B < 0 then 1 else 0 := by
      unfold RefP.recSt
      rw [ite_eq_right (show ¬ r + 1 + (r + 1) + 1 < r + 1 by omega),
        ite_eq_right (show ¬ r + 1 + (r + 1) + 1 < 2 * r + 2 by omega),
        ite_eq_right (show ¬ r + 1 + (r + 1) + 1 = 2 * r + 2 by omega),
        ite_eq_left (show r + 1 + (r + 1) + 1 = 2 * r + 3 by omega)]
    have hT : RefP.recSt r A B ⟨r + 1 + (r + 1) + 1 + 1, by omega⟩ = 0 := by
      unfold RefP.recSt
      rw [ite_eq_right (show ¬ r + 1 + (r + 1) + 1 + 1 < r + 1 by omega),
        ite_eq_right (show ¬ r + 1 + (r + 1) + 1 + 1 < 2 * r + 2 by omega),
        ite_eq_right (show ¬ r + 1 + (r + 1) + 1 + 1 = 2 * r + 2 by omega),
        ite_eq_right (show ¬ r + 1 + (r + 1) + 1 + 1 = 2 * r + 3 by omega)]
    rw [dite_eq_left (show r + 1 + (r + 1) < 2 * r + 5 by omega),
      dite_eq_left (show r + 1 + (r + 1) + 1 < 2 * r + 5 by omega),
      dite_eq_left (show r + 1 + (r + 1) + 1 + 1 < 2 * r + 5 by omega)]
    simp only [decide_eq_true_eq, emap_xW, hA, hB, hT, ite01_eq_one]
    rw [hρ ⟨r + 1 + (r + 1), by omega⟩ (by simp; omega),
      hρ ⟨r + 1 + (r + 1) + 1, by omega⟩ (by simp; omega)]
    have e3 : base + (r + 1 + (r + 1)) = base + 2 * r + 2 := by omega
    have e4 : base + (r + 1 + (r + 1) + 1) = base + 2 * r + 3 := by omega
    simp only [e3, e4, zero_ne_one, ite_false, List.append_nil]

/-! ### The tables of the round -/

theorem tab_eq (r L o : ℕ) (j : Fin (estar L)) :
    tblC (Function.Embedding.refl (RefP.Xq r)) (rhoJ r L o j) ++ tblG (rhoJ r L o j) =
      tabOut (o + (9 * estar L + 1)) (o + j) r := by
  have hC : List.ofFn (fun i : Fin (2 * r + 5) => rhoJ r L o j (.inl (Function.Embedding.refl _ i))) =
      List.ofFn (fun i : Fin (2 * r + 4) => rhoJ r L o j (.inl i.castSucc)) ++
        [rhoJ r L o j (.inl (Fin.last (2 * r + 4)))] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  have hC1 : List.ofFn (fun i : Fin (2 * r + 4) => rhoJ r L o j (.inl i.castSucc)) =
      (List.range (2 * r + 4)).map fun i => o + (9 * estar L + 1) + i :=
    ofFn_eq_range _ _ (fun i => rhoJ_inl_lt r L o j i.castSucc (by simp))
  have hC2 : rhoJ r L o j (.inl (Fin.last (2 * r + 4))) = o + j := rhoJ_iT r L o j
  have hG : List.ofFn (fun k : Fin (CoefG.nW r) => rhoJ r L o j (.inr k)) =
      (List.range (10 * r + 13)).map fun k => o + (9 * estar L + 1) + (2 * r + 4) + k :=
    ofFn_eq_range _ _ (fun k => rhoJ_inr r L o j k)
  rw [tblC, tblG, hC, hC1, hC2, hG, tabOut, rngOut, rngOut]
  simp [encL, List.map_map, Function.comp_def, Nat.add_assoc]

/-! ### One reference qubit -/

theorem encC_oneQ (r : ℕ) (A B : ℤ) (ρ : CoefG.Wg (RefP.Xq r) r → ℕ) :
    encC (ECirc.map ρ (PrefGen.oneQ r A B)) =
      encC [EG.H (ρ (.inl (CoefG.iT r)))] ++ encC (ECirc.map ρ (RCirc.lower (RefP.setRC r A B))) ++
        encC (ECirc.map ρ (CoefG.roundW (Function.Embedding.refl (RefP.Xq r)) .z)) ++
          encC (ECirc.map ρ (RCirc.lower (RefP.setRC r A B))) := by
  rw [PrefGen.oneQ, PrefGen.rotQ, PrefGen.roundW_eq]
  simp only [ECirc.map, List.map_append, encC_append, List.append_assoc]
  rfl

/-- **One reference qubit**, as the twin writes it. -/
theorem oneOut_eq (r L : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (o j : ℕ) (hj : j < estar L) :
    oneOut r L ab o j = encC [EG.H (o + j)] ++ setOut (o + (9 * estar L + 1)) (ab ⟨j, hj⟩).1 (ab ⟨j, hj⟩).2 r ++
      encC (ECirc.map (rhoJ r L o ⟨j, hj⟩) (CoefG.roundW (Function.Embedding.refl (RefP.Xq r)) .z)) ++
        setOut (o + (9 * estar L + 1)) (ab ⟨j, hj⟩).1 (ab ⟨j, hj⟩).2 r := by
  rw [oneOut, dite_eq_left hj, encC_oneQ, rhoJ_iT,
    encC_setRC r _ _ _ _ (fun i hi => rhoJ_inl_lt r L o ⟨j, hj⟩ i hi)]

/-! ### The row -/

theorem encC_prepQAN (r L : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (refN : QA r L → ℕ) :
    ∀ l : List (Fin (estar L)), encC (prepQAN r L ab refN l) =
      l.flatMap fun j => encC (ECirc.map (refN ∘ ιJQ r L j) (PrefGen.oneQ r (ab j).1 (ab j).2))
  | [] => rfl
  | j :: l => by rw [prepQAN, encC_append, encC_prepQAN r L ab refN l, List.flatMap_cons]

/-- **The value of row T-pref** is the concatenation of `oneOut` over the reference qubits. -/
theorem encC_prefN (r L : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (o : ℕ) :
    encC (prefN r L ab (fun q => o + num q)) = (List.range (estar L)).flatMap (oneOut r L ab o) := by
  rw [prefN, encC_prepQAN, flatMap_finRange]
  apply List.flatMap_congr
  intro i _
  rfl

/-! ### The coefficient table -/

theorem length_encAB {E : ℕ} (ab : Fin E → ℤ × ℤ) : (encAB ab).length = 2 * E := by
  rw [encAB, length_flatMap_w _ 2 (fun _ => rfl), List.length_finRange]

theorem getD_encAB {E : ℕ} (ab : Fin E → ℤ × ℤ) {j : ℕ} (hj : j < E) :
    (encAB ab).getD (2 * j) 0 = (ab ⟨j, hj⟩).1 ∧ (encAB ab).getD (2 * j + 1) 0 = (ab ⟨j, hj⟩).2 := by
  have h0 := getD_flatMap_w (fun j => [(ab j).1, (ab j).2]) 2 (fun _ => rfl) (List.finRange E) ⟨j, hj⟩ j 0
    (by simpa using hj) (by norm_num)
  have h1 := getD_flatMap_w (fun j => [(ab j).1, (ab j).2]) 2 (fun _ => rfl) (List.finRange E) ⟨j, hj⟩ j 1
    (by simpa using hj) (by norm_num)
  have e : (List.finRange E).getD j ⟨j, hj⟩ = ⟨j, hj⟩ := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [e] at h0 h1
  exact ⟨by simpa [encAB] using h0, by simpa [encAB] using h1⟩

end TW18

end LinearQuerySynthesis
