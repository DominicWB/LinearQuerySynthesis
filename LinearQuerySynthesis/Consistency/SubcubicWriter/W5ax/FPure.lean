import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.Pure

set_option autoImplicit false

/-!
* the front's measures: `frontWork = frontCnt^4 · X`, `1 ≤ frontWork`, and the master bound
 `(a * a + 1) * (w + 1)^4 ≤ 2 * frontWork` for `a ≤ frontDim`, `w ≤ frontWid` (adapted from `HPure`,
 `HLay`);
* the shapes the program reads: the register word and the state's value words, the child words (width
 `V`), the selector's pins (never empty), the decomposition `encGtL H.front` (from `front_split`);
* witness memories for the output-length bounds (`twin_out_len`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace FrW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

noncomputable section

/-! ## Measures -/

section Measures

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- The size factor of the front's work measure. -/
def frontX : ℕ := frontKer H + frontDim H ^ 2 * (frontWid H + 1) ^ 4

theorem work_eq : frontWork H = frontCnt H ^ 4 * frontX H := rfl

theorem cnt_four : 4 ≤ frontCnt H := by unfold frontCnt; omega

theorem X_pos : 1 ≤ frontX H := by
  have h1 : 1 ≤ frontDim H ^ 2 := Nat.one_le_pow _ _ (by unfold frontDim; omega)
  have h2 : 1 ≤ (frontWid H + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul h1 h2
  unfold frontX; omega

theorem cnt_le_X : frontCnt H * frontX H ≤ frontWork H := by
  rw [work_eq]
  have h4 := cnt_four H
  have : frontCnt H ≤ frontCnt H ^ 4 := Nat.le_self_pow (by norm_num) _
  exact Nat.mul_le_mul_right _ this

theorem X_le_work : frontX H ≤ frontWork H := by
  have h := cnt_le_X H
  have h4 := cnt_four H
  have : frontX H ≤ frontCnt H * frontX H := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem one_le_work : 1 ≤ frontWork H := (X_pos H).trans (X_le_work H)

theorem dimF_pos : 1 ≤ frontDim H := by unfold frontDim; omega

/-- **The master bound** of a dimension and a width. -/
theorem master {a w : ℕ} (ha : a ≤ frontDim H) (hw : w ≤ frontWid H) :
    (a * a + 1) * (w + 1) ^ 4 ≤ 2 * frontWork H := by
  have h1 : a * a + 1 ≤ 2 * frontDim H ^ 2 := by
    have := Nat.mul_le_mul ha ha
    have := dimF_pos H
    have : 1 ≤ frontDim H ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [sq] at *; omega
  have h2 : (w + 1) ^ 4 ≤ (frontWid H + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : 2 * frontDim H ^ 2 * (frontWid H + 1) ^ 4 ≤ 2 * frontX H := by
    unfold frontX
    have : frontDim H ^ 2 * (frontWid H + 1) ^ 4 ≤ frontKer H + frontDim H ^ 2 * (frontWid H + 1) ^ 4 :=
      Nat.le_add_left _ _
    calc 2 * frontDim H ^ 2 * (frontWid H + 1) ^ 4 = 2 * (frontDim H ^ 2 * (frontWid H + 1) ^ 4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have h5 := X_le_work H
  omega

/-- A width bound by itself. -/
theorem wid_work {w : ℕ} (hw : w ≤ frontWid H) : w + 1 ≤ frontWork H := by
  have h := master H (Nat.zero_le (frontDim H)) hw
  have h1 : w + 1 ≤ (w + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h
  have := one_le_work H
  have h2 : (w + 1) ^ 4 ≤ 2 * frontWork H := h
  -- `w + 1 ≤ frontWork` from `(w + 1)^4 ≤ 2 frontWork`: `(w + 1)^4 ≥ 2 (w + 1)` unless `w = 0`
  rcases Nat.eq_zero_or_pos w with hw0 | hw0
  · subst hw0; omega
  · have h3 : 2 * (w + 1) ≤ (w + 1) ^ 4 := by
      have : 2 ≤ (w + 1) ^ 3 := by
        calc 2 ≤ 2 ^ 3 := by norm_num
          _ ≤ (w + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc 2 * (w + 1) ≤ (w + 1) ^ 3 * (w + 1) := Nat.mul_le_mul_right _ this
        _ = (w + 1) ^ 4 := by ring
    omega

/-- A count bound. -/
theorem cnt_work {c : ℕ} (hc : c ≤ frontCnt H) : c ≤ frontWork H := by
  have h1 := cnt_le_X H
  have h2 := X_pos H
  have : c ≤ frontCnt H * frontX H := hc.trans (Nat.le_mul_of_pos_right _ (by omega))
  omega

/-- The phase work. -/
theorem phWork_le (b : ℕ) : phWork (WiredScreenNumber.Stage.template H.F.layout b) ≤ frontWork H := by
  have hs : H.C.drop (i + 1) + 1 ≤ frontDim H := by unfold frontDim; omega
  have hLK : H.C.L + H.C.K + 2 ≤ frontCnt H := by unfold frontCnt; omega
  have hW : (WiredScreenNumber.Stage.template H.F.layout b).W ≤ frontWid H := by
    show (WiredScreenNumber.Stage.template H.F.layout 0).W ≤ frontWid H
    unfold frontWid; omega
  have e1 : (H.C.drop (i + 1) + 1) ^ 2 ≤ frontDim H ^ 2 := Nat.pow_le_pow_left hs 2
  have e2 : ((WiredScreenNumber.Stage.template H.F.layout b).W + 1) ^ 3 ≤ (frontWid H + 1) ^ 4 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have e3 : phWork (WiredScreenNumber.Stage.template H.F.layout b) ≤
      frontDim H ^ 2 * frontCnt H * (frontWid H + 1) ^ 4 :=
    Nat.mul_le_mul (Nat.mul_le_mul e1 hLK) e2
  have e4 : frontDim H ^ 2 * frontCnt H * (frontWid H + 1) ^ 4 ≤ frontCnt H * frontX H := by
    have : frontDim H ^ 2 * (frontWid H + 1) ^ 4 ≤ frontX H := by unfold frontX; omega
    calc frontDim H ^ 2 * frontCnt H * (frontWid H + 1) ^ 4 =
          frontCnt H * (frontDim H ^ 2 * (frontWid H + 1) ^ 4) := by ring
      _ ≤ frontCnt H * frontX H := Nat.mul_le_mul_left _ this
  exact e3.trans (e4.trans (cnt_le_X H))

/-- An entry of the public numbers is at most their sum. -/
theorem pub_le (j : ℕ) : (frontPub H).getD j 0 ≤ frontNum H := by
  unfold frontNum
  rw [List.getD_eq_getElem?_getD]
  rcases h : (frontPub H)[j]? with _ | x
  · simp
  · simp only [Option.getD_some]
    exact List.le_sum_of_mem (List.mem_of_getElem? h)

theorem dimi_le : dim H.C i ≤ H.d := Nat.le_add_right _ _

end Measures

/-! ## Cubes and fourth powers -/

theorem cube_le {x c w : ℕ} (h : x ≤ c * (w + 1)) : x ^ 3 ≤ c ^ 3 * (w + 1) ^ 4 := by
  calc x ^ 3 ≤ (c * (w + 1)) ^ 3 := Nat.pow_le_pow_left h 3
    _ = c ^ 3 * (w + 1) ^ 3 := by ring
    _ ≤ c ^ 3 * (w + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem sq_le4 {x c w : ℕ} (h : x ≤ c * (w + 1)) : x ^ 2 ≤ c ^ 2 * (w + 1) ^ 4 := by
  calc x ^ 2 ≤ (c * (w + 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = c ^ 2 * (w + 1) ^ 2 := by ring
    _ ≤ c ^ 2 * (w + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem lin_le4 (w : ℕ) : w + 1 ≤ (w + 1) ^ 4 := Nat.le_self_pow (by norm_num) _

/-! ## Shapes -/

section Shapes

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem regW_length : H.regW.length = H.W := by rw [regW_eq_pf]; simp

theorem encL_regW_length : (encL H.regW).length = H.W := by simp [encL, regW_length]

/--  The register word from the progression. -/
theorem regW_affine : (List.range H.W).map (fun j => (H.W + 2) + 1 * j) = H.regW := by
  rw [regW_eq_pf]; exact List.map_congr_left (fun j _ => by omega)

/--  The state's value words from the progression. -/
theorem matrix_affine :
    encL ((List.range (2 * H.d * H.d * (H.e + 4))).map (fun j => (2 + 2 * H.W) + 1 * j)) =
      encAP (RecordRoot.matrix H.d H.W H.e) := by
  rw [matrix_encAP_pf, List.range'_eq_map_range]
  congr 1
  exact List.map_congr_left (fun j _ => by omega)

theorem matrix_word (x y : Fin H.d) (k : Fin 2) : (RecordRoot.matrix H.d H.W H.e x y k).length = H.e + 4 := by
  show (WiredScreen.wordPins (H.e + 4) _).length = _
  simp [WiredScreen.wordPins]

theorem matrix_len : (encAP (RecordRoot.matrix H.d H.W H.e)).length = 2 * H.d * H.d * (H.e + 4) := by
  rw [matrix_encAP_pf]; simp [encL]

/-- The child words have width `V`. -/
theorem cpins_word (x y : Fin (dim H.C i)) (k : Fin 2) : (cpins H x y k).length = H.V := by
  show (WiredScreen.resize _ H.V).length = H.V
  exact WiredScreen.resize_length _ _

/--  The source words of the level (`inputPins_twin_concrete` at `z₀ = 0`). -/
theorem source_eq : WiredRowsInput.pins (H.F.layout.w + 2) 0 (RecordRoot.matrix H.d H.W H.e) =
    H.F.layout.source := rfl

theorem finG_eq' : finG H = WiredScreenGuard.gs (top H) H.V
    (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1)) H.pass (cpins H) := rfl

theorem select_out_ne (b : ℕ) (fb : List ℕ) (hfb : fb ≠ []) :
    ∀ cs : List SelectArray.Candidate, (∀ c ∈ cs, c.bits ≠ []) → (SelectArray.select b fb cs).out ≠ []
  | [], _ => hfb
  | c :: cs, h => by
    have ih := select_out_ne b fb hfb cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    show muxOut _ c.bits (SelectArray.select b fb cs).out ≠ []
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (h c (List.mem_cons_self))
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil ih
    rw [hx, hy]; simp [muxOut]

/-- The selector's pins are never empty (the success bit comes first). -/
theorem pins_ne (b : ℕ) : (H.F.layout.mux b H.ds).pins ≠ [] := by
  simp only [WiredScreenCandidate.Public.mux, WiredScreenBank.choose, WiredChoice.plan]
  refine select_out_ne _ _ ?_ _ ?_
  · simp [WiredChoice.width]
  · intro c hc
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hc
    simp [WiredChoice.row]

theorem pass_eq : (encL (H.F.layout.mux (nxt H) H.ds).pins).getD 0 0 = (H.pass : ℤ) := by
  rw [TW5.encL_getD]; rfl

/-- **The front, piece by piece** (`front_split`). -/
theorem enc_front : encGtL H.front =
    encGtL (qG H) ++ (encGtL (phG H) ++ (encGtL (circG H) ++ (encGtL (finG H) ++
      (encGtL H.tailG ++ (encGtL H.capG ++ [2, (H.capBit : ℤ), (H.pass : ℤ)]))))) := by
  rw [front_split]
  simp only [encGtL, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  rfl

theorem div3 (gs : List Gt) : ((encGtL gs).length : ℤ) / 3 = (gs.length : ℤ) := by
  rw [encGtL_len]; push_cast; omega

end Shapes

/-! ## Witness memories -/

theorem heapAt_mid {m : Mem} {A l B : List ℤ} (h : m.heap = A ++ l ++ B) : HeapAt m A.length l := by
  refine ⟨by rw [h]; simp, fun j hj => ?_⟩
  rw [h, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]

theorem heapAt_one (l : List ℤ) : HeapAt ⟨[], l⟩ 0 l := heapAt_mid (A := []) (B := []) (by simp)

end

end FrW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
