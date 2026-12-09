import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bk.PDefs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`AlT`, `GPolyT`, `PrT`, `GaT`, `d_eq`, `s_le_d`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

/-! ## Shapes of the target twins used -/

/-- Interface predicate for `aligned_twin_concrete`. -/
abbrev AlT (TA : LProg) (Ca : ℕ) : Prop := ∀ (e f V z d w : ℕ) (P : ArrayPins d) (a : ℕ),
    (∀ i j k, (P i j k).length = w) →
    IsTwin TA 7 (fun xs m => xs = [(e : ℤ), (f : ℤ), (V : ℤ), (z : ℤ), (d : ℤ), (w : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP P))
      (fun _ _ => encAP (aligned e f V z P))
      (fun _ => Ca * (d * d * (V + 1) + 1)) (fun _ => (2 * d * d + e + f + V).size + Ca)

/--  `gport_twin`. -/
abbrev GPolyT (TG : LProg) (Cg : ℕ) : Prop := ∀ (s W V base z₀ z₁ : ℕ)
    (ptr : ArrayPins s) (a : ℕ), (∀ x y c, (ptr x y c).length = W) →
    IsTwin TG 7 (fun xs m => xs = [(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP ptr))
      (fun _ _ => encPort V (WiredRowsGaussian.port s V base z₀ z₁ ptr))
      (fun _ => Cg * (s * s + 1) * (V + 1))
      (fun _ => (s + W + V + base + z₀ + z₁ + 6 * (s * s + 1) * (V + 1)).size + Cg)

/-- Interface predicate for `phaseRefs_twin_stmt`. -/
abbrev PrT (TR : LProg) (Cr : ℕ) : Prop := ∀ (A : WiredPhase.Layout) (ws : List ℕ) (aW : ℕ),
    IsTwin TR 9 (fun xs mm => xs = phArgs A aW ws ∧ HeapAt mm aW (encL ws))
      (fun _ _ => encAP (fun i j a => (A.numbered ws).refs i j a))
      (fun _ => Cr * phWork A)
      (fun _ => (A.base + A.z₀ + A.P + A.t + Cr * phWork A).size + Cr)

/-- Interface predicate for `gather_twin_concrete`. -/
abbrev GaT (TQ : LProg) (Cq : ℕ) : Prop := ∀ (d a b W : ℕ) (P : Port (d + d) (d + d))
    (rr : Fin a → Fin d) (cc : Fin b → Fin d) (aP aR aC : ℕ),
    IsTwin TQ 7 (fun xs m => xs = [(d : ℤ), (a : ℤ), (b : ℤ), (W : ℤ), (aP : ℤ), (aR : ℤ), (aC : ℤ)] ∧
        HeapAt m aP (encPort W P) ∧ HeapAt m aR (encL (List.ofFn fun i => (rr i : ℕ))) ∧
        HeapAt m aC (encL (List.ofFn fun j => (cc j : ℕ))))
      (fun _ _ => encPort W (gather P rr cc))
      (fun _ => Cq * ((a + 1) * (b + 1) * (W + 1)))
      (fun _ => (4 * (d + 1) * (d + 1) * (W + 1) + a + b).size + Cq)

/-! ## Bounds -/

section Bounds

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem d_eq : H.d = dim H.C i + H.C.drop (i + 1) := rfl

theorem s_le_d : H.C.drop (i + 1) ≤ H.d := by rw [d_eq]; omega

/-- The size scale of the ports: `(D + 1)² (W + 1)`. -/
noncomputable def bigW : ℕ := (H.d + 1) * (H.d + 1) * (H.F.K.W + 1)

theorem bigW_le : bigW H ≤ frontWork H := by
  have h1 : (H.d + 1) * (H.d + 1) ≤ frontDim H ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by unfold frontDim; omega) (by unfold frontDim; omega)
  have h2 : H.F.K.W + 1 ≤ (frontWid H + 1) ^ 4 :=
    (by have := kW_le H; omega : H.F.K.W + 1 ≤ frontWid H + 1).trans (Nat.le_self_pow (by norm_num) _)
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : frontDim H ^ 2 * (frontWid H + 1) ^ 4 ≤ frontX H := by unfold frontX; omega
  have := X_le_work H
  unfold bigW; omega

theorem one_le_bigW : 1 ≤ bigW H := by
  unfold bigW
  calc 1 = 1 * 1 * 1 := by ring
    _ ≤ (H.d + 1) * (H.d + 1) * (H.F.K.W + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

theorem d_le_bigW : H.d ≤ bigW H := by
  unfold bigW
  have h : H.d + 1 ≤ (H.d + 1) * (H.d + 1) * (H.F.K.W + 1) :=
    calc H.d + 1 = (H.d + 1) * 1 * 1 := by ring
      _ ≤ (H.d + 1) * (H.d + 1) * (H.F.K.W + 1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
  omega

theorem W_le_bigW : H.F.K.W ≤ bigW H := by
  unfold bigW
  have h : H.F.K.W + 1 ≤ (H.d + 1) * (H.d + 1) * (H.F.K.W + 1) :=
    calc H.F.K.W + 1 = 1 * 1 * (H.F.K.W + 1) := by ring
      _ ≤ (H.d + 1) * (H.d + 1) * (H.F.K.W + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  omega

theorem sq_le_bigW {x : ℕ} (hx : x ≤ H.d) : (x * x + 1) * (H.F.K.W + 1) ≤ bigW H := by
  unfold bigW
  apply Nat.mul_le_mul_right
  have := Nat.mul_le_mul hx hx
  have e : (H.d + 1) * (H.d + 1) = H.d * H.d + 2 * H.d + 1 := by ring
  omega

theorem sqW_le_bigW {x : ℕ} (hx : x ≤ H.d) : x * x * (H.F.K.W + 1) + 1 ≤ bigW H := by
  have := sq_le_bigW H hx
  have e : (x * x + 1) * (H.F.K.W + 1) = x * x * (H.F.K.W + 1) + H.F.K.W + 1 := by ring
  omega

theorem sqW2_le_bigW {x : ℕ} (hx : x ≤ H.d) : x * x * (2 * H.F.K.W) ≤ 2 * bigW H := by
  have := sq_le_bigW H hx
  have e : (x * x + 1) * (H.F.K.W + 1) = x * x * H.F.K.W + x * x + H.F.K.W + 1 := by ring
  have e2 : x * x * (2 * H.F.K.W) = 2 * (x * x * H.F.K.W) := by ring
  omega

theorem gat_le_bigW {a c : ℕ} (ha : a ≤ H.d) (hc : c ≤ H.d) : (a + 1) * (c + 1) * (H.F.K.W + 1) ≤ bigW H := by
  unfold bigW
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl

theorem gatB_le_bigW {a c : ℕ} (ha : a ≤ H.d) (hc : c ≤ H.d) :
    4 * (H.d + 1) * (H.d + 1) * (H.F.K.W + 1) + a + c ≤ 6 * bigW H := by
  have := d_le_bigW H
  have e : 4 * (H.d + 1) * (H.d + 1) * (H.F.K.W + 1) = 4 * bigW H := by unfold bigW; ring
  omega

theorem gpB_le_bigW {x : ℕ} (hx : x ≤ H.d) :
    x + H.F.K.W + H.F.K.W + 0 + 1 + 6 * (x * x + 1) * (H.F.K.W + 1) ≤ 10 * bigW H := by
  have h1 := sq_le_bigW H hx
  have h2 := d_le_bigW H
  have h3 := W_le_bigW H
  have h4 := one_le_bigW H
  have e : 6 * (x * x + 1) * (H.F.K.W + 1) = 6 * ((x * x + 1) * (H.F.K.W + 1)) := by ring
  omega

theorem alB_le (b : ℕ) (grid : List ℕ) {x ea : ℕ} (hx : x ≤ H.d) (hea : ea ≤ frontWork H) :
    2 * x * x + ea + (hlay H b grid).e + H.F.K.W ≤ 5 * frontWork H := by
  have h1 := sq_le_bigW H hx
  have h2 := W_le_bigW H
  have h3 := bigW_le H
  have h4 := e_le H b grid
  have e : (x * x + 1) * (H.F.K.W + 1) = x * x * H.F.K.W + x * x + H.F.K.W + 1 := by ring
  have e2 : 2 * x * x = 2 * (x * x) := by ring
  omega

theorem mix_le : H.C.mixBits i ≤ frontWork H := by
  have h1 : H.C.mixBits i ≤ frontWid H := by unfold frontWid; omega
  have := wid_le_X H; have := X_le_work H; omega

theorem phW_le : (WiredScreenNumber.Stage.template H.F.layout 0).W ≤ frontWid H := by
  unfold frontWid; omega

theorem pub14 : (frontPub H).getD 14 0 = H.C.prime := rfl
theorem pub15 : (frontPub H).getD 15 0 = H.C.tolerance i + 1 := rfl

end Bounds

/-! ## Lengths -/

theorem encAP_length {d w : ℕ} (P : ArrayPins d) (hw : ∀ i j k, (P i j k).length = w) :
    (encAP P).length = d * d * (2 * w) := by
  simp only [encAP, encL, List.length_flatMap, List.length_map, hw, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]
  ring

section Lengths

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)

theorem oA_length : (oA H b grid).length = H.d * H.d * (2 * H.F.K.W) :=
  encAP_length _ (fun x y c => aligned_length _ _ _ _ _ x y c)

theorem oQ_length : (oQ H b grid).length = (H.d + H.d) * (H.d + H.d) * H.F.K.W :=
  encPort_length _ _

theorem oR_length : (oR H b grid).length =
    H.C.drop (i + 1) * H.C.drop (i + 1) * (2 * (WiredScreenNumber.Stage.template H.F.layout 0).W) :=
  encAP_length _ (fun x y c => numbered_refs_length (phA H b) grid x y c)

theorem oZ_length : (oZ H b grid).length = H.C.drop (i + 1) * H.C.drop (i + 1) * (2 * H.F.K.W) :=
  encAP_length _ (fun x y c => aligned_length _ _ _ _ _ x y c)

theorem oT_length : (oT H).length = H.d := by simp [oT, encL]

theorem oA_le : (oA H b grid).length ≤ 2 * frontWork H := by
  rw [oA_length]; have := sqW2_le_bigW H (le_refl H.d); have := bigW_le H; omega

theorem oQ_le : (oQ H b grid).length ≤ 4 * frontWork H := by
  rw [oQ_length]
  have := sqW2_le_bigW H (le_refl H.d); have := bigW_le H
  have e : (H.d + H.d) * (H.d + H.d) * H.F.K.W = 2 * (H.d * H.d * (2 * H.F.K.W)) := by ring
  omega

theorem oR_le : (oR H b grid).length ≤ 2 * frontWork H := by
  rw [oR_length]
  have h := ddw_le H (d := H.C.drop (i + 1)) (w := (WiredScreenNumber.Stage.template H.F.layout 0).W)
    (by unfold frontDim; omega) (phW_le H)
  have := X_le_work H
  have e : H.C.drop (i + 1) * H.C.drop (i + 1) * (2 * (WiredScreenNumber.Stage.template H.F.layout 0).W) =
      2 * (H.C.drop (i + 1) * H.C.drop (i + 1) * (WiredScreenNumber.Stage.template H.F.layout 0).W) := by ring
  omega

theorem oZ_le : (oZ H b grid).length ≤ 2 * frontWork H := by
  rw [oZ_length]; have := sqW2_le_bigW H (s_le_d H); have := bigW_le H; omega

theorem oT_le : (oT H).length ≤ frontWork H := by
  rw [oT_length]; have := d_le_bigW H; have := bigW_le H; omega

end Lengths

/-! ## Heap conditions -/

section Heap

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ)

def Q35 (aA : ℕ) (m : Mem) : Prop := HgHeap H b aK aP aG grid m ∧ HeapAt m aA (oA H b grid)
def Q38 (aA aQ : ℕ) (m : Mem) : Prop := Q35 H b aK aP aG grid aA m ∧ HeapAt m aQ (oQ H b grid)
def Q41 (aA aQ aR : ℕ) (m : Mem) : Prop := Q38 H b aK aP aG grid aA aQ m ∧ HeapAt m aR (oR H b grid)
def Q44 (aA aQ aR aZ : ℕ) (m : Mem) : Prop := Q41 H b aK aP aG grid aA aQ aR m ∧ HeapAt m aZ (oZ H b grid)
def Q47' (aA aQ aR aZ aT : ℕ) (m : Mem) : Prop := Q44 H b aK aP aG grid aA aQ aR aZ m ∧ HeapAt m aT (oT H)

theorem hp35 (aA : ℕ) : HP (Q35 H b aK aP aG grid aA) := (hp_hgHeap H b aK aP aG grid).and (hp_heapAt _ _)
theorem hp38 (aA aQ : ℕ) : HP (Q38 H b aK aP aG grid aA aQ) := (hp35 H b aK aP aG grid aA).and (hp_heapAt _ _)
theorem hp41 (aA aQ aR : ℕ) : HP (Q41 H b aK aP aG grid aA aQ aR) :=
  (hp38 H b aK aP aG grid aA aQ).and (hp_heapAt _ _)
theorem hp44 (aA aQ aR aZ : ℕ) : HP (Q44 H b aK aP aG grid aA aQ aR aZ) :=
  (hp41 H b aK aP aG grid aA aQ aR).and (hp_heapAt _ _)
theorem hp47 (aA aQ aR aZ aT : ℕ) : HP (Q47' H b aK aP aG grid aA aQ aR aZ aT) :=
  (hp44 H b aK aP aG grid aA aQ aR aZ).and (hp_heapAt _ _)

end Heap

/-! ## The bit bound -/

theorem le_hgB {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ) {x c C : ℕ}
    (k : ℕ) (hx : x ≤ frontNum H + (hlay H b grid).offZ + k * frontWork H) (hk : k ≤ C) (hc : c ≤ C) :
    x.size + c ≤ hgB H b grid C := by
  unfold hgB
  have h1 := Nat.mul_le_mul_right (frontWork H) hk
  have := Nat.size_le_size (show x ≤ frontNum H + (hlay H b grid).offZ + C * frontWork H by omega)
  omega

theorem one_le_hgB {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ) {C : ℕ}
    (h : 1 ≤ C) : 1 ≤ hgB H b grid C := by unfold hgB; omega

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
