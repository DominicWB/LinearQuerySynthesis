import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.PureG

set_option autoImplicit false

/-!
* `kOut_eq`: `encPort K.W (kOut K)` is the list of the register words of the output entries
 `b + count + u` (`u < cells`) of the zeroed program, compiled as `compLetsOut_twin` compiles them.
* `prog0_ok`: `LetsOK (prog0 K) (kb K)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP SLC TwinRC Bilinear BilinearEmit BooleanLower ComplexWireChain HornerTwin

/-- The output entries `b + count + u`, `u < cells`. -/
def kUs (K : Kernel) : List ℕ := List.range' (kb K + count K.k K.r K.h) (cells K.k K.h)

/-- The register words of the zeroed program, compiled at the canonical wires of `wcirc`. -/
def kWord (K : Kernel) (u : ℕ) : List ℕ :=
  (SLC.comp K.W (kb K * K.W) (kb K * K.W + 1) (kb K * K.W + 2) (inWords K.W) (kb K)
    (letsProg (kb K) (prog0 K))).2 (letsReg (kb K) (prog0 K) u)

theorem prog_split (K : Kernel) :
    ExactProduct.program K.q K.h (kb K) K.w K.C K.s (IndexCost.contiguous K.k K.h 0)
        (IndexCost.contiguous K.k K.h (cells K.k K.h)) =
      expressions (generate K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
        (IndexCost.contiguous K.k K.h (cells K.k K.h))) ++
       ExactProduct.divs (kd K) (kD K) (outBase K.k K.r K.h (kb K)) (cells K.k K.h) := rfl

/-- **Zeroing keeps the register words.** -/
theorem word_zero (K : Kernel) (u : ℕ) :
    wout K.W (kb K) (letsProg (kb K) (ExactProduct.program K.q K.h (kb K) K.w K.C K.s
        (IndexCost.contiguous K.k K.h 0) (IndexCost.contiguous K.k K.h (cells K.k K.h))))
      (letsReg (kb K) (ExactProduct.program K.q K.h (kb K) K.w K.C K.s
        (IndexCost.contiguous K.k K.h 0) (IndexCost.contiguous K.k K.h (cells K.k K.h))) u) = kWord K u := by
  rw [prog_split]
  unfold kWord wout letsReg letsProg prog0
  rw [letsComp_append, letsComp_append, letsComp_zeroCst, comp_append, comp_append, comp_snd_zero]
  rfl

theorem kWord_length (K : Kernel) (u : ℕ) : (kWord K u).length = K.W :=
  comp_snd_len _ _ _ _ (fun i => by simp [inWords]) _

theorem map_getD_self (l : List ℕ) : (List.range l.length).map (fun t => l.getD t 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem flatMap_finRange {α : Type} : ∀ (n : ℕ) (g : ℕ → List α),
    (List.finRange n).flatMap (fun i => g i.val) = (List.range n).flatMap g
  | 0, _ => by simp
  | n + 1, g => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
      List.flatMap_map]
    simp only [Fin.val_succ, Fin.val_zero]
    rw [flatMap_finRange n (fun i => g (i + 1))]

theorem range'_mul (c m : ℕ) : ∀ a : ℕ,
    List.range' c (a * m) = (List.range a).flatMap fun i => List.range' (c + i * m) m
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.flatMap_append, ← range'_mul c m a, List.flatMap_singleton,
      show (a + 1) * m = a * m + m by ring, ← List.range'_append_1]

/-- **The output table** as the register words of the output entries. -/
theorem kOut_eq (K : Kernel) : encPort K.W (kOut K) = encL ((kUs K).flatMap (kWord K)) := by
  have e : ∀ i j : Fin (K.k ^ K.h), (List.range K.W).map (kOut K i j) =
      kWord K (kb K + count K.k K.r K.h + (i.val * K.k ^ K.h + j.val)) := by
    intro i j
    have hx : xy K.k K.h ((DyadicM10b.radix K.k K.h).symm i) ((DyadicM10b.radix K.k K.h).symm j) =
        i.val * K.k ^ K.h + j.val := by
      unfold xy
      rw [← ComplexWire.radix_index, ← ComplexWire.radix_index, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    have ho : ComplexWire.output K.q K.C K.h K.w K.s i j =
        kWord K (kb K + count K.k K.r K.h + (i.val * K.k ^ K.h + j.val)) := by
      simp only [ComplexWire.output]
      rw [hx]
      exact word_zero K _
    show (List.range K.W).map (fun t => (ComplexWire.output K.q K.C K.h K.w K.s i j).getD t 0) = _
    rw [ho]
    conv_lhs => rw [← kWord_length K (kb K + count K.k K.r K.h + (i.val * K.k ^ K.h + j.val))]
    exact map_getD_self _
  unfold encPort kUs
  congr 1
  simp only [e]
  rw [flatMap_finRange (K.k ^ K.h) (fun i => (List.finRange (K.k ^ K.h)).flatMap
    (fun j => kWord K (kb K + count K.k K.r K.h + (i * K.k ^ K.h + j.val))))]
  rw [show cells K.k K.h = K.k ^ K.h * K.k ^ K.h from rfl, range'_mul, List.flatMap_assoc]
  apply List.flatMap_congr; intro i _
  rw [flatMap_finRange (K.k ^ K.h) (fun j => kWord K (kb K + count K.k K.r K.h + (i * K.k ^ K.h + j))),
    List.range'_eq_map_range, List.flatMap_map]
  apply List.flatMap_congr; intro j _
  congr 1; ring

/-! ## Well-formedness -/

theorem varsLt_zeroCst {t : ℕ} : ∀ (e : WExp), e.VarsLt t → (zeroCst e).VarsLt t
  | .var _, h => h
  | .cst _, _ => trivial
  | .add a b, h => ⟨varsLt_zeroCst a h.1, varsLt_zeroCst b h.2⟩
  | .sub a b, h => ⟨varsLt_zeroCst a h.1, varsLt_zeroCst b h.2⟩
  | .mul a b, h => ⟨varsLt_zeroCst a h.1, varsLt_zeroCst b h.2⟩
  | .sar a _, h => varsLt_zeroCst a h

theorem contiguous_lt (K : Kernel) :
    Smaller (IndexCost.contiguous K.k K.h 0) (kb K) ∧
      Smaller (IndexCost.contiguous K.k K.h (cells K.k K.h)) (kb K) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
  · have := xy_lt K.k K.h i j; simp only [IndexCost.contiguous, kb]; omega

/-- **`prog0` is a let-program over the `b` inputs.** -/
theorem prog0_ok (K : Kernel) : LetsOK (prog0 K) (kb K) := by
  obtain ⟨ha, hb⟩ := contiguous_lt K
  have hcodes := generate_codes K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
    (IndexCost.contiguous K.k K.h (cells K.k K.h))
  rw [← generate_length K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
    (IndexCost.contiguous K.k K.h (cells K.k K.h))] at hcodes
  have hPre := expressions_ok _ (kb K) hcodes
    (fun l hl => (generate_topological K.q K.h (kb K) _ _ ha hb l hl).1)
  unfold prog0
  apply LetsOK_append hPre
  apply BlkOK.letsOK
  intro e he
  simp only [ExactProduct.divs, List.mem_map, List.mem_ofFn] at he
  obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := he
  apply varsLt_zeroCst
  apply WExp.varsLt_divE
  have := out_end' K.k K.r K.h (kb K)
  have hj := j.isLt
  simp only [expressions, List.length_map, generate_length]
  show _ < _
  simp only [kb] at *
  omega

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
