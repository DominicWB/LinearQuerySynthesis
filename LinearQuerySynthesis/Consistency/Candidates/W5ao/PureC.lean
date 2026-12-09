import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Pure
import LinearQuerySynthesis.Consistency.Candidates.W5ao.SemBlk
set_option autoImplicit false

/-!
* `letsOK_zero_complete`: the zeroed program of `complete` is a valid let-program;
* `comp_lenB`: the register words of the word compiler have width `W` (inputs of width `W` below `n`);
* `letsSpec`, `word_len`: let-program compilation specification and register word-width invariants;
* `encL_srcTab`, `patch_length`, `encAP_eq`: encodings.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open Elem WordNumerics SLC IBC.LP

/-! ## The zeroed program is a let-program -/

theorem varsLt_zeroCst (t : ℕ) : ∀ e : WExp, (zeroCst e).VarsLt t ↔ e.VarsLt t
  | .var _ => Iff.rfl
  | .cst _ => Iff.rfl
  | .add a b => by simp [zeroCst, WExp.VarsLt, varsLt_zeroCst t a, varsLt_zeroCst t b]
  | .sub a b => by simp [zeroCst, WExp.VarsLt, varsLt_zeroCst t a, varsLt_zeroCst t b]
  | .mul a b => by simp [zeroCst, WExp.VarsLt, varsLt_zeroCst t a, varsLt_zeroCst t b]
  | .sar a _ => by simp [zeroCst, WExp.VarsLt, varsLt_zeroCst t a]

theorem letsOK_zero {es : List WExp} {t : ℕ} (h : LetsOK es t) : LetsOK (es.map zeroCst) t := by
  intro j hj
  simp only [List.getElem_map]
  exact (varsLt_zeroCst _ _).2 (h j (by simpa using hj))

theorem letsOK_complete {d : ℕ} (b E : ℕ) (rs : List (Fin d → Row d)) :
    LetsOK (WiredRowsFinish.complete d b E rs) (WiredRows.cells d d) := by
  apply LetsOK_append
  · simpa using WiredRows.program_ok d rs 0
  · rw [WiredRows.program_length, Nat.add_comm (WiredRows.cells d d)]
    exact (WiredRowsFinish.fin_ok d d b (E + rs.length) (rs.length * WiredRows.cells d d)).letsOK

theorem letsOK_zero_complete {d : ℕ} (b E : ℕ) (rs : List (Fin d → Row d)) :
    LetsOK ((WiredRowsFinish.complete d b E rs).map zeroCst) (WiredRows.cells d d) :=
  letsOK_zero (letsOK_complete b E rs)

/-! ## Register words -/

theorem wwf_cons' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.wwf_cons :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.wwf_cons

theorem compIns_lenB {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} (hR : ∀ i < n, (R i).length = W) {ins : WIns}
    (hr : ins.Reads n) : (compIns W z0 z1 k R ins).2.length = W := by
  cases ins with
  | cst c => simp [compIns]
  | add i j =>
    obtain ⟨hi, hj⟩ := hr
    simp only [compIns]; rw [addSum_length _ _ _ _ (by rw [hR i hi, hR j hj]), hR i hi]
  | sub i j =>
    obtain ⟨hi, hj⟩ := hr
    simp only [compIns, subOut]; rw [addSum_length _ _ _ _ (by simp [hR i hi, hR j hj]), hR i hi]
  | mul i j =>
    obtain ⟨hi, hj⟩ := hr
    exact (mulG_len (hR i hi) (hR j hj)).2
  | sar i c => simp only [compIns]; rw [sarW_length, hR i hr]

/-- **The register words have width `W`** (inputs of width `W` below `n`, every instruction reading
earlier registers). -/
theorem comp_lenB {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ), WWF n prog →
    (∀ i < n, (R i).length = W) → ∀ j < n + prog.length, ((SLC.comp W z0 z1 k R n prog).2 j).length = W
  | [], k, R, n, _, hR, j, hj => by simpa [SLC.comp] using hR j (by simpa using hj)
  | ins :: is, k, R, n, hw, hR, j, hj => by
    obtain ⟨hr, hw'⟩ := wwf_cons' hw
    simp only [SLC.comp]
    refine comp_lenB is _ _ (n + 1) hw' (fun i hi => ?_) j (by simp at hj; omega)
    by_cases h : i = n
    · subst h; simpa using compIns_lenB hR hr
    · rw [Function.update_of_ne h]; exact hR i (by omega)

theorem letsSpec (es : List WExp) (n : ℕ) (h : LetsOK es n) :
    WWF n (letsProg n es) ∧ ∀ u < n + es.length, letsReg n es u < n + (letsProg n es).length := by
  have env : WExp.EnvOK id n n (fun _ => 0) (fun _ => 0) := fun _ hu => ⟨hu, rfl⟩
  obtain ⟨hw, -, hreg, -⟩ := letsComp_spec es id n n (fun _ => 0) (fun _ => 0) h env
  exact ⟨hw, fun u hu => (hreg u hu).1⟩

/-- **The word of a variable** of a let-program compiled in place has width `W`. -/
theorem word_len {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} {es : List WExp} (h : LetsOK es n)
    (hR : ∀ i < n, (R i).length = W) {u : ℕ} (hu : u < n + es.length) :
    ((SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)).length = W :=
  comp_lenB _ k R n (letsSpec es n h).1 hR _ ((letsSpec es n h).2 u hu)

/-! ## Encodings -/

theorem encL_append (a b : List ℕ) : encL (a ++ b) = encL a ++ encL b := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.TW12K.encL_append, *]

theorem encL_srcTab (n W z0 z1 : ℕ) (R src : ℕ → List ℕ) (hR : ∀ j < n, R j = WiredScreen.resize (src j) W) :
    encL (GateTwin.srcTab n R z0 z1) = encWords n (fun j => WiredScreen.resize (src j) W) ++ [(z0 : ℤ), (z1 : ℤ)] := by
  rw [GateTwin.srcTab, encL_append, encWords]
  congr 1
  · congr 1
    exact List.flatMap_congr (fun j hj => hR j (List.mem_range.mp hj))

theorem patch_length (f : ℕ → ZMod 2) : ∀ (j : ℕ) (gs : List Gt), (patch f j gs).length = gs.length
  | _, [] => rfl
  | j, .const _ :: gs => by simp [patch, patch_length f (j + 1) gs]
  | j, .not _ :: gs => by simp [patch, patch_length f j gs]
  | j, .and _ _ :: gs => by simp [patch, patch_length f j gs]
  | j, .xor _ _ :: gs => by simp [patch, patch_length f j gs]

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (encGtL_append)

/-- **An array of pin words as indexed words**: `encAP P` lists the words `F q`, `q = (i s + j) 2 + k`. -/
theorem encAP_eq {s : ℕ} (P : ComplexFeedbackInput.ArrayPins s) (F : ℕ → List ℕ)
    (hF : ∀ (i j : Fin s) (k : Fin 2), F (i * (s * 2) + (j * 2 + k)) = P i j k) :
    HornerTwin.encAP P = encWords (s * (s * 2)) F := by
  rw [HornerTwin.encAP, encWords, encL_flatMap, flatMap_range_mul]
  refine finRange_flatMap s _ _ (fun i hi => ?_)
  rw [flatMap_range_mul]
  refine finRange_flatMap s _ _ (fun j hj => ?_)
  refine finRange_flatMap 2 _ _ (fun k hk => ?_)
  rw [hF ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩]

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
