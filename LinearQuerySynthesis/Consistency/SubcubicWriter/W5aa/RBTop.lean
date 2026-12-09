import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBOut

set_option autoImplicit false

/-!
* `low_run`, `low_fits`: `lowP` writes the bits of `±2^b` and of `0`;
* `chain_run`, `chain_work`, `chain_fits`: `chainP` runs `K - 2` half-angle steps from `(0, 2^b)` and
  writes the bits of the final pair `hQ b (K - 2)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q RandomSubcubic.FrontTwin

/-! ### `K < 2` -/

/-- The first loop body of `lowP`. -/
def lowBody : LProg :=
  .bind .eq (.var 1) (.lit 0) <|
    .ite (.var 6) (.bind .eq (.var 5) (.var 0) (.out (.var 7))) (.bind .le (.var 0) (.var 5) (.out (.var 7)))

theorem lowP_eq : lowP = .seq (.loop (.var 2) lowBody) (.loop (.var 2) (.out (.lit 0))) := rfl

/-- The bit `t` of `2^b` (`K = 0`) or of `-2^b` (`K ≠ 0`). -/
def lowV (b K t : ℕ) : ℤ := if (K : ℤ) = 0 then (if (t : ℤ) = (b : ℤ) then 1 else 0) else (if (b : ℤ) ≤ (t : ℤ) then 1 else 0)

section Low

variable {b K W : ℕ} {L c : ℤ}

theorem lowBody_run (t : ℕ) (m : Mem) :
    (lowBody.run [(b : ℤ), (K : ℤ), (W : ℤ), L, c, (t : ℤ)] m).buf = m.buf ++ [lowV b K t] ∧
      lowBody.work [(b : ℤ), (K : ℤ), (W : ℤ), L, c, (t : ℤ)] m ≤ 5 := by
  unfold lowV
  by_cases hK : (K : ℤ) = 0
  · simp only [lowBody, LProg.run, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, hK, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    exact ⟨trivial, by omega⟩
  · simp only [lowBody, LProg.run, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, hK, ↓reduceIte, ne_eq, not_true_eq_false]
    exact ⟨trivial, by omega⟩

theorem low_run (m : Mem) :
    (lowP.run [(b : ℤ), (K : ℤ), (W : ℤ), L, c] m).buf =
      m.buf ++ ((List.range W).map (lowV b K) ++ (List.range W).map fun (_ : ℕ) => (0 : ℤ)) ∧
      lowP.work [(b : ℤ), (K : ℤ), (W : ℤ), L, c] m ≤ 4 + W * 11 := by
  obtain ⟨h1, h2⟩ := loopOut_spec (env := [(b : ℤ), (K : ℤ), (W : ℤ), L, c]) (body := lowBody) (K := W) (Wo := 5)
    (Q := fun _ => True) (F := fun t => [lowV b K t]) (c := .var 2) (by simp) hmono_true
    (fun t _ m' _ => by simpa using lowBody_run (b := b) (K := K) (W := W) (L := L) (c := c) t m') (m := m) trivial
  obtain ⟨h3, h4⟩ := loopOut_spec (env := [(b : ℤ), (K : ℤ), (W : ℤ), L, c]) (body := .out (.lit 0)) (K := W)
    (Wo := 2) (Q := fun _ => True) (F := fun _ => [(0 : ℤ)]) (c := .var 2) (by simp) hmono_true
    (fun t _ m' _ => ⟨rfl, le_rfl⟩)
    (m := (LProg.loop (.var 2) lowBody).run [(b : ℤ), (K : ℤ), (W : ℤ), L, c] m) trivial
  rw [lowP_eq]
  refine ⟨?_, ?_⟩
  · show (LProg.run (.loop (.var 2) (.out (.lit 0))) _ (LProg.run (.loop (.var 2) lowBody) _ m)).buf = _
    rw [h3, h1, flatMap_single, flatMap_single (fun _ => (0 : ℤ)), List.append_assoc]
  · show LProg.work (.loop (.var 2) lowBody) _ m + LProg.work (.loop (.var 2) (.out (.lit 0))) _ _ ≤ _
    omega

theorem low_fits {Z : ℕ} {m : Mem} (h1 : m.buf.length + (4 + W * 11) < 2 ^ Z)
    (h2 : m.heap.length + (4 + W * 11) < 2 ^ Z) :
    lowP.Fits Z [(b : ℤ), (K : ℤ), (W : ℤ), L, c] m := by
  rw [lowP_eq]
  have r1 := loopOut_spec (env := [(b : ℤ), (K : ℤ), (W : ℤ), L, c]) (body := lowBody) (K := W) (Wo := 5)
    (Q := fun _ => True) (F := fun t => [lowV b K t]) (c := .var 2) (by simp) hmono_true
    (fun t _ m' _ => by simpa using lowBody_run (b := b) (K := K) (W := W) (L := L) (c := c) t m') (m := m) trivial
  have hh := run_hlen_work (.loop (.var 2) lowBody) [(b : ℤ), (K : ℤ), (W : ℤ), L, c] m
  refine ⟨?_, ?_⟩
  · refine loopOut_fits (env := [(b : ℤ), (K : ℤ), (W : ℤ), L, c]) (body := lowBody) (K := W) (Wo := 5)
      (Q := fun _ => True) (F := fun t => [lowV b K t]) (c := .var 2) (by simp) hmono_true
      (fun t _ m' _ => by simpa using lowBody_run (b := b) (K := K) (W := W) (L := L) (c := c) t m')
      (fun t _ m' _ hb _ => ?_) (m := m) trivial (by omega) (by omega)
    have e : [(b : ℤ), (K : ℤ), (W : ℤ), L, c] ++ [(t : ℤ)] = [(b : ℤ), (K : ℤ), (W : ℤ), L, c, (t : ℤ)] := rfl
    rw [e]
    by_cases hK : (K : ℤ) = 0
    · simp only [lowBody, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, hK, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      (repeat' apply And.intro) <;> (try split_ifs) <;> omega
    · simp only [lowBody, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, hK, ↓reduceIte, ne_eq, not_true_eq_false]
      (repeat' apply And.intro) <;> (try split_ifs) <;> omega
  · have hb := run_len_work (.loop (.var 2) lowBody) [(b : ℤ), (K : ℤ), (W : ℤ), L, c] m
    exact loopOut_fits (env := [(b : ℤ), (K : ℤ), (W : ℤ), L, c]) (body := .out (.lit 0)) (K := W)
      (Wo := 2) (Q := fun _ => True) (F := fun _ => [(0 : ℤ)]) (c := .var 2) (by simp) hmono_true
      (fun t _ m' _ => ⟨rfl, le_rfl⟩) (fun t _ m' _ hb' _ => by show m'.buf.length + 1 < 2 ^ Z; omega)
      trivial (by omega) (by omega)

/-- The output of `lowP` is the root bits for `K < 2`. -/
theorem low_val (hK : K < 2) :
    (List.range W).map (lowV b K) ++ (List.range W).map (fun (_ : ℕ) => (0 : ℤ)) =
      encL (cbits W (Refined.PhaseC.rootRe b K) ++ cbits W (Refined.PhaseC.rootIm b K)) := by
  rw [encL, List.map_append, ← encL, ← encL, rootRe_eq, rootIm_eq]
  have hi : rimZ b K = 0 := by simp [rimZ, hK]
  rw [hi, encL_cbits_zero]
  congr 1
  rcases (show K = 0 ∨ K = 1 by omega) with rfl | rfl
  · rw [show rreZ b 0 = 2 ^ b by simp [rreZ], encL_cbits_pow]
    exact List.map_congr_left fun t _ => by simp [lowV]
  · rw [show rreZ b 1 = 0 - 2 ^ b by simp [rreZ], encL_cbits_negpow]
    exact List.map_congr_left fun t _ => by simp [lowV]

end Low

end W5aa

end LP

end IBC

end LinearQuerySynthesis
