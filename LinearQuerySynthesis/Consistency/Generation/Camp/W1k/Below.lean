import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Pure
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks

set_option autoImplicit false

/-!
* `XE_comp_wwf`, `xletsComp_wwf`: a compiled let-list reads only earlier registers (`XWWF`) when its
  entries use earlier variables (`XLetsOK`);
* `xcompIns_below`, `xcomp_below`: every register word of the compiled circuit lies below the gate
  counter; the semantic specs are used only at fixed wire values, where their hypotheses are trivial;
* `cmpX_rows_below`: for a stage from its input rows, every row of the final table lies below the final
  counter (B4 reads the output wire through it).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic


theorem one_le_numW_one : ∀ {ws : List ℕ}, ws ≠ [] → 1 ≤ numW (fun _ => (1 : ZMod 2)) ws
  | [], h => absurd rfl h
  | _ :: _, _ => by
    have h1 : (1 : ZMod 2).val = 1 := rfl
    simp only [numW, h1]
    omega

/-- **An entry's compiled instructions read only registers below `n`.** -/
theorem XE_comp_wwf (env : ℕ → ℕ) {t : ℕ} (x : XE) (n : ℕ) (hx : x.VarsLt t)
    (henv : ∀ u < t, env u < n) : XWWF n (x.comp env n).1 ∧ (x.comp env n).2 < n + x.size := by
  have hpre : x.Pre (fun _ => 1) := by
    cases x with
    | e _ => trivial
    | div _ _ => exact ⟨by norm_num, le_rfl⟩
    | sqrt _ => show (0 : ℤ) ≤ 1; norm_num
  have h := XE.comp_spec env x n (fun _ => 1) (fun _ => 1) hx (fun u hu => ⟨henv u hu, rfl⟩) hpre
  exact ⟨h.1, h.2.1⟩

/-- **A compiled let-list reads only earlier registers.** -/
theorem xletsComp_wwf : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ), XLetsOK xs t → (∀ u < t, env u < n) →
    XWWF n (xletsComp xs env t n).1
  | [], _, _, _, _, _ => fun j hj => by simp [xletsComp] at hj
  | x :: xs, env, t, n, hok, henv => by
    obtain ⟨hx, hxs⟩ := hok.cons
    obtain ⟨h1, h2⟩ := XE_comp_wwf env x n hx henv
    have henv' : ∀ u < t + 1, Function.update env t (x.comp env n).2 u < n + (x.comp env n).1.length := by
      intro u hu
      rw [XE.comp_length]
      by_cases h : u = t
      · subst h; rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne h]; have := henv u (by omega); omega
    have ih := xletsComp_wwf xs (Function.update env t (x.comp env n).2) (t + 1)
      (n + (x.comp env n).1.length) hxs henv'
    exact XWWF_append h1 ih

/-- **Each compiled instruction's word lies below the new gate counter.** -/
theorem xcompIns_below {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} (hW : 1 ≤ W) (hz0 : z0 < k) (_hz1 : z1 < k)
    (hRl : ∀ i, (R i).length = W) (hRb : ∀ i < n, Below k (R i)) {ins : XIns} (hins : ins.Reads n) :
    Below (k + (xcompIns W z0 z1 k R ins).1.length) (xcompIns W z0 z1 k R ins).2 := by
  cases ins with
  | w ins =>
    cases ins with
    | cst c =>
      intro x hx
      simp only [xcompIns, compIns, List.mem_range'] at hx
      simp only [xcompIns, compIns, natG_length]
      omega
    | add i j =>
      obtain ⟨hi, hj⟩ := hins
      intro x hx
      simp only [xcompIns, compIns] at hx ⊢
      rw [addW_length _ _ _ _ (by rw [hRl, hRl]), hRl]
      have := addSum_lt k (R i) (R j) z0 (by rw [hRl, hRl]) x hx
      rw [hRl] at this
      exact this
    | sub i j => exact subOut_below (by rw [hRl, hRl])
    | mul i j =>
      obtain ⟨hi, hj⟩ := hins
      have hz : (fun _ => (0 : ZMod 2)) z0 = 0 := rfl
      have hA : Holds (fun _ => (0 : ZMod 2)) (R i) W 0 := ⟨hRl i, by rw [_root_.LinearQuerySynthesis.IBC.F1bW1l.numW_zero]; simp⟩
      have hacc : Holds (fun _ => (0 : ZMod 2)) (List.replicate W z0) W 0 := ⟨by simp, by rw [_root_.LinearQuerySynthesis.IBC.F1bW1l.numW_zero]; simp⟩
      have hacck : Below k (List.replicate W z0) := by
        intro x hx; rw [List.mem_replicate] at hx; omega
      exact (mulAux_spec (R j) (fun _ => 0) k (List.replicate W z0) 0 0 hA hz (hRb i hi) (hRb j hj) hz0
        hacc hacck (by rw [hRl]; omega)).2.1
    | sar i c =>
      have hi : i < n := hins
      have hne : R i ≠ [] := by
        intro h; have := hRl i; rw [h] at this; simp at this; omega
      have h := sarW_below hne (hRb i hi) c
      intro x hx
      simp only [xcompIns, compIns] at hx ⊢
      have := h x hx
      simp only [List.length_nil]
      omega
  | div i j =>
    obtain ⟨hi, hj⟩ := hins
    have hne : R j ≠ [] := by
      intro h; have := hRl j; rw [h] at this; simp at this; omega
    exact (udiv_spec (fun _ => 1) (hRb i hi) (hRb j hj) (one_le_numW_one hne)).2.2.1
  | sqrt i =>
    have hi : i < n := hins
    intro x hx
    simp only [xcompIns, List.mem_append, List.mem_replicate] at hx
    simp only [xcompIns]
    rcases hx with hx | ⟨_, rfl⟩
    · exact (usqrt_spec (fun _ => 0) (hRb i hi)).2.2.1 x hx
    · omega

/-- **Every register word of a compiled well-formed program lies below the final gate counter.** -/
theorem xcomp_below {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List XIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    XWWF n prog → z0 < k → z1 < k → (∀ i, (R i).length = W) → (∀ i < n, Below k (R i)) →
    ∀ m < n + prog.length, Below (k + (xcomp W z0 z1 k R n prog).1.length) ((xcomp W z0 z1 k R n prog).2 m)
  | [], k, R, n, _, _, _, _, hRb, m, hm => by
    simp only [List.length_nil, add_zero] at hm
    simpa [xcomp] using hRb m hm
  | ins :: is, k, R, n, hwf, hz0, hz1, hRl, hRb, m, hm => by
    have hins : ins.Reads n := by have := hwf 0 (by simp); simpa using this
    have hwf' : XWWF (n + 1) is := fun j hj => by
      have := hwf (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    have h1 := xcompIns_below hW hz0 hz1 hRl hRb hins
    have hRl' : ∀ i, (Function.update R n (xcompIns W z0 z1 k R ins).2 i).length = W := by
      intro i
      by_cases h : i = n
      · subst h; rw [Function.update_self, GenX.xcompIns_snd_length hRl]
      · rw [Function.update_of_ne h, hRl]
    have hRb' : ∀ i < n + 1, Below (k + (xcompIns W z0 z1 k R ins).1.length)
        (Function.update R n (xcompIns W z0 z1 k R ins).2 i) := by
      intro i hi
      by_cases h : i = n
      · subst h; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne h]; exact (hRb i (by omega)).mono (by omega)
    have ih := xcomp_below (z0 := z0) (z1 := z1) hW is (k + (xcompIns W z0 z1 k R ins).1.length)
      (Function.update R n (xcompIns W z0 z1 k R ins).2) (n + 1) hwf' (by omega) (by omega) hRl' hRb' m
      (by simp only [List.length_cons] at hm; omega)
    show Below (k + ((xcompIns W z0 z1 k R ins).1 ++ (xcomp W z0 z1 (k + (xcompIns W z0 z1 k R ins).1.length)
          (Function.update R n (xcompIns W z0 z1 k R ins).2) (n + 1) is).1).length) _
    rw [List.length_append, ← Nat.add_assoc]
    exact ih

/-- **The rows of a stage compiled from its input rows lie below its final gate counter.** -/
theorem cmpX_rows_below {W nIn : ℕ} (hW : 1 ≤ W) {xs : List XE} (hok : XLetsOK xs nIn) :
    ∀ l < nIn + (cmpX W (nIn * W) (nIn * W + 1) xs (nIn * W + 2) (inWords W) id nIn nIn).2.1.length,
      ∀ x ∈ (cmpX W (nIn * W) (nIn * W + 1) xs (nIn * W + 2) (inWords W) id nIn nIn).1.2 l,
        x < nIn * W + 2 + (cmpX W (nIn * W) (nIn * W + 1) xs (nIn * W + 2) (inWords W) id nIn nIn).1.1.length := by
  intro l hl x hx
  have hwf := xletsComp_wwf xs id nIn nIn hok (fun u hu => hu)
  have hRl : ∀ i, (inWords W i).length = W := fun i => by simp [inWords]
  exact xcomp_below hW _ (nIn * W + 2) (inWords W) nIn hwf (by omega) (by omega) hRl
    (fun i hi y hy => inWords_lt i hi y hy) l hl x hx

end W1k

end IBC

end LinearQuerySynthesis

