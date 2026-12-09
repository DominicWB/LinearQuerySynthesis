import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Loop

set_option autoImplicit false

/-!
# Tools for the sum nodes

* `res_lt`: the register of a compiled word expression is below the next register.
* `rep_pot`: the loop rule with a potential (the cost of an iteration is the growth of the potential).
* The left-nested sum `XC.sumF`: one step (`ins_sumF_succ`, `nextE_sumF_succ`), prefixes, variables.
* `loop_arithC`: the node share of a loop node, for any fixed overhead `c0 ≤ K - 2 KN`.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

variable {Y : Lay} {F : Fx} {KN KZ KB : ℕ}

theorem adv_mono (cs : CS) (is : List XIns) : cs.k ≤ (cs.adv F is).k ∧ cs.nv ≤ (cs.adv F is).nv := by
  simp only [adv_k, adv_nv]; omega

/-- **The register of a compiled word expression is below the next register.** -/
theorem res_lt (w : WExp) (cs : CS) (hvm : ∀ u < cs.t, cs.vm u < cs.nv) (hw : w.VarsLt cs.t) :
    cs.res w < (cs.nextE F w).nv := by
  cases w with
  | var u => rw [(ins_var cs u).2, nextE_var]; exact hvm u hw
  | cst c => rw [(ins_cst cs c).2, nextE_nv, (ins_cst cs c).1]; simp
  | add a b =>
    rw [(ins_add F cs a b).2]
    simp only [nextE_nv]
    rw [(ins_add F cs a b).1]
    simp only [List.length_append, List.length_singleton]; omega
  | sub a b =>
    rw [(ins_sub F cs a b).2]
    simp only [nextE_nv]
    rw [(ins_sub F cs a b).1]
    simp only [List.length_append, List.length_singleton]; omega
  | mul a b =>
    rw [(ins_mul F cs a b).2]
    simp only [nextE_nv]
    rw [(ins_mul F cs a b).1]
    simp only [List.length_append, List.length_singleton]; omega
  | sar a c =>
    rw [(ins_sar F cs a c).2]
    simp only [nextE_nv]
    rw [(ins_sar F cs a c).1]
    simp only [List.length_append, List.length_singleton]; omega

/-! ## The loop rule with a potential -/

theorem iter_pot (f : St → Cnt St) (c : ℕ) (I : ℕ → St → Prop) (Φ : ℕ → ℕ) (m : ℕ)
    (hstep : ∀ u < m, ∀ s, I u s → I (u + 1) (f s).val ∧ Φ u + (f s).cost ≤ Φ (u + 1)) :
    ∀ (n j : ℕ) (s : St), j + n = m → I j s →
      I m (iter f c n s).val ∧ Φ j + (iter f c n s).cost ≤ Φ m + n * c
  | 0, j, s, h, hI => by subst h; exact ⟨hI, by simp [iter]⟩
  | n + 1, j, s, h, hI => by
    obtain ⟨h1, h2⟩ := hstep j (by omega) s hI
    obtain ⟨i1, i2⟩ := iter_pot f c I Φ m hstep n (j + 1) (f s).val (by omega) h1
    refine ⟨by rw [iter_succ_val]; exact i1, ?_⟩
    rw [iter_succ_cost, Nat.succ_mul]; omega

/-- **A loop over the count in register `r`, with a potential.** -/
theorem rep_pot (r : ℕ) (p : Prog) (I : ℕ → St → Prop) (Φ : ℕ → ℕ) (s : St) (m : ℕ) (hm : s.reg r = m)
    (hstep : ∀ u < m, ∀ s, I u s → I (u + 1) (p.run s).val ∧ Φ u + (p.run s).cost ≤ Φ (u + 1))
    (h0 : I 0 s) :
    I m ((Prog.rep (.reg r) p).run s).val ∧
      Φ 0 + ((Prog.rep (.reg r) p).run s).cost ≤ Φ m + acc r m + 1 + m * cN m 1 := by
  have hv : (Arg.val s (.reg r)).toNat = m := by simp [Arg.val, hm]
  obtain ⟨i1, i2⟩ := iter_pot p.run (cN m 1) I Φ m hstep m 0 s (by omega) h0
  refine ⟨by rw [run_rep_val, hv]; exact i1, ?_⟩
  rw [run_rep_cost, hv]
  have : Arg.cost s (.reg r) = acc r m := by simp [Arg.cost, hm]
  omega

/-! ## The left-nested sum -/

theorem ins_sumF_succ (cs : CS) (g : ℕ → WExp) (u : ℕ) :
    cs.ins (XC.sumF (u + 1) g) = cs.ins (XC.sumF u g) ++ (cs.nextE F (XC.sumF u g)).ins (g u) ++
      [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))] ∧
    cs.res (XC.sumF (u + 1) g) = ((cs.nextE F (XC.sumF u g)).nextE F (g u)).nv :=
  ins_add F cs (XC.sumF u g) (g u)

theorem nextE_sumF_succ (cs : CS) (g : ℕ → WExp) (u : ℕ) :
    cs.nextE F (XC.sumF (u + 1) g) = ((cs.nextE F (XC.sumF u g)).nextE F (g u)).adv F
      [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))] := by
  rw [CS.nextE, (ins_sumF_succ (F := F) cs g u).1, adv_append, adv_append]; rfl

theorem sumF_prefix (F : Fx) (cs : CS) (g : ℕ → WExp) {u : ℕ} :
    ∀ M, u ≤ M → ∃ R, cs.ins (XC.sumF M g) = cs.ins (XC.sumF u g) ++ R
  | 0, h => ⟨[], by rw [show u = 0 by omega]; simp⟩
  | M + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · obtain ⟨R, hR⟩ := sumF_prefix F cs g (u := u) M (by omega)
      refine ⟨R ++ (cs.nextE F (XC.sumF M g)).ins (g M) ++
        [.w (.add (cs.res (XC.sumF M g)) ((cs.nextE F (XC.sumF M g)).res (g M)))], ?_⟩
      rw [(ins_sumF_succ (F := F) cs g M).1, hR]; simp only [List.append_assoc]
    · exact ⟨[], by rw [h']; simp⟩

theorem nextE_sumF_mono (cs : CS) (g : ℕ → WExp) {u M : ℕ} (h : u ≤ M) :
    (cs.nextE F (XC.sumF u g)).k ≤ (cs.nextE F (XC.sumF M g)).k ∧
      (cs.nextE F (XC.sumF u g)).nv ≤ (cs.nextE F (XC.sumF M g)).nv := by
  obtain ⟨R, hR⟩ := sumF_prefix F cs g M h
  have e : cs.nextE F (XC.sumF M g) = (cs.nextE F (XC.sumF u g)).adv F R := by
    rw [CS.nextE, hR, adv_append]; rfl
  rw [e]
  exact adv_mono (F := F) _ R

theorem varsLt_sumF {g : ℕ → WExp} {t : ℕ} : ∀ M, (XC.sumF M g).VarsLt t →
    (∀ u < M, (g u).VarsLt t) ∧ ∀ u ≤ M, (XC.sumF u g).VarsLt t
  | 0, h => ⟨fun u hu => by omega, fun u hu => by rw [show u = 0 by omega]; trivial⟩
  | M + 1, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨i1, i2⟩ := varsLt_sumF M h1
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · exact i1 u hu
      · subst hu; exact h2
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hu) with hu | hu
      · exact i2 u (by omega)
      · subst hu; exact ⟨h1, h2⟩

/-! ## The node share of a loop node -/

theorem loop_arithC {K KN A Q M V mob o G I W P c c0 : ℕ} (hK1 : 9 ≤ K) (hK2 : 2 * KN + c0 ≤ K)
    (hMV : M ≤ V) (hcP : c ≤ P) :
    K * (M * (Q * (o + 1)) + G + I * (W + 1)) * P + (2 * KN * A + c0 + 9 * M) * c ≤
      K * ((A + Q + 1) * (mob + V * (o + 1) + 1) + G + I * (W + 1)) * P := by
  have e1 : (A + Q + 1) * (mob + V * (o + 1) + 1) = Q * V * (o + 1) + V * (o + 1) + (A + 1) +
      (A * mob + A * V * (o + 1) + Q * mob + Q + mob) := by ring
  have h1 : M * (Q * (o + 1)) ≤ Q * V * (o + 1) := by
    calc M * (Q * (o + 1)) ≤ V * (Q * (o + 1)) := Nat.mul_le_mul_right _ hMV
      _ = Q * V * (o + 1) := by ring
  have h2 : 9 * M ≤ K * (V * (o + 1)) := by
    have a := Nat.mul_le_mul hK1 hMV
    have b : V ≤ V * (o + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.mul_le_mul_left K b
    omega
  have h3 : 2 * KN * A + c0 ≤ K * (A + 1) := by
    have a := Nat.mul_le_mul_right (A + 1) hK2
    have b : (2 * KN + c0) * (A + 1) = 2 * KN * A + 2 * KN + c0 * A + c0 := by ring
    omega
  have h4 := Nat.mul_le_mul_left K h1
  have id4 : K * (Q * V * (o + 1) + V * (o + 1) + (A + 1) + (A * mob + A * V * (o + 1) + Q * mob + Q + mob)) =
      K * (Q * V * (o + 1)) + K * (V * (o + 1)) + K * (A + 1) +
        K * (A * mob + A * V * (o + 1) + Q * mob + Q + mob) := by ring
  have hX : K * (M * (Q * (o + 1))) + (2 * KN * A + c0 + 9 * M) ≤
      K * ((A + Q + 1) * (mob + V * (o + 1) + 1)) := by
    rw [e1, id4]; omega
  have step := Nat.mul_le_mul_right P hX
  have hc := Nat.mul_le_mul_left (2 * KN * A + c0 + 9 * M) hcP
  have id1 : K * (M * (Q * (o + 1)) + G + I * (W + 1)) * P =
      K * (M * (Q * (o + 1))) * P + K * (G + I * (W + 1)) * P := by ring
  have id2 : K * ((A + Q + 1) * (mob + V * (o + 1) + 1) + G + I * (W + 1)) * P =
      K * ((A + Q + 1) * (mob + V * (o + 1) + 1)) * P + K * (G + I * (W + 1)) * P := by ring
  have id3 : (K * (M * (Q * (o + 1))) + (2 * KN * A + c0 + 9 * M)) * P =
      K * (M * (Q * (o + 1))) * P + (2 * KN * A + c0 + 9 * M) * P := by ring
  omega

/-- **One B2 call fits in the share of its instruction**: `(KB + 96)(|g| + W + 1) ≤ K (|g| + (W + 1))`. -/
theorem callB_share {K KB g W P : ℕ} (hK : KB + 96 ≤ K) :
    (KB + 96) * (g + W + 1) * P ≤ K * (g + 1 * (W + 1)) * P := by
  have : g + W + 1 = g + 1 * (W + 1) := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)

end F1bW1l

end IBC

end LinearQuerySynthesis

