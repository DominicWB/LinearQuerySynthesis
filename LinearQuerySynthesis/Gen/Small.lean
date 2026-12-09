/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.OpsBound

/-!
# Counted generation: the constants and the shifts of the program are small

The constants and the shift amounts of the words a template emits are numbers the template computes, so the bound
`bd M (cdA)` on its numbers bounds them too:

* `WSmall Z e`: every constant of `e` below `2^Z` in absolute value, every shift amount below `2^Z`;
* `PE.small_of_cdA`: every word of a template is small when its parameters are at most `M` and
  `bd M (cdA) < 2^Z`;
* `letsProg_small`: the instructions of the word program of small words are small (`insSmall Z Z`);
* **`AsmT.oprog4C_small`**: every word of the program `oprog4` is small under the bounds `AsmT.Bnds` and
  `64 M³ < 2^Z`, so the instructions of its word program satisfy the size condition of the compilation
  (`oprog4_insSmall`).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm

/-- Every constant of a word expression below `2^Z` in absolute value, every shift amount below `2^Z`. -/
def WSmall (Z : ℕ) : WExp → Prop
  | .var _ => True
  | .cst c => c.natAbs < 2 ^ Z
  | .add a b => WSmall Z a ∧ WSmall Z b
  | .sub a b => WSmall Z a ∧ WSmall Z b
  | .mul a b => WSmall Z a ∧ WSmall Z b
  | .sar a k => WSmall Z a ∧ k < 2 ^ Z

theorem WSmall.shift {Z : ℕ} (b : ℕ) : ∀ {e : WExp}, WSmall Z e → WSmall Z (e.shift b)
  | .var _, _ => trivial
  | .cst _, h => h
  | .add _ _, h => ⟨WSmall.shift b h.1, WSmall.shift b h.2⟩
  | .sub _ _, h => ⟨WSmall.shift b h.1, WSmall.shift b h.2⟩
  | .mul _ _, h => ⟨WSmall.shift b h.1, WSmall.shift b h.2⟩
  | .sar _ _, h => ⟨WSmall.shift b h.1, h.2⟩

theorem sumE_small {Z : ℕ} : ∀ (l : List WExp), (∀ e ∈ l, WSmall Z e) → WSmall Z (sumE l)
  | [], _ => by show (0 : ℤ).natAbs < 2 ^ Z; simp
  | e :: es, h => ⟨h e (by simp), sumE_small es fun x hx => h x (by simp [hx])⟩

/-! ### Templates -/

theorem TE.small_of_Lt {E : Env} {Z : ℕ} :
    ∀ (t : TE) (ctx : List ℕ), t.Lt E Z ctx → WSmall Z (t.eval E ctx)
  | .var _, _, _ => trivial
  | .cst _, _, h => ZE.lt_root h
  | .add x y, ctx, h => ⟨TE.small_of_Lt x ctx h.1, TE.small_of_Lt y ctx h.2⟩
  | .sub x y, ctx, h => ⟨TE.small_of_Lt x ctx h.1, TE.small_of_Lt y ctx h.2⟩
  | .mul x y, ctx, h => ⟨TE.small_of_Lt x ctx h.1, TE.small_of_Lt y ctx h.2⟩
  | .sar x _, ctx, h => ⟨TE.small_of_Lt x ctx h.1, NE.lt_root h.2⟩
  | .sum _ t, ctx, h => sumE_small _ fun e he => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
      exact TE.small_of_Lt t _ (h.2 r (List.mem_range.1 hr))
  | .ite c x y a b, ctx, h => by
      show WSmall Z (c.sel (x.eval E ctx) (y.eval E ctx) (a.eval E ctx) (b.eval E ctx))
      unfold Cmp.sel
      split
      · exact TE.small_of_Lt a ctx h.2.2.1
      · exact TE.small_of_Lt b ctx h.2.2.2
  | .letN _ t, _, h => TE.small_of_Lt t _ h.2

theorem PE.small_of_Lt {E : Env} {Z : ℕ} :
    ∀ (q : PE) (ctx : List ℕ), q.Lt E Z ctx → ∀ e ∈ q.eval E ctx, WSmall Z e
  | .nil, _, _, e, he => by simp [PE.eval] at he
  | .one t, ctx, h, e, he => by
      simp only [PE.eval, List.mem_singleton] at he
      subst he
      exact TE.small_of_Lt t ctx h
  | .app p q, ctx, h, e, he => by
      simp only [PE.eval, List.mem_append] at he
      rcases he with he | he
      · exact PE.small_of_Lt p ctx h.1 e he
      · exact PE.small_of_Lt q ctx h.2 e he
  | .ofFn _ t, ctx, h, e, he => by
      simp only [PE.eval, List.mem_map, List.mem_range] at he
      obtain ⟨u, hu, rfl⟩ := he
      exact TE.small_of_Lt t _ (h.2 u hu)
  | .letN _ q, _, h, e, he => PE.small_of_Lt q _ h.2 e he

/-- **The words of a template are small** when its parameters are at most `M` and `bd M (cdA) < 2^Z`. -/
theorem PE.small_of_cdA {E : Env} {M Z : ℕ} (q : PE) (b : ℕ) (hM : 1 ≤ M) (hE : EnvB E M)
    (h : bd M (q.cdA []) < 2 ^ Z) : ∀ e ∈ (q.evalC E b []).val, WSmall Z e := by
  rw [PE.evalC_val]
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact (PE.small_of_Lt q [] (PE.lt_of_cdA hM hE q [] [] (BndCD.nil M) h) e' he').shift b

/-! ### The word program -/

theorem comp_small {Z : ℕ} (env : ℕ → ℕ) :
    ∀ (e : WExp) (m : ℕ), WSmall Z e → ∀ ins ∈ (e.comp env m).1, insSmall Z Z ins
  | .var _, _, _, ins, h => by simp [WExp.comp] at h
  | .cst _, _, hc, ins, h => by
      simp only [WExp.comp, List.mem_singleton] at h
      subst h
      exact hc
  | .add a b, _, hs, ins, h => by
      simp only [WExp.comp, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact comp_small env a _ hs.1 ins h
      · exact comp_small env b _ hs.2 ins h
      · subst h; trivial
  | .sub a b, _, hs, ins, h => by
      simp only [WExp.comp, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact comp_small env a _ hs.1 ins h
      · exact comp_small env b _ hs.2 ins h
      · subst h; trivial
  | .mul a b, _, hs, ins, h => by
      simp only [WExp.comp, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact comp_small env a _ hs.1 ins h
      · exact comp_small env b _ hs.2 ins h
      · subst h; trivial
  | .sar a _, _, hs, ins, h => by
      simp only [WExp.comp, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact comp_small env a _ hs.1 ins h
      · subst h; exact hs.2

theorem letsComp_small {Z : ℕ} :
    ∀ (es : List WExp) (env : ℕ → ℕ) (t m : ℕ), (∀ e ∈ es, WSmall Z e) →
      ∀ ins ∈ (letsComp es env t m).1, insSmall Z Z ins
  | [], _, _, _, _, ins, h => by simp [letsComp] at h
  | e :: es, env, t, m, hs, ins, h => by
      simp only [letsComp, List.mem_append] at h
      rcases h with h | h
      · exact comp_small env e m (hs e (by simp)) ins h
      · exact letsComp_small es _ _ _ (fun x hx => hs x (by simp [hx])) ins h

/-- The instructions of the word program of small words are small. -/
theorem letsProg_small {Z : ℕ} (nIn : ℕ) (es : List WExp) (hs : ∀ e ∈ es, WSmall Z e) :
    ∀ ins ∈ letsProg nIn es, insSmall Z Z ins :=
  letsComp_small es id nIn nIn hs

theorem insSmall_mono {Z Zc Zc' : ℕ} (h : Zc ≤ Zc') : ∀ {ins : WIns}, insSmall Z Zc ins → insSmall Z Zc' ins
  | .cst _, hc => lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) h)
  | .add _ _, _ => trivial
  | .sub _ _, _ => trivial
  | .mul _ _, _ => trivial
  | .sar _ _, hc => hc

/-! ### The blocks -/

theorem small_append {Z : ℕ} {a b : List WExp} (ha : ∀ e ∈ a, WSmall Z e) (hb : ∀ e ∈ b, WSmall Z e) :
    ∀ e ∈ a ++ b, WSmall Z e := fun e he => by
  rcases List.mem_append.1 he with h | h
  · exact ha e h
  · exact hb e h

theorem tprogC_small (F : FPar) (b : ℕ) {M Z : ℕ} (hM : 1 ≤ M) (hF : FPT.Bounded F M)
    (h : 16 * M ^ 3 < 2 ^ Z) : ∀ e ∈ (FPT.tprogC F b).val, WSmall Z e := by
  have hM2 : 16 * M ^ 2 ≤ 16 * M ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by norm_num))
  have h1 := PE.small_of_cdA (Z := Z) (E := FPT.env F) FPT.s1aT b hM hF.1 (by rw [FPT.s1aT_cdA]; simp only [bd]; omega)
  have h2 := PE.small_of_cdA (Z := Z) (E := SelT.env F.P1) SelT.progT (F.nIn0 + b) hM (SelT.envB F.P1 hF.2)
    (by rw [SelT.progT_cdA]; exact h)
  have h3 := PE.small_of_cdA (Z := Z) (E := FPT.env F) FPT.midT b hM hF.1 (by rw [FPT.midT_cdA]; exact h)
  simp only [FPT.tprogC, val_bind, val_pure, addN_val]
  exact small_append (small_append h1 h2) h3

section Chain

variable (n p : ℕ)

theorem blocksC_small (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    {M Z : ℕ} (hM : 1 ≤ M) (h : 16 * M ^ 3 < 2 ^ Z) (hW : widthX n p + 7 ≤ M)
    (hLW : LW n p ≤ M) (htop : ∀ u, (topV n p Uin u).natAbs ≤ M) :
    ∀ (c b : ℕ) (src : Option ℕ), c ≤ M → src.getD 0 ≤ M →
      (∀ i < c, FPT.Bounded (trF n p W E1 i) M) →
      (∀ i < c, bAt n p W E1 c b i + (trF n p W E1 i).o2 + (trF n p W E1 i).nIn0 ≤ M) →
      ∀ e ∈ (ChainT.blocksC n p W E1 Uin c b src).val, WSmall Z e
  | 0, _, _, _, _, _, _ => by simp [ChainT.blocksC]
  | c + 1, b, src, hc, hs, hF, hpos => by
    have hM3 : M ≤ 16 * M ^ 3 := by have := Nat.le_self_pow (by norm_num : 3 ≠ 0) M; omega
    have hM2 : 16 * M ^ 2 ≤ 16 * M ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by norm_num))
    have hp := hpos c (by omega)
    rw [bAt_self] at hp
    have hoF : (trF n p W E1 c).oF ≤ (trF n p W E1 c).o2 := by simp only [FPar.o2]; omega
    have hdd : 2 * ((trF n p W E1 c).d * (trF n p W E1 c).d) ≤ (trF n p W E1 c).nIn0 := by
      simp only [FPar.nIn0]; omega
    have hE : EnvB (ChainT.env n p W E1 c (src.getD 0) Uin) M := by
      refine ⟨⟨fun i => ?_, fun _ _ => by simp [ChainT.env]⟩, fun _ => by simp [ChainT.env], fun _ u => htop u⟩
      simp only [ChainT.env]
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
    have h1 := PE.small_of_cdA (Z := Z) (E := ChainT.env n p W E1 c (src.getD 0) Uin) (ChainT.srcT src.isNone) 0 hM hE
      (by rw [ChainT.srcT_cdA]; simp only [bd]; omega)
    have h2 := tprogC_small (trF n p W E1 c) b hM (hF c (by omega)) h
    have ih := blocksC_small W E1 Uin hM h hW hLW htop c (b + (trF n p W E1 c).o2)
      (some (b + (trF n p W E1 c).oF)) (by omega) (by simp; omega)
      (fun i hi => hF i (by omega))
      (fun i hi => by
        have := hpos i (by omega)
        rw [bAt_ne n p W E1 c b (by omega)] at this
        exact this)
    simp only [ChainT.blocksC, val_bind, val_pure, addN_val]
    exact small_append (small_append h1 h2) ih

end Chain

namespace AsmT

section Prog

variable {n p : ℕ}

theorem small_le_of {M Z : ℕ} (hM : 1 ≤ M) (h : 64 * M ^ 3 < 2 ^ Z) {c d : ℕ} (hc : c ≤ 64) (hd3 : d ≤ 3) :
    bd M (c, d) < 2 ^ Z := by simp only [bd]; exact small_le hM h hc hd3

theorem rowsPC_small {W E1 M Z D : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))}
    (hM : 1 ≤ M) (h : 64 * M ^ 3 < 2 ^ Z) (hB : Bnds n p W E1 Uin M D) :
    ∀ i ≤ J n, ∀ e ∈ (rowsPC n p W E1 (oR3 n p W E1) i).val, WSmall Z e
  | 0, _ => by simp [rowsPC]
  | i + 1, hi => by
    have ih := rowsPC_small hM h hB i (by omega)
    have h1 := PE.small_of_cdA (Z := Z) FqT.decT 0 hM (hB.fq i (by omega))
      (by rw [FqT.decT_cdA]; exact small_le_of hM h (by norm_num) le_rfl)
    have h2 := PE.small_of_cdA (Z := Z) RowT.rowT 0 hM (hB.row i (by omega))
      (by rw [RowT.rowT_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
    have h3 := PE.small_of_cdA (Z := Z) selT 0 hM (hB.sel i (by omega))
      (by rw [selT_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
    simp only [rowsPC, lvBC, val_bind, val_pure, FqT.decC, RowT.rowC] at ih ⊢
    exact small_append ih (small_append (small_append h1 h2) h3)

theorem colsPC_small {W E1 M Z D : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))}
    (hM : 1 ≤ M) (h : 64 * M ^ 3 < 2 ^ Z) (hB : Bnds n p W E1 Uin M D) :
    ∀ c ≤ J n, ∀ e ∈ (colsPC n p W E1 (oR4 n p W E1) c).val, WSmall Z e
  | 0, _ => by simp [colsPC]
  | c + 1, hc => by
    have ih := colsPC_small hM h hB c (by omega)
    have h1 := PE.small_of_cdA (Z := Z) ColT.colT 0 hM (hB.col c (by omega))
      (by rw [ColT.colT_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
    have h2 := PE.small_of_cdA (Z := Z) selCT 0 hM (hB.selc c (by omega))
      (by rw [selCT_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
    simp only [colsPC, colBC, val_bind, val_pure, ColT.colC] at ih ⊢
    exact small_append ih (small_append h1 h2)

/-- **The words of the program are small** under the bounds on the parameters of the blocks. -/
theorem oprog4C_small {W E1 M Z D : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))}
    (hM : 1 ≤ M) (h : 64 * M ^ 3 < 2 ^ Z) (hB : Bnds n p W E1 Uin M D) :
    ∀ e ∈ (oprog4C n p W E1 Uin).val, WSmall Z e := by
  have h16 : 16 * M ^ 3 < 2 ^ Z := by omega
  have h1 := PE.small_of_cdA (Z := Z) DecT.decT 0 hM hB.dec
    (by rw [DecT.decT_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
  have h2 := blocksC_small n p W E1 Uin hM h16 hB.wid hB.lw hB.top (J n) (bStart n p) none hB.jm (by simp)
    hB.fpar hB.pos
  have h3 := PE.small_of_cdA (Z := Z) OutT.outT 0 hM hB.out
    (by rw [OutT.outT_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
  have h4 := PE.small_of_cdA (Z := Z) (TermT.termT TermT.msT) 0 hM hB.term
    (by rw [TermT.termT_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
  have h5 := PE.small_of_cdA (Z := Z) fin2T 0 hM hB.fin2
    (by rw [fin2T_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
  have h6 := rowsPC_small hM h hB (J n) le_rfl
  have h7 := PE.small_of_cdA (Z := Z) fin3T 0 hM hB.fin3
    (by rw [fin3T_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
  have h8 := colsPC_small hM h hB (J n) le_rfl
  have h9 := PE.small_of_cdA (Z := Z) fin3T 0 hM hB.fin4
    (by rw [fin3T_cdA]; exact small_le_of hM h (by norm_num) (by norm_num))
  simp only [oprog4C, oprog3C, oprog2C, oprogC, val_bind, val_pure, DecT.decC, OutT.outC, TermT.termC]
  exact small_append (small_append (small_append (small_append (small_append (small_append
    (small_append (small_append h1 h2) h3) h4) h5) h6) h7) h8) h9

/-- **The instructions of the word program satisfy the size condition of the compilation.** -/
theorem oprog4_insSmall {M Z Zc D : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (hM : 1 ≤ M) (h : 64 * M ^ 3 < 2 ^ Z) (hB : Bnds n p (wJ4 n p) (eJ4 n p) Uin M D) (hZ : Z ≤ Zc) :
    ∀ ins ∈ letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin), insSmall Z Zc ins := by
  have hs := oprog4C_small hM h hB
  rw [oprog4C_val] at hs
  exact fun ins hi => insSmall_mono hZ (letsProg_small _ _ hs ins hi)

end Prog

end AsmT

end Gen

end LinearQuerySynthesis
