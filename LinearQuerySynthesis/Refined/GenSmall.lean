/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenAll
import LinearQuerySynthesis.Gen.Small

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the constants and shifts of the programs are small

The constants and the shift amounts of the entries a template of `Refined.GenTmpl` emits are numbers the template
computes, so the bound `bd M (cdA)` on its numbers bounds them too (as `Gen.PE.small_of_cdA` for the templates of the
equal-register generator):

* `XSmall Z x`: an entry whose word expression is small (`Gen.WSmall`); divisions and square roots are small;
* `RT.RE.small_of_Lt`, `RT.XT.small_of_Lt`, `RT.XP.small_of_Lt`, **`RT.XP.small_of_cdA`**;
* **`xletsProg_small`**: the instructions of the extended word program of small entries are small (`xinsSmall Z Z`),
  the size condition of the gate compiler.
-/

namespace LinearQuerySynthesis

namespace Refined

open Gen SLC XC

/-- Every constant and shift amount of an entry below `2^Z`. -/
def XSmall (Z : ℕ) : XE → Prop
  | .e x => WSmall Z x
  | .div _ _ => True
  | .sqrt _ => True

theorem XSmall.shift {Z : ℕ} (b : ℕ) : ∀ {x : XE}, XSmall Z x → XSmall Z (x.shift b)
  | .e _, h => WSmall.shift b h
  | .div _ _, _ => trivial
  | .sqrt _, _ => trivial

theorem sumF_small {Z : ℕ} (f : ℕ → WExp) : ∀ k, (∀ r < k, WSmall Z (f r)) → WSmall Z (XC.sumF k f)
  | 0, _ => by show (0 : ℤ).natAbs < 2 ^ Z; simp
  | k + 1, h => ⟨sumF_small f k fun r hr => h r (by omega), h k (by omega)⟩

namespace RT

theorem RE.small_of_Lt {E : Env} {Z : ℕ} :
    ∀ (t : RE) (ctx : List ℕ), t.Lt E Z ctx → WSmall Z (t.eval E ctx)
  | .var _, _, _ => trivial
  | .cst _, _, h => ZE.lt_root h
  | .add x y, ctx, h => ⟨RE.small_of_Lt x ctx h.1, RE.small_of_Lt y ctx h.2⟩
  | .sub x y, ctx, h => ⟨RE.small_of_Lt x ctx h.1, RE.small_of_Lt y ctx h.2⟩
  | .mul x y, ctx, h => ⟨RE.small_of_Lt x ctx h.1, RE.small_of_Lt y ctx h.2⟩
  | .sar x _, ctx, h => ⟨RE.small_of_Lt x ctx h.1, NE.lt_root h.2⟩
  | .sumE _ t, ctx, h => sumE_small _ fun e he => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
      exact RE.small_of_Lt t _ (h.2 r (List.mem_range.1 hr))
  | .sumF _ t, ctx, h => sumF_small _ _ fun r hr => RE.small_of_Lt t _ (h.2 r hr)
  | .ite c x y a b, ctx, h => by
      show WSmall Z (c.sel (x.eval E ctx) (y.eval E ctx) (a.eval E ctx) (b.eval E ctx))
      unfold Cmp.sel
      split
      · exact RE.small_of_Lt a ctx h.2.2.1
      · exact RE.small_of_Lt b ctx h.2.2.2
  | .letN _ t, _, h => RE.small_of_Lt t _ h.2

theorem XT.small_of_Lt {E : Env} {Z : ℕ} :
    ∀ (t : XT) (ctx : List ℕ), t.Lt E Z ctx → XSmall Z (t.eval E ctx)
  | .e t, ctx, h => RE.small_of_Lt t ctx h
  | .div _ _, _, _ => trivial
  | .sqrt _, _, _ => trivial
  | .ite c x y a b, ctx, h => by
      show XSmall Z (c.sel (x.eval E ctx) (y.eval E ctx) (a.eval E ctx) (b.eval E ctx))
      unfold Cmp.sel
      split
      · exact XT.small_of_Lt a ctx h.2.2.1
      · exact XT.small_of_Lt b ctx h.2.2.2

theorem XP.small_of_Lt {E : Env} {Z : ℕ} :
    ∀ (q : XP) (ctx : List ℕ), q.Lt E Z ctx → ∀ e ∈ q.eval E ctx, XSmall Z e
  | .nil, _, _, e, he => by simp [XP.eval] at he
  | .one t, ctx, h, e, he => by
      simp only [XP.eval, List.mem_singleton] at he
      subst he
      exact XT.small_of_Lt t ctx h
  | .app p q, ctx, h, e, he => by
      simp only [XP.eval, List.mem_append] at he
      rcases he with he | he
      · exact XP.small_of_Lt p ctx h.1 e he
      · exact XP.small_of_Lt q ctx h.2 e he
  | .ofFn _ t, ctx, h, e, he => by
      simp only [XP.eval, List.mem_map, List.mem_range] at he
      obtain ⟨u, hu, rfl⟩ := he
      exact XT.small_of_Lt t _ (h.2 u hu)
  | .loop _ q, ctx, h, e, he => by
      simp only [XP.eval, List.mem_flatten, List.mem_map, List.mem_range] at he
      obtain ⟨l, ⟨u, hu, rfl⟩, hl⟩ := he
      exact XP.small_of_Lt q _ (h.2 u hu) e hl
  | .letN _ q, _, h, e, he => XP.small_of_Lt q _ h.2 e he

/-- **The entries of a template are small** when its parameters are at most `M` and `bd M (cdA) < 2^Z`. -/
theorem XP.small_of_cdA {E : Env} {M Z : ℕ} (q : XP) (b : ℕ) (hM : 1 ≤ M) (hE : EnvB E M)
    (h : bd M (q.cdA []) < 2 ^ Z) : ∀ e ∈ (q.evalC E b []).val, XSmall Z e := by
  rw [XP.evalC_val]
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact (XP.small_of_Lt q [] (XP.lt_of_cdA hM hE q [] [] (BndCD.nil M) h) e' he').shift b

end RT

/-! ### The extended word program -/

theorem xcomp_small {Z : ℕ} (env : ℕ → ℕ) :
    ∀ (x : XE) (m : ℕ), XSmall Z x → ∀ ins ∈ (x.comp env m).1, GenX.xinsSmall Z Z ins
  | .e x, m, hs, ins, h => by
      simp only [XE.comp, List.mem_map] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact comp_small env x m hs w hw
  | .div _ _, _, _, ins, h => by
      simp only [XE.comp, List.mem_singleton] at h
      subst h; trivial
  | .sqrt _, _, _, ins, h => by
      simp only [XE.comp, List.mem_singleton] at h
      subst h; trivial

theorem xletsComp_small {Z : ℕ} :
    ∀ (xs : List XE) (env : ℕ → ℕ) (t m : ℕ), (∀ x ∈ xs, XSmall Z x) →
      ∀ ins ∈ (xletsComp xs env t m).1, GenX.xinsSmall Z Z ins
  | [], _, _, _, _, ins, h => by simp [xletsComp] at h
  | x :: xs, env, t, m, hs, ins, h => by
      simp only [xletsComp, List.mem_append] at h
      rcases h with h | h
      · exact xcomp_small env x m (hs x (by simp)) ins h
      · exact xletsComp_small xs _ _ _ (fun y hy => hs y (by simp [hy])) ins h

/-- **The instructions of the extended word program of small entries are small.** -/
theorem xletsProg_small {Z : ℕ} (nIn : ℕ) (xs : List XE) (hs : ∀ x ∈ xs, XSmall Z x) :
    ∀ ins ∈ xletsProg nIn xs, GenX.xinsSmall Z Z ins :=
  xletsComp_small xs id nIn nIn hs

end Refined

end LinearQuerySynthesis
