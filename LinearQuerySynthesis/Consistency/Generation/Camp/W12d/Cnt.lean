import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.TwoW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel

set_option autoImplicit false

/-!
# Counting the wide constants of a template

`xpBg E Zs ctx q` counts the constant evaluations `.cst z` (along the actual evaluation) that are not below
`2^Zs`. This file bounds it by a **syntactic count**: with a Boolean flag `f` on integer templates,
`xpC f E ctx q` counts the flagged constant evaluations along the same evaluation.

* `restr2 sn st sz E`: the restriction of `E` to the masked parameters, number tables and integer tables
 (`sz`); `zeOK sn st sz z`: the constant `z` reads only masked numbers;
* **`xpBg_le_xpC`**: if the natural-number templates outside `.cst` read masked numbers (`xpOK sn st q`) and
 `q.Lt (restr2 sn st sz E) Zs ctx`, then `xpBg E Zs ctx q ≤ xpC (fun z => !zeOK sn st sz z) E ctx q`: an
 unflagged constant is below `2^Zs` in `E` because it is in the restriction;
* **`xpC_rel`**: the count of a relocated template, under a view `R.View E ctx₀ E'`, is the count of the
 template in `E'` with the flag `f ∘ ZE.rel R`;
* `xpC_zero`: no flagged constant (`xpNF`, decidable), count `0`; `sum_range_le`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined

/-! ### The restriction with integer tables -/

/-- The restriction keeping the masked parameters, number tables and integer tables. -/
def restr2 (sn st sz : ℕ → Bool) (E : Env) : Env :=
  { en := fun i => if sn i then E.en i else 0,
    tn := fun t i => if st t then E.tn t i else 0,
    tz := fun t i => if sz t then E.tz t i else 0,
    tnB := E.tnB }

/-- The constant reads only masked numbers and masked integer tables (no integer parameter). -/
def zeOK (sn st sz : ℕ → Bool) : ZE → Bool
  | .ofN a => neOK sn st a
  | .prm _ => false
  | .tab t a => sz t && neOK sn st a
  | .add a b => zeOK sn st sz a && zeOK sn st sz b
  | .sub a b => zeOK sn st sz a && zeOK sn st sz b
  | .mul a b => zeOK sn st sz a && zeOK sn st sz b
  | .ite _ x y a b => neOK sn st x && neOK sn st y && zeOK sn st sz a && zeOK sn st sz b

variable {sn st sz : ℕ → Bool} {E : Env}

theorem ne_eval_congr {E E' : Env} (hn : ∀ i, E.en i = E'.en i) (ht : ∀ t i, E.tn t i = E'.tn t i)
    (ctx : List ℕ) : ∀ a : NE, a.eval E ctx = a.eval E' ctx
  | .lit _ => rfl
  | .prm i => hn i
  | .lv _ => rfl
  | .tab t a => by simp only [NE.eval]; rw [ne_eval_congr hn ht ctx a, ht]
  | .add a b => by simp only [NE.eval]; rw [ne_eval_congr hn ht ctx a, ne_eval_congr hn ht ctx b]
  | .sub a b => by simp only [NE.eval]; rw [ne_eval_congr hn ht ctx a, ne_eval_congr hn ht ctx b]
  | .mul a b => by simp only [NE.eval]; rw [ne_eval_congr hn ht ctx a, ne_eval_congr hn ht ctx b]
  | .div a b => by simp only [NE.eval]; rw [ne_eval_congr hn ht ctx a, ne_eval_congr hn ht ctx b]
  | .mod a b => by simp only [NE.eval]; rw [ne_eval_congr hn ht ctx a, ne_eval_congr hn ht ctx b]
  | .min a b => by simp only [NE.eval]; rw [ne_eval_congr hn ht ctx a, ne_eval_congr hn ht ctx b]
  | .ite c x y a b => by
    simp only [NE.eval]
    rw [ne_eval_congr hn ht ctx x, ne_eval_congr hn ht ctx y, ne_eval_congr hn ht ctx a,
      ne_eval_congr hn ht ctx b]

theorem ne_lt_congr {E E' : Env} (hn : ∀ i, E.en i = E'.en i) (ht : ∀ t i, E.tn t i = E'.tn t i)
    (ctx : List ℕ) (Z : ℕ) : ∀ a : NE, a.Lt E ctx Z → a.Lt E' ctx Z
  | .lit _, h => h
  | .prm i, h => by simp only [NE.Lt] at h ⊢; rw [← hn]; exact h
  | .lv _, h => h
  | .tab t a, h => by
    simp only [NE.Lt] at h ⊢
    rw [← ne_eval_congr hn ht ctx a, ← ht]
    exact ⟨ne_lt_congr hn ht ctx Z a h.1, h.2⟩
  | .add a b, h => by
    simp only [NE.Lt] at h ⊢
    rw [← ne_eval_congr hn ht ctx a, ← ne_eval_congr hn ht ctx b]
    exact ⟨ne_lt_congr hn ht ctx Z a h.1, ne_lt_congr hn ht ctx Z b h.2.1, h.2.2⟩
  | .sub a b, h => by
    simp only [NE.Lt] at h ⊢
    rw [← ne_eval_congr hn ht ctx a, ← ne_eval_congr hn ht ctx b]
    exact ⟨ne_lt_congr hn ht ctx Z a h.1, ne_lt_congr hn ht ctx Z b h.2.1, h.2.2⟩
  | .mul a b, h => by
    simp only [NE.Lt] at h ⊢
    rw [← ne_eval_congr hn ht ctx a, ← ne_eval_congr hn ht ctx b]
    exact ⟨ne_lt_congr hn ht ctx Z a h.1, ne_lt_congr hn ht ctx Z b h.2.1, h.2.2⟩
  | .div a b, h => by
    simp only [NE.Lt] at h ⊢
    rw [← ne_eval_congr hn ht ctx a, ← ne_eval_congr hn ht ctx b]
    exact ⟨ne_lt_congr hn ht ctx Z a h.1, ne_lt_congr hn ht ctx Z b h.2.1, h.2.2⟩
  | .mod a b, h => by
    simp only [NE.Lt] at h ⊢
    rw [← ne_eval_congr hn ht ctx a, ← ne_eval_congr hn ht ctx b]
    exact ⟨ne_lt_congr hn ht ctx Z a h.1, ne_lt_congr hn ht ctx Z b h.2.1, h.2.2⟩
  | .min a b, h => by
    simp only [NE.Lt] at h ⊢
    rw [← ne_eval_congr hn ht ctx a, ← ne_eval_congr hn ht ctx b]
    exact ⟨ne_lt_congr hn ht ctx Z a h.1, ne_lt_congr hn ht ctx Z b h.2.1, h.2.2⟩
  | .ite _ x y a b, h => by
    simp only [NE.Lt] at h ⊢
    exact ⟨ne_lt_congr hn ht ctx Z x h.1, ne_lt_congr hn ht ctx Z y h.2.1, ne_lt_congr hn ht ctx Z a h.2.2.1,
      ne_lt_congr hn ht ctx Z b h.2.2.2⟩

theorem ne_eval_restr2 (ctx : List ℕ) (a : NE) (h : neOK sn st a = true) :
    a.eval (restr2 sn st sz E) ctx = a.eval E ctx :=
  (ne_eval_congr (E := restr2 sn st sz E) (E' := restr sn st E) (fun _ => rfl) (fun _ _ => rfl) ctx a).trans (ne_eval_restr ctx a h)

theorem ne_lt_restr2 (ctx : List ℕ) (Z : ℕ) (a : NE) (h : neOK sn st a = true)
    (hl : a.Lt (restr2 sn st sz E) ctx Z) : a.Lt E ctx Z :=
  ne_lt_restr ctx Z a h (ne_lt_congr (E := restr2 sn st sz E) (E' := restr sn st E) (fun _ => rfl) (fun _ _ => rfl) ctx Z a hl)

theorem ze_eval_restr2 (ctx : List ℕ) : ∀ z : ZE, zeOK sn st sz z = true →
    z.eval (restr2 sn st sz E) ctx = z.eval E ctx
  | .ofN a, h => by simp only [zeOK] at h; simp only [ZE.eval]; rw [ne_eval_restr2 ctx a h]
  | .prm _, h => by simp [zeOK] at h
  | .tab t a, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    show (if sz t then E.tz t (a.eval (restr2 sn st sz E) ctx) else 0) = E.tz t (a.eval E ctx)
    rw [ite_eq_left h.1, ne_eval_restr2 ctx a h.2]
  | .add a b, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.eval]; rw [ze_eval_restr2 ctx a h.1, ze_eval_restr2 ctx b h.2]
  | .sub a b, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.eval]; rw [ze_eval_restr2 ctx a h.1, ze_eval_restr2 ctx b h.2]
  | .mul a b, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.eval]; rw [ze_eval_restr2 ctx a h.1, ze_eval_restr2 ctx b h.2]
  | .ite c x y a b, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.eval]
    rw [ne_eval_restr2 ctx x h.1.1.1, ne_eval_restr2 ctx y h.1.1.2, ze_eval_restr2 ctx a h.1.2,
      ze_eval_restr2 ctx b h.2]

theorem ze_lt_restr2 (ctx : List ℕ) (Z : ℕ) : ∀ z : ZE, zeOK sn st sz z = true →
    z.Lt (restr2 sn st sz E) ctx Z → z.Lt E ctx Z
  | .ofN a, h, hl => by simp only [zeOK] at h; simp only [ZE.Lt] at hl ⊢; exact ne_lt_restr2 ctx Z a h hl
  | .prm _, h, _ => by simp [zeOK] at h
  | .tab t a, h, hl => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.Lt] at hl ⊢
    refine ⟨ne_lt_restr2 ctx Z a h.2 hl.1, ?_⟩
    have h2 : (if sz t then E.tz t (a.eval (restr2 sn st sz E) ctx) else 0).natAbs < 2 ^ Z := hl.2
    rwa [ite_eq_left h.1, ne_eval_restr2 ctx a h.2] at h2
  | .add a b, h, hl => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.Lt] at hl ⊢
    rw [ze_eval_restr2 ctx a h.1, ze_eval_restr2 ctx b h.2] at hl
    exact ⟨ze_lt_restr2 ctx Z a h.1 hl.1, ze_lt_restr2 ctx Z b h.2 hl.2.1, hl.2.2⟩
  | .sub a b, h, hl => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.Lt] at hl ⊢
    rw [ze_eval_restr2 ctx a h.1, ze_eval_restr2 ctx b h.2] at hl
    exact ⟨ze_lt_restr2 ctx Z a h.1 hl.1, ze_lt_restr2 ctx Z b h.2 hl.2.1, hl.2.2⟩
  | .mul a b, h, hl => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.Lt] at hl ⊢
    rw [ze_eval_restr2 ctx a h.1, ze_eval_restr2 ctx b h.2] at hl
    exact ⟨ze_lt_restr2 ctx Z a h.1 hl.1, ze_lt_restr2 ctx Z b h.2 hl.2.1, hl.2.2⟩
  | .ite _ x y a b, h, hl => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.Lt] at hl ⊢
    exact ⟨ne_lt_restr2 ctx Z x h.1.1.1 hl.1, ne_lt_restr2 ctx Z y h.1.1.2 hl.2.1,
      ze_lt_restr2 ctx Z a h.1.2 hl.2.2.1, ze_lt_restr2 ctx Z b h.2 hl.2.2.2⟩

/-! ### The syntactic count along the evaluation -/

/-- The flagged constant evaluations of an expression template. -/
def reC (f : ZE → Bool) (E : Env) : List ℕ → RT.RE → ℕ
  | _, .var _ => 0
  | _, .cst z => if f z then 1 else 0
  | ctx, .add x y => reC f E ctx x + reC f E ctx y
  | ctx, .sub x y => reC f E ctx x + reC f E ctx y
  | ctx, .mul x y => reC f E ctx x + reC f E ctx y
  | ctx, .sar x _ => reC f E ctx x
  | ctx, .sumE m t => ((List.range (m.eval E ctx)).map fun r => reC f E (ctx ++ [r]) t).sum
  | ctx, .sumF m t => ((List.range (m.eval E ctx)).map fun r => reC f E (ctx ++ [r]) t).sum
  | ctx, .ite c x y a b => if c.test (x.eval E ctx) (y.eval E ctx) then reC f E ctx a else reC f E ctx b
  | ctx, .letN a t => reC f E (ctx ++ [a.eval E ctx]) t

/-- The flagged constant evaluations of an entry template. -/
def xtC (f : ZE → Bool) (E : Env) : List ℕ → RT.XT → ℕ
  | ctx, .e t => reC f E ctx t
  | _, .div _ _ => 0
  | _, .sqrt _ => 0
  | ctx, .ite c x y a b => if c.test (x.eval E ctx) (y.eval E ctx) then xtC f E ctx a else xtC f E ctx b

/-- **The flagged constant evaluations of a program template.** -/
def xpC (f : ZE → Bool) (E : Env) : List ℕ → RT.XP → ℕ
  | _, .nil => 0
  | ctx, .one t => xtC f E ctx t
  | ctx, .app p q => xpC f E ctx p + xpC f E ctx q
  | ctx, .ofFn m t => ((List.range (m.eval E ctx)).map fun u => xtC f E (ctx ++ [u]) t).sum
  | ctx, .loop m q => ((List.range (m.eval E ctx)).map fun u => xpC f E (ctx ++ [u]) q).sum
  | ctx, .letN a q => xpC f E (ctx ++ [a.eval E ctx]) q

theorem sum_map_le {g h : ℕ → ℕ} : ∀ (l : List ℕ), (∀ r ∈ l, g r ≤ h r) → (l.map g).sum ≤ (l.map h).sum
  | [], _ => le_rfl
  | r :: l, hl => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hl r (by simp)) (sum_map_le l fun x hx => hl x (by simp [hx]))

/-- `Σ_{u < k} g u ≤ k B` when every term is at most `B`. -/
theorem sum_range_le (k B : ℕ) (g : ℕ → ℕ) (h : ∀ u < k, g u ≤ B) : ((List.range k).map g).sum ≤ k * B := by
  have := sum_map_le (g := g) (h := fun _ => B) (List.range k) (fun r hr => h r (List.mem_range.1 hr))
  simpa [List.map_const', List.sum_replicate] using this

/-! ### The count dominates the wide constants -/

section Dom

variable (Zs : ℕ)

theorem re_bg_le : ∀ (t : RT.RE) (ctx : List ℕ), reOK sn st t = true →
    t.Lt (restr2 sn st sz E) Zs ctx → reBg E Zs ctx t ≤ reC (fun z => !zeOK sn st sz z) E ctx t
  | .var _, _, _, _ => by simp only [reBg, reC]; exact le_rfl
  | .cst z, ctx, _, hl => by
    simp only [RT.RE.Lt] at hl
    simp only [reBg, reC]
    by_cases hz : zeOK sn st sz z = true
    · rw [ite_eq_left (ze_lt_restr2 ctx Zs z hz hl)]; exact Nat.zero_le _
    · split_ifs <;> simp_all
  | .add x y, ctx, hok, hl => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at hl
    simp only [reBg, reC]
    exact Nat.add_le_add (re_bg_le x ctx hok.1 hl.1) (re_bg_le y ctx hok.2 hl.2)
  | .sub x y, ctx, hok, hl => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at hl
    simp only [reBg, reC]
    exact Nat.add_le_add (re_bg_le x ctx hok.1 hl.1) (re_bg_le y ctx hok.2 hl.2)
  | .mul x y, ctx, hok, hl => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at hl
    simp only [reBg, reC]
    exact Nat.add_le_add (re_bg_le x ctx hok.1 hl.1) (re_bg_le y ctx hok.2 hl.2)
  | .sar x _, ctx, hok, hl => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at hl
    simp only [reBg, reC]
    exact re_bg_le x ctx hok.1 hl.1
  | .sumE m t, ctx, hok, hl => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at hl
    simp only [reBg, reC]
    refine sum_map_le _ fun r hr => re_bg_le t _ hok.2 (hl.2 r ?_)
    rw [ne_eval_restr2 ctx m hok.1]; exact List.mem_range.1 hr
  | .sumF m t, ctx, hok, hl => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at hl
    simp only [reBg, reC]
    refine sum_map_le _ fun r hr => re_bg_le t _ hok.2 (hl.2 r ?_)
    rw [ne_eval_restr2 ctx m hok.1]; exact List.mem_range.1 hr
  | .ite c x y a b, ctx, hok, hl => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at hl
    simp only [reBg, reC]
    split_ifs
    · exact re_bg_le a ctx hok.1.2 hl.2.2.1
    · exact re_bg_le b ctx hok.2 hl.2.2.2
  | .letN a t, ctx, hok, hl => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at hl
    simp only [reBg, reC]
    rw [ne_eval_restr2 ctx a hok.1] at hl
    exact re_bg_le t _ hok.2 hl.2

theorem xt_bg_le : ∀ (t : RT.XT) (ctx : List ℕ), xtOK sn st t = true →
    t.Lt (restr2 sn st sz E) Zs ctx → xtBg E Zs ctx t ≤ xtC (fun z => !zeOK sn st sz z) E ctx t
  | .e t, ctx, hok, hl => by
    simp only [xtOK] at hok
    simp only [RT.XT.Lt] at hl
    simp only [xtBg, xtC]
    exact re_bg_le Zs t ctx hok hl
  | .div _ _, _, _, _ => by simp only [xtBg, xtC]; exact le_rfl
  | .sqrt _, _, _, _ => by simp only [xtBg, xtC]; exact le_rfl
  | .ite c x y a b, ctx, hok, hl => by
    simp only [xtOK, Bool.and_eq_true] at hok
    simp only [RT.XT.Lt] at hl
    simp only [xtBg, xtC]
    split_ifs
    · exact xt_bg_le a ctx hok.1.2 hl.2.2.1
    · exact xt_bg_le b ctx hok.2 hl.2.2.2

/-- **The wide constants are at most the flagged ones** (the flag: the constant reads an unmasked number). -/
theorem xpBg_le_xpC : ∀ (q : RT.XP) (ctx : List ℕ), xpOK sn st q = true →
    q.Lt (restr2 sn st sz E) Zs ctx → xpBg E Zs ctx q ≤ xpC (fun z => !zeOK sn st sz z) E ctx q
  | .nil, _, _, _ => by simp only [xpBg, xpC]; exact le_rfl
  | .one t, ctx, hok, hl => by
    simp only [xpOK] at hok
    simp only [RT.XP.Lt] at hl
    simp only [xpBg, xpC]
    exact xt_bg_le Zs t ctx hok hl
  | .app p q, ctx, hok, hl => by
    simp only [xpOK, Bool.and_eq_true] at hok
    simp only [RT.XP.Lt] at hl
    simp only [xpBg, xpC]
    exact Nat.add_le_add (xpBg_le_xpC p ctx hok.1 hl.1) (xpBg_le_xpC q ctx hok.2 hl.2)
  | .ofFn m t, ctx, hok, hl => by
    simp only [xpOK, Bool.and_eq_true] at hok
    simp only [RT.XP.Lt] at hl
    simp only [xpBg, xpC]
    refine sum_map_le _ fun u hu => xt_bg_le Zs t _ hok.2 (hl.2 u ?_)
    rw [ne_eval_restr2 ctx m hok.1]; exact List.mem_range.1 hu
  | .loop m q, ctx, hok, hl => by
    simp only [xpOK, Bool.and_eq_true] at hok
    simp only [RT.XP.Lt] at hl
    simp only [xpBg, xpC]
    refine sum_map_le _ fun u hu => xpBg_le_xpC q _ hok.2 (hl.2 u ?_)
    rw [ne_eval_restr2 ctx m hok.1]; exact List.mem_range.1 hu
  | .letN a q, ctx, hok, hl => by
    simp only [xpOK, Bool.and_eq_true] at hok
    simp only [RT.XP.Lt] at hl
    simp only [xpBg, xpC]
    rw [ne_eval_restr2 ctx a hok.1] at hl
    exact xpBg_le_xpC q _ hok.2 hl.2

end Dom

/-! ### Relocated templates -/

section Rel

open RelT

variable {R : Rel} {E' : Env} {ctx₀ : List ℕ} (hV : R.View E ctx₀ E') (f : ZE → Bool)
include hV

theorem reC_rel : ∀ (t : RT.RE) (c : List ℕ), reC f E (ctx₀ ++ c) (RelT.RE.rel R t) = reC (f ∘ ZE.rel R) E' c t
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add x y, c => by simp only [RelT.RE.rel, reC]; rw [reC_rel x c, reC_rel y c]
  | .sub x y, c => by simp only [RelT.RE.rel, reC]; rw [reC_rel x c, reC_rel y c]
  | .mul x y, c => by simp only [RelT.RE.rel, reC]; rw [reC_rel x c, reC_rel y c]
  | .sar x _, c => by simp only [RelT.RE.rel, reC]; rw [reC_rel x c]
  | .sumE m t, c => by
    simp only [RelT.RE.rel, reC]
    rw [NE.rel_eval hV m c]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    rw [List.append_assoc, reC_rel t (c ++ [r])]
  | .sumF m t, c => by
    simp only [RelT.RE.rel, reC]
    rw [NE.rel_eval hV m c]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    rw [List.append_assoc, reC_rel t (c ++ [r])]
  | .ite _ x y a b, c => by
    simp only [RelT.RE.rel, reC]
    rw [NE.rel_eval hV x c, NE.rel_eval hV y c, reC_rel a c, reC_rel b c]
  | .letN a t, c => by
    simp only [RelT.RE.rel, reC]
    rw [NE.rel_eval hV a c, List.append_assoc, reC_rel t (c ++ [a.eval E' c])]

theorem xtC_rel : ∀ (t : RT.XT) (c : List ℕ), xtC f E (ctx₀ ++ c) (RelT.XT.rel R t) = xtC (f ∘ ZE.rel R) E' c t
  | .e t, c => by simp only [RelT.XT.rel, xtC]; exact reC_rel hV f t c
  | .div _ _, _ => rfl
  | .sqrt _, _ => rfl
  | .ite _ x y a b, c => by
    simp only [RelT.XT.rel, xtC]
    rw [NE.rel_eval hV x c, NE.rel_eval hV y c, xtC_rel a c, xtC_rel b c]

/-- **The count of a relocated template** is the count in the view with the relocated flag. -/
theorem xpC_rel : ∀ (q : RT.XP) (c : List ℕ), xpC f E (ctx₀ ++ c) (RelT.XP.rel R q) = xpC (f ∘ ZE.rel R) E' c q
  | .nil, _ => rfl
  | .one t, c => by simp only [RelT.XP.rel, xpC]; exact xtC_rel hV f t c
  | .app p q, c => by simp only [RelT.XP.rel, xpC]; rw [xpC_rel p c, xpC_rel q c]
  | .ofFn m t, c => by
    simp only [RelT.XP.rel, xpC]
    rw [NE.rel_eval hV m c]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    rw [List.append_assoc, xtC_rel hV f t (c ++ [u])]
  | .loop m q, c => by
    simp only [RelT.XP.rel, xpC]
    rw [NE.rel_eval hV m c]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    rw [List.append_assoc, xpC_rel q (c ++ [u])]
  | .letN a q, c => by
    simp only [RelT.XP.rel, xpC]
    rw [NE.rel_eval hV a c, List.append_assoc, xpC_rel q (c ++ [a.eval E' c])]

theorem xpC_rel_nil (q : RT.XP) : xpC f E ctx₀ (RelT.XP.rel R q) = xpC (f ∘ ZE.rel R) E' [] q := by
  have := xpC_rel hV f q []
  rwa [List.append_nil] at this

end Rel

/-! ### No flagged constant -/

/-- No constant of the expression template is flagged. -/
def reNF (f : ZE → Bool) : RT.RE → Bool
  | .var _ => true
  | .cst z => !f z
  | .add x y => reNF f x && reNF f y
  | .sub x y => reNF f x && reNF f y
  | .mul x y => reNF f x && reNF f y
  | .sar x _ => reNF f x
  | .sumE _ t => reNF f t
  | .sumF _ t => reNF f t
  | .ite _ _ _ a b => reNF f a && reNF f b
  | .letN _ t => reNF f t

def xtNF (f : ZE → Bool) : RT.XT → Bool
  | .e t => reNF f t
  | .div _ _ => true
  | .sqrt _ => true
  | .ite _ _ _ a b => xtNF f a && xtNF f b

/-- No constant of the program template is flagged. -/
def xpNF (f : ZE → Bool) : RT.XP → Bool
  | .nil => true
  | .one t => xtNF f t
  | .app p q => xpNF f p && xpNF f q
  | .ofFn _ t => xtNF f t
  | .loop _ q => xpNF f q
  | .letN _ q => xpNF f q

theorem reC_zero (f : ZE → Bool) : ∀ (t : RT.RE) (ctx : List ℕ), reNF f t = true → reC f E ctx t = 0
  | .var _, _, _ => rfl
  | .cst z, _, h => by simp only [reNF, Bool.not_eq_true'] at h; simp [reC, h]
  | .add x y, ctx, h => by
    simp only [reNF, Bool.and_eq_true] at h; simp only [reC, reC_zero f x ctx h.1, reC_zero f y ctx h.2]
  | .sub x y, ctx, h => by
    simp only [reNF, Bool.and_eq_true] at h; simp only [reC, reC_zero f x ctx h.1, reC_zero f y ctx h.2]
  | .mul x y, ctx, h => by
    simp only [reNF, Bool.and_eq_true] at h; simp only [reC, reC_zero f x ctx h.1, reC_zero f y ctx h.2]
  | .sar x _, ctx, h => by simp only [reNF] at h; simp only [reC, reC_zero f x ctx h]
  | .sumE m t, ctx, h => by
    simp only [reNF] at h
    simp only [reC]
    rw [List.map_congr_left (g := fun _ => 0) fun r _ => reC_zero f t _ h]
    simp
  | .sumF m t, ctx, h => by
    simp only [reNF] at h
    simp only [reC]
    rw [List.map_congr_left (g := fun _ => 0) fun r _ => reC_zero f t _ h]
    simp
  | .ite _ _ _ a b, ctx, h => by
    simp only [reNF, Bool.and_eq_true] at h
    simp only [reC, reC_zero f a ctx h.1, reC_zero f b ctx h.2, ite_self]
  | .letN a t, ctx, h => by simp only [reNF] at h; simp only [reC, reC_zero f t _ h]

theorem xtC_zero (f : ZE → Bool) : ∀ (t : RT.XT) (ctx : List ℕ), xtNF f t = true → xtC f E ctx t = 0
  | .e t, ctx, h => by simp only [xtNF] at h; simp only [xtC]; exact reC_zero f t ctx h
  | .div _ _, _, _ => rfl
  | .sqrt _, _, _ => rfl
  | .ite _ _ _ a b, ctx, h => by
    simp only [xtNF, Bool.and_eq_true] at h
    simp only [xtC, xtC_zero f a ctx h.1, xtC_zero f b ctx h.2, ite_self]

/-- **No flagged constant, count `0`.** -/
theorem xpC_zero (f : ZE → Bool) : ∀ (q : RT.XP) (ctx : List ℕ), xpNF f q = true → xpC f E ctx q = 0
  | .nil, _, _ => rfl
  | .one t, ctx, h => by simp only [xpNF] at h; simp only [xpC]; exact xtC_zero f t ctx h
  | .app p q, ctx, h => by
    simp only [xpNF, Bool.and_eq_true] at h; simp only [xpC, xpC_zero f p ctx h.1, xpC_zero f q ctx h.2]
  | .ofFn m t, ctx, h => by
    simp only [xpNF] at h
    simp only [xpC]
    rw [List.map_congr_left (g := fun _ => 0) fun u _ => xtC_zero f t _ h]
    simp
  | .loop m q, ctx, h => by
    simp only [xpNF] at h
    simp only [xpC]
    rw [List.map_congr_left (g := fun _ => 0) fun u _ => xpC_zero f q _ h]
    simp
  | .letN a q, ctx, h => by simp only [xpNF] at h; simp only [xpC, xpC_zero f q _ h]

end W12d

end D12

end IBC

end LinearQuerySynthesis

