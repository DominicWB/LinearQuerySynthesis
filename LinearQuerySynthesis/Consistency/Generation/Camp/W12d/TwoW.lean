import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements

set_option autoImplicit false

/-!
# The two-width template bound from a one-width bound and a restriction

The natural-number templates outside `.cst` read only some parameters `en i` and some number tables `tn t`.
If those are recorded in two Boolean masks `sn`, `st` (`XP.outOK sn st q`, decidable), then the values outside
`.cst` are the same in the **restriction** `restr sn st E` (the other parameters and tables zero, no integer
parameters or tables), and:

* **`xpLtV_of_restr`**: `XP.outOK sn st q → q.Lt E Zb ctx → q.Lt (restr sn st E) Zs ctx → xpLtV E Zs Zb ctx q`.

The two hypotheses are one-width bounds, which the package gives from crude bounds (`RT.XP.Lt` from `cdA`):
the first with all of `E` at the wide width, the second with only the masked numbers at the small width.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined

/-! ### The masks -/

/-- The parameters and number tables read by a number template are in the masks. -/
def neOK (sn st : ℕ → Bool) : NE → Bool
  | .lit _ => true
  | .prm i => sn i
  | .lv _ => true
  | .tab t a => st t && neOK sn st a
  | .add a b => neOK sn st a && neOK sn st b
  | .sub a b => neOK sn st a && neOK sn st b
  | .mul a b => neOK sn st a && neOK sn st b
  | .div a b => neOK sn st a && neOK sn st b
  | .mod a b => neOK sn st a && neOK sn st b
  | .min a b => neOK sn st a && neOK sn st b
  | .ite _ x y a b => neOK sn st x && neOK sn st y && neOK sn st a && neOK sn st b

/-- Every number template of an expression template outside `.cst` reads only masked numbers. -/
def reOK (sn st : ℕ → Bool) : RT.RE → Bool
  | .var a => neOK sn st a
  | .cst _ => true
  | .add x y => reOK sn st x && reOK sn st y
  | .sub x y => reOK sn st x && reOK sn st y
  | .mul x y => reOK sn st x && reOK sn st y
  | .sar x c => reOK sn st x && neOK sn st c
  | .sumE m t => neOK sn st m && reOK sn st t
  | .sumF m t => neOK sn st m && reOK sn st t
  | .ite _ x y a b => neOK sn st x && neOK sn st y && reOK sn st a && reOK sn st b
  | .letN a t => neOK sn st a && reOK sn st t

/-- The same for an entry template. -/
def xtOK (sn st : ℕ → Bool) : RT.XT → Bool
  | .e t => reOK sn st t
  | .div a c => neOK sn st a && neOK sn st c
  | .sqrt a => neOK sn st a
  | .ite _ x y a b => neOK sn st x && neOK sn st y && xtOK sn st a && xtOK sn st b

/-- **The same for a program template.** -/
def xpOK (sn st : ℕ → Bool) : RT.XP → Bool
  | .nil => true
  | .one t => xtOK sn st t
  | .app p q => xpOK sn st p && xpOK sn st q
  | .ofFn m t => neOK sn st m && xtOK sn st t
  | .loop m q => neOK sn st m && xpOK sn st q
  | .letN a q => neOK sn st a && xpOK sn st q

/-- **The restriction** of an environment to the masked numbers: the other numbers, the integer parameters and
the integer tables are zero; the bounds `tnB` are kept. -/
def restr (sn st : ℕ → Bool) (E : Env) : Env :=
  { en := fun i => if sn i then E.en i else 0,
    tn := fun t i => if st t then E.tn t i else 0,
    tnB := E.tnB }

variable {sn st : ℕ → Bool} {E : Env}

theorem ne_eval_restr (ctx : List ℕ) : ∀ a : NE, neOK sn st a = true →
    a.eval (restr sn st E) ctx = a.eval E ctx
  | .lit _, _ => rfl
  | .prm i, h => by
    simp only [neOK] at h
    simp only [NE.eval, restr, h, ite_true]
  | .lv _, _ => rfl
  | .tab t a, h => by
    simp only [neOK, Bool.and_eq_true] at h
    show (if st t then E.tn t (a.eval (restr sn st E) ctx) else 0) = E.tn t (a.eval E ctx)
    rw [ite_eq_left h.1, ne_eval_restr ctx a h.2]
  | .add a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restr ctx a h.1, ne_eval_restr ctx b h.2]
  | .sub a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restr ctx a h.1, ne_eval_restr ctx b h.2]
  | .mul a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restr ctx a h.1, ne_eval_restr ctx b h.2]
  | .div a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restr ctx a h.1, ne_eval_restr ctx b h.2]
  | .mod a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restr ctx a h.1, ne_eval_restr ctx b h.2]
  | .min a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restr ctx a h.1, ne_eval_restr ctx b h.2]
  | .ite c x y a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]
    rw [ne_eval_restr ctx x h.1.1.1, ne_eval_restr ctx y h.1.1.2, ne_eval_restr ctx a h.1.2,
      ne_eval_restr ctx b h.2]

theorem ne_lt_restr (ctx : List ℕ) (Z : ℕ) : ∀ a : NE, neOK sn st a = true →
    a.Lt (restr sn st E) ctx Z → a.Lt E ctx Z
  | .lit _, _, h => h
  | .prm i, hok, h => by
    simp only [neOK] at hok
    simp only [NE.Lt, restr, hok, ite_true] at h ⊢; exact h
  | .lv _, _, h => h
  | .tab t a, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    refine ⟨ne_lt_restr ctx Z a hok.2 h.1, ?_⟩
    have h2 : (if st t then E.tn t (a.eval (restr sn st E) ctx) else 0) < 2 ^ Z := h.2
    rwa [ite_eq_left hok.1, ne_eval_restr ctx a hok.2] at h2
  | .add a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restr ctx a hok.1, ne_eval_restr ctx b hok.2] at h
    exact ⟨ne_lt_restr ctx Z a hok.1 h.1, ne_lt_restr ctx Z b hok.2 h.2.1, h.2.2⟩
  | .sub a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restr ctx a hok.1, ne_eval_restr ctx b hok.2] at h
    exact ⟨ne_lt_restr ctx Z a hok.1 h.1, ne_lt_restr ctx Z b hok.2 h.2.1, h.2.2⟩
  | .mul a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restr ctx a hok.1, ne_eval_restr ctx b hok.2] at h
    exact ⟨ne_lt_restr ctx Z a hok.1 h.1, ne_lt_restr ctx Z b hok.2 h.2.1, h.2.2⟩
  | .div a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restr ctx a hok.1, ne_eval_restr ctx b hok.2] at h
    exact ⟨ne_lt_restr ctx Z a hok.1 h.1, ne_lt_restr ctx Z b hok.2 h.2.1, h.2.2⟩
  | .mod a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restr ctx a hok.1, ne_eval_restr ctx b hok.2] at h
    exact ⟨ne_lt_restr ctx Z a hok.1 h.1, ne_lt_restr ctx Z b hok.2 h.2.1, h.2.2⟩
  | .min a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restr ctx a hok.1, ne_eval_restr ctx b hok.2] at h
    exact ⟨ne_lt_restr ctx Z a hok.1 h.1, ne_lt_restr ctx Z b hok.2 h.2.1, h.2.2⟩
  | .ite _ x y a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    exact ⟨ne_lt_restr ctx Z x hok.1.1.1 h.1, ne_lt_restr ctx Z y hok.1.1.2 h.2.1,
      ne_lt_restr ctx Z a hok.1.2 h.2.2.1, ne_lt_restr ctx Z b hok.2 h.2.2.2⟩

theorem re_ltV (Zs Zb : ℕ) : ∀ (t : RT.RE) (ctx : List ℕ), reOK sn st t = true →
    t.Lt E Zb ctx → t.Lt (restr sn st E) Zs ctx → reLtV E Zs Zb ctx t
  | .var a, ctx, hok, _, h2 => by
    simp only [reOK] at hok
    simp only [RT.RE.Lt] at h2
    simp only [reLtV]
    exact ne_lt_restr ctx Zs a hok h2
  | .cst z, ctx, _, h1, _ => by
    simp only [RT.RE.Lt] at h1
    simp only [reLtV]; exact h1
  | .add x y, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at h1 h2
    simp only [reLtV]
    exact ⟨re_ltV Zs Zb x ctx hok.1 h1.1 h2.1, re_ltV Zs Zb y ctx hok.2 h1.2 h2.2⟩
  | .sub x y, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at h1 h2
    simp only [reLtV]
    exact ⟨re_ltV Zs Zb x ctx hok.1 h1.1 h2.1, re_ltV Zs Zb y ctx hok.2 h1.2 h2.2⟩
  | .mul x y, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at h1 h2
    simp only [reLtV]
    exact ⟨re_ltV Zs Zb x ctx hok.1 h1.1 h2.1, re_ltV Zs Zb y ctx hok.2 h1.2 h2.2⟩
  | .sar x c, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at h1 h2
    simp only [reLtV]
    exact ⟨re_ltV Zs Zb x ctx hok.1 h1.1 h2.1, ne_lt_restr ctx Zs c hok.2 h2.2⟩
  | .sumE m t, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at h1 h2
    simp only [reLtV]
    refine ⟨ne_lt_restr ctx Zs m hok.1 h2.1, fun r hr => ?_⟩
    have hr' : r < m.eval (restr sn st E) ctx := by rw [ne_eval_restr ctx m hok.1]; exact hr
    exact re_ltV Zs Zb t (ctx ++ [r]) hok.2 (h1.2 r hr) (h2.2 r hr')
  | .sumF m t, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at h1 h2
    simp only [reLtV]
    refine ⟨ne_lt_restr ctx Zs m hok.1 h2.1, fun r hr => ?_⟩
    have hr' : r < m.eval (restr sn st E) ctx := by rw [ne_eval_restr ctx m hok.1]; exact hr
    exact re_ltV Zs Zb t (ctx ++ [r]) hok.2 (h1.2 r hr) (h2.2 r hr')
  | .ite _ x y a b, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at h1 h2
    simp only [reLtV]
    exact ⟨ne_lt_restr ctx Zs x hok.1.1.1 h2.1, ne_lt_restr ctx Zs y hok.1.1.2 h2.2.1,
      re_ltV Zs Zb a ctx hok.1.2 h1.2.2.1 h2.2.2.1, re_ltV Zs Zb b ctx hok.2 h1.2.2.2 h2.2.2.2⟩
  | .letN a t, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [RT.RE.Lt] at h1 h2
    simp only [reLtV]
    rw [ne_eval_restr ctx a hok.1] at h2
    exact ⟨ne_lt_restr ctx Zs a hok.1 h2.1, re_ltV Zs Zb t _ hok.2 h1.2 h2.2⟩

theorem xt_ltV (Zs Zb : ℕ) : ∀ (t : RT.XT) (ctx : List ℕ), xtOK sn st t = true →
    t.Lt E Zb ctx → t.Lt (restr sn st E) Zs ctx → xtLtV E Zs Zb ctx t
  | .e t, ctx, hok, h1, h2 => by
    simp only [xtOK] at hok
    simp only [RT.XT.Lt] at h1 h2
    simp only [xtLtV]
    exact re_ltV Zs Zb t ctx hok h1 h2
  | .div a c, ctx, hok, _, h2 => by
    simp only [xtOK, Bool.and_eq_true] at hok
    simp only [RT.XT.Lt] at h2
    simp only [xtLtV]
    exact ⟨ne_lt_restr ctx Zs a hok.1 h2.1, ne_lt_restr ctx Zs c hok.2 h2.2⟩
  | .sqrt a, ctx, hok, _, h2 => by
    simp only [xtOK] at hok
    simp only [RT.XT.Lt] at h2
    simp only [xtLtV]
    exact ne_lt_restr ctx Zs a hok h2
  | .ite _ x y a b, ctx, hok, h1, h2 => by
    simp only [xtOK, Bool.and_eq_true] at hok
    simp only [RT.XT.Lt] at h1 h2
    simp only [xtLtV]
    exact ⟨ne_lt_restr ctx Zs x hok.1.1.1 h2.1, ne_lt_restr ctx Zs y hok.1.1.2 h2.2.1,
      xt_ltV Zs Zb a ctx hok.1.2 h1.2.2.1 h2.2.2.1, xt_ltV Zs Zb b ctx hok.2 h1.2.2.2 h2.2.2.2⟩

/-- **The two-width bound from two one-width bounds**: the whole template at the wide width in `E`, and the
template at the small width in the restriction of `E` to the numbers read outside `.cst`. -/
theorem xpLtV_of_restr (Zs Zb : ℕ) : ∀ (q : RT.XP) (ctx : List ℕ), xpOK sn st q = true →
    q.Lt E Zb ctx → q.Lt (restr sn st E) Zs ctx → xpLtV E Zs Zb ctx q
  | .nil, ctx, _, _, _ => by simp only [xpLtV]
  | .one t, ctx, hok, h1, h2 => by
    simp only [xpOK] at hok
    simp only [RT.XP.Lt] at h1 h2
    simp only [xpLtV]
    exact xt_ltV Zs Zb t ctx hok h1 h2
  | .app p q, ctx, hok, h1, h2 => by
    simp only [xpOK, Bool.and_eq_true] at hok
    simp only [RT.XP.Lt] at h1 h2
    simp only [xpLtV]
    exact ⟨xpLtV_of_restr Zs Zb p ctx hok.1 h1.1 h2.1, xpLtV_of_restr Zs Zb q ctx hok.2 h1.2 h2.2⟩
  | .ofFn m t, ctx, hok, h1, h2 => by
    simp only [xpOK, Bool.and_eq_true] at hok
    simp only [RT.XP.Lt] at h1 h2
    simp only [xpLtV]
    refine ⟨ne_lt_restr ctx Zs m hok.1 h2.1, fun u hu => ?_⟩
    have hu' : u < m.eval (restr sn st E) ctx := by rw [ne_eval_restr ctx m hok.1]; exact hu
    exact xt_ltV Zs Zb t (ctx ++ [u]) hok.2 (h1.2 u hu) (h2.2 u hu')
  | .loop m q, ctx, hok, h1, h2 => by
    simp only [xpOK, Bool.and_eq_true] at hok
    simp only [RT.XP.Lt] at h1 h2
    simp only [xpLtV]
    refine ⟨ne_lt_restr ctx Zs m hok.1 h2.1, fun u hu => ?_⟩
    have hu' : u < m.eval (restr sn st E) ctx := by rw [ne_eval_restr ctx m hok.1]; exact hu
    exact xpLtV_of_restr Zs Zb q (ctx ++ [u]) hok.2 (h1.2 u hu) (h2.2 u hu')
  | .letN a q, ctx, hok, h1, h2 => by
    simp only [xpOK, Bool.and_eq_true] at hok
    simp only [RT.XP.Lt] at h1 h2
    simp only [xpLtV]
    rw [ne_eval_restr ctx a hok.1] at h2
    exact ⟨ne_lt_restr ctx Zs a hok.1 h2.1, xpLtV_of_restr Zs Zb q _ hok.2 h1.2 h2.2⟩

/-- The restriction is bounded by the bound of the masked numbers (`EnvB`, integer part zero). -/
theorem envB_restr {M : ℕ} (hn : ∀ i, sn i = true → E.en i ≤ M)
    (ht : ∀ t, st t = true → ∀ i, E.tn t i ≤ M) : EnvB (restr sn st E) M := by
  refine ⟨⟨fun i => ?_, fun t i => ?_⟩, fun _ => by simp [restr], fun _ _ => by simp [restr]⟩
  · simp only [restr]; split_ifs with h
    · exact hn i h
    · exact Nat.zero_le _
  · simp only [restr]; split_ifs with h
    · exact ht t h i
    · exact Nat.zero_le _

end W12d

end D12

end IBC

end LinearQuerySynthesis

