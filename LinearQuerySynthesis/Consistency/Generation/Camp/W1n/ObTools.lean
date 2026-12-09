import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.Lift
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel

set_option autoImplicit false

/-!
The operation count `RT.XP.ob E bctx q` of a template reads the environment only through its numbers
`E.en` and its table bounds `E.tnB` (the loop counts are bounded through `NE.vb`). Here:

* `XP.ob_congr`: environments with the same numbers and table bounds have the same count;
* `TL.Inj.view`, **`TL.Inj.liftP_ob`**: a template lifted into an outer level loop (`TL.Inj.liftP`) has,
  at the outer context `b:: bctx`, exactly the count of the template in the *view* environment whose number
  `j` is the bound of the outer table `pn j` and whose table bound `t` is that of the outer table `tn t`;
* `TL.toXP_ob`, `RelT.PE.toXP_ob`: the conversions of `Gen.Tmpl` templates keep the count;
* `RelT.Clean`, **`RelT.XP.rel_ob_le`**: a relocation whose parameter templates cost nothing and whose table
  templates cost at most their index, relocated into a view environment, counts at most the template there;
* `evalP`, **`evalP_le`**: a polynomial `Σ c U^i N^l` whose monomials have `i ≤ d` and `l ≤ 2` or
  (`l = 3`, `i ≤ 2`) is at most its coefficient sum times `U² N³ + U^d N²` (for `U, N ≥ 1`);
* **`succ_pow_le`**: `(n + 1)^k ≤ k^k 2^n` for `k ≥ 1`.
-/

namespace LinearQuerySynthesis

namespace Refined

open Gen RT XC SLC SLC.WExp

namespace W1n

/-! ### The count reads only the numbers and the table bounds -/

theorem bnd_refl (b : List ℕ) : Bnd b b := ⟨rfl, fun _ => le_rfl⟩

/-- A function overridden on a list of points: `ovr l f t` is the value paired with the first `t` in `l`,
`f t` past them. -/
def ovr : List (ℕ × ℕ) → (ℕ → ℕ) → ℕ → ℕ
  | [], f, t => f t
  | (a, b) :: l, f, t => if t = a then b else ovr l f t

theorem ovr_ge (f : ℕ → ℕ) : ∀ (l : List (ℕ × ℕ)), (∀ q ∈ l, f q.1 ≤ q.2) → ∀ t, f t ≤ ovr l f t
  | [], _, _ => le_rfl
  | (a, b) :: l, h, t => by
    simp only [ovr]
    split_ifs with ht
    · subst ht; exact h (t, b) (List.mem_cons_self ..)
    · exact ovr_ge f l (fun q hq => h q (List.mem_cons_of_mem _ hq)) t

/-- **The bounding environment**: the numbers and the table bounds of `E` overridden on two lists. -/
def bEnv (E : Env) (le lt : List (ℕ × ℕ)) : Env := { en := ovr le E.en, tnB := ovr lt E.tnB }

theorem envLe_bEnv (E : Env) (le lt : List (ℕ × ℕ)) (he : ∀ q ∈ le, E.en q.1 ≤ q.2)
    (ht : ∀ q ∈ lt, E.tnB q.1 ≤ q.2) : EnvLe E (bEnv E le lt) :=
  ⟨ovr_ge E.en le he, ovr_ge E.tnB lt ht⟩

theorem XP.ob_congr {E E' : Env} (hen : ∀ i, E.en i = E'.en i) (htn : ∀ t, E.tnB t = E'.tnB t)
    (q : XP) (b : List ℕ) : q.ob E b = q.ob E' b :=
  le_antisymm (XP.ob_mono ⟨fun i => (hen i).le, fun t => (htn t).le⟩ (bnd_refl b) q)
    (XP.ob_mono ⟨fun i => (hen i).ge, fun t => (htn t).ge⟩ (bnd_refl b) q)

end W1n

/-! ### Lifted templates -/

namespace TL

namespace Inj

variable (ι : Inj)

/-- **The view of the outer environment** seen by a lifted template: number `j` is the bound of the
outer table `pn j`, the bound of table `t` is that of the outer table `tn t`. -/
def view (E : Env) : Env := { en := fun j => E.tnB (ι.pn j), tnB := fun t => E.tnB (ι.tn t) }

theorem view_en (E : Env) (j : ℕ) : (ι.view E).en j = E.tnB (ι.pn j) := rfl

theorem view_tnB (E : Env) (t : ℕ) : (ι.view E).tnB t = E.tnB (ι.tn t) := rfl

variable {ι}

theorem liftN_ob : ∀ e : NE, (ι.liftN e).ob = e.ob
  | .lit _ => rfl
  | .prm _ => rfl
  | .lv _ => rfl
  | .tab _ x => by simp only [liftN, NE.ob, liftN_ob x]
  | .add a b => by simp only [liftN, NE.ob, liftN_ob a, liftN_ob b]
  | .sub a b => by simp only [liftN, NE.ob, liftN_ob a, liftN_ob b]
  | .mul a b => by simp only [liftN, NE.ob, liftN_ob a, liftN_ob b]
  | .div a b => by simp only [liftN, NE.ob, liftN_ob a, liftN_ob b]
  | .mod a b => by simp only [liftN, NE.ob, liftN_ob a, liftN_ob b]
  | .min a b => by simp only [liftN, NE.ob, liftN_ob a, liftN_ob b]
  | .ite _ x y a b => by simp only [liftN, NE.ob, liftN_ob x, liftN_ob y, liftN_ob a, liftN_ob b]

theorem liftN_vb (E : Env) (b : ℕ) : ∀ (e : NE) (bctx : List ℕ),
    (ι.liftN e).vb E (b :: bctx) = e.vb (ι.view E) bctx
  | .lit _, _ => rfl
  | .prm _, _ => rfl
  | .lv _, _ => by simp only [liftN, NE.vb, List.getD_cons_succ]
  | .tab _ _, _ => rfl
  | .add x y, c => by simp only [liftN, NE.vb, liftN_vb E b x c, liftN_vb E b y c]
  | .sub x _, c => by simp only [liftN, NE.vb, liftN_vb E b x c]
  | .mul x y, c => by simp only [liftN, NE.vb, liftN_vb E b x c, liftN_vb E b y c]
  | .div x _, c => by simp only [liftN, NE.vb, liftN_vb E b x c]
  | .mod x _, c => by simp only [liftN, NE.vb, liftN_vb E b x c]
  | .min x y, c => by simp only [liftN, NE.vb, liftN_vb E b x c, liftN_vb E b y c]
  | .ite _ _ _ x y, c => by simp only [liftN, NE.vb, liftN_vb E b x c, liftN_vb E b y c]

theorem liftZ_ob : ∀ z : ZE, (ι.liftZ z).ob = z.ob
  | .ofN a => by simp only [liftZ, ZE.ob, liftN_ob a]
  | .prm _ => rfl
  | .tab _ x => by simp only [liftZ, ZE.ob, liftN_ob x]
  | .add a b => by simp only [liftZ, ZE.ob, liftZ_ob a, liftZ_ob b]
  | .sub a b => by simp only [liftZ, ZE.ob, liftZ_ob a, liftZ_ob b]
  | .mul a b => by simp only [liftZ, ZE.ob, liftZ_ob a, liftZ_ob b]
  | .ite _ x y a b => by simp only [liftZ, ZE.ob, liftN_ob x, liftN_ob y, liftZ_ob a, liftZ_ob b]

theorem liftR_ob (E : Env) (b : ℕ) : ∀ (t : RE) (bctx : List ℕ),
    (ι.liftR t).ob E (b :: bctx) = t.ob (ι.view E) bctx
  | .var a, _ => by simp only [liftR, RE.ob, liftN_ob a]
  | .cst z, _ => by simp only [liftR, RE.ob, liftZ_ob z]
  | .add x y, c => by simp only [liftR, RE.ob, liftR_ob E b x c, liftR_ob E b y c]
  | .sub x y, c => by simp only [liftR, RE.ob, liftR_ob E b x c, liftR_ob E b y c]
  | .mul x y, c => by simp only [liftR, RE.ob, liftR_ob E b x c, liftR_ob E b y c]
  | .sar x k, c => by simp only [liftR, RE.ob, liftR_ob E b x c, liftN_ob k]
  | .sumE m t, c => by
    simp only [liftR, RE.ob, liftN_ob m, liftN_vb E b m c, List.cons_append, liftR_ob E b t]
  | .sumF m t, c => by
    simp only [liftR, RE.ob, liftN_ob m, liftN_vb E b m c, List.cons_append, liftR_ob E b t]
  | .ite _ x y u v, c => by
    simp only [liftR, RE.ob, liftN_ob x, liftN_ob y, liftR_ob E b u c, liftR_ob E b v c]
  | .letN a t, c => by
    simp only [liftR, RE.ob, liftN_ob a, liftN_vb E b a c, List.cons_append, liftR_ob E b t]

theorem liftT_ob (E : Env) (b : ℕ) : ∀ (t : XT) (bctx : List ℕ),
    (ι.liftT t).ob E (b :: bctx) = t.ob (ι.view E) bctx
  | .e t, c => by simp only [liftT, XT.ob, liftR_ob E b t c]
  | .div a k, _ => by simp only [liftT, XT.ob, liftN_ob a, liftN_ob k]
  | .sqrt a, _ => by simp only [liftT, XT.ob, liftN_ob a]
  | .ite _ x y u v, c => by
    simp only [liftT, XT.ob, liftN_ob x, liftN_ob y, liftT_ob E b u c, liftT_ob E b v c]

/-- **The count of a lifted template** is the count of the template in the view environment. -/
theorem liftP_ob (E : Env) (b : ℕ) : ∀ (q : XP) (bctx : List ℕ),
    (ι.liftP q).ob E (b :: bctx) = q.ob (ι.view E) bctx
  | .nil, _ => rfl
  | .one t, c => by simp only [liftP, XP.ob, liftT_ob E b t c]
  | .app p q, c => by simp only [liftP, XP.ob, liftP_ob E b p c, liftP_ob E b q c]
  | .ofFn m t, c => by
    simp only [liftP, XP.ob, liftN_ob m, liftN_vb E b m c, List.cons_append, liftT_ob E b t]
  | .loop m q, c => by
    simp only [liftP, XP.ob, liftN_ob m, liftN_vb E b m c, List.cons_append, liftP_ob E b q]
  | .letN a q, c => by
    simp only [liftP, XP.ob, liftN_ob a, liftN_vb E b a c, List.cons_append, liftP_ob E b q]

end Inj

/-! ### Conversions keep the count -/

theorem toRE_ob (E : Env) : ∀ (t : TE) (bctx : List ℕ), (toRE t).ob E bctx = t.ob E bctx
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add x y, c => by simp only [toRE, RE.ob, TE.ob, toRE_ob E x c, toRE_ob E y c]
  | .sub x y, c => by simp only [toRE, RE.ob, TE.ob, toRE_ob E x c, toRE_ob E y c]
  | .mul x y, c => by simp only [toRE, RE.ob, TE.ob, toRE_ob E x c, toRE_ob E y c]
  | .sar x _, c => by simp only [toRE, RE.ob, TE.ob, toRE_ob E x c]
  | .sum _ t, c => by simp only [toRE, RE.ob, TE.ob, toRE_ob E t]
  | .ite _ _ _ a b, c => by simp only [toRE, RE.ob, TE.ob, toRE_ob E a c, toRE_ob E b c]
  | .letN _ t, c => by simp only [toRE, RE.ob, TE.ob, toRE_ob E t]

theorem toXP_ob (E : Env) : ∀ (q : PE) (bctx : List ℕ), (toXP q).ob E bctx = q.ob E bctx
  | .nil, _ => rfl
  | .one t, c => by simp only [toXP, XP.ob, XT.ob, PE.ob, toRE_ob E t c]
  | .app p q, c => by simp only [toXP, XP.ob, PE.ob, toXP_ob E p c, toXP_ob E q c]
  | .ofFn _ t, c => by simp only [toXP, XP.ob, XT.ob, PE.ob, toRE_ob E t]
  | .letN _ q, c => by simp only [toXP, XP.ob, PE.ob, toXP_ob E q]

end TL

namespace RelT

theorem TE.toRE_ob (E : Env) : ∀ (t : TE) (bctx : List ℕ), (TE.toRE t).ob E bctx = t.ob E bctx
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add x y, c => by simp only [TE.toRE, RE.ob, TE.ob, TE.toRE_ob E x c, TE.toRE_ob E y c]
  | .sub x y, c => by simp only [TE.toRE, RE.ob, TE.ob, TE.toRE_ob E x c, TE.toRE_ob E y c]
  | .mul x y, c => by simp only [TE.toRE, RE.ob, TE.ob, TE.toRE_ob E x c, TE.toRE_ob E y c]
  | .sar x _, c => by simp only [TE.toRE, RE.ob, TE.ob, TE.toRE_ob E x c]
  | .sum _ t, c => by simp only [TE.toRE, RE.ob, TE.ob, TE.toRE_ob E t]
  | .ite _ _ _ a b, c => by simp only [TE.toRE, RE.ob, TE.ob, TE.toRE_ob E a c, TE.toRE_ob E b c]
  | .letN _ t, c => by simp only [TE.toRE, RE.ob, TE.ob, TE.toRE_ob E t]

theorem PE.toXP_ob (E : Env) : ∀ (q : PE) (bctx : List ℕ), (PE.toXP q).ob E bctx = q.ob E bctx
  | .nil, _ => rfl
  | .one t, c => by simp only [PE.toXP, XP.ob, XT.ob, PE.ob, TE.toRE_ob E t c]
  | .app p q, c => by simp only [PE.toXP, XP.ob, PE.ob, PE.toXP_ob E p c, PE.toXP_ob E q c]
  | .ofFn _ t, c => by simp only [PE.toXP, XP.ob, XT.ob, PE.ob, TE.toRE_ob E t]
  | .letN _ q, c => by simp only [PE.toXP, XP.ob, PE.ob, PE.toXP_ob E q]

/-! ### Clean relocations -/

/-- **A clean relocation** of templates into `E` after the outer bound context `b₀`, viewed as `V`: the
parameter templates cost nothing and are bounded by the numbers of `V`, the table templates cost at most
their index and are bounded by the table bounds of `V`. -/
structure Clean (R : Rel) (E : Env) (b₀ : List ℕ) (V : Env) : Prop where
  len : b₀.length = R.d
  pnOb : ∀ i, (R.pn i).ob = 0
  pnVb : ∀ i c, (R.pn i).vb E (b₀ ++ c) ≤ V.en i
  pzOb : ∀ i, (R.pz i).ob = 0
  tnOb : ∀ t a, (R.tn t a).ob ≤ a.ob
  tnVb : ∀ t a c, (R.tn t a).vb E (b₀ ++ c) ≤ V.tnB t
  tzOb : ∀ t a, (R.tz t a).ob ≤ a.ob

section Clean

variable {R : Rel} {E V : Env} {b₀ : List ℕ} (h : Clean R E b₀ V)
include h

theorem NE.rel_ob_le : ∀ e : NE, (NE.rel R e).ob ≤ e.ob
  | .lit _ => le_rfl
  | .prm i => by simp only [NE.rel, NE.ob, h.pnOb i, le_refl]
  | .lv _ => le_rfl
  | .tab t a => by
    simp only [NE.rel, NE.ob]
    exact (h.tnOb t _).trans (NE.rel_ob_le a)
  | .add a b => by simp only [NE.rel, NE.ob]; have := NE.rel_ob_le a; have := NE.rel_ob_le b; omega
  | .sub a b => by simp only [NE.rel, NE.ob]; have := NE.rel_ob_le a; have := NE.rel_ob_le b; omega
  | .mul a b => by simp only [NE.rel, NE.ob]; have := NE.rel_ob_le a; have := NE.rel_ob_le b; omega
  | .div a b => by simp only [NE.rel, NE.ob]; have := NE.rel_ob_le a; have := NE.rel_ob_le b; omega
  | .mod a b => by simp only [NE.rel, NE.ob]; have := NE.rel_ob_le a; have := NE.rel_ob_le b; omega
  | .min a b => by simp only [NE.rel, NE.ob]; have := NE.rel_ob_le a; have := NE.rel_ob_le b; omega
  | .ite _ x y a b => by
    simp only [NE.rel, NE.ob]
    have := NE.rel_ob_le x; have := NE.rel_ob_le y; have := NE.rel_ob_le a; have := NE.rel_ob_le b
    omega

theorem NE.rel_vb_le : ∀ (e : NE) (c c' : List ℕ), Bnd c c' → (NE.rel R e).vb E (b₀ ++ c) ≤ e.vb V c'
  | .lit _, _, _, _ => le_rfl
  | .prm i, c, _, _ => h.pnVb i c
  | .lv i, c, c', hc => by
    simp only [NE.rel, NE.vb, ← h.len]
    rw [getD_append_len b₀ c i]
    exact hc.2 i
  | .tab t a, c, _, _ => h.tnVb t _ c
  | .add x y, c, c', hc => Nat.add_le_add (NE.rel_vb_le x c c' hc) (NE.rel_vb_le y c c' hc)
  | .sub x _, c, c', hc => NE.rel_vb_le x c c' hc
  | .mul x y, c, c', hc => Nat.mul_le_mul (NE.rel_vb_le x c c' hc) (NE.rel_vb_le y c c' hc)
  | .div x _, c, c', hc => NE.rel_vb_le x c c' hc
  | .mod x _, c, c', hc => NE.rel_vb_le x c c' hc
  | .min x y, c, c', hc => min_le_min (NE.rel_vb_le x c c' hc) (NE.rel_vb_le y c c' hc)
  | .ite _ _ _ x y, c, c', hc => max_le_max (NE.rel_vb_le x c c' hc) (NE.rel_vb_le y c c' hc)

theorem ZE.rel_ob_le : ∀ z : ZE, (ZE.rel R z).ob ≤ z.ob
  | .ofN a => by simp only [ZE.rel, ZE.ob]; exact NE.rel_ob_le h a
  | .prm i => by simp only [ZE.rel, ZE.ob, h.pzOb i, le_refl]
  | .tab t a => by
    simp only [ZE.rel, ZE.ob]
    exact (h.tzOb t _).trans (NE.rel_ob_le h a)
  | .add a b => by simp only [ZE.rel, ZE.ob]; have := ZE.rel_ob_le a; have := ZE.rel_ob_le b; omega
  | .sub a b => by simp only [ZE.rel, ZE.ob]; have := ZE.rel_ob_le a; have := ZE.rel_ob_le b; omega
  | .mul a b => by simp only [ZE.rel, ZE.ob]; have := ZE.rel_ob_le a; have := ZE.rel_ob_le b; omega
  | .ite _ x y a b => by
    simp only [ZE.rel, ZE.ob]
    have := NE.rel_ob_le h x; have := NE.rel_ob_le h y; have := ZE.rel_ob_le a; have := ZE.rel_ob_le b
    omega

theorem RE.rel_ob_le : ∀ (t : RE) (c c' : List ℕ), Bnd c c' → (RE.rel R t).ob E (b₀ ++ c) ≤ t.ob V c'
  | .var a, _, _, _ => by simp only [RE.rel, RE.ob]; have := NE.rel_ob_le h a; omega
  | .cst z, _, _, _ => by simp only [RE.rel, RE.ob]; exact ZE.rel_ob_le h z
  | .add x y, c, c', hc => by
    simp only [RE.rel, RE.ob]
    exact Nat.add_le_add (RE.rel_ob_le x c c' hc) (RE.rel_ob_le y c c' hc)
  | .sub x y, c, c', hc => by
    simp only [RE.rel, RE.ob]
    exact Nat.add_le_add (RE.rel_ob_le x c c' hc) (RE.rel_ob_le y c c' hc)
  | .mul x y, c, c', hc => by
    simp only [RE.rel, RE.ob]
    exact Nat.add_le_add (RE.rel_ob_le x c c' hc) (RE.rel_ob_le y c c' hc)
  | .sar x k, c, c', hc => by
    simp only [RE.rel, RE.ob]
    exact Nat.add_le_add (RE.rel_ob_le x c c' hc) (NE.rel_ob_le h k)
  | .sumE m t, c, c', hc => by
    simp only [RE.rel, RE.ob]
    have hm := NE.rel_vb_le h m c c' hc
    have ht := RE.rel_ob_le t (c ++ [(NE.rel R m).vb E (b₀ ++ c)]) (c' ++ [m.vb V c']) (hc.snoc hm)
    rw [List.append_assoc]
    exact Nat.add_le_add (NE.rel_ob_le h m) (Nat.mul_le_mul hm (Nat.add_le_add_right ht 1))
  | .sumF m t, c, c', hc => by
    simp only [RE.rel, RE.ob]
    have hm := NE.rel_vb_le h m c c' hc
    have ht := RE.rel_ob_le t (c ++ [(NE.rel R m).vb E (b₀ ++ c)]) (c' ++ [m.vb V c']) (hc.snoc hm)
    rw [List.append_assoc]
    exact Nat.add_le_add (NE.rel_ob_le h m) (Nat.mul_le_mul hm (Nat.add_le_add_right ht 1))
  | .ite _ x y a b, c, c', hc => by
    simp only [RE.rel, RE.ob]
    have := NE.rel_ob_le h x; have := NE.rel_ob_le h y
    have := RE.rel_ob_le a c c' hc; have := RE.rel_ob_le b c c' hc
    omega
  | .letN a t, c, c', hc => by
    simp only [RE.rel, RE.ob]
    have ha := NE.rel_vb_le h a c c' hc
    have ht := RE.rel_ob_le t (c ++ [(NE.rel R a).vb E (b₀ ++ c)]) (c' ++ [a.vb V c']) (hc.snoc ha)
    rw [List.append_assoc]
    exact Nat.add_le_add (NE.rel_ob_le h a) ht

theorem XT.rel_ob_le : ∀ (t : XT) (c c' : List ℕ), Bnd c c' → (XT.rel R t).ob E (b₀ ++ c) ≤ t.ob V c'
  | .e t, c, c', hc => by simp only [XT.rel, XT.ob]; exact RE.rel_ob_le h t c c' hc
  | .div a k, _, _, _ => by
    simp only [XT.rel, XT.ob]; have := NE.rel_ob_le h a; have := NE.rel_ob_le h k; omega
  | .sqrt a, _, _, _ => by simp only [XT.rel, XT.ob]; have := NE.rel_ob_le h a; omega
  | .ite _ x y a b, c, c', hc => by
    simp only [XT.rel, XT.ob]
    have := NE.rel_ob_le h x; have := NE.rel_ob_le h y
    have := XT.rel_ob_le a c c' hc; have := XT.rel_ob_le b c c' hc
    omega

/-- **The count of a cleanly relocated template** is at most the count of the template in the view. -/
theorem XP.rel_ob_le : ∀ (q : XP) (c c' : List ℕ), Bnd c c' → (XP.rel R q).ob E (b₀ ++ c) ≤ q.ob V c'
  | .nil, _, _, _ => le_rfl
  | .one t, c, c', hc => by simp only [XP.rel, XP.ob]; exact XT.rel_ob_le h t c c' hc
  | .app p q, c, c', hc => by
    simp only [XP.rel, XP.ob]
    exact Nat.add_le_add (XP.rel_ob_le p c c' hc) (XP.rel_ob_le q c c' hc)
  | .ofFn m t, c, c', hc => by
    simp only [XP.rel, XP.ob]
    have hm := NE.rel_vb_le h m c c' hc
    have ht := XT.rel_ob_le h t (c ++ [(NE.rel R m).vb E (b₀ ++ c)]) (c' ++ [m.vb V c']) (hc.snoc hm)
    rw [List.append_assoc]
    exact Nat.add_le_add (NE.rel_ob_le h m) (Nat.mul_le_mul hm (Nat.add_le_add_right ht 1))
  | .loop m q, c, c', hc => by
    simp only [XP.rel, XP.ob]
    have hm := NE.rel_vb_le h m c c' hc
    have ht := XP.rel_ob_le q (c ++ [(NE.rel R m).vb E (b₀ ++ c)]) (c' ++ [m.vb V c']) (hc.snoc hm)
    rw [List.append_assoc]
    exact Nat.add_le_add (NE.rel_ob_le h m) (Nat.mul_le_mul hm (Nat.add_le_add_right ht 1))
  | .letN a q, c, c', hc => by
    simp only [XP.rel, XP.ob]
    have ha := NE.rel_vb_le h a c c' hc
    have ht := XP.rel_ob_le q (c ++ [(NE.rel R a).vb E (b₀ ++ c)]) (c' ++ [a.vb V c']) (hc.snoc ha)
    rw [List.append_assoc]
    exact Nat.add_le_add (NE.rel_ob_le h a) ht

/-- The clean relocation at the top of the outer context. -/
theorem XP.rel_ob_le_nil (q : XP) : (XP.rel R q).ob E b₀ ≤ q.ob V [] := by
  have := XP.rel_ob_le h q [] [] Bnd.nil
  rwa [List.append_nil] at this

end Clean

end RelT

namespace W1n

/-! ### Polynomials in two variables -/

/-- The polynomial `Σ c U^i N^l` of a list of monomials `(c, i, l)`. -/
def evalP (ms : List (ℕ × ℕ × ℕ)) (U N : ℕ) : ℕ := (ms.map fun m => m.1 * (U ^ m.2.1 * N ^ m.2.2)).sum

/-- The shape of an admissible monomial: `i ≤ d`, and `l ≤ 2` or (`l = 3`, `i ≤ 2`). -/
def okM (d : ℕ) (m : ℕ × ℕ × ℕ) : Bool := decide (m.2.1 ≤ d) && (decide (m.2.2 ≤ 2) || decide (m.2.2 = 3 ∧ m.2.1 ≤ 2))

theorem mono_le {U N : ℕ} (hU : 1 ≤ U) (hN : 1 ≤ N) {d i l : ℕ} (h : okM d (1, i, l) = true) :
    U ^ i * N ^ l ≤ U ^ 2 * N ^ 3 + U ^ d * N ^ 2 := by
  simp only [okM, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨hid, hl | ⟨hl, hi⟩⟩ := h
  · have h1 : U ^ i ≤ U ^ d := Nat.pow_le_pow_right hU hid
    have h2 : N ^ l ≤ N ^ 2 := Nat.pow_le_pow_right hN hl
    have := Nat.mul_le_mul h1 h2
    omega
  · subst hl
    have h1 : U ^ i ≤ U ^ 2 := Nat.pow_le_pow_right hU hi
    have := Nat.mul_le_mul_right (N ^ 3) h1
    omega

/-- **A polynomial with admissible monomials** is at most its coefficient sum times `U² N³ + U^d N²`. -/
theorem evalP_le {U N : ℕ} (hU : 1 ≤ U) (hN : 1 ≤ N) (d : ℕ) :
    ∀ (ms : List (ℕ × ℕ × ℕ)), ms.all (okM d) = true →
      evalP ms U N ≤ evalP ms 1 1 * (U ^ 2 * N ^ 3 + U ^ d * N ^ 2)
  | [], _ => by simp [evalP]
  | m :: ms, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := evalP_le hU hN d ms h.2
    have hm : U ^ m.2.1 * N ^ m.2.2 ≤ U ^ 2 * N ^ 3 + U ^ d * N ^ 2 :=
      mono_le hU hN (by simpa [okM] using h.1)
    have := Nat.mul_le_mul_left m.1 hm
    simp only [evalP, List.map_cons, List.sum_cons, one_pow, Nat.mul_one] at ih ⊢
    nlinarith

/-! ### Polynomials against the exponential -/

/-- **`(n + 1)^k ≤ k^k 2^n`** for `k ≥ 1`. -/
theorem succ_pow_le (k n : ℕ) (hk : 1 ≤ k) : (n + 1) ^ k ≤ k ^ k * 2 ^ n := by
  have h1 : n + 1 ≤ k * (n / k + 1) := Nat.lt_mul_div_succ n (by omega)
  have h2 : n / k + 1 ≤ 2 ^ (n / k) := Nat.lt_two_pow_self
  have h3 : n / k * k ≤ n := Nat.div_mul_le_self n k
  calc (n + 1) ^ k ≤ (k * (n / k + 1)) ^ k := Nat.pow_le_pow_left h1 k
    _ = k ^ k * (n / k + 1) ^ k := Nat.mul_pow _ _ _
    _ ≤ k ^ k * (2 ^ (n / k)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 k)
    _ = k ^ k * 2 ^ (n / k * k) := by rw [← pow_mul]
    _ ≤ k ^ k * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h3)

/-- **The two shapes against the budget**: for `U = c (n + 1)(p + 1)`, `U² N³ + U^d N²` is at most
`c^{d+2} (d^d + 1) (p + 1)^{d+2} N³ (n + 1)²` with `N = 2^n`, `d ≥ 1`. -/
theorem shape_le (c d n p : ℕ) (hd : 1 ≤ d) :
    (c * ((n + 1) * (p + 1))) ^ 2 * (2 ^ n) ^ 3 + (c * ((n + 1) * (p + 1))) ^ d * (2 ^ n) ^ 2 ≤
      (c ^ 2 + c ^ d * d ^ d) * ((p + 1) ^ (d + 2) * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) := by
  set N := 2 ^ n
  set a := n + 1
  set b := p + 1
  have hb : 1 ≤ b := by omega
  have hd' : (n + 1) ^ d ≤ d ^ d * 2 ^ n := succ_pow_le d n hd
  have e1 : (c * (a * b)) ^ 2 * N ^ 3 = c ^ 2 * (b ^ 2 * (N ^ 3 * a ^ 2)) := by ring
  have e2 : (c * (a * b)) ^ d * N ^ 2 = c ^ d * (a ^ d * (b ^ d * N ^ 2)) := by rw [mul_pow, mul_pow]; ring
  have f1 : b ^ 2 ≤ b ^ (d + 2) := Nat.pow_le_pow_right hb (by omega)
  have f2 : b ^ d ≤ b ^ (d + 2) := Nat.pow_le_pow_right hb (by omega)
  have ha : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ (by omega)
  have g1 : c ^ 2 * (b ^ 2 * (N ^ 3 * a ^ 2)) ≤ c ^ 2 * (b ^ (d + 2) * (N ^ 3 * a ^ 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f1)
  have g2 : c ^ d * (a ^ d * (b ^ d * N ^ 2)) ≤ c ^ d * (d ^ d * N * (b ^ (d + 2) * N ^ 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hd' (Nat.mul_le_mul_right _ f2))
  have g3 : c ^ d * (d ^ d * N * (b ^ (d + 2) * N ^ 2)) ≤
      c ^ d * d ^ d * (b ^ (d + 2) * (N ^ 3 * a ^ 2)) := by
    have : d ^ d * N * (b ^ (d + 2) * N ^ 2) * 1 ≤ d ^ d * (b ^ (d + 2) * (N ^ 3 * a ^ 2)) := by
      have e : d ^ d * N * (b ^ (d + 2) * N ^ 2) * 1 = d ^ d * (b ^ (d + 2) * N ^ 3) * 1 := by ring
      rw [e]
      have e' : d ^ d * (b ^ (d + 2) * (N ^ 3 * a ^ 2)) = d ^ d * (b ^ (d + 2) * N ^ 3) * a ^ 2 := by ring
      rw [e']
      exact Nat.mul_le_mul_left _ ha
    rw [Nat.mul_one] at this
    calc c ^ d * (d ^ d * N * (b ^ (d + 2) * N ^ 2)) ≤ c ^ d * (d ^ d * (b ^ (d + 2) * (N ^ 3 * a ^ 2))) :=
          Nat.mul_le_mul_left _ this
      _ = _ := by ring
  rw [e1, e2]
  have e3 : (c ^ 2 + c ^ d * d ^ d) * (b ^ (d + 2) * (N ^ 3 * a ^ 2)) =
      c ^ 2 * (b ^ (d + 2) * (N ^ 3 * a ^ 2)) + c ^ d * d ^ d * (b ^ (d + 2) * (N ^ 3 * a ^ 2)) := by ring
  rw [e3]
  exact Nat.add_le_add g1 (g2.trans g3)

end W1n

end Refined

end LinearQuerySynthesis

