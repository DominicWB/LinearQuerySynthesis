import LinearQuerySynthesis.Consistency.Generation.Camp.W1n.ObTools
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel

set_option autoImplicit false

/-!
# The operation count of a relocated template, once for all templates

* `ObK R K`: every relocated parameter costs at most `K` operations, every relocated table read at most `K`
 operations more than its index;
* `VbView R E bctx₀ E'`: in `E` after the outer bounds `bctx₀`, the bounds `vb` of the relocated parameters and
 table reads are at most the parameters and table bounds of `E'`;
* **`XP.ob_rel_le`**: `ob (XP.rel R q) E (bctx₀ ++ b₁) ≤ (K S + 1) · ob q E' b₂ + K · psz q` for every bounds
 `b₁ ≤ b₂` and every `S ≥ psz q` (`psz`: the number of nodes of the template, a constant of `q`);
* **`XP.ob_rel_le0`**: for a relocation with `K = 0`, `ob (XP.rel R q) E bctx₀ ≤ ob q E' []`;
* `RelT.PE.toXP_ob`: the templates of `Gen.Tmpl` keep their operation count as extended templates;
* `XP.ob_app`, `XP.ob_loop`, `XP.ob_one`: sequencing adds the counts, a loop multiplies by its bound.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RelOb

open Gen RT RelT

/-! ### Sizes (numbers of nodes) -/

/-- The number of nodes of a number template. -/
def nsz : NE → ℕ
  | .lit _ => 1
  | .prm _ => 1
  | .lv _ => 1
  | .tab _ a => nsz a + 1
  | .add a b => nsz a + nsz b + 1
  | .sub a b => nsz a + nsz b + 1
  | .mul a b => nsz a + nsz b + 1
  | .div a b => nsz a + nsz b + 1
  | .mod a b => nsz a + nsz b + 1
  | .min a b => nsz a + nsz b + 1
  | .ite _ x y a b => nsz x + nsz y + nsz a + nsz b + 1

/-- The number of nodes of an integer template. -/
def zsz : ZE → ℕ
  | .ofN a => nsz a + 1
  | .prm _ => 1
  | .tab _ a => nsz a + 1
  | .add a b => zsz a + zsz b + 1
  | .sub a b => zsz a + zsz b + 1
  | .mul a b => zsz a + zsz b + 1
  | .ite _ x y a b => nsz x + nsz y + zsz a + zsz b + 1

/-- The number of nodes of an expression template. -/
def rsz : RE → ℕ
  | .var a => nsz a + 1
  | .cst z => zsz z + 1
  | .add x y => rsz x + rsz y + 1
  | .sub x y => rsz x + rsz y + 1
  | .mul x y => rsz x + rsz y + 1
  | .sar x c => rsz x + nsz c + 1
  | .sumE m t => nsz m + rsz t + 1
  | .sumF m t => nsz m + rsz t + 1
  | .ite _ x y a b => nsz x + nsz y + rsz a + rsz b + 1
  | .letN a t => nsz a + rsz t + 1

/-- The number of nodes of an entry template. -/
def tsz : XT → ℕ
  | .e t => rsz t + 1
  | .div a c => nsz a + nsz c + 1
  | .sqrt a => nsz a + 1
  | .ite _ x y a b => nsz x + nsz y + tsz a + tsz b + 1

/-- The number of nodes of a program template. -/
def psz : XP → ℕ
  | .nil => 1
  | .one t => tsz t + 1
  | .app p q => psz p + psz q + 1
  | .ofFn m t => nsz m + tsz t + 1
  | .loop m q => nsz m + psz q + 1
  | .letN a q => nsz a + psz q + 1

/-! ### The hypotheses on the relocation -/

/-- **Every relocated parameter costs at most `K` operations**, every relocated table read at most `K` more
than its index. -/
structure ObK (R : Rel) (K : ℕ) : Prop where
  pn : ∀ i, (R.pn i).ob ≤ K
  pz : ∀ i, (R.pz i).ob ≤ K
  tn : ∀ t a, (R.tn t a).ob ≤ a.ob + K
  tz : ∀ t a, (R.tz t a).ob ≤ a.ob + K

/-- **The relocated bounds are at most those of `E'`**, in `E` after the outer bounds `bctx₀`. -/
structure VbView (R : Rel) (E : Env) (bctx₀ : List ℕ) (E' : Env) : Prop where
  len : bctx₀.length = R.d
  pn : ∀ i b, (R.pn i).vb E (bctx₀ ++ b) ≤ E'.en i
  tn : ∀ t a b, (R.tn t a).vb E (bctx₀ ++ b) ≤ E'.tnB t

/-! ### Numbers and integers -/

section Leaves

variable {R : Rel} {K : ℕ} (hK : ObK R K)
include hK

theorem NE.ob_rel : ∀ e : NE, (RelT.NE.rel R e).ob ≤ e.ob + K * nsz e
  | .lit _ => by simp only [RelT.NE.rel, NE.ob, nsz]; omega
  | .prm i => by
    have := hK.pn i
    simp only [RelT.NE.rel, NE.ob, nsz]; omega
  | .lv _ => by simp only [RelT.NE.rel, NE.ob, nsz]; omega
  | .tab t a => by
    have h1 := hK.tn t (RelT.NE.rel R a)
    have h2 := NE.ob_rel a
    simp only [RelT.NE.rel, NE.ob, nsz, Nat.mul_add, Nat.mul_one]; omega
  | .add a b => by
    have h1 := NE.ob_rel a; have h2 := NE.ob_rel b
    simp only [RelT.NE.rel, NE.ob, nsz, Nat.mul_add, Nat.mul_one]; omega
  | .sub a b => by
    have h1 := NE.ob_rel a; have h2 := NE.ob_rel b
    simp only [RelT.NE.rel, NE.ob, nsz, Nat.mul_add, Nat.mul_one]; omega
  | .mul a b => by
    have h1 := NE.ob_rel a; have h2 := NE.ob_rel b
    simp only [RelT.NE.rel, NE.ob, nsz, Nat.mul_add, Nat.mul_one]; omega
  | .div a b => by
    have h1 := NE.ob_rel a; have h2 := NE.ob_rel b
    simp only [RelT.NE.rel, NE.ob, nsz, Nat.mul_add, Nat.mul_one]; omega
  | .mod a b => by
    have h1 := NE.ob_rel a; have h2 := NE.ob_rel b
    simp only [RelT.NE.rel, NE.ob, nsz, Nat.mul_add, Nat.mul_one]; omega
  | .min a b => by
    have h1 := NE.ob_rel a; have h2 := NE.ob_rel b
    simp only [RelT.NE.rel, NE.ob, nsz, Nat.mul_add, Nat.mul_one]; omega
  | .ite _ x y a b => by
    have h1 := NE.ob_rel x; have h2 := NE.ob_rel y; have h3 := NE.ob_rel a; have h4 := NE.ob_rel b
    simp only [RelT.NE.rel, NE.ob, nsz, Nat.mul_add, Nat.mul_one]; omega

theorem ZE.ob_rel : ∀ z : ZE, (RelT.ZE.rel R z).ob ≤ z.ob + K * zsz z
  | .ofN a => by
    have h1 := NE.ob_rel hK a
    simp only [RelT.ZE.rel, ZE.ob, zsz, Nat.mul_add, Nat.mul_one]; omega
  | .prm i => by
    have := hK.pz i
    simp only [RelT.ZE.rel, ZE.ob, zsz]; omega
  | .tab t a => by
    have h1 := hK.tz t (RelT.NE.rel R a)
    have h2 := NE.ob_rel hK a
    simp only [RelT.ZE.rel, ZE.ob, zsz, Nat.mul_add, Nat.mul_one]; omega
  | .add a b => by
    have h1 := ZE.ob_rel a; have h2 := ZE.ob_rel b
    simp only [RelT.ZE.rel, ZE.ob, zsz, Nat.mul_add, Nat.mul_one]; omega
  | .sub a b => by
    have h1 := ZE.ob_rel a; have h2 := ZE.ob_rel b
    simp only [RelT.ZE.rel, ZE.ob, zsz, Nat.mul_add, Nat.mul_one]; omega
  | .mul a b => by
    have h1 := ZE.ob_rel a; have h2 := ZE.ob_rel b
    simp only [RelT.ZE.rel, ZE.ob, zsz, Nat.mul_add, Nat.mul_one]; omega
  | .ite _ x y a b => by
    have h1 := NE.ob_rel hK x; have h2 := NE.ob_rel hK y; have h3 := ZE.ob_rel a; have h4 := ZE.ob_rel b
    simp only [RelT.ZE.rel, ZE.ob, zsz, Nat.mul_add, Nat.mul_one]; omega

end Leaves

section View

variable {R : Rel} {E E' : Env} {bctx₀ : List ℕ} (hV : VbView R E bctx₀ E')
include hV

theorem NE.vb_rel : ∀ (e : NE) {b₁ b₂ : List ℕ}, Bnd b₁ b₂ →
    (RelT.NE.rel R e).vb E (bctx₀ ++ b₁) ≤ e.vb E' b₂
  | .lit _, _, _, _ => le_rfl
  | .prm i, _, _, _ => hV.pn i _
  | .lv i, b₁, _, hB => by
    simp only [RelT.NE.rel, NE.vb, ← hV.len, getD_append_len bctx₀ b₁ i]
    exact hB.2 i
  | .tab t a, _, _, _ => hV.tn t _ _
  | .add a b, _, _, hB => Nat.add_le_add (NE.vb_rel a hB) (NE.vb_rel b hB)
  | .sub a _, _, _, hB => NE.vb_rel a hB
  | .mul a b, _, _, hB => Nat.mul_le_mul (NE.vb_rel a hB) (NE.vb_rel b hB)
  | .div a _, _, _, hB => NE.vb_rel a hB
  | .mod a _, _, _, hB => NE.vb_rel a hB
  | .min a b, _, _, hB => min_le_min (NE.vb_rel a hB) (NE.vb_rel b hB)
  | .ite _ _ _ a b, _, _, hB => max_le_max (NE.vb_rel a hB) (NE.vb_rel b hB)

end View

/-! ### Expressions, entries and programs -/

/-- The step of a loop: `v₁ (x₁ + 1) ≤ v₂ (A (X + 1))` from `v₁ ≤ v₂` and `x₁ ≤ A X + K s`, `K s ≤ K S`. -/
theorem loop_step {K S v₁ v₂ x₁ X s : ℕ} (hv : v₁ ≤ v₂) (hx : x₁ ≤ (K * S + 1) * X + K * s) (hs : s ≤ S) :
    v₁ * (x₁ + 1) ≤ v₂ * ((K * S + 1) * (X + 1)) := by
  have h2 : K * s ≤ K * S := Nat.mul_le_mul_left K hs
  have h3 : x₁ + 1 ≤ (K * S + 1) * (X + 1) := by
    have e : (K * S + 1) * (X + 1) = (K * S + 1) * X + K * S + 1 := by ring
    omega
  exact Nat.mul_le_mul hv h3

theorem le_mulA (K S x : ℕ) : x ≤ (K * S + 1) * x := Nat.le_mul_of_pos_left _ (by omega)

section Main

variable {R : Rel} {K : ℕ} {E E' : Env} {bctx₀ : List ℕ} (hK : ObK R K) (hV : VbView R E bctx₀ E') (S : ℕ)
include hK hV

theorem RE.ob_rel : ∀ (t : RE) {b₁ b₂ : List ℕ}, rsz t ≤ S → Bnd b₁ b₂ →
    (RelT.RE.rel R t).ob E (bctx₀ ++ b₁) ≤ (K * S + 1) * t.ob E' b₂ + K * rsz t
  | .var a, _, _, _, _ => by
    have h1 := NE.ob_rel hK a
    have h2 := le_mulA K S (a.ob + 1)
    simp only [RelT.RE.rel, RE.ob, rsz, Nat.mul_add, Nat.mul_one] at h2 ⊢; omega
  | .cst z, _, _, _, _ => by
    have h1 := ZE.ob_rel hK z
    have h2 := le_mulA K S z.ob
    simp only [RelT.RE.rel, RE.ob, rsz, Nat.mul_add, Nat.mul_one]; omega
  | .add x y, _, _, hs, hB => by
    simp only [rsz] at hs
    have h1 := RE.ob_rel x (by omega) hB; have h2 := RE.ob_rel y (by omega) hB
    simp only [RelT.RE.rel, RE.ob, rsz, Nat.mul_add, Nat.mul_one]; omega
  | .sub x y, _, _, hs, hB => by
    simp only [rsz] at hs
    have h1 := RE.ob_rel x (by omega) hB; have h2 := RE.ob_rel y (by omega) hB
    simp only [RelT.RE.rel, RE.ob, rsz, Nat.mul_add, Nat.mul_one]; omega
  | .mul x y, _, _, hs, hB => by
    simp only [rsz] at hs
    have h1 := RE.ob_rel x (by omega) hB; have h2 := RE.ob_rel y (by omega) hB
    simp only [RelT.RE.rel, RE.ob, rsz, Nat.mul_add, Nat.mul_one]; omega
  | .sar x c, _, _, hs, hB => by
    simp only [rsz] at hs
    have h1 := RE.ob_rel x (by omega) hB
    have h2 := NE.ob_rel hK c
    have h3 := le_mulA K S c.ob
    simp only [RelT.RE.rel, RE.ob, rsz, Nat.mul_add, Nat.mul_one]; omega
  | .sumE m t, b₁, b₂, hs, hB => by
    simp only [rsz] at hs
    have hv := NE.vb_rel hV m hB
    have h1 := NE.ob_rel hK m
    have h2 := RE.ob_rel t (b₁ := b₁ ++ [(RelT.NE.rel R m).vb E (bctx₀ ++ b₁)])
      (b₂ := b₂ ++ [m.vb E' b₂]) (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h3 := loop_step hv h2 (show rsz t ≤ S by omega)
    have h4 := le_mulA K S m.ob
    have e : (K * S + 1) * (m.ob + m.vb E' b₂ * (t.ob E' (b₂ ++ [m.vb E' b₂]) + 1)) =
        (K * S + 1) * m.ob + m.vb E' b₂ * ((K * S + 1) * (t.ob E' (b₂ ++ [m.vb E' b₂]) + 1)) := by ring
    have e2 : K * (nsz m + rsz t + 1) = K * nsz m + K * rsz t + K := by ring
    simp only [RelT.RE.rel, RE.ob, rsz]
    rw [e, e2]; omega
  | .sumF m t, b₁, b₂, hs, hB => by
    simp only [rsz] at hs
    have hv := NE.vb_rel hV m hB
    have h1 := NE.ob_rel hK m
    have h2 := RE.ob_rel t (b₁ := b₁ ++ [(RelT.NE.rel R m).vb E (bctx₀ ++ b₁)])
      (b₂ := b₂ ++ [m.vb E' b₂]) (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h3 := loop_step hv h2 (show rsz t ≤ S by omega)
    have h4 := le_mulA K S m.ob
    have e : (K * S + 1) * (m.ob + m.vb E' b₂ * (t.ob E' (b₂ ++ [m.vb E' b₂]) + 1)) =
        (K * S + 1) * m.ob + m.vb E' b₂ * ((K * S + 1) * (t.ob E' (b₂ ++ [m.vb E' b₂]) + 1)) := by ring
    have e2 : K * (nsz m + rsz t + 1) = K * nsz m + K * rsz t + K := by ring
    simp only [RelT.RE.rel, RE.ob, rsz]
    rw [e, e2]; omega
  | .ite _ x y a b, _, _, hs, hB => by
    simp only [rsz] at hs
    have h1 := NE.ob_rel hK x; have h2 := NE.ob_rel hK y
    have h3 := RE.ob_rel a (by omega) hB; have h4 := RE.ob_rel b (by omega) hB
    have h5 := le_mulA K S (x.ob + y.ob + 1)
    simp only [RelT.RE.rel, RE.ob, rsz, Nat.mul_add, Nat.mul_one] at h5 ⊢; omega
  | .letN a t, b₁, b₂, hs, hB => by
    simp only [rsz] at hs
    have hv := NE.vb_rel hV a hB
    have h1 := NE.ob_rel hK a
    have h2 := RE.ob_rel t (b₁ := b₁ ++ [(RelT.NE.rel R a).vb E (bctx₀ ++ b₁)])
      (b₂ := b₂ ++ [a.vb E' b₂]) (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h4 := le_mulA K S a.ob
    simp only [RelT.RE.rel, RE.ob, rsz, Nat.mul_add, Nat.mul_one]; omega

theorem XT.ob_rel : ∀ (t : XT) {b₁ b₂ : List ℕ}, tsz t ≤ S → Bnd b₁ b₂ →
    (RelT.XT.rel R t).ob E (bctx₀ ++ b₁) ≤ (K * S + 1) * t.ob E' b₂ + K * tsz t
  | .e t, _, _, hs, hB => by
    simp only [tsz] at hs
    have h1 := RE.ob_rel hK hV S t (by omega) hB
    simp only [RelT.XT.rel, XT.ob, tsz, Nat.mul_add, Nat.mul_one]; omega
  | .div a c, _, _, _, _ => by
    have h1 := NE.ob_rel hK a; have h2 := NE.ob_rel hK c
    have h3 := le_mulA K S (a.ob + c.ob + 2)
    simp only [RelT.XT.rel, XT.ob, tsz, Nat.mul_add, Nat.mul_one] at h3 ⊢; omega
  | .sqrt a, _, _, _, _ => by
    have h1 := NE.ob_rel hK a
    have h3 := le_mulA K S (a.ob + 1)
    simp only [RelT.XT.rel, XT.ob, tsz, Nat.mul_add, Nat.mul_one] at h3 ⊢; omega
  | .ite _ x y a b, _, _, hs, hB => by
    simp only [tsz] at hs
    have h1 := NE.ob_rel hK x; have h2 := NE.ob_rel hK y
    have h3 := XT.ob_rel a (by omega) hB; have h4 := XT.ob_rel b (by omega) hB
    have h5 := le_mulA K S (x.ob + y.ob + 1)
    simp only [RelT.XT.rel, XT.ob, tsz, Nat.mul_add, Nat.mul_one] at h5 ⊢; omega

/-- **The operation count of a relocated program template**, by the constructors. -/
theorem XP.ob_rel_le : ∀ (q : XP) {b₁ b₂ : List ℕ}, psz q ≤ S → Bnd b₁ b₂ →
    (RelT.XP.rel R q).ob E (bctx₀ ++ b₁) ≤ (K * S + 1) * q.ob E' b₂ + K * psz q
  | .nil, _, _, _, _ => by simp only [RelT.XP.rel, XP.ob, psz]; omega
  | .one t, _, _, hs, hB => by
    simp only [psz] at hs
    have h1 := XT.ob_rel hK hV S t (by omega) hB
    simp only [RelT.XP.rel, XP.ob, psz, Nat.mul_add, Nat.mul_one]; omega
  | .app p q, _, _, hs, hB => by
    simp only [psz] at hs
    have h1 := XP.ob_rel_le p (by omega) hB; have h2 := XP.ob_rel_le q (by omega) hB
    simp only [RelT.XP.rel, XP.ob, psz, Nat.mul_add, Nat.mul_one]; omega
  | .ofFn m t, b₁, b₂, hs, hB => by
    simp only [psz] at hs
    have hv := NE.vb_rel hV m hB
    have h1 := NE.ob_rel hK m
    have h2 := XT.ob_rel hK hV S t (b₁ := b₁ ++ [(RelT.NE.rel R m).vb E (bctx₀ ++ b₁)])
      (b₂ := b₂ ++ [m.vb E' b₂]) (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h3 := loop_step hv h2 (show tsz t ≤ S by omega)
    have h4 := le_mulA K S m.ob
    have e : (K * S + 1) * (m.ob + m.vb E' b₂ * (t.ob E' (b₂ ++ [m.vb E' b₂]) + 1)) =
        (K * S + 1) * m.ob + m.vb E' b₂ * ((K * S + 1) * (t.ob E' (b₂ ++ [m.vb E' b₂]) + 1)) := by ring
    have e2 : K * (nsz m + tsz t + 1) = K * nsz m + K * tsz t + K := by ring
    simp only [RelT.XP.rel, XP.ob, psz]
    rw [e, e2]; omega
  | .loop m q, b₁, b₂, hs, hB => by
    simp only [psz] at hs
    have hv := NE.vb_rel hV m hB
    have h1 := NE.ob_rel hK m
    have h2 := XP.ob_rel_le q (b₁ := b₁ ++ [(RelT.NE.rel R m).vb E (bctx₀ ++ b₁)])
      (b₂ := b₂ ++ [m.vb E' b₂]) (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h3 := loop_step hv h2 (show psz q ≤ S by omega)
    have h4 := le_mulA K S m.ob
    have e : (K * S + 1) * (m.ob + m.vb E' b₂ * (q.ob E' (b₂ ++ [m.vb E' b₂]) + 1)) =
        (K * S + 1) * m.ob + m.vb E' b₂ * ((K * S + 1) * (q.ob E' (b₂ ++ [m.vb E' b₂]) + 1)) := by ring
    have e2 : K * (nsz m + psz q + 1) = K * nsz m + K * psz q + K := by ring
    simp only [RelT.XP.rel, XP.ob, psz]
    rw [e, e2]; omega
  | .letN a q, b₁, b₂, hs, hB => by
    simp only [psz] at hs
    have hv := NE.vb_rel hV a hB
    have h1 := NE.ob_rel hK a
    have h2 := XP.ob_rel_le q (b₁ := b₁ ++ [(RelT.NE.rel R a).vb E (bctx₀ ++ b₁)])
      (b₂ := b₂ ++ [a.vb E' b₂]) (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h4 := le_mulA K S a.ob
    simp only [RelT.XP.rel, XP.ob, psz, Nat.mul_add, Nat.mul_one]; omega

end Main

/-- **The relocated template at the top of the outer bounds**: `ob ≤ (K S + 1) · ob q E' [] + K S`. -/
theorem XP.ob_rel_nil {R : Rel} {K : ℕ} {E E' : Env} {bctx₀ : List ℕ} (hK : ObK R K)
    (hV : VbView R E bctx₀ E') (q : XP) {S : ℕ} (hs : psz q ≤ S) :
    (RelT.XP.rel R q).ob E bctx₀ ≤ (K * S + 1) * q.ob E' [] + K * S := by
  have h := XP.ob_rel_le hK hV S q (b₁ := []) (b₂ := []) hs Bnd.nil
  rw [List.append_nil] at h
  have := Nat.mul_le_mul_left K hs
  omega

/-- **A relocation that adds no operations** (`K = 0`): `ob (XP.rel R q) E bctx₀ ≤ ob q E' []`. -/
theorem XP.ob_rel_le0 {R : Rel} {E E' : Env} {bctx₀ : List ℕ} (hK : ObK R 0) (hV : VbView R E bctx₀ E')
    (q : XP) : (RelT.XP.rel R q).ob E bctx₀ ≤ q.ob E' [] := by
  have h := XP.ob_rel_nil hK hV q (le_refl (psz q))
  simpa using h

/-! ### Templates of `Gen.Tmpl` and sequencing -/

theorem TE.toRE_ob (E : Env) : ∀ (t : TE) (b : List ℕ), (TE.toRE t).ob E b = t.ob E b
  := by
    solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.RelT.TE.toRE_ob, *]


/-- Sequencing adds the operation counts. -/
theorem XP.ob_app (E : Env) (b : List ℕ) (p q : XP) : (XP.app p q).ob E b = p.ob E b + q.ob E b := rfl

/-- One entry. -/
theorem XP.ob_one (E : Env) (b : List ℕ) (t : XT) : (XP.one t).ob E b = t.ob E b := rfl

/-- A loop multiplies the count of its body by the bound of its count. -/
theorem XP.ob_loop (E : Env) (b : List ℕ) (m : NE) (q : XP) :
    (XP.loop m q).ob E b = m.ob + m.vb E b * (q.ob E (b ++ [m.vb E b]) + 1) := rfl

/-- `List.ofFn` over a range multiplies the count of its entry by the bound of the range. -/
theorem XP.ob_ofFn (E : Env) (b : List ℕ) (m : NE) (t : XT) :
    (XP.ofFn m t).ob E b = m.ob + m.vb E b * (t.ob E (b ++ [m.vb E b]) + 1) := rfl

end RelOb

end Refined

end LinearQuerySynthesis

