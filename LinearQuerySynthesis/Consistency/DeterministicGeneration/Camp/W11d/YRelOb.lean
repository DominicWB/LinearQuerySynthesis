import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel
import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.RelOb

set_option autoImplicit false

/-!
# The operation count of a relocated template with Boolean blocks

* **`YP.ob_rel_le`**: `ob (YP.rel R q) E (bctx₀ ++ b₁) ≤ (K S + 1) · ob q E' b₂ + K · ypsz q` for bounds
 `b₁ ≤ b₂` and `S ≥ ypsz q`;
* **`YP.ob_rel_nil`**: at the top, `ob (YP.rel R q) E bctx₀ ≤ (K S + 1) · ob q E' [] + K S`.

The bookkeeping is the predicate `Rl K S x' x k:= x' ≤ (K S + 1) x + K k`, closed under sums, products by
a loop bound and constants.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open Gen RT RelT RelOb

/-! ### The bookkeeping predicate -/

/-- `x'` (relocated) is at most `(K S + 1) x + K k`. -/
def Rl (K S x' x k : ℕ) : Prop := x' ≤ (K * S + 1) * x + K * k

namespace Rl

variable {K S : ℕ}

theorem add {x' x k y' y l : ℕ} (h1 : Rl K S x' x k) (h2 : Rl K S y' y l) : Rl K S (x' + y') (x + y) (k + l) := by
  unfold Rl at *
  rw [Nat.mul_add, Nat.mul_add]
  omega

theorem const (c : ℕ) : Rl K S c c 0 := by
  unfold Rl
  have := le_mulA K S c
  omega

theorem of_le {x' x : ℕ} (h : x' ≤ x) : Rl K S x' x 0 := by
  unfold Rl
  have := le_mulA K S x
  omega

theorem mono {x' x k k' : ℕ} (h : Rl K S x' x k) (hk : k ≤ k') : Rl K S x' x k' := by
  unfold Rl at *
  have := Nat.mul_le_mul_left K hk
  omega

/-- A relocated number or integer template. -/
theorem ob {x' x k : ℕ} (h : x' ≤ x + K * k) : Rl K S x' x k := by
  unfold Rl
  have := le_mulA K S x
  omega

/-- A product by a bound `v` of a count with relocated templates (`c ≥ 1`). -/
theorem mul {v₁ v₂ x₁ x₂ k c : ℕ} (hv : v₁ ≤ v₂) (hx : x₁ ≤ x₂ + K * k) (hk : k ≤ S) (hc : 1 ≤ c) :
    Rl K S (v₁ * (x₁ + c)) (v₂ * (x₂ + c)) 0 := by
  unfold Rl
  have h1 : K * k ≤ K * S := Nat.mul_le_mul_left K hk
  have h2 : K * S ≤ K * S * (x₂ + c) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : x₁ + c ≤ (K * S + 1) * (x₂ + c) := by
    have e : (K * S + 1) * (x₂ + c) = K * S * (x₂ + c) + (x₂ + c) := by ring
    omega
  calc v₁ * (x₁ + c) ≤ v₂ * ((K * S + 1) * (x₂ + c)) := Nat.mul_le_mul hv h3
    _ = (K * S + 1) * (v₂ * (x₂ + c)) + K * 0 := by ring

/-- A loop: the bound of its count times its body plus one. -/
theorem loop {v₁ v₂ x₁ X s : ℕ} (hv : v₁ ≤ v₂) (hx : x₁ ≤ (K * S + 1) * X + K * s) (hs : s ≤ S) :
    Rl K S (v₁ * (x₁ + 1)) (v₂ * (X + 1)) 0 := by
  unfold Rl
  have h := loop_step hv hx hs
  calc v₁ * (x₁ + 1) ≤ v₂ * ((K * S + 1) * (X + 1)) := h
    _ = (K * S + 1) * (v₂ * (X + 1)) + K * 0 := by ring

end Rl

/-! ### The constructors -/

section Main

variable {R : Rel} {K : ℕ} {E E' : Env} {bctx₀ : List ℕ} (hK : ObK R K) (hV : VbView R E bctx₀ E') (S : ℕ)
include hK hV

omit hV in
theorem ne_rl (e : NE) : Rl K S (RelT.NE.rel R e).ob e.ob (nsz e) := Rl.ob (RelOb.NE.ob_rel hK e)

omit hV in
theorem ze_rl (z : ZE) : Rl K S (RelT.ZE.rel R z).ob z.ob (zsz z) := Rl.ob (RelOb.ZE.ob_rel hK z)

theorem AT.ob_rel : ∀ (a : AT) {b₁ b₂ : List ℕ}, asz a ≤ S → Bnd b₁ b₂ →
    Rl K S ((AT.rel R a).ob E (bctx₀ ++ b₁)) (a.ob E' b₂) (asz a)
  | .nil, _, _, _, _ => (Rl.const 0).mono (Nat.zero_le _)
  | .one x q, _, _, _, _ => by
    refine (((ne_rl hK S x).add (ne_rl hK S q)).add (Rl.const 1)).mono ?_
    simp only [asz]; omega
  | .app a c, _, _, hs, hB => by
    simp only [asz] at hs
    refine ((AT.ob_rel a (by omega) hB).add (AT.ob_rel c (by omega) hB)).mono ?_
    simp only [asz]; omega
  | .ofFn k x q, _, _, hs, hB => by
    simp only [asz] at hs
    have hx := RelOb.NE.ob_rel hK x
    have hq := RelOb.NE.ob_rel hK q
    refine ((ne_rl hK S k).add (Rl.mul (NE.vb_rel hV k hB) (k := nsz x + nsz q) (by rw [Nat.mul_add]; omega)
      (by omega) le_rfl)).mono ?_
    simp only [asz]; omega
  | .loop k a, b₁, b₂, hs, hB => by
    simp only [asz] at hs
    have hv := NE.vb_rel hV k hB
    have h2 := AT.ob_rel a (b₁ := b₁ ++ [(RelT.NE.rel R k).vb E (bctx₀ ++ b₁)]) (b₂ := b₂ ++ [k.vb E' b₂])
      (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    refine ((ne_rl hK S k).add (Rl.loop hv h2 (show asz a ≤ S by omega))).mono ?_
    simp only [asz]; omega
  | .loopIf k c a, b₁, b₂, hs, hB => by
    simp only [asz] at hs
    have hv := NE.vb_rel hV k hB
    have h2 := AT.ob_rel a (b₁ := b₁ ++ [(RelT.NE.rel R k).vb E (bctx₀ ++ b₁)]) (b₂ := b₂ ++ [k.vb E' b₂])
      (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h3 := ((ze_rl hK S c).add h2).add (Rl.const 1)
    refine ((ne_rl hK S k).add (Rl.loop hv h3 (show zsz c + asz a + 0 ≤ S by omega))).mono ?_
    simp only [asz]; omega

theorem G1.ob_rel {b₁ b₂ : List ℕ} (hB : Bnd b₁ b₂) : ∀ (g : G1), g1sz g ≤ S →
    Rl K S ((G1.rel R g).ob E (bctx₀ ++ b₁)) (g.ob E' b₂) (g1sz g)
  | .k0, _ => (Rl.const 1).mono (Nat.zero_le _)
  | .k1, _ => (Rl.const 1).mono (Nat.zero_le _)
  | .nt0, _ => (Rl.const 1).mono (Nat.zero_le _)
  | .an01, _ => (Rl.const 1).mono (Nat.zero_le _)
  | .anNt, _ => (Rl.const 2).mono (Nat.zero_le _)
  | .mx012, _ => (Rl.const 3).mono (Nat.zero_le _)
  | .mxNw, _ => (Rl.const 6).mono (Nat.zero_le _)
  | .eqC B x, _ => by
    have hv := NE.vb_rel hV B hB
    refine (((ne_rl hK S B).add (ne_rl hK S x)).add (Rl.of_le (show 3 * ((RelT.NE.rel R B).vb E
      (bctx₀ ++ b₁) + 1) ≤ 3 * (B.vb E' b₂ + 1) by omega))).mono ?_
    simp only [g1sz]; omega
  | .xorR k, _ => by
    have hv := NE.vb_rel hV k hB
    refine ((ne_rl hK S k).add (Rl.of_le (show (RelT.NE.rel R k).vb E (bctx₀ ++ b₁) + 1 ≤
      k.vb E' b₂ + 1 by omega))).mono ?_
    simp only [g1sz]; omega
  | .cand m, _ => by
    have hv := NE.vb_rel hV m hB
    refine ((ne_rl hK S m).add (Rl.of_le (show 3 * ((RelT.NE.rel R m).vb E (bctx₀ ++ b₁) + 1) ≤
      3 * (m.vb E' b₂ + 1) by omega))).mono ?_
    simp only [g1sz]; omega
  | .selS t, _ => by
    have hv := NE.vb_rel hV t hB
    refine ((ne_rl hK S t).add (Rl.of_le (show 2 * ((RelT.NE.rel R t).vb E (bctx₀ ++ b₁) + 1) ≤
      2 * (t.vb E' b₂ + 1) by omega))).mono ?_
    simp only [g1sz]; omega
  | .fsq m rt h, hs => by
    simp only [g1sz] at hs
    have hv := NE.vb_rel hV m hB
    have hr := RelOb.ZE.ob_rel hK rt
    refine (((ne_rl hK S m).add (ne_rl hK S h)).add
      (Rl.mul (Nat.add_le_add_right hv 1) hr (by omega) (by norm_num))).mono ?_
    simp only [g1sz]; omega
  | .subsF B idx k c, hs => by
    simp only [g1sz] at hs
    have hvB := NE.vb_rel hV B hB
    have hvk := NE.vb_rel hV k hB
    have hc := RelOb.ZE.ob_rel hK c
    refine ((((ne_rl hK S B).add (ne_rl hK S idx)).add (ne_rl hK S k)).add
      (Rl.mul (Nat.add_le_add_right hvk 1) (k := zsz c) (by omega) (by omega) le_rfl)).mono ?_
    simp only [g1sz]; omega
  | .lin c Kn cond, hs => by
    simp only [g1sz] at hs
    have hv := NE.vb_rel hV Kn hB
    have hc := RelOb.ZE.ob_rel hK cond
    refine (((ze_rl hK S c).add (ne_rl hK S Kn)).add
      (Rl.mul (Nat.add_le_add_right hv 1) hc (by omega) (by norm_num))).mono ?_
    simp only [g1sz]; omega
  | .norR m, _ => by
    have hv := NE.vb_rel hV m hB
    refine (((ne_rl hK S m).add (Rl.of_le (show 3 * ((RelT.NE.rel R m).vb E (bctx₀ ++ b₁) + 1) ≤
      3 * (m.vb E' b₂ + 1) by omega))).add (Rl.const 1)).mono ?_
    simp only [g1sz]; omega
  | .addsF e k c, hs => by
    simp only [g1sz] at hs
    have hve := NE.vb_rel hV e hB
    have hvk := NE.vb_rel hV k hB
    have hc := RelOb.ZE.ob_rel hK c
    refine (((((ne_rl hK S e).add (ne_rl hK S k)).add
      (Rl.mul (Nat.add_le_add_right hvk 1) (k := zsz c) (by omega) (by omega) le_rfl)).add
      (Rl.of_le (show 3 * ((RelT.NE.rel R e).vb E (bctx₀ ++ b₁) + 1) ≤ 3 * (e.vb E' b₂ + 1) by omega))).add
      (Rl.const 1)).mono ?_
    simp only [g1sz]; omega
  | .leC B x, _ => by
    have hv := NE.vb_rel hV B hB
    refine (((ne_rl hK S B).add (ne_rl hK S x)).add (Rl.of_le (show 10 * ((RelT.NE.rel R B).vb E
      (bctx₀ ++ b₁) + 2) ≤ 10 * (B.vb E' b₂ + 2) by omega))).mono ?_
    simp only [g1sz]; omega
  | .addNor e, _ => by
    have hv := NE.vb_rel hV e hB
    refine ((ne_rl hK S e).add (Rl.of_le (show 10 * ((RelT.NE.rel R e).vb E (bctx₀ ++ b₁) + 1) ≤
      10 * (e.vb E' b₂ + 1) by omega))).mono ?_
    simp only [g1sz]; omega
  | .andR k, _ => by
    have hv := NE.vb_rel hV k hB
    refine ((ne_rl hK S k).add (Rl.of_le (show (RelT.NE.rel R k).vb E (bctx₀ ++ b₁) + 1 ≤
      k.vb E' b₂ + 1 by omega))).mono ?_
    simp only [g1sz]; omega
  | .orR k, _ => by
    have hv := NE.vb_rel hV k hB
    refine ((ne_rl hK S k).add (Rl.of_le (show 3 * ((RelT.NE.rel R k).vb E (bctx₀ ++ b₁) + 1) ≤
      3 * (k.vb E' b₂ + 1) by omega))).mono ?_
    simp only [g1sz]; omega

theorem GC.ob_rel {b₁ b₂ : List ℕ} (hB : Bnd b₁ b₂) : ∀ (g : GC), gcsz g ≤ S →
    Rl K S ((GC.rel R g).ob E (bctx₀ ++ b₁)) (g.ob E' b₂) (gcsz g)
  | .nil, _ => (Rl.const 0).mono (Nat.zero_le _)
  | .fmul m rd, hs => by
    simp only [gcsz] at hs
    have hv := NE.vb_rel hV m hB
    have hr := RelOb.ZE.ob_rel hK rd
    have hv2 : 4 * ((RelT.NE.rel R m).vb E (bctx₀ ++ b₁) + 1) ^ 2 ≤ 4 * (m.vb E' b₂ + 1) ^ 2 := by gcongr
    refine ((ne_rl hK S m).add (Rl.mul hv2 hr (by omega) (by norm_num))).mono ?_
    simp only [gcsz]; omega
  | .faddMul m rd, hs => by
    simp only [gcsz] at hs
    have hv := NE.vb_rel hV m hB
    have hr := RelOb.ZE.ob_rel hK rd
    have hv2 : 4 * ((RelT.NE.rel R m).vb E (bctx₀ ++ b₁) + 1) ^ 2 ≤ 4 * (m.vb E' b₂ + 1) ^ 2 := by gcongr
    refine (((ne_rl hK S m).add (Rl.mul hv2 hr (by omega) (by norm_num))).add
      (Rl.of_le (Nat.add_le_add_right hv 1))).mono ?_
    simp only [gcsz]; omega
  | .incR B, _ => by
    have hv := NE.vb_rel hV B hB
    refine ((ne_rl hK S B).add (Rl.of_le (show 7 * ((RelT.NE.rel R B).vb E (bctx₀ ++ b₁) + 1) ≤
      7 * (B.vb E' b₂ + 1) by omega))).mono ?_
    simp only [gcsz]; omega
  | .negR e, _ => by
    have hv := NE.vb_rel hV e hB
    refine ((ne_rl hK S e).add (Rl.of_le (show 8 * ((RelT.NE.rel R e).vb E (bctx₀ ++ b₁) + 1) ≤
      8 * (e.vb E' b₂ + 1) by omega))).mono ?_
    simp only [gcsz]; omega
  | .sumExt B s l, _ => by
    have hvB := NE.vb_rel hV B hB
    have hvs := NE.vb_rel hV s hB
    have hp : ((RelT.NE.rel R s).vb E (bctx₀ ++ b₁) + 1) * (7 * ((RelT.NE.rel R B).vb E (bctx₀ ++ b₁) + 1)) ≤
        (s.vb E' b₂ + 1) * (7 * (B.vb E' b₂ + 1)) := by gcongr
    refine (((((ne_rl hK S B).add (ne_rl hK S s)).add (ne_rl hK S l)).add (Rl.of_le hp)).add
      (Rl.of_le (Nat.add_le_add_right hvB 1))).mono ?_
    simp only [gcsz]; omega

theorem YT.ob_rel : ∀ (t : YT) {b₁ b₂ : List ℕ}, ytsz t ≤ S → Bnd b₁ b₂ →
    Rl K S ((YT.rel R t).ob E (bctx₀ ++ b₁)) (t.ob E' b₂) (ytsz t)
  | .wd t, _, _, hs, hB => by
    simp only [ytsz] at hs
    exact (show Rl K S _ _ (tsz t) from RelOb.XT.ob_rel hK hV S t (by omega) hB).mono
      (by simp only [ytsz]; omega)
  | .bc1 a g, _, _, hs, hB => by
    simp only [ytsz] at hs
    refine (((AT.ob_rel hK hV S a (by omega) hB).add (G1.ob_rel hK hV S hB g (by omega))).add
      (Rl.const 1)).mono ?_
    simp only [ytsz]; omega
  | .bcE a g, _, _, hs, hB => by
    simp only [ytsz] at hs
    refine (((AT.ob_rel hK hV S a (by omega) hB).add (GC.ob_rel hK hV S hB g (by omega))).add
      (Rl.const 1)).mono ?_
    simp only [ytsz]; omega
  | .bcH a g h, _, _, hs, hB => by
    simp only [ytsz] at hs
    refine ((((AT.ob_rel hK hV S a (by omega) hB).add (GC.ob_rel hK hV S hB g (by omega))).add
      (ne_rl hK S h)).add (Rl.const 1)).mono ?_
    simp only [ytsz]; omega
  | .raw a k, _, _, hs, hB => by
    simp only [ytsz] at hs
    refine ((((AT.ob_rel hK hV S a (by omega) hB).add (ne_rl hK S k)).add
      (Rl.of_le (NE.vb_rel hV k hB))).add (Rl.const 1)).mono ?_
    simp only [ytsz]; omega
  | .ite _ x y a c, _, _, hs, hB => by
    simp only [ytsz] at hs
    refine (((((ne_rl hK S x).add (ne_rl hK S y)).add (Rl.const 1)).add
      (YT.ob_rel a (by omega) hB)).add (YT.ob_rel c (by omega) hB)).mono ?_
    simp only [ytsz]; omega

/-- **The operation count of a relocated program template**, by the constructors. -/
theorem YP.ob_rel_le : ∀ (q : YP) {b₁ b₂ : List ℕ}, ypsz q ≤ S → Bnd b₁ b₂ →
    (YP.rel R q).ob E (bctx₀ ++ b₁) ≤ (K * S + 1) * q.ob E' b₂ + K * ypsz q
  | .nil, _, _, _, _ => by simp only [YP.rel, YP.ob]; omega
  | .one t, _, _, hs, hB => by
    simp only [ypsz] at hs
    have h := (YT.ob_rel hK hV S t (by omega) hB).mono (show ytsz t ≤ ypsz (.one t) by simp only [ypsz]; omega)
    exact h
  | .app p q, _, _, hs, hB => by
    simp only [ypsz] at hs
    have h := (Rl.add (YP.ob_rel_le p (by omega) hB) (YP.ob_rel_le q (by omega) hB)).mono
      (show ypsz p + ypsz q ≤ ypsz (.app p q) by simp only [ypsz]; omega)
    exact h
  | .ofFn m t, b₁, b₂, hs, hB => by
    simp only [ypsz] at hs
    have hv := NE.vb_rel hV m hB
    have h2 := YT.ob_rel hK hV S t (b₁ := b₁ ++ [(RelT.NE.rel R m).vb E (bctx₀ ++ b₁)])
      (b₂ := b₂ ++ [m.vb E' b₂]) (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h := ((ne_rl hK S m).add (Rl.loop hv h2 (show ytsz t ≤ S by omega))).mono
      (show nsz m + 0 ≤ ypsz (.ofFn m t) by simp only [ypsz]; omega)
    exact h
  | .loop m q, b₁, b₂, hs, hB => by
    simp only [ypsz] at hs
    have hv := NE.vb_rel hV m hB
    have h2 := YP.ob_rel_le q (b₁ := b₁ ++ [(RelT.NE.rel R m).vb E (bctx₀ ++ b₁)])
      (b₂ := b₂ ++ [m.vb E' b₂]) (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h := ((ne_rl hK S m).add (Rl.loop hv h2 (show ypsz q ≤ S by omega))).mono
      (show nsz m + 0 ≤ ypsz (.loop m q) by simp only [ypsz]; omega)
    exact h
  | .letN a q, b₁, b₂, hs, hB => by
    simp only [ypsz] at hs
    have hv := NE.vb_rel hV a hB
    have h2 := YP.ob_rel_le q (b₁ := b₁ ++ [(RelT.NE.rel R a).vb E (bctx₀ ++ b₁)])
      (b₂ := b₂ ++ [a.vb E' b₂]) (by omega) (hB.snoc hv)
    rw [← List.append_assoc] at h2
    have h := ((ne_rl hK S a).add (h2 : Rl K S _ _ _)).mono
      (show nsz a + ypsz q ≤ ypsz (.letN a q) by simp only [ypsz]; omega)
    exact h

end Main

/-- **The relocated template at the top of the outer bounds**: `ob ≤ (K S + 1) · ob q E' [] + K S`. -/
theorem YP.ob_rel_nil {R : Rel} {K : ℕ} {E E' : Env} {bctx₀ : List ℕ} (hK : ObK R K)
    (hV : VbView R E bctx₀ E') (q : YP) {S : ℕ} (hs : ypsz q ≤ S) :
    (YP.rel R q).ob E bctx₀ ≤ (K * S + 1) * q.ob E' [] + K * S := by
  have h := YP.ob_rel_le hK hV S q (b₁ := []) (b₂ := []) hs Bnd.nil
  rw [List.append_nil] at h
  have := Nat.mul_le_mul_left K hs
  omega

end YGen

end Refined

end LinearQuerySynthesis
