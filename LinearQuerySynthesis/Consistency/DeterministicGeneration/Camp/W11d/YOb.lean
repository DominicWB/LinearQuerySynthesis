import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.RelOb

set_option autoImplicit false

/-!
# The operation count `ob` of a template with Boolean blocks

The analog of the package's `RT.XP.ob` (the operation count of a word template, its loops bounded through
`vb`) for the templates `YP` of `YTmpl`:

* number and integer templates count as in `RT` (`NE.ob`, `ZE.ob`); a loop multiplies the count of its body
 by the bound `vb` of its count (argument lists `AT.ofFn`, `AT.loop`, `AT.loopIf`, `YP.ofFn`, `YP.loop`);
* **a gadget call** (`G1`, `GC`) counts its parameters and a **work bound**: a polynomial in the bounds of its
 parameters that bounds its gates (the gadget lengths) and the table reads of its loops (`fsqL` reads
 `rt u u h` at `u < m`, `fmulL` reads `rd d h` at `d < 2m - 1`, `h < m`, `linL` and the filters of `subsF`,
 `addsF` read their tables once per index), at most `10` per gate;
* `YT.wd`: the word entry's `XT.ob`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open Gen RT RelOb

/-! ### The operation counts -/

namespace AT

/-- The operations of an argument list. -/
def ob (E : Env) : List ℕ → AT → ℕ
  | _, nil => 0
  | _, one x q => x.ob + q.ob + 1
  | b, app a c => a.ob E b + c.ob E b
  | b, ofFn k x q => k.ob + k.vb E b * (x.ob + q.ob + 1)
  | b, loop k a => k.ob + k.vb E b * (a.ob E (b ++ [k.vb E b]) + 1)
  | b, loopIf k c a => k.ob + k.vb E b * (c.ob + a.ob E (b ++ [k.vb E b]) + 1 + 1)

end AT

namespace G1

/-- **The operations of a gadget call with one output**: its parameters and its work bound. -/
def ob (E : Env) (b : List ℕ) : G1 → ℕ
  | k0 => 1
  | k1 => 1
  | nt0 => 1
  | an01 => 1
  | anNt => 2
  | mx012 => 3
  | mxNw => 6
  | eqC B x => B.ob + x.ob + 3 * (B.vb E b + 1)
  | xorR k => k.ob + (k.vb E b + 1)
  | cand m => m.ob + 3 * (m.vb E b + 1)
  | selS t => t.ob + 2 * (t.vb E b + 1)
  | fsq m rt h => m.ob + h.ob + (m.vb E b + 1) * (rt.ob + 2)
  | subsF B idx k c => B.ob + idx.ob + k.ob + (k.vb E b + 1) * (c.ob + 7 * (B.vb E b + 1) + 1)
  | lin c K cond => c.ob + K.ob + (K.vb E b + 1) * (cond.ob + 2)
  | norR m => m.ob + 3 * (m.vb E b + 1) + 1
  | addsF e k c => e.ob + k.ob + (k.vb E b + 1) * (c.ob + 6 * (e.vb E b + 1) + 1) + 3 * (e.vb E b + 1) + 1
  | leC B x => B.ob + x.ob + 10 * (B.vb E b + 2)
  | addNor e => e.ob + 10 * (e.vb E b + 1)
  | andR k => k.ob + (k.vb E b + 1)
  | orR k => k.ob + 3 * (k.vb E b + 1)

end G1

namespace GC

/-- **The operations of a gadget call with an output word**: its parameters and its work bound. -/
def ob (E : Env) (b : List ℕ) : GC → ℕ
  | nil => 0
  | fmul m rd => m.ob + 4 * (m.vb E b + 1) ^ 2 * (rd.ob + 3)
  | faddMul m rd => m.ob + 4 * (m.vb E b + 1) ^ 2 * (rd.ob + 3) + (m.vb E b + 1)
  | incR B => B.ob + 7 * (B.vb E b + 1)
  | negR e => e.ob + 8 * (e.vb E b + 1)
  | sumExt B s l => B.ob + s.ob + l.ob + (s.vb E b + 1) * (7 * (B.vb E b + 1)) + (B.vb E b + 1)

end GC

namespace YT

/-- The operations of an entry. -/
def ob (E : Env) : List ℕ → YT → ℕ
  | b, wd t => t.ob E b
  | b, bc1 a g => a.ob E b + g.ob E b + 1
  | b, bcE a g => a.ob E b + g.ob E b + 1
  | b, bcH a g h => a.ob E b + g.ob E b + h.ob + 1
  | b, raw a k => a.ob E b + k.ob + k.vb E b + 1
  | b, ite _ x y a c => x.ob + y.ob + 1 + a.ob E b + c.ob E b

end YT

namespace YP

/-- **The operations of a program template** (as `RT.XP.ob`). -/
def ob (E : Env) : List ℕ → YP → ℕ
  | _, nil => 0
  | b, one t => t.ob E b
  | b, app p q => p.ob E b + q.ob E b
  | b, ofFn m t => m.ob + m.vb E b * (t.ob E (b ++ [m.vb E b]) + 1)
  | b, loop m q => m.ob + m.vb E b * (q.ob E (b ++ [m.vb E b]) + 1)
  | b, letN a q => a.ob + q.ob E (b ++ [a.vb E b])

/-- **A word template keeps its operation count** as a template of entries `YE.x`. -/
theorem ofXP_ob (E : Env) : ∀ (q : XP) (b : List ℕ), (ofXP q).ob E b = q.ob E b
  | .nil, _ => rfl
  | .one _, _ => rfl
  | .app p q, b => by simp only [ofXP, ob, XP.ob, ofXP_ob E p b, ofXP_ob E q b]
  | .ofFn _ _, _ => rfl
  | .loop m q, b => by simp only [ofXP, ob, XP.ob, ofXP_ob E q]
  | .letN a q, b => by simp only [ofXP, ob, XP.ob, ofXP_ob E q]

theorem ob_app (E : Env) (b : List ℕ) (p q : YP) : (app p q).ob E b = p.ob E b + q.ob E b := rfl


end YP

/-! ### Monotonicity in the bounds -/

section Mono

variable {E E' : Env} (h : EnvLe E E')
include h

theorem AT.ob_mono : ∀ {b b' : List ℕ}, Bnd b b' → ∀ a : AT, a.ob E b ≤ a.ob E' b'
  | _, _, _, .nil => le_rfl
  | _, _, _, .one _ _ => le_rfl
  | _, _, hb, .app a c => Nat.add_le_add (AT.ob_mono hb a) (AT.ob_mono hb c)
  | _, _, hb, .ofFn k _ _ => Nat.add_le_add le_rfl (Nat.mul_le_mul (vb_mono h hb k) le_rfl)
  | _, _, hb, .loop k a => Nat.add_le_add le_rfl (Nat.mul_le_mul (vb_mono h hb k)
      (Nat.add_le_add (AT.ob_mono (hb.snoc (vb_mono h hb k)) a) le_rfl))
  | _, _, hb, .loopIf k _ a => Nat.add_le_add le_rfl (Nat.mul_le_mul (vb_mono h hb k)
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (AT.ob_mono (hb.snoc (vb_mono h hb k)) a))
        le_rfl) le_rfl))

theorem G1.ob_mono {b b' : List ℕ} (hb : Bnd b b') : ∀ g : G1, g.ob E b ≤ g.ob E' b'
  | .k0 => le_rfl
  | .k1 => le_rfl
  | .nt0 => le_rfl
  | .an01 => le_rfl
  | .anNt => le_rfl
  | .mx012 => le_rfl
  | .mxNw => le_rfl
  | .eqC B _ => by have := vb_mono h hb B; simp only [G1.ob]; omega
  | .xorR k => by have := vb_mono h hb k; simp only [G1.ob]; omega
  | .cand m => by have := vb_mono h hb m; simp only [G1.ob]; omega
  | .selS t => by have := vb_mono h hb t; simp only [G1.ob]; omega
  | .fsq m _ _ => by
    have := vb_mono h hb m
    simp only [G1.ob]
    gcongr
  | .subsF B _ k _ => by
    have h1 := vb_mono h hb B; have h2 := vb_mono h hb k
    simp only [G1.ob]
    gcongr
  | .lin _ K _ => by
    have := vb_mono h hb K
    simp only [G1.ob]
    gcongr
  | .norR m => by have := vb_mono h hb m; simp only [G1.ob]; omega
  | .addsF e k _ => by
    have h1 := vb_mono h hb e; have h2 := vb_mono h hb k
    simp only [G1.ob]
    gcongr
  | .leC B _ => by have := vb_mono h hb B; simp only [G1.ob]; omega
  | .addNor e => by have := vb_mono h hb e; simp only [G1.ob]; omega
  | .andR k => by have := vb_mono h hb k; simp only [G1.ob]; omega
  | .orR k => by have := vb_mono h hb k; simp only [G1.ob]; omega

theorem GC.ob_mono {b b' : List ℕ} (hb : Bnd b b') : ∀ g : GC, g.ob E b ≤ g.ob E' b'
  | .nil => le_rfl
  | .fmul m _ => by
    have := vb_mono h hb m
    simp only [GC.ob]
    gcongr
  | .faddMul m _ => by
    have := vb_mono h hb m
    simp only [GC.ob]
    gcongr
  | .incR B => by have := vb_mono h hb B; simp only [GC.ob]; omega
  | .negR e => by have := vb_mono h hb e; simp only [GC.ob]; omega
  | .sumExt B s _ => by
    have h1 := vb_mono h hb B; have h2 := vb_mono h hb s
    simp only [GC.ob]
    gcongr

theorem YT.ob_mono {b b' : List ℕ} (hb : Bnd b b') : ∀ t : YT, t.ob E b ≤ t.ob E' b'
  | .wd t => XT.ob_mono h hb t
  | .bc1 a g => by
    have := AT.ob_mono h hb a; have := G1.ob_mono h hb g
    simp only [YT.ob]; omega
  | .bcE a g => by
    have := AT.ob_mono h hb a; have := GC.ob_mono h hb g
    simp only [YT.ob]; omega
  | .bcH a g _ => by
    have := AT.ob_mono h hb a; have := GC.ob_mono h hb g
    simp only [YT.ob]; omega
  | .raw a k => by
    have := AT.ob_mono h hb a; have := vb_mono h hb k
    simp only [YT.ob]; omega
  | .ite _ _ _ a c => by
    have := YT.ob_mono hb a; have := YT.ob_mono hb c
    simp only [YT.ob]; omega

/-- **The operation count is monotone in the bounds.** -/
theorem YP.ob_mono : ∀ {b b' : List ℕ}, Bnd b b' → ∀ q : YP, q.ob E b ≤ q.ob E' b'
  | _, _, _, .nil => le_rfl
  | _, _, hb, .one t => YT.ob_mono h hb t
  | _, _, hb, .app p q => Nat.add_le_add (YP.ob_mono hb p) (YP.ob_mono hb q)
  | _, _, hb, .ofFn m t => Nat.add_le_add le_rfl (Nat.mul_le_mul (vb_mono h hb m)
      (Nat.add_le_add (YT.ob_mono h (hb.snoc (vb_mono h hb m)) t) le_rfl))
  | _, _, hb, .loop m q => Nat.add_le_add le_rfl (Nat.mul_le_mul (vb_mono h hb m)
      (Nat.add_le_add (YP.ob_mono (hb.snoc (vb_mono h hb m)) q) le_rfl))
  | _, _, hb, .letN a q => Nat.add_le_add le_rfl (YP.ob_mono (hb.snoc (vb_mono h hb a)) q)

end Mono

/-! ### Sizes (numbers of nodes) -/

/-- The nodes of an argument list. -/
def asz : AT → ℕ
  | .nil => 1
  | .one x q => nsz x + nsz q + 1
  | .app a c => asz a + asz c + 1
  | .ofFn k x q => nsz k + nsz x + nsz q + 1
  | .loop k a => nsz k + asz a + 1
  | .loopIf k c a => nsz k + zsz c + asz a + 1

/-- The nodes of a gadget call with one output. -/
def g1sz : G1 → ℕ
  | .eqC B x => nsz B + nsz x + 1
  | .xorR k => nsz k + 1
  | .cand m => nsz m + 1
  | .selS t => nsz t + 1
  | .fsq m rt h => nsz m + zsz rt + nsz h + 1
  | .subsF B idx k c => nsz B + nsz idx + nsz k + zsz c + 1
  | .lin c K cond => zsz c + nsz K + zsz cond + 1
  | .norR m => nsz m + 1
  | .addsF e k c => nsz e + nsz k + zsz c + 1
  | .leC B x => nsz B + nsz x + 1
  | .addNor e => nsz e + 1
  | .andR k => nsz k + 1
  | .orR k => nsz k + 1
  | _ => 1

/-- The nodes of a gadget call with an output word. -/
def gcsz : GC → ℕ
  | .nil => 1
  | .fmul m rd => nsz m + zsz rd + 1
  | .faddMul m rd => nsz m + zsz rd + 1
  | .incR B => nsz B + 1
  | .negR e => nsz e + 1
  | .sumExt B s l => nsz B + nsz s + nsz l + 1

/-- The nodes of an entry. -/
def ytsz : YT → ℕ
  | .wd t => tsz t + 1
  | .bc1 a g => asz a + g1sz g + 1
  | .bcE a g => asz a + gcsz g + 1
  | .bcH a g h => asz a + gcsz g + nsz h + 1
  | .raw a k => asz a + nsz k + 1
  | .ite _ x y a c => nsz x + nsz y + ytsz a + ytsz c + 1

/-- The nodes of a program template. -/
def ypsz : YP → ℕ
  | .nil => 1
  | .one t => ytsz t + 1
  | .app p q => ypsz p + ypsz q + 1
  | .ofFn m t => nsz m + ytsz t + 1
  | .loop m q => nsz m + ypsz q + 1
  | .letN a q => nsz a + ypsz q + 1

end YGen

end Refined

end LinearQuerySynthesis
