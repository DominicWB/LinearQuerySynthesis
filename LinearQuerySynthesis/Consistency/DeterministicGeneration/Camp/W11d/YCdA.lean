import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YGatesE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Tools
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl

set_option autoImplicit false

/-!
# The bound pair of a template with Boolean blocks, `YP.cdA` and `ypLtV_of_cdA`

* `YP.cdA bcd q`: the word entries by `RT.XT.cdA`; an argument list by the pairs of its numbers (`AT.cdA`) and of
 its length (`AT.cdl`); a gadget call by the pairs of its numbers and tables (`G1.cdA`, `GC.cdA`) and of the
 sum of its numbers (`G1.cpv`, `GC.cpv`); a block by `wp`, the pair of `|args| + 16 (pv + 2)²`;
* `YP.gzs q`: the integer templates the gadgets and filters of `q` read (they are read at the index width:
 `ypLtV` puts them below `2^Zs`); `ZOK E M z`: `z` reads no parameter and only tables bounded by `M`;
* **`ypLtV_of_cdA`**: `ypLtV E Zs Zb ctx q` when the numbers of `E` are at most `Ms`, all of `E` at most `Mb ≥ Ms`,
 the integer templates of the gadgets `ZOK E Ms`, `bd Ms (q.cdA bcd) < 2^Zs` and `bd Mb (q.cdA bcd) < 2^Zb`;
 `ypLtV_of_cdA_nil` at the top, and `progRDY_cdA` / `progRDY_gzs` for the row-stage template.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open SLC Gen RT YC IBC.W12f

/-! ### Pairs -/

/-- The pair of a sum. -/
def padd (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 + y.1, max x.2 y.2)

/-- The pair of a product. -/
def pmul (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.1, x.2 + y.2)

/-- The pair of the wires of a block, `|args| + 16 (pv + 2)²`. -/
def wp (L P : ℕ × ℕ) : ℕ × ℕ := (L.1 + 16 * (P.1 + 2) ^ 2, max L.2 (2 * P.2))

theorem bd_padd {M : ℕ} (hM : 1 ≤ M) {a b : ℕ} {x y : ℕ × ℕ} (ha : a ≤ bd M x) (hb : b ≤ bd M y) :
    a + b ≤ bd M (padd x y) :=
  (Nat.add_le_add ha hb).trans (bd_add_le hM x y)

theorem bd_pmul (M : ℕ) {a b : ℕ} {x y : ℕ × ℕ} (ha : a ≤ bd M x) (hb : b ≤ bd M y) :
    a * b ≤ bd M (pmul x y) :=
  (Nat.mul_le_mul ha hb).trans (bd_mul_eq M x y).le

theorem bd_two (M : ℕ) (x : ℕ × ℕ) : 2 * bd M x = bd M (2 * x.1, x.2) := by
  unfold bd; ring

theorem bd_wp {M : ℕ} (hM : 1 ≤ M) {l p : ℕ} {L P : ℕ × ℕ} (hl : l ≤ bd M L) (hp : p ≤ bd M P) :
    l + 16 * (p + 2) ^ 2 ≤ bd M (wp L P) := by
  unfold wp bd at *
  have h1 : M ^ L.2 ≤ M ^ max L.2 (2 * P.2) := Nat.pow_le_pow_right hM (le_max_left _ _)
  have h2 : M ^ (2 * P.2) ≤ M ^ max L.2 (2 * P.2) := Nat.pow_le_pow_right hM (le_max_right _ _)
  have hx : 1 ≤ M ^ P.2 := Nat.one_le_pow _ _ hM
  have h3 : p + 2 ≤ (P.1 + 2) * M ^ P.2 := by nlinarith
  have h4 : (p + 2) ^ 2 ≤ (P.1 + 2) ^ 2 * M ^ (2 * P.2) := by
    calc (p + 2) ^ 2 ≤ ((P.1 + 2) * M ^ P.2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (P.1 + 2) ^ 2 * M ^ (2 * P.2) := by rw [mul_pow, ← pow_mul, Nat.mul_comm P.2 2]
  have h5 : L.1 * M ^ L.2 ≤ L.1 * M ^ max L.2 (2 * P.2) := Nat.mul_le_mul_left _ h1
  have h6 : 16 * (P.1 + 2) ^ 2 * M ^ (2 * P.2) ≤ 16 * (P.1 + 2) ^ 2 * M ^ max L.2 (2 * P.2) :=
    Nat.mul_le_mul_left _ h2
  have e : (L.1 + 16 * (P.1 + 2) ^ 2) * M ^ max L.2 (2 * P.2) =
      L.1 * M ^ max L.2 (2 * P.2) + 16 * (P.1 + 2) ^ 2 * M ^ max L.2 (2 * P.2) := by ring
  rw [e]
  nlinarith

/-! ### Integer templates read at the index width -/

/-- The tables an integer template reads. -/
def ztabs : ZE → List ℕ
  | .ofN _ => []
  | .prm _ => []
  | .tab t _ => [t]
  | .add a b => ztabs a ++ ztabs b
  | .sub a b => ztabs a ++ ztabs b
  | .mul a b => ztabs a ++ ztabs b
  | .ite _ _ _ a b => ztabs a ++ ztabs b

/-- The integer template reads no parameter `ez`. -/
def znp : ZE → Bool
  | .ofN _ => true
  | .prm _ => false
  | .tab _ _ => true
  | .add a b => znp a && znp b
  | .sub a b => znp a && znp b
  | .mul a b => znp a && znp b
  | .ite _ _ _ a b => znp a && znp b

/-- **The integer template `z` is narrow in `E` at `M`**: no parameter, every table it reads at most `M`. -/
def ZOK (E : Env) (M : ℕ) (z : ZE) : Prop := znp z = true ∧ ∀ t ∈ ztabs z, ∀ i, (E.tz t i).natAbs ≤ M


theorem zok_bin {E : Env} {M : ℕ} {a b : ZE} (hp : (znp a && znp b) = true)
    (ht : ∀ t ∈ ztabs a ++ ztabs b, ∀ i, (E.tz t i).natAbs ≤ M) : ZOK E M a ∧ ZOK E M b := by
  simp only [Bool.and_eq_true] at hp
  exact ⟨⟨hp.1, fun t h => ht t (List.mem_append_left _ h)⟩, ⟨hp.2, fun t h => ht t (List.mem_append_right _ h)⟩⟩

section Z

variable {E : Env} {M : ℕ} (hM : 1 ≤ M) (hE : (∀ i, E.en i ≤ M) ∧ ∀ t i, E.tn t i ≤ M) {ctx : List ℕ}
  {bcd : List (ℕ × ℕ)} (h : BndCD M ctx bcd)
include hM hE h

/-- The package's `ZE.eval_le_cd` with the bounds of the tables the template reads only. -/
theorem ZE.eval_le_cd' : ∀ z : ZE, ZOK E M z → (z.eval E ctx).natAbs ≤ bd M (z.cd bcd)
  | .ofN a, _ => by simpa [ZE.eval, ZE.cd] using NE.eval_le_cd hM hE h a
  | .prm _, hz => by simp [ZOK, znp] at hz
  | .tab t i, hz => by simpa [ZE.eval, ZE.cd, bd] using hz.2 t (by simp [ztabs]) (i.eval E ctx)
  | .add a b, hz => by
    obtain ⟨ha, hb⟩ := zok_bin hz.1 hz.2
    exact (Int.natAbs_add_le _ _).trans
      ((Nat.add_le_add (ZE.eval_le_cd' a ha) (ZE.eval_le_cd' b hb)).trans (bd_add_le hM _ _))
  | .sub a b, hz => by
    obtain ⟨ha, hb⟩ := zok_bin hz.1 hz.2
    exact (Int.natAbs_sub_le _ _).trans
      ((Nat.add_le_add (ZE.eval_le_cd' a ha) (ZE.eval_le_cd' b hb)).trans (bd_add_le hM _ _))
  | .mul a b, hz => by
    obtain ⟨ha, hb⟩ := zok_bin hz.1 hz.2
    simp only [ZE.eval, Int.natAbs_mul]
    exact (Nat.mul_le_mul (ZE.eval_le_cd' a ha) (ZE.eval_le_cd' b hb)).trans (bd_mul_eq M _ _).le
  | .ite c x y a b, hz => by
    obtain ⟨ha, hb⟩ := zok_bin hz.1 hz.2
    simp only [ZE.eval, ZE.cd, Cmp.sel]
    have := (max_le_max (ZE.eval_le_cd' a ha) (ZE.eval_le_cd' b hb)).trans (bd_max_le hM _ _)
    split
    · exact (le_max_left _ _).trans this
    · exact (le_max_right _ _).trans this

/-- The package's `ZE.lt_of_cdA` with the bounds of the tables the template reads only. -/
theorem ZE.lt_of_cdA' {Z : ℕ} : ∀ z : ZE, ZOK E M z → bd M (z.cdA bcd) < 2 ^ Z → z.Lt E ctx Z
  | .ofN a, _, hb => NE.lt_of_cdA hM hE h a hb
  | .prm _, hz, _ => by simp [ZOK, znp] at hz
  | .tab t i, hz, hb => by
    simp only [ZE.cdA] at hb
    have h1 : M ≤ bd M (pmax (1, 1) (i.cdA bcd)) := by
      have := bd_le_pmax_left hM (1, 1) (i.cdA bcd)
      simpa [bd] using this
    have h2 := bd_le_pmax_right hM (1, 1) (i.cdA bcd)
    have h3 := hz.2 t (by simp [ztabs]) (i.eval E ctx)
    exact ⟨NE.lt_of_cdA hM hE h i (by omega), by omega⟩
  | .add a b, hz, hb => by
    obtain ⟨ha, hb'⟩ := zok_bin hz.1 hz.2
    simp only [ZE.cdA] at hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hM hb
    obtain ⟨s3, s4⟩ := bd_pmax_lt hM s2
    exact ⟨ZE.lt_of_cdA' a ha s3, ZE.lt_of_cdA' b hb' s4,
      lt_of_le_of_lt (ZE.eval_le_cd' hM hE h (.add a b) hz) s1⟩
  | .sub a b, hz, hb => by
    obtain ⟨ha, hb'⟩ := zok_bin hz.1 hz.2
    simp only [ZE.cdA] at hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hM hb
    obtain ⟨s3, s4⟩ := bd_pmax_lt hM s2
    exact ⟨ZE.lt_of_cdA' a ha s3, ZE.lt_of_cdA' b hb' s4,
      lt_of_le_of_lt (ZE.eval_le_cd' hM hE h (.sub a b) hz) s1⟩
  | .mul a b, hz, hb => by
    obtain ⟨ha, hb'⟩ := zok_bin hz.1 hz.2
    simp only [ZE.cdA] at hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hM hb
    obtain ⟨s3, s4⟩ := bd_pmax_lt hM s2
    exact ⟨ZE.lt_of_cdA' a ha s3, ZE.lt_of_cdA' b hb' s4,
      lt_of_le_of_lt (ZE.eval_le_cd' hM hE h (.mul a b) hz) s1⟩
  | .ite c x y a b, hz, hb => by
    obtain ⟨ha, hb'⟩ := zok_bin hz.1 hz.2
    simp only [ZE.cdA] at hb
    obtain ⟨-, s2⟩ := bd_pmax_lt hM hb
    obtain ⟨s3, s4⟩ := bd_pmax_lt hM s2
    obtain ⟨s5, s6⟩ := bd_pmax_lt hM s4
    obtain ⟨s7, s8⟩ := bd_pmax_lt hM s6
    exact ⟨NE.lt_of_cdA hM hE h x s3, NE.lt_of_cdA hM hE h y s5, ZE.lt_of_cdA' a ha s7,
      ZE.lt_of_cdA' b hb' s8⟩

end Z

/-! ### The pairs of a template -/

/-- The pair of every number of an argument list. -/
def AT.cdA (bcd : List (ℕ × ℕ)) : AT → ℕ × ℕ
  | .nil => (0, 0)
  | .one x q => pmax (x.cdA bcd) (q.cdA bcd)
  | .app a c => pmax (AT.cdA bcd a) (AT.cdA bcd c)
  | .ofFn k x q => pmax (k.cdA bcd) (pmax (x.cdA (bcd ++ [k.cd bcd])) (q.cdA (bcd ++ [k.cd bcd])))
  | .loop k a => pmax (k.cdA bcd) (AT.cdA (bcd ++ [k.cd bcd]) a)
  | .loopIf k c a => pmax (k.cdA bcd) (pmax (c.cdA (bcd ++ [k.cd bcd])) (AT.cdA (bcd ++ [k.cd bcd]) a))

/-- The pair of the length of an argument list. -/
def AT.cdl (bcd : List (ℕ × ℕ)) : AT → ℕ × ℕ
  | .nil => (0, 0)
  | .one _ _ => (1, 0)
  | .app a c => padd (AT.cdl bcd a) (AT.cdl bcd c)
  | .ofFn k _ _ => k.cd bcd
  | .loop k a => pmul (k.cd bcd) (AT.cdl (bcd ++ [k.cd bcd]) a)
  | .loopIf k _ a => pmul (k.cd bcd) (AT.cdl (bcd ++ [k.cd bcd]) a)

/-- The integer templates an argument list reads (its filters). -/
def AT.gzs : AT → List ZE
  | .app a c => AT.gzs a ++ AT.gzs c
  | .loop _ a => AT.gzs a
  | .loopIf _ c a => c :: AT.gzs a
  | _ => []

/-- The pair of every number and table entry of a gadget call. -/
def G1.cdA (bcd : List (ℕ × ℕ)) : G1 → ℕ × ℕ
  | .eqC B x => pmax (B.cdA bcd) (x.cdA bcd)
  | .xorR k => k.cdA bcd
  | .cand m => m.cdA bcd
  | .selS t => t.cdA bcd
  | .fsq m rt h => pmax (m.cdA bcd) (pmax (h.cdA bcd) (rt.cdA (bcd ++ [m.cd bcd, m.cd bcd, h.cd bcd])))
  | .subsF B idx k c => pmax (B.cdA bcd) (pmax (idx.cdA bcd) (pmax (k.cdA bcd) (c.cdA (bcd ++ [k.cd bcd]))))
  | .lin c K cond => pmax (c.cdA bcd) (pmax (K.cdA bcd) (cond.cdA (bcd ++ [K.cd bcd])))
  | .norR m => m.cdA bcd
  | .addsF e k c => pmax (e.cdA bcd) (pmax (k.cdA bcd) (c.cdA (bcd ++ [k.cd bcd])))
  | .leC B x => pmax (B.cdA bcd) (x.cdA bcd)
  | .addNor e => e.cdA bcd
  | .andR k => k.cdA bcd
  | .orR k => k.cdA bcd
  | _ => (0, 0)

/-- The pair of the sum of the numbers of a gadget call. -/
def G1.cpv (bcd : List (ℕ × ℕ)) : G1 → ℕ × ℕ
  | .eqC B x => padd (B.cd bcd) (x.cd bcd)
  | .xorR k => k.cd bcd
  | .cand m => m.cd bcd
  | .selS t => t.cd bcd
  | .fsq m _ h => padd (m.cd bcd) (h.cd bcd)
  | .subsF B idx k _ => padd (padd (B.cd bcd) (idx.cd bcd)) (k.cd bcd)
  | .lin _ K _ => K.cd bcd
  | .norR m => m.cd bcd
  | .addsF e k _ => padd (e.cd bcd) (k.cd bcd)
  | .leC B x => padd (B.cd bcd) (x.cd bcd)
  | .addNor e => e.cd bcd
  | .andR k => k.cd bcd
  | .orR k => k.cd bcd
  | _ => (0, 0)

/-- The integer templates a gadget call reads. -/
def G1.gzs : G1 → List ZE
  | .fsq _ rt _ => [rt]
  | .subsF _ _ _ c => [c]
  | .lin c _ cond => [c, cond]
  | .addsF _ _ c => [c]
  | _ => []

/-- The pair of every number and table entry of a word gadget call. -/
def GC.cdA (bcd : List (ℕ × ℕ)) : GC → ℕ × ℕ
  | .nil => (0, 0)
  | .fmul m rd => pmax (m.cdA bcd) (rd.cdA (bcd ++ [(2 * (m.cd bcd).1, (m.cd bcd).2), m.cd bcd]))
  | .faddMul m rd => pmax (m.cdA bcd) (rd.cdA (bcd ++ [(2 * (m.cd bcd).1, (m.cd bcd).2), m.cd bcd]))
  | .incR B => B.cdA bcd
  | .negR e => e.cdA bcd
  | .sumExt B s l => pmax (B.cdA bcd) (pmax (s.cdA bcd) (l.cdA bcd))

/-- The pair of the sum of the numbers of a word gadget call. -/
def GC.cpv (bcd : List (ℕ × ℕ)) : GC → ℕ × ℕ
  | .nil => (0, 0)
  | .fmul m _ => m.cd bcd
  | .faddMul m _ => m.cd bcd
  | .incR B => B.cd bcd
  | .negR e => e.cd bcd
  | .sumExt B s l => padd (padd (B.cd bcd) (s.cd bcd)) (l.cd bcd)

/-- The integer templates a word gadget call reads. -/
def GC.gzs : GC → List ZE
  | .fmul _ rd => [rd]
  | .faddMul _ rd => [rd]
  | _ => []

/-- The pair of an entry. -/
def YT.cdA (bcd : List (ℕ × ℕ)) : YT → ℕ × ℕ
  | .wd t => t.cdA bcd
  | .bc1 a g => pmax (a.cdA bcd) (pmax (g.cdA bcd) (wp (a.cdl bcd) (g.cpv bcd)))
  | .bcE a g => pmax (a.cdA bcd) (pmax (g.cdA bcd) (wp (a.cdl bcd) (g.cpv bcd)))
  | .bcH a g h => pmax (a.cdA bcd) (pmax (g.cdA bcd) (pmax (h.cdA bcd) (wp (a.cdl bcd) (g.cpv bcd))))
  | .raw a k => pmax (a.cdA bcd) (pmax (k.cdA bcd) (padd (a.cdl bcd) (k.cd bcd)))
  | .ite _ x y a c => pmax (x.cdA bcd) (pmax (y.cdA bcd) (pmax (YT.cdA bcd a) (YT.cdA bcd c)))

/-- The integer templates an entry reads at the index width. -/
def YT.gzs : YT → List ZE
  | .wd _ => []
  | .bc1 a g => a.gzs ++ g.gzs
  | .bcE a g => a.gzs ++ g.gzs
  | .bcH a g _ => a.gzs ++ g.gzs
  | .raw a _ => a.gzs
  | .ite _ _ _ a c => YT.gzs a ++ YT.gzs c

/-- **The bound pair of a program template.** -/
def YP.cdA : List (ℕ × ℕ) → YP → ℕ × ℕ
  | _, .nil => (0, 0)
  | bcd, .one t => t.cdA bcd
  | bcd, .app p q => pmax (YP.cdA bcd p) (YP.cdA bcd q)
  | bcd, .ofFn m t => pmax (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
  | bcd, .loop m q => pmax (m.cdA bcd) (YP.cdA (bcd ++ [m.cd bcd]) q)
  | bcd, .letN a q => pmax (a.cdA bcd) (YP.cdA (bcd ++ [a.cd bcd]) q)

/-- **The integer templates a program template reads at the index width** (gadget tables and filters). -/
def YP.gzs : YP → List ZE
  | .nil => []
  | .one t => t.gzs
  | .app p q => YP.gzs p ++ YP.gzs q
  | .ofFn _ t => t.gzs
  | .loop _ q => YP.gzs q
  | .letN _ q => YP.gzs q

/-! ### The bound -/

section Main

variable {E : Env} {Ms Mb Zs Zb : ℕ} (hMs : 1 ≤ Ms) (hMb : Ms ≤ Mb)
  (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) (hEb : EnvB E Mb)

theorem AT.length_le_cdl (hMs : 1 ≤ Ms) (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) :
    ∀ (a : AT) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD Ms ctx bcd → (a.eval E ctx).length ≤ bd Ms (a.cdl bcd)
  | .nil, _, _, _ => Nat.zero_le _
  | .one _ _, _, _, _ => by simp [AT.eval, AT.cdl, bd]
  | .app a c, ctx, bcd, h => by
    simp only [AT.eval, AT.cdl, List.length_append]
    exact bd_padd hMs (AT.length_le_cdl hMs hEs a ctx bcd h) (AT.length_le_cdl hMs hEs c ctx bcd h)
  | .ofFn k _ _, ctx, bcd, h => by
    simp only [AT.eval, AT.cdl, List.length_map, List.length_range]
    exact NE.eval_le_cd hMs hEs h k
  | .loop k a, ctx, bcd, h => by
    have hk := NE.eval_le_cd hMs hEs h k
    have hf := flatMap_length_le (fun u => a.eval E (ctx ++ [u])) (bd Ms (a.cdl (bcd ++ [k.cd bcd])))
      (List.range (k.eval E ctx)) (fun u hu => AT.length_le_cdl hMs hEs a (ctx ++ [u]) (bcd ++ [k.cd bcd])
        (h.snoc ((List.mem_range.1 hu).le.trans hk)))
    simp only [List.length_range] at hf
    simp only [AT.eval, AT.cdl]
    exact hf.trans (bd_pmul Ms hk le_rfl)
  | .loopIf k c a, ctx, bcd, h => by
    have hk := NE.eval_le_cd hMs hEs h k
    have hf := flatMap_length_le (fun u => a.eval E (ctx ++ [u])) (bd Ms (a.cdl (bcd ++ [k.cd bcd])))
      ((List.range (k.eval E ctx)).filter fun u => decide (c.eval E (ctx ++ [u]) = 1))
      (fun u hu => AT.length_le_cdl hMs hEs a (ctx ++ [u]) (bcd ++ [k.cd bcd])
        (h.snoc ((List.mem_range.1 (List.mem_of_mem_filter hu)).le.trans hk)))
    have hl := List.length_filter_le (fun u => decide (c.eval E (ctx ++ [u]) = 1)) (List.range (k.eval E ctx))
    simp only [List.length_range] at hl
    simp only [AT.eval, AT.cdl]
    exact hf.trans (bd_pmul Ms (hl.trans hk) le_rfl)

theorem G1.pv_le (hMs : 1 ≤ Ms) (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) {ctx : List ℕ}
    {bcd : List (ℕ × ℕ)} (h : BndCD Ms ctx bcd) : ∀ g : G1, g.pv E ctx ≤ bd Ms (g.cpv bcd)
  | .eqC B x => bd_padd hMs (NE.eval_le_cd hMs hEs h B) (NE.eval_le_cd hMs hEs h x)
  | .xorR k => NE.eval_le_cd hMs hEs h k
  | .cand m => NE.eval_le_cd hMs hEs h m
  | .selS t => NE.eval_le_cd hMs hEs h t
  | .fsq m _ hh => bd_padd hMs (NE.eval_le_cd hMs hEs h m) (NE.eval_le_cd hMs hEs h hh)
  | .subsF B idx k _ => bd_padd hMs (bd_padd hMs (NE.eval_le_cd hMs hEs h B) (NE.eval_le_cd hMs hEs h idx))
      (NE.eval_le_cd hMs hEs h k)
  | .lin _ K _ => NE.eval_le_cd hMs hEs h K
  | .norR m => NE.eval_le_cd hMs hEs h m
  | .addsF e k _ => bd_padd hMs (NE.eval_le_cd hMs hEs h e) (NE.eval_le_cd hMs hEs h k)
  | .leC B x => bd_padd hMs (NE.eval_le_cd hMs hEs h B) (NE.eval_le_cd hMs hEs h x)
  | .addNor e => NE.eval_le_cd hMs hEs h e
  | .andR k => NE.eval_le_cd hMs hEs h k
  | .orR k => NE.eval_le_cd hMs hEs h k
  | .k0 => Nat.zero_le _
  | .k1 => Nat.zero_le _
  | .nt0 => Nat.zero_le _
  | .an01 => Nat.zero_le _
  | .anNt => Nat.zero_le _
  | .mx012 => Nat.zero_le _
  | .mxNw => Nat.zero_le _

theorem GC.pv_le (hMs : 1 ≤ Ms) (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) {ctx : List ℕ}
    {bcd : List (ℕ × ℕ)} (h : BndCD Ms ctx bcd) : ∀ g : GC, g.pv E ctx ≤ bd Ms (g.cpv bcd)
  | .nil => Nat.zero_le _
  | .fmul m _ => NE.eval_le_cd hMs hEs h m
  | .faddMul m _ => NE.eval_le_cd hMs hEs h m
  | .incR B => NE.eval_le_cd hMs hEs h B
  | .negR e => NE.eval_le_cd hMs hEs h e
  | .sumExt B s l => bd_padd hMs (bd_padd hMs (NE.eval_le_cd hMs hEs h B) (NE.eval_le_cd hMs hEs h s))
      (NE.eval_le_cd hMs hEs h l)

theorem atLtV_of_cdA (hMs : 1 ≤ Ms) (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) :
    ∀ (a : AT) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD Ms ctx bcd → (∀ z ∈ a.gzs, ZOK E Ms z) →
      bd Ms (a.cdA bcd) < 2 ^ Zs → atLtV E Zs ctx a
  | .nil, _, _, _, _, _ => trivial
  | .one x q, ctx, bcd, h, _, hs => by
    simp only [AT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    exact ⟨NE.lt_of_cdA hMs hEs h x s1, NE.lt_of_cdA hMs hEs h q s2⟩
  | .app a c, ctx, bcd, h, hz, hs => by
    simp only [AT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    exact ⟨atLtV_of_cdA hMs hEs a ctx bcd h (fun z hzm => hz z (List.mem_append_left _ hzm)) s1,
      atLtV_of_cdA hMs hEs c ctx bcd h (fun z hzm => hz z (List.mem_append_right _ hzm)) s2⟩
  | .ofFn k x q, ctx, bcd, h, _, hs => by
    simp only [AT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    refine ⟨NE.lt_of_cdA hMs hEs h k s1, fun u hu => ?_⟩
    have h' := h.snoc ((le_of_lt hu).trans (NE.eval_le_cd hMs hEs h k))
    exact ⟨NE.lt_of_cdA hMs hEs h' x s3, NE.lt_of_cdA hMs hEs h' q s4⟩
  | .loop k a, ctx, bcd, h, hz, hs => by
    simp only [AT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    refine ⟨NE.lt_of_cdA hMs hEs h k s1, fun u hu => ?_⟩
    exact atLtV_of_cdA hMs hEs a (ctx ++ [u]) (bcd ++ [k.cd bcd])
      (h.snoc ((le_of_lt hu).trans (NE.eval_le_cd hMs hEs h k))) hz s2
  | .loopIf k c a, ctx, bcd, h, hz, hs => by
    simp only [AT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    refine ⟨NE.lt_of_cdA hMs hEs h k s1, fun u hu => ?_⟩
    have h' := h.snoc ((le_of_lt hu).trans (NE.eval_le_cd hMs hEs h k))
    exact ⟨ZE.lt_of_cdA' hMs hEs h' c (hz c (by simp [AT.gzs])) s3,
      atLtV_of_cdA hMs hEs a (ctx ++ [u]) (bcd ++ [k.cd bcd]) h'
        (fun z hzm => hz z (by simp [AT.gzs, hzm])) s4⟩

theorem g1LtV_of_cdA (hMs : 1 ≤ Ms) (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) {ctx : List ℕ}
    {bcd : List (ℕ × ℕ)} (h : BndCD Ms ctx bcd) :
    ∀ g : G1, (∀ z ∈ g.gzs, ZOK E Ms z) → bd Ms (g.cdA bcd) < 2 ^ Zs → g1LtV E Zs ctx g
  | .eqC B x, _, hs => by
    simp only [G1.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    exact ⟨NE.lt_of_cdA hMs hEs h B s1, NE.lt_of_cdA hMs hEs h x s2⟩
  | .xorR k, _, hs => NE.lt_of_cdA hMs hEs h k hs
  | .cand m, _, hs => NE.lt_of_cdA hMs hEs h m hs
  | .selS t, _, hs => NE.lt_of_cdA hMs hEs h t hs
  | .fsq m rt hh, hz, hs => by
    simp only [G1.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    refine ⟨NE.lt_of_cdA hMs hEs h m s1, NE.lt_of_cdA hMs hEs h hh s3, fun u hu => ?_⟩
    have hu' := (le_of_lt hu).trans (NE.eval_le_cd hMs hEs h m)
    have h' := ((h.snoc hu').snoc hu').snoc (NE.eval_le_cd hMs hEs h hh)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h'
    exact ZE.lt_of_cdA' hMs hEs h' rt (hz rt (by simp [G1.gzs])) s4
  | .subsF B idx k c, hz, hs => by
    simp only [G1.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    obtain ⟨s5, s6⟩ := bd_pmax_lt hMs s4
    refine ⟨NE.lt_of_cdA hMs hEs h B s1, NE.lt_of_cdA hMs hEs h idx s3, NE.lt_of_cdA hMs hEs h k s5,
      fun u hu => ?_⟩
    exact ZE.lt_of_cdA' hMs hEs (h.snoc ((le_of_lt hu).trans (NE.eval_le_cd hMs hEs h k))) c
      (hz c (by simp [G1.gzs])) s6
  | .lin c K cond, hz, hs => by
    simp only [G1.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    refine ⟨ZE.lt_of_cdA' hMs hEs h c (hz c (by simp [G1.gzs])) s1, NE.lt_of_cdA hMs hEs h K s3,
      fun q hq => ?_⟩
    exact ZE.lt_of_cdA' hMs hEs (h.snoc ((le_of_lt hq).trans (NE.eval_le_cd hMs hEs h K))) cond
      (hz cond (by simp [G1.gzs])) s4
  | .norR m, _, hs => NE.lt_of_cdA hMs hEs h m hs
  | .addsF e k c, hz, hs => by
    simp only [G1.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    refine ⟨NE.lt_of_cdA hMs hEs h e s1, NE.lt_of_cdA hMs hEs h k s3, fun u hu => ?_⟩
    exact ZE.lt_of_cdA' hMs hEs (h.snoc ((le_of_lt hu).trans (NE.eval_le_cd hMs hEs h k))) c
      (hz c (by simp [G1.gzs])) s4
  | .leC B x, _, hs => by
    simp only [G1.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    exact ⟨NE.lt_of_cdA hMs hEs h B s1, NE.lt_of_cdA hMs hEs h x s2⟩
  | .addNor e, _, hs => NE.lt_of_cdA hMs hEs h e hs
  | .andR k, _, hs => NE.lt_of_cdA hMs hEs h k hs
  | .orR k, _, hs => NE.lt_of_cdA hMs hEs h k hs
  | .k0, _, _ => trivial
  | .k1, _, _ => trivial
  | .nt0, _, _ => trivial
  | .an01, _, _ => trivial
  | .anNt, _, _ => trivial
  | .mx012, _, _ => trivial
  | .mxNw, _, _ => trivial

theorem gcLtV_of_cdA (hMs : 1 ≤ Ms) (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) {ctx : List ℕ}
    {bcd : List (ℕ × ℕ)} (h : BndCD Ms ctx bcd) :
    ∀ g : GC, (∀ z ∈ g.gzs, ZOK E Ms z) → bd Ms (g.cdA bcd) < 2 ^ Zs → gcLtV E Zs ctx g
  | .nil, _, _ => trivial
  | .fmul m rd, hz, hs => by
    simp only [GC.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    refine ⟨NE.lt_of_cdA hMs hEs h m s1, fun d hd hh hhl => ?_⟩
    have hm := NE.eval_le_cd hMs hEs h m
    have hd' : d ≤ bd Ms (2 * (m.cd bcd).1, (m.cd bcd).2) := by rw [← bd_two]; omega
    have h' := (h.snoc hd').snoc ((le_of_lt hhl).trans hm)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h'
    exact ZE.lt_of_cdA' hMs hEs h' rd (hz rd (by simp [GC.gzs])) s2
  | .faddMul m rd, hz, hs => by
    simp only [GC.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    refine ⟨NE.lt_of_cdA hMs hEs h m s1, fun d hd hh hhl => ?_⟩
    have hm := NE.eval_le_cd hMs hEs h m
    have hd' : d ≤ bd Ms (2 * (m.cd bcd).1, (m.cd bcd).2) := by rw [← bd_two]; omega
    have h' := (h.snoc hd').snoc ((le_of_lt hhl).trans hm)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h'
    exact ZE.lt_of_cdA' hMs hEs h' rd (hz rd (by simp [GC.gzs])) s2
  | .incR B, _, hs => NE.lt_of_cdA hMs hEs h B hs
  | .negR e, _, hs => NE.lt_of_cdA hMs hEs h e hs
  | .sumExt B s l, _, hs => by
    simp only [GC.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    exact ⟨NE.lt_of_cdA hMs hEs h B s1, NE.lt_of_cdA hMs hEs h s s3, NE.lt_of_cdA hMs hEs h l s4⟩

include hMs hMb hEs hEb

theorem ytLtV_of_cdA : ∀ (t : YT) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD Ms ctx bcd →
    (∀ z ∈ t.gzs, ZOK E Ms z) → bd Ms (t.cdA bcd) < 2 ^ Zs → bd Mb (t.cdA bcd) < 2 ^ Zb → ytLtV E Zs Zb ctx t
  | .wd t, ctx, bcd, h, _, hs, hb => xtLtV_of_cdA hMs hMb hEs hEb t ctx bcd h hs hb
  | .bc1 a g, ctx, bcd, h, hz, hs, _ => by
    simp only [YT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    refine ⟨atLtV_of_cdA hMs hEs a ctx bcd h (fun z hzm => hz z (List.mem_append_left _ hzm)) s1,
      g1LtV_of_cdA hMs hEs h g (fun z hzm => hz z (List.mem_append_right _ hzm)) s3, ?_⟩
    exact lt_of_le_of_lt (bd_wp hMs (AT.length_le_cdl hMs hEs a ctx bcd h) (G1.pv_le hMs hEs h g)) s4
  | .bcE a g, ctx, bcd, h, hz, hs, _ => by
    simp only [YT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    refine ⟨atLtV_of_cdA hMs hEs a ctx bcd h (fun z hzm => hz z (List.mem_append_left _ hzm)) s1,
      gcLtV_of_cdA hMs hEs h g (fun z hzm => hz z (List.mem_append_right _ hzm)) s3, ?_⟩
    exact lt_of_le_of_lt (bd_wp hMs (AT.length_le_cdl hMs hEs a ctx bcd h) (GC.pv_le hMs hEs h g)) s4
  | .bcH a g hh, ctx, bcd, h, hz, hs, _ => by
    simp only [YT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    obtain ⟨s5, s6⟩ := bd_pmax_lt hMs s4
    refine ⟨atLtV_of_cdA hMs hEs a ctx bcd h (fun z hzm => hz z (List.mem_append_left _ hzm)) s1,
      gcLtV_of_cdA hMs hEs h g (fun z hzm => hz z (List.mem_append_right _ hzm)) s3,
      NE.lt_of_cdA hMs hEs h hh s5, ?_⟩
    exact lt_of_le_of_lt (bd_wp hMs (AT.length_le_cdl hMs hEs a ctx bcd h) (GC.pv_le hMs hEs h g)) s6
  | .raw a k, ctx, bcd, h, hz, hs, _ => by
    simp only [YT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    exact ⟨atLtV_of_cdA hMs hEs a ctx bcd h hz s1, NE.lt_of_cdA hMs hEs h k s3,
      lt_of_le_of_lt (bd_padd hMs (AT.length_le_cdl hMs hEs a ctx bcd h) (NE.eval_le_cd hMs hEs h k)) s4⟩
  | .ite _ x y a c, ctx, bcd, h, hz, hs, hb => by
    simp only [YT.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    obtain ⟨s5, s6⟩ := bd_pmax_lt hMs s4
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    obtain ⟨-, b4⟩ := bd_pmax_lt (hMs.trans hMb) b2
    obtain ⟨b5, b6⟩ := bd_pmax_lt (hMs.trans hMb) b4
    exact ⟨NE.lt_of_cdA hMs hEs h x s1, NE.lt_of_cdA hMs hEs h y s3,
      ytLtV_of_cdA a ctx bcd h (fun z hzm => hz z (List.mem_append_left _ hzm)) s5 b5,
      ytLtV_of_cdA c ctx bcd h (fun z hzm => hz z (List.mem_append_right _ hzm)) s6 b6⟩

/-- **The two-width bound of a template with Boolean blocks from its bound pair.** -/
theorem ypLtV_of_cdA : ∀ (q : YP) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD Ms ctx bcd →
    (∀ z ∈ q.gzs, ZOK E Ms z) → bd Ms (q.cdA bcd) < 2 ^ Zs → bd Mb (q.cdA bcd) < 2 ^ Zb → ypLtV E Zs Zb ctx q
  | .nil, _, _, _, _, _, _ => trivial
  | .one t, ctx, bcd, h, hz, hs, hb => ytLtV_of_cdA hMs hMb hEs hEb t ctx bcd h hz hs hb
  | .app p q, ctx, bcd, h, hz, hs, hb => by
    simp only [YP.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨b1, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    exact ⟨ypLtV_of_cdA p ctx bcd h (fun z hzm => hz z (List.mem_append_left _ hzm)) s1 b1,
      ypLtV_of_cdA q ctx bcd h (fun z hzm => hz z (List.mem_append_right _ hzm)) s2 b2⟩
  | .ofFn m t, ctx, bcd, h, hz, hs, hb => by
    simp only [YP.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    refine ⟨NE.lt_of_cdA hMs hEs h m s1, fun u hu => ?_⟩
    exact ytLtV_of_cdA hMs hMb hEs hEb t (ctx ++ [u]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hu).trans (NE.eval_le_cd hMs hEs h m))) hz s2 b2
  | .loop m q, ctx, bcd, h, hz, hs, hb => by
    simp only [YP.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    refine ⟨NE.lt_of_cdA hMs hEs h m s1, fun u hu => ?_⟩
    exact ypLtV_of_cdA q (ctx ++ [u]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hu).trans (NE.eval_le_cd hMs hEs h m))) hz s2 b2
  | .letN a q, ctx, bcd, h, hz, hs, hb => by
    simp only [YP.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    exact ⟨NE.lt_of_cdA hMs hEs h a s1, ypLtV_of_cdA q (ctx ++ [a.eval E ctx]) (bcd ++ [a.cd bcd])
      (h.snoc (NE.eval_le_cd hMs hEs h a)) hz s2 b2⟩

/-- **At the top** (`ctx = []`): the model's `LtY` from the bound pair. -/
theorem ypLtV_of_cdA_nil (q : YP) (hz : ∀ z ∈ q.gzs, ZOK E Ms z) (hs : bd Ms (q.cdA []) < 2 ^ Zs)
    (hb : bd Mb (q.cdA []) < 2 ^ Zb) : ypLtV E Zs Zb [] q :=
  ypLtV_of_cdA hMs hMb hEs hEb q [] [] (BndCD.nil Ms) hz hs hb

end Main

/-! ### Bound pairs of the Boolean-block templates -/

/-- **The bound pair of the row-stage template.** -/
theorem progRDY_cdA : YP.cdA [] RowDY.progRDY = (1030, 6) := by decide +kernel


/-- The gadgets of the row-stage template read no parameter and only the tables `5`–`8` (`rt`, `bn`, `ca`,
`cm` of the decoders, relocated by `relDD`). -/
theorem progRDY_gzs : ∀ z ∈ RowDY.progRDY.gzs, znp z = true ∧ ∀ t ∈ ztabs z, 5 ≤ t ∧ t ≤ 8 := by
  decide +kernel

/-- **The two-width bound of the row-stage template**: numbers of `E` at most `Ms`, all of `E` at most
`Mb ≥ Ms`, the tables `5`–`8` at most `Ms`, `1030 Ms⁶ < 2^Zs`, `1030 Mb⁶ < 2^Zb`. -/
theorem progRDY_ltV {E : Env} {Ms Mb Zs Zb : ℕ} (hMs : 1 ≤ Ms) (hMb : Ms ≤ Mb)
    (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) (hEb : EnvB E Mb)
    (hz : ∀ t, 5 ≤ t → t ≤ 8 → ∀ i, (E.tz t i).natAbs ≤ Ms)
    (hs : 1030 * Ms ^ 6 < 2 ^ Zs) (hb : 1030 * Mb ^ 6 < 2 ^ Zb) : ypLtV E Zs Zb [] RowDY.progRDY := by
  refine ypLtV_of_cdA_nil hMs hMb hEs hEb RowDY.progRDY (fun z hzm => ?_) ?_ ?_
  · obtain ⟨h1, h2⟩ := progRDY_gzs z hzm
    exact ⟨h1, fun t ht i => hz t (h2 t ht).1 (h2 t ht).2 i⟩
  · rw [progRDY_cdA]; exact hs
  · rw [progRDY_cdA]; exact hb

end YGen

end Refined

namespace IBC

namespace D11G

open Gen Refined Refined.RT Refined.YGen


end D11G

end IBC

end LinearQuerySynthesis
