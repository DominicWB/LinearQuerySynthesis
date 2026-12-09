/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecBnd

set_option autoImplicit false

/-!
# The words of the decoder program stay in range

With `B u = |G u|`, every variable is bounded by `B` (`varsP_natAbs`), so a word is in range as soon
as `rbd B e < 2^{W-1}` (`allIn_nat`). The bounds of the gadgets then give:

* `CIn.colB_allIn`: the words of a column block, for `4 (t + m + 3)² < 2^{W-1}`;
* `RIn.rdB_allIn`: the words of a round; **`LIn.Lev_allIn`**: the words of the decoder of a grid
  point, for `128 (X_L + 2)² < 2^{W-1}`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC SLC.WExp

theorem varsP_natAbs (v : ℕ → ℤ) : ∀ e : WExp, VarsP (fun u => |v u| ≤ (v u).natAbs) e
  | .var u => (Int.abs_eq_natAbs (v u)).le
  | .cst _ => trivial
  | .add a b => ⟨varsP_natAbs v a, varsP_natAbs v b⟩
  | .sub a b => ⟨varsP_natAbs v a, varsP_natAbs v b⟩
  | .mul a b => ⟨varsP_natAbs v a, varsP_natAbs v b⟩
  | .sar a _ => varsP_natAbs v a

/-- **A word is in range when its bound for the actual values is.** -/
theorem allIn_nat {W : ℕ} {v : ℕ → ℤ} {e : WExp}
    (hb : ((rbd (fun u => (v u).natAbs) e : ℕ) : ℤ) < 2 ^ (W - 1)) : e.AllIn W v :=
  allIn_of_rbd (varsP_natAbs v e) hb

section Comb

variable {B : ℕ → ℕ} {R : ℕ}

/-- A pair of bounds. -/
def Bd (B : ℕ → ℕ) (e : WExp) (V R : ℕ) : Prop := vbd B e ≤ V ∧ rbd B e ≤ R

theorem Bd.var {u V R : ℕ} (h : B u ≤ V) (hVR : V ≤ R) : Bd B (var u) V R := ⟨h, h.trans hVR⟩

theorem Bd.cst {c : ℤ} {V R : ℕ} (h : c.natAbs ≤ V) (hVR : V ≤ R) : Bd B (cst c) V R :=
  ⟨h, h.trans hVR⟩

theorem Bd.add {a b : WExp} {Va Vb : ℕ} (ha : Bd B a Va R) (hb : Bd B b Vb R) (h : Va + Vb ≤ R) :
    Bd B (add a b) (Va + Vb) R :=
  ⟨Nat.add_le_add ha.1 hb.1, max_le (max_le ha.2 hb.2) ((Nat.add_le_add ha.1 hb.1).trans h)⟩

theorem Bd.sub {a b : WExp} {Va Vb : ℕ} (ha : Bd B a Va R) (hb : Bd B b Vb R) (h : Va + Vb ≤ R) :
    Bd B (sub a b) (Va + Vb) R :=
  ⟨Nat.add_le_add ha.1 hb.1, max_le (max_le ha.2 hb.2) ((Nat.add_le_add ha.1 hb.1).trans h)⟩

theorem Bd.mul {a b : WExp} {Va Vb : ℕ} (ha : Bd B a Va R) (hb : Bd B b Vb R) (h : Va * Vb ≤ R) :
    Bd B (mul a b) (Va * Vb) R :=
  ⟨Nat.mul_le_mul ha.1 hb.1, max_le (max_le ha.2 hb.2) ((Nat.mul_le_mul ha.1 hb.1).trans h)⟩

theorem Bd.mono {e : WExp} {V V' R R' : ℕ} (h : Bd B e V R) (hV : V ≤ V') (hR : R ≤ R') :
    Bd B e V' R' := ⟨h.1.trans hV, h.2.trans hR⟩

theorem Bd.sumF {n : ℕ} {f : ℕ → WExp} {V : ℕ} (h : ∀ i < n, Bd B (f i) V R) (hR : n * V ≤ R) :
    Bd B (sumF n f) (n * V) R := by
  have hv : vbd B (XC.sumF n f) ≤ n * V := vbd_sumF_le B n f fun i hi => (h i hi).1
  refine ⟨hv, rbd_sumF_le B n f (fun i hi => (h i hi).2) ?_⟩
  rw [← vbd_sumF]; exact hv.trans hR

theorem Bd.bitE {x : WExp} {V : ℕ} (b : ℕ) (h : Bd B x V R) (hR : 2 * V + 3 ≤ R) :
    Bd B (bitE x b) (2 * V + 3) R := by
  obtain ⟨h1, h2⟩ := bitE_bd B x b h.1 h.2
  exact ⟨h1, h2.trans (max_le le_rfl hR)⟩

theorem Bd.eqE {W : ℕ} {x y : WExp} {X : ℕ} (hx : Bd B x X R) (hy : Bd B y X R)
    (hW : (2 * X) * (2 * X) < 2 ^ (W - 1)) (hR : 4 * X * X + 2 ≤ R) : Bd B (eqE W x y) 2 R := by
  obtain ⟨h1, h2⟩ := eqE_bd B W x y hx.1 hy.1 hx.2 hy.2 hW
  exact ⟨h1, h2.trans (max_le le_rfl hR)⟩

theorem Bd.selX {f a b : WExp} {V : ℕ} (hf : Bd B f 1 R) (ha : Bd B a V R) (hb : Bd B b V R)
    (h2 : 2 ≤ R) (hR : 3 * V ≤ R) : Bd B (Refined.DecC.DPar.selX f a b) (3 * V) R := by
  obtain ⟨h1, h3⟩ := selX_bd B f a b hf.1 ha.1 hb.1 hf.2 ha.2 hb.2 h2
  exact ⟨h1, h3.trans (max_le le_rfl hR)⟩

theorem Bd.sar {x : WExp} {V : ℕ} (c : ℕ) (h : Bd B x V R) (hR : V / 2 ^ c + 1 ≤ R) :
    Bd B (sar x c) (V / 2 ^ c + 1) R := by
  have h1 : vbd B x / 2 ^ c ≤ V / 2 ^ c := Nat.div_le_div_right h.1
  exact ⟨Nat.add_le_add_right h1 1, max_le h.2 ((Nat.add_le_add_right h1 1).trans hR)⟩

end Comb

end XC

namespace DecC

open SLC SLC.WExp XC Gauss GaussO Decoder

theorem natAbs_ite (P : Prop) [Decidable P] : (if P then (1 : ℤ) else 0).natAbs ≤ 1 := by
  split_ifs <;> simp

theorem natAbs_bz {n : ℕ} (x : Fld n) (h : ℕ) : (GFB.bz n x h).natAbs ≤ 1 := by
  rcases GFB.bz01 x h with e | e <;> rw [e] <;> simp

namespace DPar

variable {D : DPar} {n : ℕ}

theorem rtB_of (hD : D.FOK n) : D.RtB := fun u v h => by rw [hD.hrt]; exact natAbs_bz _ _

namespace CIn

variable {t : ℕ} {pM : ℕ → ℕ → ℕ → ℕ} {pr c o : ℕ} {G : ℕ → ℤ} {st : RState t (t + 1) (Fld n)}
  (S : D.CIn n t pM pr c o G st)
include S

/-- The bound of the column block. -/
abbrev Rc (D : DPar) (t : ℕ) : ℕ := 4 * (t + D.m + 3) * (t + D.m + 3)

theorem hM1 (x : Fin t) (y : Fin (t + 1)) {h : ℕ} (hh : h < D.m) : (G (pM x y h)).natAbs ≤ 1 := by
  rw [S.hM x y h hh]; exact natAbs_bz _ _

omit S in
theorem nb (x : ℤ) (h : x = 0 ∨ x = 1) : x.natAbs ≤ 1 := by rcases h with h | h <;> rw [h] <;> simp

theorem bIs (x : ℕ) (hx : x < t) : (G (o + x)).natAbs ≤ 1 := nb _ (S.isr01 ⟨x, hx⟩)
theorem bGe (x : ℕ) (hx : x < t) : (G (oGe t o + x)).natAbs ≤ 1 := by
  rw [S.ge_val ⟨x, hx⟩]; exact natAbs_ite _
theorem bCa (x : ℕ) (hx : x < t) : (G (oCa t o + x)).natAbs ≤ 1 := by
  rw [S.cand_val ⟨x, hx⟩]; exact natAbs_ite _
theorem bNp (x : ℕ) (hx : x ≤ t) : (G (oNp t o + x)).natAbs ≤ 1 := by
  rw [S.np_val x hx]; exact natAbs_ite _
theorem bFs (x : ℕ) (hx : x < t) : (G (oFs t o + x)).natAbs ≤ 1 := nb _ (S.fs01 ⟨x, hx⟩)
theorem bFd : (G (oFd t o)).natAbs ≤ 1 := nb _ S.fd01
theorem bPR {y h : ℕ} (hy : y < t + 1) (hh : h < D.m) : (G (oPR t o + (y * D.m + h))).natAbs ≤ 1 := by
  have := S.pr_val ⟨y, hy⟩ hh; simp only at this; rw [this]; exact natAbs_bz _ _
theorem bRR {y h : ℕ} (hy : y < t + 1) (hh : h < D.m) : (G (D.oRR t o + (y * D.m + h))).natAbs ≤ 1 := by
  have := S.rr_val ⟨y, hy⟩ hh; simp only at this; rw [this]; exact natAbs_bz _ _
theorem bIv {k h : ℕ} (hk : k < 2 * D.m) (hh : h < D.m) : (G (D.oIv t o + (k * D.m + h))).natAbs ≤ 1 := by
  rw [S.iv_val k hk hh]; exact natAbs_bz _ _
theorem bNR {y h : ℕ} (hy : y < t + 1) (hh : h < D.m) : (G (D.oNR t o + (y * D.m + h))).natAbs ≤ 1 := by
  have := S.nr_val ⟨y, hy⟩ hh; simp only at this; rw [this]; exact natAbs_bz _ _
theorem bSr {x y h : ℕ} (hx : x < t) (hy : y < t + 1) (hh : h < D.m) :
    (G (D.oSr t o + (x * D.nM t + y * D.m + h))).natAbs ≤ 1 := by
  have := S.sr_val ⟨x, hx⟩ ⟨y, hy⟩ hh; simp only at this; rw [this]; exact natAbs_bz _ _
theorem bEl {x y h : ℕ} (hx : x < t) (hy : y < t + 1) (hh : h < D.m) :
    (G (D.oEl t o + (x * D.nM t + y * D.m + h))).natAbs ≤ 1 := by
  have := S.el_val ⟨x, hx⟩ ⟨y, hy⟩ hh; simp only at this; rw [this]; exact natAbs_bz _ _
theorem bpr : (G pr).natAbs ≤ t := by rw [S.hr]; simpa using S.hrt

omit S in
/-- Decoding the index of a matrix word. -/
theorem dec3' {w T m t : ℕ} (hw : w < t * (T * m)) :
    w / (T * m) < t ∧ w / m % T < T ∧ w % m < m ∧
      w = w / (T * m) * (T * m) + w / m % T * m + w % m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hw; simp at hw
    · exact h
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h] at hw; simp at hw
    · exact h
  refine ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt _ hT, Nat.mod_lt _ hm, ?_⟩
  have e1 := Nat.div_add_mod w (T * m)
  have e2 := Nat.div_add_mod (w % (T * m)) m
  have e3 : w % (T * m) / m = w / m % T := by
    rw [Nat.mul_comm T m, Nat.mod_mul_right_div_self]
  have e4 : w % (T * m) % m = w % m := Nat.mod_mul_left_mod w T m
  rw [e3, e4] at e2
  nlinarith

omit S in
theorem dec2' {w T m : ℕ} (hw : w < T * m) : w / m < T ∧ w % m < m ∧ w = w / m * m + w % m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hw; simp at hw
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt _ hm, (Nat.div_add_mod' w m).symm⟩

/-- **The words of the column block stay in range.** -/
theorem colB_allIn (hR : Rc D t < 2 ^ (D.W - 1)) : ∀ e ∈ D.colB t pM pr c o, e.AllIn D.W G := by
  have hRz : ((Rc D t : ℕ) : ℤ) < 2 ^ (D.W - 1) := by exact_mod_cast hR
  have hW2 : ∀ X ≤ t + D.m + 1, (2 * X) * (2 * X) < 2 ^ (D.W - 1) := fun X hX =>
    lt_of_le_of_lt (by unfold Rc; nlinarith) hR
  have hrt := rtB_of S.fok
  have big : ∀ k ≤ 2 * (D.m * D.m) + 5, k ≤ Rc D t := fun k hk => by unfold Rc; nlinarith
  have small : ∀ k ≤ 9 * (t + D.m + 3), k ≤ Rc D t := fun k hk => by unfold Rc; nlinarith
  have sq : 4 * (t + 1) * (t + 1) + 2 ≤ Rc D t := by unfold Rc; nlinarith
  have sqm : 4 * D.m * D.m + 2 ≤ Rc D t := by unfold Rc; nlinarith
  have hnM : D.nM t = (t + 1) * D.m := rfl
  have hnX : D.nX t = t * ((t + 1) * D.m) := rfl
  set B : ℕ → ℕ := fun u => (G u).natAbs with hB
  -- every entry is bounded by `Rc`
  suffices H : ∀ e ∈ D.colB t pM pr c o, rbd B e ≤ Rc D t from
    fun e he => allIn_nat (lt_of_le_of_lt (by exact_mod_cast H e he) hRz)
  intro e he
  unfold colB at he
  simp only [List.mem_append, List.mem_singleton, isrB, geB, candB, npB, fsB, prB, rrB, ivB, nrB,
    srB, elB, nwB, List.mem_ofFn] at he
  have v1 : ∀ u, B u ≤ 1 → Bd B (var u) 1 (Rc D t) := fun u h => Bd.var h (small 1 (by omega))
  have c1 : ∀ c' : ℤ, c'.natAbs ≤ 1 → Bd B (cst c') 1 (Rc D t) := fun c' h => Bd.cst h (small 1 (by omega))
  rcases he with ((((((((((((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | rfl) |
    ⟨w, rfl⟩) | ⟨w, rfl⟩) | ⟨w, rfl⟩) | ⟨w, rfl⟩) | ⟨w, rfl⟩) | ⟨w, rfl⟩) | ⟨w, rfl⟩) | rfl
  · -- `[x = r]`
    exact (Bd.eqE (X := t + 1) (Bd.var (show B pr ≤ t + 1 by have := S.bpr; simp only [hB]; omega)
      (small _ (by omega))) (Bd.cst (by simp; have := x.2; omega) (small _ (by omega)))
      (hW2 _ (by omega)) sq).2
  · -- `[r ≤ x]`
    exact (Bd.sumF (V := 1) (fun x' hx' => v1 _ (S.bIs x' (by have := x.2; omega)))
      (small _ (by have := x.2; omega))).2
  · -- candidates
    have hs : Bd B (sumF D.m fun h => var (pM x c h)) D.m (Rc D t) :=
      (Bd.sumF (V := 1) (fun h hh => v1 _ (S.hM1 x ⟨c, S.hc⟩ hh)) (small _ (by omega))).mono
        (by omega) le_rfl
    exact (Bd.mul (Bd.sub (c1 1 (by simp)) (Bd.eqE hs (Bd.cst (by simp) (small _ (by omega)))
      (hW2 _ (by omega)) sqm) (small _ (by omega)))
      (v1 _ (S.bGe x x.2)) (small _ (by omega))).2
  · -- no candidate below
    split_ifs with h0
    · exact (c1 1 (by simp)).2
    · have b1 : B (oNp t o + x - 1) ≤ 1 := by
        rw [show oNp t o + x - 1 = oNp t o + ((x : ℕ) - 1) by omega]; exact S.bNp _ (by omega)
      have b2 : B (oCa t o + x - 1) ≤ 1 := by
        rw [show oCa t o + x - 1 = oCa t o + ((x : ℕ) - 1) by omega]
        exact S.bCa _ (by have := x.2; omega)
      exact (Bd.mul (v1 _ b1) (Bd.sub (c1 1 (by simp)) (v1 _ b2) (small _ (by omega)))
        (small _ (by omega))).2
  · exact (Bd.mul (v1 _ (S.bCa x x.2)) (v1 _ (S.bNp x (by omega))) (small _ (by omega))).2
  · exact (Bd.sub (c1 1 (by simp)) (v1 _ (S.bNp t le_rfl)) (small _ (by omega))).2
  · -- pivot row
    obtain ⟨h1, h2, -⟩ := dec2' (show (w : ℕ) < (t + 1) * D.m from w.2)
    exact (Bd.sumF (V := 1) (fun x hx => Bd.mul (v1 _ (S.bFs x hx))
      (v1 _ (S.hM1 ⟨x, hx⟩ ⟨_, h1⟩ h2)) (small _ (by omega))) (small _ (by omega))).2
  · obtain ⟨h1, h2, -⟩ := dec2' (show (w : ℕ) < (t + 1) * D.m from w.2)
    exact (Bd.sumF (V := 1) (fun x hx => Bd.mul (v1 _ (S.bIs x hx))
      (v1 _ (S.hM1 ⟨x, hx⟩ ⟨_, h1⟩ h2)) (small _ (by omega))) (small _ (by omega))).2
  · -- the inverse chain
    have hw : (w : ℕ) < 2 * D.m * D.m := by have := w.2; linarith
    obtain ⟨h1, h2, -⟩ := dec2' hw
    by_cases h0 : (w : ℕ) / D.m = 0
    · rw [ite_eq_left h0]; exact (c1 _ (natAbs_ite _)).2
    · rw [ite_eq_right h0]
      have hk : 1 ≤ (w : ℕ) / D.m := Nat.pos_of_ne_zero h0
      have hprev : ∀ v < D.m, B (D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + v) ≤ 1 := fun v hv => by
        rw [Nat.add_assoc]; exact S.bIv (by omega) hv
      split_ifs
      · exact (D.mulE_bd B hrt _ hprev hprev).2.trans (big _ (by omega))
      · exact (D.mulE_bd B hrt _ hprev (fun v hv => by
          rw [Nat.add_assoc]; exact S.bPR S.hc hv)).2.trans (big _ (by omega))
  · -- normalised row
    obtain ⟨h1, h2, -⟩ := dec2' (show (w : ℕ) < (t + 1) * D.m from w.2)
    have hm1 : 1 ≤ D.m := by omega
    exact (D.mulE_bd B hrt _ (fun v hv => by rw [Nat.add_assoc]; exact S.bPR h1 hv)
      (fun v hv => by rw [Nat.add_assoc]; exact S.bIv (by omega) hv)).2.trans (big _ (by omega))
  · -- source rows
    obtain ⟨h1, h2, h3, -⟩ := dec3' (show (w : ℕ) < t * ((t + 1) * D.m) from w.2)
    have h4 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by
      rw [hnM]; exact Nat.mul_pos (by omega) (by omega))
    obtain ⟨g1, g2, g3⟩ := dec2' (show (w : ℕ) % D.nM t < (t + 1) * D.m from h4)
    exact (Bd.selX (v1 _ (S.bFs _ h1)) (v1 _ (by rw [g3]; exact S.bRR g1 g2))
      (v1 _ (S.hM1 ⟨_, h1⟩ ⟨_, h2⟩ h3)) (small _ (by omega)) (small _ (by omega))).2
  · -- eliminated rows
    obtain ⟨h1, h2, h3, h4⟩ := dec3' (show (w : ℕ) < t * ((t + 1) * D.m) from w.2)
    refine (D.addMulE_bd B hrt _ ?_ (fun u hu => ?_) (fun v hv => ?_)).trans (big _ le_rfl)
    · simp only [hB]; rw [h4]; exact S.bSr h1 h2 h3
    · rw [show D.oSr t o + (w : ℕ) / D.nM t * D.nM t + c * D.m + u =
        D.oSr t o + ((w : ℕ) / D.nM t * D.nM t + c * D.m + u) by ring]
      exact S.bSr h1 S.hc hu
    · rw [Nat.add_assoc]; exact S.bNR h2 hv
  · -- new matrix
    obtain ⟨h1, h2, h3, h4⟩ := dec3' (show (w : ℕ) < t * ((t + 1) * D.m) from w.2)
    have h5 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by
      rw [hnM]; exact Nat.mul_pos (by omega) (by omega))
    obtain ⟨g1, g2, g3⟩ := dec2' (show (w : ℕ) % D.nM t < (t + 1) * D.m from h5)
    have inner : Bd B (selX (var (o + (w : ℕ) / D.nM t)) (var (D.oNR t o + (w : ℕ) % D.nM t))
        (var (D.oEl t o + w))) 3 (Rc D t) :=
      (Bd.selX (V := 1) (v1 _ (S.bIs _ h1)) (v1 _ (by rw [g3]; exact S.bNR g1 g2))
        (v1 _ (by simp only [hB]; rw [h4]; exact S.bEl h1 h2 h3)) (small _ (by omega))
        (small _ (by omega)))
    exact (Bd.selX (V := 3) (v1 _ S.bFd) inner
      ((v1 _ (S.hM1 ⟨_, h1⟩ ⟨_, h2⟩ h3)).mono (by omega) le_rfl) (small _ (by omega))
      (small _ (by omega))).2
  · -- new pivot count
    exact (Bd.add (Bd.var (show B pr ≤ t by have := S.bpr; simp only [hB]; omega)
      (small _ (by omega))) (v1 _ S.bFd) (small _ (by omega))).2

end CIn

theorem mem_colsB (j o : ℕ) {e : WExp} : ∀ c', e ∈ D.colsB j o c' →
    ∃ c < c', e ∈ D.colB (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c)
  | 0, h => by simp [colsB] at h
  | c' + 1, h => by
    rw [colsB, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨c, hc, hm⟩ := mem_colsB j o c' h
      exact ⟨c, by omega, hm⟩
    · exact ⟨c', by omega, h⟩

namespace RIn

variable {j pw pd o : ℕ} {G : ℕ → ℤ} {w : BGrid D.L (fieldDeg n)} {d : VArr D.s}
  (S : D.RIn n j pw pd o G w d)
include S

/-- The bound of a round. -/
abbrev Rr (D : DPar) (X : ℕ) : ℕ := 4 * (X + D.L + D.m + 3) * (X + D.L + D.m + 3)

theorem hmn' : D.m = fieldDeg n := S.lok.fok.hm

/-- **The words of a round stay in range**, for inputs bounded by `X ≥ s`. -/
theorem rdB_allIn {X : ℕ} (hXs : D.s ≤ X)
    (hwv : ∀ u < D.L, ∀ h < D.m, (G (pw + u * D.m + h)).natAbs ≤ X)
    (hd2 : ∀ i < D.s, (G (pd + i)).natAbs + 2 ^ j ≤ X)
    (hR : Rr D X < 2 ^ (D.W - 1)) : ∀ e ∈ D.rdB j pw pd o, e.AllIn D.W G := by
  have hRz : ((Rr D X : ℕ) : ℤ) < 2 ^ (D.W - 1) := by exact_mod_cast hR
  have htL : D.tt j ≤ D.L := (min_le_right _ _).trans (Nat.div_le_self _ _)
  have hW2 : ∀ Y ≤ X + D.L + D.m + 1, (2 * Y) * (2 * Y) < 2 ^ (D.W - 1) := fun Y hY =>
    lt_of_le_of_lt (by unfold Rr; nlinarith) hR
  have hrt := rtB_of S.lok.fok
  have small : ∀ k ≤ 9 * (X + D.L + D.m + 3), k ≤ Rr D X := fun k hk => by unfold Rr; nlinarith
  have big : ∀ k ≤ 2 * (D.m * D.m) + 5, k ≤ Rr D X := fun k hk => by
    have : D.m * D.m ≤ (X + D.L + D.m + 3) * (X + D.L + D.m + 3) := Nat.mul_le_mul (by omega) (by omega)
    unfold Rr; nlinarith
  have sqm : 4 * D.m * D.m + 2 ≤ Rr D X := by unfold Rr; nlinarith
  have hsX : D.s * X ≤ X * X := Nat.mul_le_mul_right _ hXs
  set B : ℕ → ℕ := fun u => (G u).natAbs with hB
  have v1 : ∀ u, B u ≤ 1 → Bd B (var u) 1 (Rr D X) := fun u h => Bd.var h (small 1 (by omega))
  have c1 : ∀ c' : ℤ, c'.natAbs ≤ 1 → Bd B (cst c') 1 (Rr D X) := fun c' h => Bd.cst h (small 1 (by omega))
  -- the bits of the power sums and of the final matrix
  have bS : ∀ k, 1 ≤ k → k ≤ 2 * D.tt j → ∀ v < D.m, B (o + ((k - 1) * D.m + v)) ≤ 1 := fun k h1 h2 v hv => by
    simp only [hB]; rw [S.s_val k h1 h2 v hv]; exact natAbs_bz _ _
  obtain ⟨hMf, -⟩ := S.col_val (D.tt j + 1) le_rfl
  have bF : ∀ b k v, b < D.tt j → k < D.tt j + 1 → v < D.m →
      B (D.pMc j o (D.tt j + 1) b k v) ≤ 1 := fun b k v hb hk hv => by
    simp only [hB]; rw [hMf ⟨b, hb⟩ ⟨k, hk⟩ v hv]; exact natAbs_bz _ _
  have bFd : ∀ k < D.tt j + 1, B (oFd (D.tt j) (D.oCl j o k)) ≤ 1 := fun k hk => by
    simp only [hB]; rw [S.fd_val hk]; exact natAbs_ite _
  have fin : ∀ e, rbd B e ≤ Rr D X → e.AllIn D.W G := fun e h =>
    allIn_nat (lt_of_le_of_lt (by exact_mod_cast h) hRz)
  intro e he
  unfold rdB at he
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with (((((((he | rfl) | he) | he) | he) | he) | he) | he) | he
  · -- power sums
    obtain ⟨w', rfl⟩ := List.mem_ofFn.1 he
    refine fin _ ?_
    have hw : (w' : ℕ) < 2 * D.tt j * D.m := w'.2
    obtain ⟨h1, h2, -⟩ := CIn.dec2' hw
    by_cases h0 : (w' : ℕ) / D.m % 2 = 0
    · rw [ite_eq_left h0]
      have hs : Bd B (sumF D.s fun i => mul (cst (D.bn ((w' : ℕ) / D.m / 2) ((w' : ℕ) % D.m) i))
          (var (pd + i))) (D.s * X) (Rr D X) :=
        Bd.sumF (V := X) (fun i hi => (Bd.mul (Bd.cst (by rw [S.lok.hbn]; exact natAbs_bz _ _)
          (small 1 (by omega))) (Bd.var (show B (pd + i) ≤ X from
            le_trans (Nat.le_add_right _ _) (hd2 i hi)) (small _ (by omega)))
          (by have := small X (by omega); omega)).mono (by omega) le_rfl)
          (by unfold Rr; nlinarith)
      have hu : (w' : ℕ) / D.m / 2 < D.L := by
        have : (w' : ℕ) / D.m / 2 < D.tt j := Nat.div_lt_of_lt_mul (by linarith)
        omega
      have hv := Bd.var (B := B) (show B (pw + (w' : ℕ) / D.m / 2 * D.m + (w' : ℕ) % D.m) ≤ X from
        hwv _ hu _ h2) (show X ≤ Rr D X from small _ (by omega))
      exact (Bd.bitE j (Bd.sub hv hs (by unfold Rr; nlinarith)) (by unfold Rr; nlinarith)).2
    · rw [ite_eq_right h0]
      have hk : 1 ≤ (w' : ℕ) / D.m := Nat.pos_of_ne_zero (fun h => h0 (by rw [h]))
      have hp : ∀ v < D.m, B (o + (((w' : ℕ) / D.m + 1) / 2 - 1) * D.m + v) ≤ 1 := fun v hv => by
        rw [Nat.add_assoc]
        exact bS (((w' : ℕ) / D.m + 1) / 2) (by omega) (by omega) v hv
      exact (D.mulE_bd B hrt _ hp hp).2.trans (big _ (by omega))
  · exact allIn_nat (by simp [rbd])
  · -- the column blocks
    obtain ⟨c, hc, hm⟩ := mem_colsB (D := D) j o _ he
    obtain ⟨hM, hr⟩ := S.col_val c (by omega)
    have C : D.CIn n (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c) G
        (stc (D.HR n w d j) c) :=
      { fok := S.lok.fok
        fix := S.fCol hc
        hc := hc
        hM := hM
        hr := hr
        hrt := stc_len _ c
        hW := S.hW }
    exact C.colB_allIn (lt_of_le_of_lt (by unfold CIn.Rc Rr; nlinarith) hR) e hm
  · -- the products of the pivot flags
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he
    refine fin _ ?_
    split_ifs with h0
    · exact (c1 1 (by simp)).2
    · have b1 : B (D.oT j o + k - 1) ≤ 1 := by
        rw [show D.oT j o + k - 1 = D.oT j o + ((k : ℕ) - 1) by omega]
        show (G _).natAbs ≤ 1
        rw [S.ap_val _ (by omega)]; exact natAbs_ite _
      exact (Bd.mul (v1 _ b1) (v1 _ (bFd _ (by have := k.2; omega))) (small _ (by omega))).2
  · -- the first column without a pivot
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he
    refine fin _ ?_
    have b1 : B (D.oT j o + k) ≤ 1 := by
      show (G _).natAbs ≤ 1
      rw [S.ap_val _ (by omega)]; exact natAbs_ite _
    exact (Bd.mul (v1 _ b1) (Bd.sub (c1 1 (by simp)) (v1 _ (bFd _ k.2)) (small _ (by omega)))
      (small _ (by omega))).2
  · -- the locator bits
    obtain ⟨w', rfl⟩ := List.mem_ofFn.1 he
    refine fin _ ?_
    obtain ⟨h1, h2, h3, -⟩ := CIn.dec3' (show (w' : ℕ) < D.s * ((D.tt j + 1) * D.m) from w'.2)
    have hin : ∀ b < (w' : ℕ) / D.m % (D.tt j + 1),
        Bd B (sumF D.m fun v => mul (cst (D.cm ((w' : ℕ) / D.nM (D.tt j)) b v ((w' : ℕ) % D.m)))
          (var (D.pMc j o (D.tt j + 1) b ((w' : ℕ) / D.m % (D.tt j + 1)) v))) D.m (Rr D X) :=
      fun b hb => (Bd.sumF (V := 1) (fun v hv => (Bd.mul (Bd.cst (by rw [S.lok.hcm]; exact natAbs_bz _ _)
        (small 1 (by omega))) (v1 _ (bF _ _ _ (by omega) h2 hv)) (small _ (by omega))))
        (small _ (by omega))).mono (by omega) le_rfl
    have hs := Bd.sumF hin (show (w' : ℕ) / D.m % (D.tt j + 1) * D.m ≤ Rr D X by
      have : (w' : ℕ) / D.m % (D.tt j + 1) * D.m ≤ (D.tt j + 1) * D.m := Nat.mul_le_mul_right _ h2.le
      unfold Rr; nlinarith)
    have ha := Bd.add (Bd.cst (B := B) (c := D.ca ((w' : ℕ) / D.nM (D.tt j))
      ((w' : ℕ) / D.m % (D.tt j + 1)) ((w' : ℕ) % D.m)) (by rw [S.lok.hca]; exact natAbs_bz _ _)
      (small 1 (by omega))) hs
      (show 1 + (w' : ℕ) / D.m % (D.tt j + 1) * D.m ≤ Rr D X by
        have : (w' : ℕ) / D.m % (D.tt j + 1) * D.m ≤ (D.tt j + 1) * D.m :=
          Nat.mul_le_mul_right _ h2.le
        unfold Rr; nlinarith)
    exact (Bd.bitE 0 ha (by
      have : (w' : ℕ) / D.m % (D.tt j + 1) * D.m ≤ (D.tt j + 1) * D.m := Nat.mul_le_mul_right _ h2.le
      unfold Rr; nlinarith)).2
  · -- the zero tests
    obtain ⟨w', rfl⟩ := List.mem_ofFn.1 he
    refine fin _ ?_
    obtain ⟨h1, h2, h3⟩ := CIn.dec2' (show (w' : ℕ) < D.s * (D.tt j + 1) from w'.2)
    have hs : Bd B (sumF D.m fun h => var (D.oE2 j o + (w' : ℕ) * D.m + h)) D.m (Rr D X) :=
      (Bd.sumF (V := 1) (fun h hh => v1 _ (by
        show (G _).natAbs ≤ 1
        have e := S.e2_val h1 ⟨_, h2⟩ hh
        simp only at e
        rw [show D.oE2 j o + (w' : ℕ) * D.m + h = D.oE2 j o + ((w' : ℕ) / (D.tt j + 1) * D.nM (D.tt j)
          + (w' : ℕ) % (D.tt j + 1) * D.m + h) by
          conv_lhs => rw [h3]
          simp only [nM]; ring, e]
        exact natAbs_bz _ _)) (small _ (by omega))).mono (by omega) le_rfl
    exact (Bd.eqE hs (Bd.cst (by simp) (small _ (by omega))) (hW2 _ (by omega)) sqm).2
  · -- the labels hit
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    refine fin _ ?_
    exact (Bd.sumF (V := 1) (fun k hk => Bd.mul (v1 _ (by
        show (G _).natAbs ≤ 1
        rw [S.fn_val ⟨k, hk⟩]; exact natAbs_ite _)) (v1 _ (by
        show (G _).natAbs ≤ 1
        rw [Nat.add_assoc, S.z_val i.2 ⟨k, hk⟩]; exact natAbs_ite _)) (small _ (by omega)))
      (small _ (by omega))).2
  · -- the new multiplicities
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    refine fin _ ?_
    have bH : B (D.oH j o + i) ≤ 1 := by
      show (G _).natAbs ≤ 1
      rw [S.h_val i.2]
      split
      · simp
      · exact natAbs_ite _
    have hd := hd2 i i.2
    have hX9 : X ≤ Rr D X := small _ (by omega)
    have h2j : 2 ^ j ≤ Rr D X := le_trans (le_trans (Nat.le_add_left _ _) hd) hX9
    exact (Bd.add (Bd.var (show B (pd + i) ≤ (G (pd + i)).natAbs from le_rfl)
        (le_trans (Nat.le_add_right _ _) (le_trans hd hX9)))
      (Bd.mul (Bd.cst (show ((2 : ℤ) ^ j).natAbs ≤ 2 ^ j by simp) h2j) (v1 _ bH)
        (by rw [Nat.mul_one]; exact h2j))
      (by rw [Nat.mul_one]; exact le_trans hd hX9)).2

end RIn

theorem mem_rdsB (o : ℕ) {e : WExp} : ∀ j', e ∈ D.rdsB o j' →
    ∃ j < j', e ∈ D.rdB j o (D.pdR o j) (D.oR0 o + D.oRd j)
  | 0, h => by simp [rdsB] at h
  | j' + 1, h => by
    rw [rdsB, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨j, hj, hm⟩ := mem_rdsB o j' h
      exact ⟨j, by omega, hm⟩
    · exact ⟨j', by omega, h⟩

namespace LIn

variable {pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)} (S : D.LIn n pg o G z)
include S

/-- The bound of the decoder. -/
abbrev Rl (D : DPar) : ℕ := 128 * (D.XL + 2) * (D.XL + 2)

omit S in
theorem Bd_dvE {B : ℕ → ℕ} {x : WExp} {e Xx : ℕ} (hx : Bd B x (2 * Xx) (Rl D))
    (he : 2 ^ e ≤ Xx) (hXL : Xx ≤ D.XL) (hR : Rl D < 2 ^ (D.W - 1)) :
    Bd B (D.dvE x e) 2 (Rl D) := by
  have hR' : Xx ≤ Rl D := by unfold Rl; nlinarith
  have hs := Bd.sar e hx (show 2 * Xx / 2 ^ e + 1 ≤ Rl D by
    have := Nat.div_le_self (2 * Xx) (2 ^ e); unfold Rl; nlinarith)
  have hp : 2 ^ e * (2 * Xx / 2 ^ e + 1) ≤ 3 * Xx := by
    have := Nat.mul_div_le (2 * Xx) (2 ^ e); rw [Nat.mul_add, Nat.mul_one]; omega
  have hm := Bd.mul (Bd.cst (B := B) (c := ((2 : ℤ) ^ e)) (show ((2 : ℤ) ^ e).natAbs ≤ 2 ^ e by simp)
    (by unfold Rl; nlinarith)) hs (by unfold Rl; nlinarith)
  have hsub := Bd.sub hx hm (by unfold Rl; nlinarith)
  have hY : 2 * Xx + 2 ^ e * (2 * Xx / 2 ^ e + 1) ≤ 5 * Xx := by omega
  unfold dvE
  exact Bd.eqE (X := 5 * Xx) (hsub.mono hY le_rfl) (Bd.cst (by simp) (by unfold Rl; nlinarith))
    (lt_of_le_of_lt (by unfold Rl; nlinarith) hR) (by unfold Rl; nlinarith)

/-- **The words of the decoder stay in range.** -/
theorem Lev_allIn (hR : Rl D < 2 ^ (D.W - 1)) : ∀ e ∈ D.Lev pg o, e.AllIn D.W G := by
  have hRz : ((Rl D : ℕ) : ℤ) < 2 ^ (D.W - 1) := by exact_mod_cast hR
  set X := D.XL with hXdef
  have hXL := XL_L (D := D)
  have hXs := XL_s (D := D)
  have hXes := XL_es (D := D)
  have hXLm := XL_Lm (D := D)
  have hsX : D.s ≤ X := le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hXs
  have h2L : ∀ i < D.s, 2 ^ (D.L + 1) ≤ X := fun i hi =>
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hXs
  have small : ∀ k ≤ 9 * (X + 4), k ≤ Rl D := fun k hk => by unfold Rl; nlinarith
  have hW2 : ∀ Y ≤ 4 * (X + 2), (2 * Y) * (2 * Y) < 2 ^ (D.W - 1) := fun Y hY =>
    lt_of_le_of_lt (by unfold Rl; nlinarith) hR
  have sqX : ∀ Y ≤ 2 * X + 4, 4 * Y * Y + 2 ≤ Rl D := fun Y hY => by unfold Rl; nlinarith
  set B : ℕ → ℕ := fun u => (G u).natAbs with hB
  have v1 : ∀ u, B u ≤ 1 → Bd B (var u) 1 (Rl D) := fun u h => Bd.var h (small 1 (by omega))
  have c1 : ∀ c' : ℤ, c'.natAbs ≤ 1 → Bd B (cst c') 1 (Rl D) := fun c' h =>
    Bd.cst h (small 1 (by omega))
  have fin : ∀ e, rbd B e ≤ Rl D → e.AllIn D.W G := fun e h =>
    allIn_nat (lt_of_le_of_lt (by exact_mod_cast h) hRz)
  -- the registers of the grid point and the multiplicities
  have bZ : ∀ w < D.nW, B (pg + 1 + w) ≤ X := fun w hw => by
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · simp only [nW, h, Nat.mul_zero] at hw; omega
      · exact h
    have hu : w / D.m < D.L := Nat.div_lt_of_lt_mul (by unfold nW at hw; linarith)
    have hh : w % D.m < fieldDeg n := by rw [← S.hmn]; exact Nat.mod_lt _ hm
    have := S.hz ⟨w / D.m, hu⟩ ⟨w % D.m, hh⟩
    simp only [Fin.val_mk] at this
    rw [show w / D.m * D.m + w % D.m = w from Nat.div_add_mod' w D.m] at this
    show (G _).natAbs ≤ X
    rw [this, Int.natAbs_natCast]
    have h1 := ZMod.val_lt (z.2 ⟨w / D.m, hu⟩ ⟨w % D.m, hh⟩)
    have h2 : (2 : ℕ) ^ Refined.eu D.L (w / D.m + 1) ≤ 2 ^ D.es := by
      rw [← S.heu]; exact Nat.pow_le_pow_right (by norm_num) (S.hEu _ hu)
    exact le_trans h1.le (le_trans h2 hXes)
  have bz0 : B pg ≤ X := by
    show (G _).natAbs ≤ X
    rw [S.hz0, Int.natAbs_natCast]
    have h1 := ZMod.val_lt z.1
    have h2 : 2 ^ estar D.L ≤ X := by rw [← S.hes]; exact hXes
    exact le_trans h1.le h2
  have bdF : ∀ i < D.s, B (D.pdR o (D.L + 1) + i) < 2 ^ (D.L + 1) := fun i hi => by
    show (G _).natAbs < _
    rw [S.pd_val (D.L + 1) le_rfl i hi, Int.natAbs_natCast]
    exact Dj_lt (D := D) n (-z) (D.L + 1) ⟨i, hi⟩
  have bsd : B (D.pSd o) ≤ X := by
    show (G _).natAbs ≤ X
    rw [S.sd_val]
    have h1 := sd_le (D := D) (n := n) (z := z)
    have h2 := sd_nonneg (D := D) (n := n) (z := z)
    have h3 : ((D.s * 2 ^ (D.L + 1) : ℕ) : ℤ) ≤ X := by exact_mod_cast hXs
    push_cast at h3
    omega
  intro e he
  unfold Lev at he
  simp only [List.mem_append] at he
  rcases he with ((he | he) | he) | he
  · -- the registers of the frequency
    obtain ⟨w, rfl⟩ := List.mem_ofFn.1 he
    refine fin _ ?_
    have hw : (w : ℕ) < D.L * D.m := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have hu : (w : ℕ) / D.m < D.L := Nat.div_lt_of_lt_mul (by linarith)
    have hZ := Bd.var (B := B) (bZ w w.2) (small X (by omega))
    have heq := Bd.eqE (W := D.W) (X := X) hZ (Bd.cst (c := 0) (by simp) (small X (by omega)))
      (hW2 _ (by omega)) (sqX _ (by omega))
    have h2e : 2 ^ D.eu ((w : ℕ) / D.m) ≤ X :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (S.hEu _ hu)) hXes
    have hc : Bd B (cst (2 ^ D.eu ((w : ℕ) / D.m))) X (Rl D) :=
      Bd.cst (show ((2 : ℤ) ^ D.eu ((w : ℕ) / D.m)).natAbs ≤ X by simpa using h2e) (small X (by omega))
    have hs2 := Bd.sub hc hZ (small _ (by omega))
    exact (Bd.mul (Bd.sub (c1 1 (by simp)) heq (small _ (by omega))) hs2
      (small _ (by omega))).2
  · obtain ⟨w, rfl⟩ := List.mem_ofFn.1 he
    exact fin _ (by simp only [rbd, Int.natAbs_zero]; exact Nat.zero_le _)
  · -- the rounds
    obtain ⟨j, hj, hm⟩ := mem_rdsB (D := D) o _ he
    have R : D.RIn n j o (D.pdR o j) (D.oR0 o + D.oRd j) G (-z) (D.Dj n (-z) j) :=
      { lok := S.lok
        fix := S.fRd hj
        hw := fun u hu h => by rw [Nat.add_assoc]; exact S.wv_val ⟨u, hu⟩ h
        hd := S.pd_val j (by omega)
        hW := S.sq_le (by
          have h1 : D.tt j ≤ D.L := (min_le_right _ _).trans (Nat.div_le_self _ _)
          have h2 : D.L + 1 + D.m ≤ D.XL := by have := XL_L (D := D); omega
          exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 1) _) h2) }
    refine R.rdB_allIn (X := X) hsX (fun u hu h hh => ?_) (fun i hi => ?_)
      (lt_of_le_of_lt (by unfold RIn.Rr Rl; nlinarith) hR) e hm
    · rw [Nat.add_assoc]
      have hhn : h < fieldDeg n := by rw [← S.hmn]; exact hh
      have := S.wv_val ⟨u, hu⟩ ⟨h, hhn⟩
      simp only at this
      rw [this, Int.natAbs_natCast]
      unfold wv
      rw [dite_eq_left hu]
      have h1 := ZMod.val_lt ((-z).2 ⟨u, hu⟩ ⟨h, hhn⟩)
      have h2 : (2 : ℕ) ^ Refined.eu D.L (u + 1) ≤ 2 ^ D.es := by
        rw [← S.heu]; exact Nat.pow_le_pow_right (by norm_num) (S.hEu _ hu)
      exact le_trans h1.le (le_trans h2 hXes)
    · rw [S.pd_val j (by omega) i hi, Int.natAbs_natCast]
      have h1 := Dj_lt (D := D) n (-z) j ⟨i, hi⟩
      have h2 : 2 ^ j + 2 ^ j ≤ 2 ^ (D.L + 1) := by
        rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h2L i hi
      omega
  · -- the final block
    unfold finB at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at he
    rcases he with ((((rfl | rfl | rfl) | he) | rfl) | ⟨i, rfl⟩)
    · -- the size
      refine fin _ (Bd.sumF (V := 2 ^ (D.L + 1)) (fun i hi => Bd.var (bdF i hi).le
        (by have := h2L i hi; exact small _ (by omega))) (le_trans hXs (small X (by omega)))).2
    · -- `[size ≤ L]`
      refine fin _ (Bd.sumF (V := 2) (fun v hv => Bd.eqE (X := X) (Bd.var bsd (small X (by omega)))
        (Bd.cst (c := (v : ℕ)) (by simp; omega) (small X (by omega))) (hW2 _ (by omega)) (sqX _ (by omega)))
        (small _ (by omega))).2
    · -- the degree register check
      refine fin _ (Bd_dvE (Xx := X) ((Bd.add (Bd.var bz0 (small X (by omega)))
        (Bd.var bsd (small X (by omega))) (small _ (by omega))).mono (by omega) le_rfl)
        hXes le_rfl hR).2
    · -- the register checks
      obtain ⟨w, rfl⟩ := List.mem_ofFn.1 he
      have hw : (w : ℕ) < D.L * D.m := w.2
      have hm : 0 < D.m := by
        rcases Nat.eq_zero_or_pos D.m with h | h
        · rw [h] at hw; simp at hw
        · exact h
      have hu : (w : ℕ) / D.m < D.L := Nat.div_lt_of_lt_mul (by linarith)
      have hs : Bd B (sumF D.s fun i => mul (cst (D.bn ((w : ℕ) / D.m) ((w : ℕ) % D.m) i))
          (var (D.pdR o (D.L + 1) + i))) X (Rl D) :=
        (Bd.sumF (V := 2 ^ (D.L + 1)) (fun i hi => (Bd.mul (Bd.cst
          (show (D.bn ((w : ℕ) / D.m) ((w : ℕ) % D.m) i).natAbs ≤ 1 by rw [S.lok.hbn]; exact natAbs_bz _ _)
          (small 1 (by omega))) (Bd.var (bdF i hi).le (by have := h2L i hi; exact small _ (by omega)))
          (by have := h2L i hi; exact small _ (by omega))).mono (by omega) le_rfl)
          (le_trans hXs (small X (by omega)))).mono hXs le_rfl
      refine fin _ (Bd_dvE (Xx := X) ((Bd.add (Bd.var (bZ w w.2) (small X (by omega))) hs
        (small _ (by omega))).mono (by omega) le_rfl)
        (le_trans (Nat.pow_le_pow_right (by norm_num) (S.hEu _ hu)) hXes) le_rfl hR).2
    · -- the acceptance
      have hle : B (D.pLe o) ≤ 1 := by show (G _).natAbs ≤ 1; rw [S.le_val]; exact natAbs_ite _
      have hc0 : B (D.pC0 o) ≤ 1 := by show (G _).natAbs ≤ 1; rw [S.c0_val]; exact natAbs_ite _
      have hcu : ∀ w < D.nW, Bd B (sub (cst 1) (var (D.oCu o + w))) 2 (Rl D) := fun w hw =>
        Bd.sub (c1 1 (by simp)) (v1 _ (by
          show (G _).natAbs ≤ 1
          rcases S.cu01 w hw with h | h <;> rw [h] <;> simp)) (small _ (by omega))
      have hsum := Bd.sumF hcu (small _ (by unfold nW at *; omega))
      have h4 := Bd.add (Bd.add (Bd.sub (c1 1 (by simp)) (v1 _ hle) (small _ (by omega)))
        (Bd.sub (c1 1 (by simp)) (v1 _ hc0) (small _ (by omega))) (small _ (by omega))) hsum
        (small _ (by unfold nW at *; omega))
      refine fin _ (Bd.eqE (X := 2 * X + 4) (h4.mono (by unfold nW at *; omega) le_rfl)
        (Bd.cst (c := 0) (by simp) (small _ (by omega))) (hW2 _ (by omega)) (sqX _ le_rfl)).2
    · -- the memberships
      refine fin _ (Bd.sub (c1 1 (by simp)) (Bd.eqE (X := X) (Bd.var
        (le_trans (bdF i i.2).le (h2L i i.2)) (small X (by omega))) (Bd.cst (c := 0) (by simp)
        (small X (by omega))) (hW2 _ (by omega)) (sqX _ (by omega))) (small _ (by omega))).2

end LIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
