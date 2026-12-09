/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.Small

/-!
# Counted generation: the parameters of the blocks are at most `Λ^K`

The cost lemmas of the counted generator (`AsmT.oprog4C_cost_le`) and the smallness of the compiled
instructions (`oprog4_insSmall`) hold when every parameter of every block template is at most `M`
(`AsmT.Bnds`). This file proves that bound for `M = Λ^K`, `Λ = 2^L`, from bounds on the fields of the
blocks.

* **A bound calculus.** `x ≤ Λ^a` is closed under the arithmetic of the parameters with literal
  exponents: `x + y ≤ Λ^(a+b+1)`, `x y ≤ Λ^(a+b)`, `x - y, x / y, x % y ≤ Λ^a`, `2^e ≤ Λ^j` for
  `e ≤ j L`. The tactic `lb_tac` proves `x ≤ Λ^?a` by following the structure of `x` (unfolding the
  definitions of the derived numbers), from hypotheses `y ≤ L`, `y ≤ Λ`, `y ≤ 2^e` on its atoms;
  `lbK` closes `x ≤ Λ^K` when the exponent found is at most `K`.
* **The blocks.** `fqEnvB`, `rowEnvB`, `colEnvB`, `termEnvB`, `fptBounded`: the environment of a
  frequency decoder, a row-word block, a column-word block, the terminal block, a transition (with
  its first selection stage) is bounded by `Λ^K`, `K ≥ 200`, when its word sizes, bit counts and
  exponents are at most `L` and its dimensions and positions at most `Λ`.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace Lb

theorem add {Λ x y a b : ℕ} (hΛ : 2 ≤ Λ) (hx : x ≤ Λ ^ a) (hy : y ≤ Λ ^ b) : x + y ≤ Λ ^ (a + b + 1) := by
  have h1 : Λ ^ a ≤ Λ ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : Λ ^ b ≤ Λ ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]
  nlinarith

theorem mul {Λ x y a b : ℕ} (hx : x ≤ Λ ^ a) (hy : y ≤ Λ ^ b) : x * y ≤ Λ ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem sub {Λ x y a : ℕ} (hx : x ≤ Λ ^ a) : x - y ≤ Λ ^ a := le_trans (Nat.sub_le _ _) hx

theorem div {Λ x y a : ℕ} (hx : x ≤ Λ ^ a) : x / y ≤ Λ ^ a := le_trans (Nat.div_le_self _ _) hx

theorem mod {Λ x y a : ℕ} (hx : x ≤ Λ ^ a) : x % y ≤ Λ ^ a := le_trans (Nat.mod_le _ _) hx

theorem leaf {Λ x : ℕ} (h : x ≤ Λ) : x ≤ Λ ^ 1 := by rw [pow_one]; exact h

theorem leafL {Λ L x : ℕ} (hΛ : Λ = 2 ^ L) (h : x ≤ L) : x ≤ Λ ^ 1 := by
  rw [pow_one, hΛ]; exact le_trans h Nat.lt_two_pow_self.le

theorem leafP {Λ L x e j : ℕ} (hΛ : Λ = 2 ^ L) (h : x ≤ 2 ^ e) (he : e ≤ j * L) : x ≤ Λ ^ j := by
  rw [hΛ, ← pow_mul]; exact le_trans h (Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm]; exact he))

theorem lit {Λ L c : ℕ} (hΛ : Λ = 2 ^ L) (hL : 2000 ≤ L) (hc : c ≤ 2000) : c ≤ Λ ^ 1 :=
  leafL hΛ (le_trans hc hL)

theorem pw2 {Λ L e j : ℕ} (hΛ : Λ = 2 ^ L) (he : e ≤ j * L) : 2 ^ e ≤ Λ ^ j := leafP hΛ le_rfl he

theorem pw4 {Λ L e j : ℕ} (hΛ : Λ = 2 ^ L) (he : 2 * e ≤ j * L) : 4 ^ e ≤ Λ ^ j := by
  rw [show (4 : ℕ) ^ e = 2 ^ (2 * e) by rw [pow_mul]; norm_num]; exact pw2 hΛ he

theorem ite {Λ x y a b : ℕ} {c : Prop} [Decidable c] (hΛ : 2 ≤ Λ) (hx : x ≤ Λ ^ a) (hy : y ≤ Λ ^ b) :
    (if c then x else y) ≤ Λ ^ (a + b) := by
  have h1 : Λ ^ a ≤ Λ ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : Λ ^ b ≤ Λ ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  split_ifs <;> omega

theorem max {Λ x y a b : ℕ} (hΛ : 2 ≤ Λ) (hx : x ≤ Λ ^ a) (hy : y ≤ Λ ^ b) : Max.max x y ≤ Λ ^ (a + b) := by
  have h1 : Λ ^ a ≤ Λ ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : Λ ^ b ≤ Λ ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem min {Λ x y a : ℕ} (hx : x ≤ Λ ^ a) : Min.min x y ≤ Λ ^ a := le_trans (Nat.min_le_left _ _) hx

theorem fin {Λ x a K : ℕ} (hΛ : 2 ≤ Λ) (hx : x ≤ Λ ^ a) (ha : a ≤ K) : x ≤ Λ ^ K :=
  le_trans hx (Nat.pow_le_pow_right (by omega) ha)

/-! ### Exponents: `e ≤ j · L` -/

theorem eadd {L e f j k : ℕ} (he : e ≤ j * L) (hf : f ≤ k * L) : e + f ≤ (j + k) * L := by
  rw [Nat.add_mul]; omega

theorem esub {L e f j : ℕ} (he : e ≤ j * L) : e - f ≤ j * L := le_trans (Nat.sub_le _ _) he

theorem ediv {L e f j : ℕ} (he : e ≤ j * L) : e / f ≤ j * L := le_trans (Nat.div_le_self _ _) he

theorem emul {L e c j : ℕ} (he : e ≤ j * L) : c * e ≤ (c * j) * L := by
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ he

theorem emul' {L e c j : ℕ} (he : e ≤ j * L) : e * c ≤ (c * j) * L := by
  rw [mul_comm e]; exact emul he

theorem eleaf {L e : ℕ} (he : e ≤ L) : e ≤ 1 * L := by rw [one_mul]; exact he

theorem elit {L c : ℕ} (hL : 2000 ≤ L) (hc : c ≤ 2000) : c ≤ 1 * L := by omega

theorem emax {L e f j k : ℕ} (he : e ≤ j * L) (hf : f ≤ k * L) : Max.max e f ≤ (j + k) * L := by
  rw [Nat.add_mul]; omega

theorem emin {L e f j : ℕ} (he : e ≤ j * L) : Min.min e f ≤ j * L := le_trans (Nat.min_le_left _ _) he


theorem zsub {Λ p q : ℕ} {a b : ℤ} (hΛ : 2 ≤ Λ) (ha : a.natAbs ≤ Λ ^ p) (hb : b.natAbs ≤ Λ ^ q) :
    (a - b).natAbs ≤ Λ ^ (p + q + 1) := le_trans (Int.natAbs_sub_le a b) (add hΛ ha hb)

theorem zadd {Λ p q : ℕ} {a b : ℤ} (hΛ : 2 ≤ Λ) (ha : a.natAbs ≤ Λ ^ p) (hb : b.natAbs ≤ Λ ^ q) :
    (a + b).natAbs ≤ Λ ^ (p + q + 1) := le_trans (Int.natAbs_add_le a b) (add hΛ ha hb)

theorem zmul {Λ p q : ℕ} {a b : ℤ} (ha : a.natAbs ≤ Λ ^ p) (hb : b.natAbs ≤ Λ ^ q) :
    (a * b).natAbs ≤ Λ ^ (p + q) := by rw [Int.natAbs_mul]; exact mul ha hb

theorem zpw2 {Λ L e j : ℕ} (hΛ : Λ = 2 ^ L) (he : e ≤ j * L) : ((2 : ℤ) ^ e).natAbs ≤ Λ ^ j := by
  rw [Int.natAbs_pow]; exact pw2 hΛ he

theorem zone {Λ : ℕ} : (1 : ℤ).natAbs ≤ Λ ^ 0 := by simp

theorem zcast {Λ x a : ℕ} (h : x ≤ Λ ^ a) : ((x : ℤ)).natAbs ≤ Λ ^ a := by rw [Int.natAbs_natCast]; exact h

end Lb

open Lean Elab Tactic Meta in
/-- Fails unless the left side of the goal `x ≤ _` is a numeral. -/
elab "guard_lhs_num" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  let some (_, x, _) := t.le? | throwError "guard_lhs_num: not an inequality"
  unless x.nat?.isSome || x.rawNatLit?.isSome do throwError "guard_lhs_num: not a numeral"

open Lean Elab Tactic Meta in
/-- Fails unless the left side of the goal `x ≤ _` is a product with a numeral factor on the left (`0`) or on the
right (`1`). -/
elab "guard_lhs_mul_num " k:num : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  let some (_, x, _) := t.le? | throwError "guard_lhs_mul_num: not an inequality"
  let x ← whnfR x
  unless x.isAppOfArity ``HMul.hMul 6 do throwError "guard_lhs_mul_num: not a product"
  let a := if k.getNat = 0 then x.getArg! 4 else x.getArg! 5
  unless a.nat?.isSome || a.rawNatLit?.isSome do throwError "guard_lhs_mul_num: no numeral factor"

/-- Exponent bounds `e ≤ ?j * L`. -/
syntax "exp_tac" : tactic
macro_rules
  | `(tactic| exp_tac) => `(tactic| first
    | (guard_lhs_num; exact Lb.elit (by assumption) (by decide))
    | with_reducible assumption
    | with_reducible exact Lb.eleaf (by assumption)
    | (show _ + _ ≤ _; exact Lb.eadd (by exp_tac) (by exp_tac))
    | (show _ - _ ≤ _; exact Lb.esub (by exp_tac))
    | (show _ / _ ≤ _; exact Lb.ediv (by exp_tac))
    | (show max _ _ ≤ _; exact Lb.emax (by exp_tac) (by exp_tac))
    | (show min _ _ ≤ _; exact Lb.emin (by exp_tac))
    | (show _ * _ ≤ _; guard_lhs_mul_num 0; exact Lb.emul (by exp_tac))
    | (show _ * _ ≤ _; guard_lhs_mul_num 1; exact Lb.emul' (by exp_tac))
    | assumption
    | exact Lb.eleaf (by assumption)
    | exact Lb.eleaf le_rfl)

/-- Value bounds `x ≤ Λ ^ ?a`: a hypothesis on `x` itself (up to reducible unfolding), else the structure of `x`,
else a hypothesis on `x` up to the unfolding of definitions. -/
syntax "lb_tac" : tactic
macro_rules
  | `(tactic| lb_tac) => `(tactic| first
    | (guard_lhs_num; exact Lb.lit (by assumption) (by assumption) (by decide))
    | with_reducible assumption
    | with_reducible exact Lb.leaf (by assumption)
    | with_reducible exact Lb.leafL (by assumption) (by assumption)
    | with_reducible exact Lb.leafP (by assumption) (by assumption) (by exp_tac)
    | (show 2 ^ _ ≤ _; exact Lb.pw2 (by assumption) (by exp_tac))
    | (show 4 ^ _ ≤ _; exact Lb.pw4 (by assumption) (by exp_tac))
    | (show _ + _ ≤ _; exact Lb.add (by assumption) (by lb_tac) (by lb_tac))
    | (show _ * _ ≤ _; exact Lb.mul (by lb_tac) (by lb_tac))
    | (show _ - _ ≤ _; exact Lb.sub (by lb_tac))
    | (show _ / _ ≤ _; exact Lb.div (by lb_tac))
    | (show _ % _ ≤ _; exact Lb.mod (by lb_tac))
    | (show ite _ _ _ ≤ _; exact Lb.ite (by assumption) (by lb_tac) (by lb_tac))
    | (show max _ _ ≤ _; exact Lb.max (by assumption) (by lb_tac) (by lb_tac))
    | (show min _ _ ≤ _; exact Lb.min (by lb_tac))
    | assumption
    | exact Lb.leaf (by assumption)
    | exact Lb.leafL (by assumption) (by assumption)
    | exact Lb.leafP (by assumption) (by assumption) (by exp_tac))

/-- Integer bounds `x.natAbs ≤ Λ ^ ?a`. -/
syntax "lbz_tac" : tactic
macro_rules
  | `(tactic| lbz_tac) => `(tactic| first
    | (show (_ - _ : ℤ).natAbs ≤ _; exact Lb.zsub (by assumption) (by lbz_tac) (by lbz_tac))
    | (show (_ + _ : ℤ).natAbs ≤ _; exact Lb.zadd (by assumption) (by lbz_tac) (by lbz_tac))
    | (show (_ * _ : ℤ).natAbs ≤ _; exact Lb.zmul (by lbz_tac) (by lbz_tac))
    | (show ((2 : ℤ) ^ _).natAbs ≤ _; exact Lb.zpw2 (by assumption) (by exp_tac))
    | exact Lb.zone
    | (show ((_ : ℕ) : ℤ).natAbs ≤ _; exact Lb.zcast (by lb_tac))
    | assumption
    | exact Lb.leaf (by assumption)
    | exact Lb.leafP (by assumption) (by assumption) (by exp_tac))

/-- `x ≤ Λ ^ K`. -/
macro "lbK" : tactic => `(tactic| exact Lb.fin (by assumption) (by lb_tac) (by omega))

/-- `x.natAbs ≤ Λ ^ K`. -/
macro "lbzK" : tactic => `(tactic| exact Lb.fin (by assumption) (by lbz_tac) (by omega))

theorem getDZ_le {l : List ℤ} {M : ℕ} (h : ∀ x ∈ l, x.natAbs ≤ M) (i : ℕ) : (l.getD i 0).natAbs ≤ M := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem lbK_le {Λ K x : ℕ} (hΛ2 : 2 ≤ Λ) (hK : 1 ≤ K) (h : x ≤ Λ) : x ≤ Λ ^ K :=
  le_trans h (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ Λ) hK)


open Exec SLC SLC.WExp FbC SelC Prm AsmT

/-! ### Tables -/

theorem powL_natAbs {m X : ℕ} (h : 2 ^ m ≤ X) : ∀ x ∈ powL m, x.natAbs ≤ X := by
  intro x hx
  simp only [powL, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [Int.natAbs_pow]
  exact le_trans (Nat.pow_le_pow_right (by norm_num) hi.le) h

theorem rreL_natAbs {prec b X : ℕ} (hp : 7 ≤ prec) (h : 2 ^ (prec + 1) ≤ X) : ∀ x ∈ rreL prec b, x.natAbs ≤ X := by
  intro x hx
  simp only [rreL, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact le_trans (AngC.rre_bd prec hp) h

theorem rimL_natAbs {prec b X : ℕ} (hp : 7 ≤ prec) (h : 2 ^ (prec + 1) ≤ X) : ∀ x ∈ rimL prec b, x.natAbs ≤ X := by
  intro x hx
  simp only [rimL, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact le_trans (AngC.rim_bd prec hp) h

theorem mg_le (t m : ℕ) : (2 ^ t + m - 1) / m ≤ 2 ^ t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · apply Nat.div_le_of_le_mul
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : (m - 1) * 1 ≤ (m - 1) * 2 ^ t := Nat.mul_le_mul_left _ h1
    have h3 : m * 2 ^ t = (m - 1) * 2 ^ t + 2 ^ t := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      ring
    rw [h3]; omega

/-! ### The frequency decoder -/

theorem fqEnvB (R : FqC.QPar) (pz o : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L)
    (hW : R.W ≤ L) (hs : R.s ≤ Λ) (hLL : R.L ≤ L) (hP : R.P ≤ Λ) (hP0 : 0 < R.P) (hKM : R.KM ≤ L) (hA : R.A ≤ L)
    (hcP : Nat.clog 2 R.P ≤ L) (hpz : pz ≤ Λ) (ho : o ≤ Λ) (hK : 200 ≤ K) :
    EnvB (FqT.env R pz o (fqTabs R)) (Λ ^ K) := by
  refine ⟨⟨fun i => getD_le_of ?_ i, fun _ _ => by simp [FqT.env]⟩, fun _ => by simp [FqT.env], ?_⟩
  · simp only [FqT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbK
  · have hPK : R.P ≤ Λ ^ K := lbK_le hΛ2 (by omega) hP
    have : NeZero R.P := ⟨by omega⟩
    intro t i
    simp only [FqT.env]
    rcases t with _ | _ | t
    · refine getDZ_le (fun x hx => ?_) i
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨a, -, rfl⟩ := hx
      simp only [Int.natAbs_natCast]
      exact le_trans (Nat.mod_lt _ hP0).le hPK
    · refine getDZ_le (fun x hx => ?_) i
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨a, -, rfl⟩ := hx
      simp only [Int.natAbs_natCast]
      exact le_trans (Nat.mod_lt _ hP0).le hPK
    · refine getDZ_le (fun x hx => ?_) i
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨a, -, rfl⟩ := hx
      simp only [Int.natAbs_natCast]
      exact le_trans (ZMod.val_lt _).le hPK

/-! ### The row-word block -/

set_option maxHeartbeats 1000000 in
theorem rowEnvB (R : RwC.RPar) (pq pm pu pok o : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L)
    (hW : R.W ≤ L) (hk : R.k ≤ Λ) (hs : R.s ≤ Λ) (hLL : R.L ≤ L) (hq : R.qQ ≤ L) (hB : R.B ≤ Λ)
    (hK1 : R.K₁ ≤ L) (hK2 : R.K₂ ≤ L) (hKh : R.Kh ≤ L) (hbF : R.bF ≤ L) (hcWB : R.cWB ≤ Λ) (hcWc : R.cWc ≤ Λ)
    (hcMA : R.cMA ≤ Λ) (htD : R.tD ≤ L) (hpq : pq ≤ Λ) (hpm : pm ≤ Λ) (hpu : pu ≤ Λ) (hpok : pok ≤ Λ) (ho : o ≤ Λ)
    (hK : 200 ≤ K) : EnvB (RowT.env R pq pm pu pok o (rowTabs R)) (Λ ^ K) := by
  refine ⟨⟨fun i => getD_le_of ?_ i, fun _ j => ?_⟩, fun _ => by simp [RowT.env], ?_⟩
  · simp only [RowT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbK
  · show (RowT.mgL R).getD j 0 ≤ _
    exact getD_map_range_le (fun j _ => le_trans (mg_le _ _) (by lbK)) j
  · intro t i
    have h7 : 7 ≤ GtC.pF R.bF := by simp only [GtC.pF]; omega
    simp only [RowT.env]
    rcases t with _ | _ | t <;> simp only [rowTabs]
    · exact getDZ_le (powL_natAbs (by lbK)) i
    · exact getDZ_le (rreL_natAbs h7 (by lbK)) i
    · exact getDZ_le (rimL_natAbs h7 (by lbK)) i

/-! ### The column-word block -/

set_option maxHeartbeats 4000000 in
theorem colEnvB (C : ClC.CPar) (pq pρ pκ pW pB o : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L)
    (hW : C.W ≤ L) (hk : C.k ≤ Λ) (hs : C.s ≤ Λ) (hLL : C.L ≤ L) (hKK : C.K ≤ L) (heV : C.eV ≤ L) (hbZ : C.bZ ≤ L)
    (hbZ7 : 7 ≤ C.bZ) (hbR : C.bR ≤ L) (hq : C.qQ ≤ L) (hbB : C.bB ≤ L) (hpr : C.prec ≤ L) (hpr7 : 7 ≤ C.prec)
    (hK1 : C.K₁ ≤ L) (hK2 : C.K₂ ≤ L) (hKh : C.Kh ≤ L) (hbF : C.bF ≤ L) (heSc : C.eSc ≤ L) (hPs : C.Ps ≤ Λ)
    (hpq : pq ≤ Λ) (hpρ : pρ ≤ Λ) (hpκ : pκ ≤ Λ) (hpW : pW ≤ Λ) (hpB : pB ≤ Λ) (ho : o ≤ Λ) (hK : 200 ≤ K) :
    EnvB (ColT.env C pq pρ pκ pW pB o (colTabs C)) (Λ ^ K) := by
  have hwre : C.wre.natAbs ≤ 2 ^ (C.bZ + 1) := AngC.rre_bd C.bZ hbZ7
  have hwim : C.wim.natAbs ≤ 2 ^ (C.bZ + 1) := AngC.rim_bd C.bZ hbZ7
  refine ⟨⟨fun i => getD_le_of ?_ i, fun _ _ => by simp [ColT.env]⟩, fun i => getDZ_le ?_ i, ?_⟩
  · simp only [ColT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbK
  · simp only [ColT.zprms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbzK
  · intro t i
    have h7 : 7 ≤ GtC.pF C.bF := by simp only [GtC.pF]; omega
    simp only [ColT.env]
    rcases t with _ | _ | _ | _ | t <;> simp only [colTabs]
    · exact getDZ_le (powL_natAbs (by lbK)) i
    · exact getDZ_le (rreL_natAbs hpr7 (by lbK)) i
    · exact getDZ_le (rimL_natAbs hpr7 (by lbK)) i
    · exact getDZ_le (rreL_natAbs h7 (by lbK)) i
    · exact getDZ_le (rimL_natAbs h7 (by lbK)) i

/-! ### The terminal block -/

set_option maxHeartbeats 4000000 in
theorem termEnvB (T : TmC.TPar) (pr p1 p2 o jz dd2 mb : ℕ) (top : ℕ → ℤ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L)
    (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L) (hW : T.W ≤ L) (hA : T.A ≤ L) (hd : T.d ≤ Λ) (hcR : T.cR0 ≤ Λ) (hcT : T.cTW ≤ Λ)
    (heSc : T.eSc ≤ L) (hq : T.qQ ≤ L) (heLb : T.eLb ≤ L) (hE : T.E ≤ L) (hpr : T.prec ≤ L) (hpr7 : 7 ≤ T.prec)
    (hbB : T.bB ≤ L) (hK1 : T.K₁ ≤ L) (hK2 : T.K₂ ≤ L) (hKh : T.Kh ≤ L) (hbF : T.bF ≤ L) (hpr' : pr ≤ Λ) (hp1 : p1 ≤ Λ)
    (hp2 : p2 ≤ Λ) (ho : o ≤ Λ) (hjz : jz ≤ Λ) (hdd : dd2 ≤ Λ) (hmb : mb ≤ Λ) (htop : ∀ u, (top u).natAbs ≤ Λ)
    (hK : 200 ≤ K) : EnvB (TermT.env T pr p1 p2 o jz dd2 mb (termTabs T top)) (Λ ^ K) := by
  refine ⟨⟨fun i => getD_le_of ?_ i, fun _ _ => by simp [TermT.env]⟩, fun _ => by simp [TermT.env], ?_⟩
  · simp only [TermT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbK
  · intro t i
    have h7 : 7 ≤ GtC.pF T.bF := by simp only [GtC.pF]; omega
    simp only [TermT.env]
    rcases t with _ | _ | _ | _ | _ | t <;> simp only [termTabs]
    · exact getDZ_le (powL_natAbs (by lbK)) i
    · exact getDZ_le (rreL_natAbs hpr7 (by lbK)) i
    · exact getDZ_le (rimL_natAbs hpr7 (by lbK)) i
    · exact getDZ_le (rreL_natAbs h7 (by lbK)) i
    · exact getDZ_le (rimL_natAbs h7 (by lbK)) i
    · exact lbK_le hΛ2 (by omega) (htop _)

/-! ### A transition -/

set_option maxHeartbeats 4000000 in
theorem fptBounded (F : FPar) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L)
    (hk2 : F.k2 ≤ Λ) (hs2 : F.s2 ≤ Λ) (hs : F.s ≤ Λ) (heV : F.eV ≤ L) (hbS : F.bS ≤ L) (hbph : F.bph ≤ L)
    (hbph7 : 7 ≤ F.bph) (hnI : F.nI ≤ L) (hKK : F.K ≤ L) (hLL : F.L ≤ L) (hPm : F.Pm ≤ Λ) (hPm0 : 0 < F.Pm)
    (hW : F.W ≤ L) (hE1 : F.E1 ≤ L) (hK1 : selDbl F.d ≤ L) (hb1 : selBits F.d ≤ L) (hK : 200 ≤ K) : FPT.Bounded F (Λ ^ K) := by
  have hwre : F.wre.natAbs ≤ 2 ^ (F.bph + 1) := AngC.rre_bd F.bph hbph7
  have hwim : F.wim.natAbs ≤ 2 ^ (F.bph + 1) := AngC.rim_bd F.bph hbph7
  refine ⟨⟨⟨fun i => getD_le_of ?_ i, fun _ _ => by simp [FPT.env]⟩, fun i => getDZ_le ?_ i, fun _ i => ?_⟩,
    fun i => getD_le_of ?_ i⟩
  · simp only [FPT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbK
  · simp only [FPT.zprms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbzK
  · show ((FPT.coefL F).getD i 0).natAbs ≤ _
    by_cases hi : i < F.s * F.L
    · rw [FPT.coefL, getD_map_range _ _ hi]
      simp only [FPT.coefT, Int.natAbs_natCast, FPar.coef]
      exact le_trans (Nat.mod_lt _ hPm0).le (lbK_le hΛ2 (by omega) hPm)
    · rw [List.getD_eq_default _ _ (by simpa [FPT.coefL] using hi)]; simp
  · simp only [SelT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbK

end Gen

end LinearQuerySynthesis
