import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.F1bSide
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HwBound

set_option autoImplicit false

/-!
* (a): `hypA`: any constant below `2000 c` is below `2^(c Tb)`; A1 takes `c` with
 `b + a + 8 (S + 1) ≤ 2000 c`, `S` the largest `szXP` of its 14 templates;
* (b): the step's `t + |q.eval E []|` is at most the stage's `n_in + |prog|` (`pw_hypB_le` for the steps of
 the first stage, at the state their prefix leaves; `t = n_in` for the four one-template stages), which is
 at most `Hw n p U_in` (`stage_le_Hw`), and **`Hw_lt_Tb`**: `Hw n p U_in < 2^(Tb n p)` (no input promise).
 So `pw_hypB`, `stage_hypB`: (b) holds at every `c ≥ 1`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-- **The non-gate size is below `2^(Tb n p)`.** -/
theorem Hw_lt_Tb (n p : ℕ) (Uin : UM n p) : Hw n p Uin < 2 ^ Prm.Tb n p := by
  have h := Hw_le_poly n p Uin
  have hp := GateX.pow_le_two_pow 11 (n + p)
  have hC : (461648 * 11183 + 2 ^ 23 * 49250 ^ 11) * (Nat.factorial 11 * 2 ^ 11) < 2 ^ 240 := by
    norm_num [Nat.factorial]
  have hX : 1 ≤ 2 ^ (3 * n + (n + p)) := Nat.one_le_two_pow
  have e1 : (2 ^ n) ^ 3 = 2 ^ (3 * n) := by rw [← pow_mul, Nat.mul_comm]
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  calc Hw n p Uin ≤ (461648 * 11183 + 2 ^ 23 * 49250 ^ 11) * (2 ^ n) ^ 3 * (n + p + 1) ^ 11 := h
    _ ≤ (461648 * 11183 + 2 ^ 23 * 49250 ^ 11) * (2 ^ n) ^ 3 *
        ((Nat.factorial 11 * 2 ^ 11) * 2 ^ (n + p)) := Nat.mul_le_mul_left _ hp
    _ = (461648 * 11183 + 2 ^ 23 * 49250 ^ 11) * (Nat.factorial 11 * 2 ^ 11) * 2 ^ (3 * n + (n + p)) := by
        rw [e1, pow_add]; ring
    _ < 2 ^ 240 * 2 ^ (3 * n + (n + p)) := Nat.mul_lt_mul_of_pos_right hC hX
    _ = 2 ^ (240 + (3 * n + (n + p))) := by rw [pow_add 2 240]
    _ ≤ 2 ^ Prm.Tb n p := Nat.pow_le_pow_right (by norm_num) (by rw [hT]; omega)

/-- A stage's inputs and entries are at most its size term. -/
theorem stH_ge (W nIn : ℕ) (xs : List XE) : nIn + xs.length ≤ stH W nIn xs := by
  unfold stH
  have : nIn + (xletsProg nIn xs).length + xs.length + 1 ≤
      (nIn + (xletsProg nIn xs).length + xs.length + 1) * (W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **Each stage's `n_in + |prog|` is at most `Hw`.** -/
theorem stage_le_Hw (n p : ℕ) (Uin : UM n p) :
    WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length ≤ Hw n p Uin ∧
    WireT.nT n p (RS.rCh n p) + (WireT.progT n p (RS.rCh n p)).length ≤ Hw n p Uin ∧
    WireC.nC n p (RS.rCh n p) + (WireC.progC n p (RS.rCh n p)).length ≤ Hw n p Uin ∧
    WireR.nIn n p (RS.rCh n p) + (WireR.progR n p (RS.rCh n p)).length ≤ Hw n p Uin ∧
    WireQ.nInq n p + (WireQ.progQ n p).length ≤ Hw n p Uin := by
  have h1 := stH_ge (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))
  have h2 := stH_ge (WireT.WT n p (RS.rCh n p)) (WireT.nT n p (RS.rCh n p)) (WireT.progT n p (RS.rCh n p))
  have h3 := stH_ge (WireC.WW n p (RS.rCh n p)) (WireC.nC n p (RS.rCh n p)) (WireC.progC n p (RS.rCh n p))
  have h4 := stH_ge (WireR.WWr n p (RS.rCh n p)) (WireR.nIn n p (RS.rCh n p)) (WireR.progR n p (RS.rCh n p))
  have h5 := stH_ge (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p)
  unfold Hw
  omega

/-- **(a)**: a constant below `2000 c` is below `2^(c Tb n p)`. -/
theorem hypA {x c : ℕ} (n p : ℕ) (hx : x ≤ 2000 * c) : x < 2 ^ (c * Prm.Tb n p) := by
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have : x ≤ c * Prm.Tb n p := by rw [hT]; nlinarith
  exact lt_of_le_of_lt this Nat.lt_two_pow_self

/-- `2^(Tb)` is at most `2^(c Tb)` for `c ≥ 1`. -/
theorem two_pow_Tb_le {c : ℕ} (hc : 1 ≤ c) (n p : ℕ) : 2 ^ Prm.Tb n p ≤ 2 ^ (c * Prm.Tb n p) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hc)

/-- The step's `t + |entries|` is at most the first stage's `n_in + |prog|`. -/
theorem pw_hypB_le {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    {l₁ l₂ : List Step} {s : Step} (hl : pwSteps (FirstWT.pWEnvs n p r Uin) = l₁ ++ s :: l₂) :
    (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1) l₁
        (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r,
          WireP.nIn n p r)).2.2.2.2.1 + (s.1.eval s.2.1 []).length ≤
      WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length := by
  have hw : runSteps (l₁ ++ s :: l₂) = WireP.prog n p r (AddrP.Mtop n p Uin) := by rw [← hl, pwSteps_at]
  rw [← hw, runSteps_append, runSteps_cons, foldS_eq]
  simp only [Step.xs, List.length_append, List.length_map]
  omega

/-- **(b) for every step of the first stage**, at `Z = c Tb n p`, `c ≥ 1`. -/
theorem pw_hypB {n p : ℕ} {Uin : UM n p} {c : ℕ} (hc : 1 ≤ c) {l₁ l₂ : List Step} {s : Step}
    (hl : pwSteps (FirstWT.pWEnvs n p (RS.rCh n p) Uin) = l₁ ++ s :: l₂) :
    (foldS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) l₁
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p (RS.rCh n p),
          WireP.nIn n p (RS.rCh n p))).2.2.2.2.1 + (s.1.eval s.2.1 []).length < 2 ^ (c * Prm.Tb n p) :=
  lt_of_le_of_lt ((pw_hypB_le hl).trans (stage_le_Hw n p Uin).1)
    (lt_of_lt_of_le (Hw_lt_Tb n p Uin) (two_pow_Tb_le hc n p))

/-- **(b) for a one-template stage** (`t = n_in`), at `Z = c Tb n p`, `c ≥ 1`. -/
theorem stage_hypB {n p : ℕ} {Uin : UM n p} {c nIn : ℕ} {prog : List XE} {q : RT.XP} {E : Env}
    (hc : 1 ≤ c) (hq : q.eval E [] = prog) (hle : nIn + prog.length ≤ Hw n p Uin) :
    nIn + (q.eval E []).length < 2 ^ (c * Prm.Tb n p) := by
  rw [hq]
  exact lt_of_le_of_lt hle (lt_of_lt_of_le (Hw_lt_Tb n p Uin) (two_pow_Tb_le hc n p))

end W1k

end IBC

end LinearQuerySynthesis

