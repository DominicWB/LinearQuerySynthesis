import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Val
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinIface

/-!
The phase oracles of `amp3V` in closed form (`phaseC_eq0`, `phaseC_eq1`): Bennett's construction of
the zero test, lowered, is `xW (W+2)`, the lowered triples of the inputs `j < |Q|` (`trF`), the copy
gates, the lowered reversed triples in descending order (`trR`), `xW (W+2)` (`benC`); the phase oracle
is that, `zW` on the target, and that again (`phC`). `amp3V_eq`: the whole value, piece by piece.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace Amp3T

open SLC Elem Elem.GenQ NumL IBC IBC.LP

section Pos

variable (W : ℕ) (Q : List ℕ)

theorem posF_lt {i : ℕ} (h : i < Q.length) : posF W Q i = Q.getD i 0 := by
  unfold posF; rw [ite_eq_left h]

theorem posF_ge {i : ℕ} (h1 : Q.length ≤ i) (h2 : i - Q.length < 2 * Q.length + 3) :
    posF W Q i = W + 2 + (i - Q.length) := by
  unfold posF; rw [ite_eq_right (by omega), ite_eq_left h2]; omega

end Pos

/-! ### The lowered circuit -/

/-- The lowered forward triple of input `j`. -/
def trF (W : ℕ) (Q : List ℕ) (j : ℕ) : ECirc ℕ :=
  [EG.CNOT (Q.getD j 0) (W + 2 + j * 2 + 1)] ++ xW (W + 2 + j * 2 + 1) ++
    ccxW (W + 2 + j * 2) (W + 2 + j * 2 + 1) (W + 2 + j * 2 + 2)

/-- The lowered reversed triple of input `j`. -/
def trR (W : ℕ) (Q : List ℕ) (j : ℕ) : ECirc ℕ :=
  ccxW (W + 2 + j * 2) (W + 2 + j * 2 + 1) (W + 2 + j * 2 + 2) ++ xW (W + 2 + j * 2 + 1) ++
    [EG.CNOT (Q.getD j 0) (W + 2 + j * 2 + 1)]

/-- Bennett's construction with the copy gates `cp`, lowered. -/
def benC (W : ℕ) (Q : List ℕ) (cp : ECirc ℕ) : ECirc ℕ :=
  xW (W + 2) ++ (List.range Q.length).flatMap (trF W Q) ++ cp ++
    (List.range Q.length).flatMap (fun i => trR W Q (Q.length - 1 - i)) ++ xW (W + 2)

/-- The phase oracle. -/
def phC (W : ℕ) (Q : List ℕ) (cp : ECirc ℕ) : ECirc ℕ :=
  benC W Q cp ++ zW (W + 2 + Q.length * 2 + 2) ++ benC W Q cp

/-- The copy gates of the zero test and of the negated zero test. -/
def cp0 (W k : ℕ) : ECirc ℕ := [EG.CNOT (W + 2 + k * 2) (W + 2 + k * 2 + 2)]

def cp1 (W k : ℕ) : ECirc ℕ :=
  [EG.CNOT (W + 2 + k * 2) (W + 2 + k * 2 + 1)] ++ xW (W + 2 + k * 2 + 1) ++
    [EG.CNOT (W + 2 + k * 2 + 1) (W + 2 + k * 2 + 2)] ++ xW (W + 2 + k * 2 + 1) ++
    [EG.CNOT (W + 2 + k * 2) (W + 2 + k * 2 + 1)]

theorem lower_append (c₁ c₂ : RCirc ℕ) : RCirc.lower (c₁ ++ c₂) = RCirc.lower c₁ ++ RCirc.lower c₂ :=
  List.flatMap_append

theorem lower_cons (g : RG ℕ) (c : RCirc ℕ) : RCirc.lower (g :: c) = g.lower ++ RCirc.lower c :=
  List.flatMap_cons

theorem lower_flatMap (l : List ℕ) (f : ℕ → RCirc ℕ) :
    RCirc.lower (l.flatMap f) = l.flatMap (fun j => RCirc.lower (f j)) :=
  List.flatMap_assoc

theorem flatMap_reverse_range {α : Type*} (k : ℕ) (f : ℕ → List α) :
    (List.range k).reverse.flatMap f = (List.range k).flatMap (fun i => f (k - 1 - i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : (List.range (k + 1)).reverse.flatMap f =
        f k ++ (List.range k).flatMap (fun i => f (k - 1 - i)) := by
      rw [List.range_succ, List.reverse_append, List.flatMap_append, ih, List.reverse_singleton,
        List.flatMap_singleton]
    rw [hl, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    refine congrArg₂ (· ++ ·) (by simp) (List.flatMap_congr fun i _ => ?_)
    show f (k - 1 - i) = f (k + 1 - 1 - (i + 1))
    congr 1
    omega

section Lower

variable (W : ℕ) (Q : List ℕ)

theorem lower_triple {j : ℕ} (hj : j < Q.length) :
    RCirc.lower (triple (posF W Q) Q.length j) = trF W Q j := by
  have e0 : posF W Q j = Q.getD j 0 := posF_lt W Q hj
  have e1 : posF W Q (Q.length + 2 * j + 1) = W + 2 + j * 2 + 1 := by
    rw [posF_ge W Q (by omega) (by omega)]; omega
  have e2 : posF W Q (Q.length + 2 * j) = W + 2 + j * 2 := by
    rw [posF_ge W Q (by omega) (by omega)]; omega
  have e3 : posF W Q (Q.length + 2 * j + 2) = W + 2 + j * 2 + 2 := by
    rw [posF_ge W Q (by omega) (by omega)]; omega
  simp only [triple, lower_cons, RG.lower, e0, e1, e2, e3]
  rw [ite_eq_left (by omega)]
  rfl

theorem lower_triple_rev {j : ℕ} (hj : j < Q.length) :
    RCirc.lower (triple (posF W Q) Q.length j).reverse = trR W Q j := by
  have e0 : posF W Q j = Q.getD j 0 := posF_lt W Q hj
  have e1 : posF W Q (Q.length + 2 * j + 1) = W + 2 + j * 2 + 1 := by
    rw [posF_ge W Q (by omega) (by omega)]; omega
  have e2 : posF W Q (Q.length + 2 * j) = W + 2 + j * 2 := by
    rw [posF_ge W Q (by omega) (by omega)]; omega
  have e3 : posF W Q (Q.length + 2 * j + 2) = W + 2 + j * 2 + 2 := by
    rw [posF_ge W Q (by omega) (by omega)]; omega
  simp only [triple, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    lower_cons, RG.lower, e0, e1, e2, e3]
  rw [ite_eq_left (by omega)]
  rfl

theorem posF_k : posF W Q Q.length = W + 2 := by
  rw [posF_ge W Q le_rfl (by omega)]; omega

/-- **The lowered forward pass.** -/
theorem lower_fwd :
    RCirc.lower (RG.X (posF W Q Q.length) :: (List.range Q.length).flatMap (triple (posF W Q) Q.length)) =
      xW (W + 2) ++ (List.range Q.length).flatMap (trF W Q) := by
  rw [lower_cons, lower_flatMap, RG.lower, posF_k]
  congr 1
  apply List.flatMap_congr
  intro j hj
  exact lower_triple W Q (List.mem_range.1 hj)

/-- **The lowered reversed triples**, in descending order. -/
theorem lower_revs :
    RCirc.lower ((List.range Q.length).flatMap (triple (posF W Q) Q.length)).reverse =
      (List.range Q.length).flatMap (fun i => trR W Q (Q.length - 1 - i)) := by
  rw [List.reverse_flatMap, lower_flatMap, flatMap_reverse_range]
  apply List.flatMap_congr
  intro i hi
  have := List.mem_range.1 hi
  exact lower_triple_rev W Q (by omega)

theorem lower_rev :
    RCirc.lower (RG.X (posF W Q Q.length) :: (List.range Q.length).flatMap (triple (posF W Q) Q.length)).reverse =
      (List.range Q.length).flatMap (fun i => trR W Q (Q.length - 1 - i)) ++ xW (W + 2) := by
  rw [List.reverse_cons, lower_append, lower_revs, posF_k]
  simp only [RCirc.lower, List.flatMap_cons, List.flatMap_nil, List.append_nil, RG.lower]

theorem tgt_eq : W + (2 + (2 * Q.length + 2)) = W + 2 + Q.length * 2 + 2 := by omega

/-- **The first phase oracle** (the zero test), lowered. -/
theorem phaseC_eq0 :
    phaseC (posF W Q) Q.length (ztG Q.length Q.length) (Q.length + 2 * Q.length)
      (W + (2 + (2 * Q.length + 2))) = phC W Q (cp0 W Q.length) := by
  have hp : posF W Q (Q.length + 2 * Q.length) = W + 2 + Q.length * 2 := by
    rw [posF_ge W Q (by omega) (by omega)]; omega
  have hb : RCirc.lower (bennett (posF W Q) Q.length (ztG Q.length Q.length)
      [(Q.length + 2 * Q.length, W + (2 + (2 * Q.length + 2)))]) = benC W Q (cp0 W Q.length) := by
    rw [bennett, lower_append, lower_append, RCirc.rev, fwdRC_ztG, lower_fwd, lower_rev]
    simp only [copyRC, List.map_cons, List.map_nil, RCirc.lower, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, RG.lower, hp, tgt_eq, benC, cp0, List.append_assoc]
  rw [phaseC, hb, phC, tgt_eq]

/-- **The second phase oracle** (the negated zero test), lowered. -/
theorem phaseC_eq1 :
    phaseC (posF W Q) Q.length (ztG Q.length Q.length ++ [Gt.not (Q.length + 2 * Q.length)])
      (Q.length + (2 * Q.length + 1)) (W + (2 + (2 * Q.length + 2))) = phC W Q (cp1 W Q.length) := by
  have hp : posF W Q (Q.length + 2 * Q.length) = W + 2 + Q.length * 2 := by
    rw [posF_ge W Q (by omega) (by omega)]; omega
  have hp1 : posF W Q (Q.length + (2 * Q.length + 1)) = W + 2 + Q.length * 2 + 1 := by
    rw [posF_ge W Q (by omega) (by omega)]; omega
  have hb : RCirc.lower (bennett (posF W Q) Q.length (ztG Q.length Q.length ++ [Gt.not (Q.length + 2 * Q.length)])
      [(Q.length + (2 * Q.length + 1), W + (2 + (2 * Q.length + 2)))]) = benC W Q (cp1 W Q.length) := by
    rw [bennett, lower_append, lower_append, RCirc.rev, fwdRC_ztG_not, List.reverse_append,
      lower_append, lower_append, lower_fwd, lower_rev]
    simp only [copyRC, List.map_cons, List.map_nil, RCirc.lower, List.flatMap_nil,
      List.flatMap_cons, List.append_nil, RG.lower, hp, hp1, tgt_eq, benC, cp1,
      List.append_assoc, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [phaseC, hb, phC, tgt_eq]

end Lower

theorem nadjL_eq (l : List (NOp Unit)) : nadjL l = nopAdjL l := by
  have h : (nadj : NOp Unit → NOp Unit) = nopAdj := by funext o; cases o <;> rfl
  rw [nadjL, nopAdjL, h]

/-- **The value, piece by piece**: the call, the first phase oracle, the adjoint call, the second
phase oracle, the call. -/
theorem amp3V_eq (W : ℕ) (D : List ℕ) (osN : List (NOp Unit)) :
    amp3V W D osN = (osN ++ nofCirc [EG.H W, EG.H (W + 1)]) ++
      nofCirc (phC W (qL W D) (cp0 W (qL W D).length)) ++
      (nofCirc [EG.H (W + 1), EG.H W] ++ nopAdjL osN) ++
      nofCirc (phC W (qL W D) (cp1 W (qL W D).length)) ++ (osN ++ nofCirc [EG.H W, EG.H (W + 1)]) := by
  rw [amp3V, amp3N, phaseC_eq0, phaseC_eq1]
  congr 2
  rw [nadjL_eq, nopAdjL, nopAdjL, List.map_append, List.reverse_append]
  rfl

end Amp3T

end GenA2

end RS

end Refined

end LinearQuerySynthesis

