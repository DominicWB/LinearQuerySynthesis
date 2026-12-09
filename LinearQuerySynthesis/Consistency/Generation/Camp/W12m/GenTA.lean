import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAC
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV

set_option autoImplicit false

/-! # The generator of the terminal environment `envTA` (`EnvGenZAB` at `BdA2`) -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12m

open Exec Gen Refined W1jB W1ga

theorem scr_rE : scr rE = 36 := by unfold scr; rw [rE_ops]

theorem ScT_le : ScT ≤ 28216 := by
  have h := txE_ops
  unfold ScT
  rw [taE_ops0]
  omega

theorem pow20 (Zi : ℕ) : 2 ^ (Zi + 20) = 1048576 * 2 ^ Zi := by rw [pow_add]; ring

/-- **The budget of the terminal generator**: `(n + p + 1)³`. -/
def BdTA (n p : ℕ) : ℕ := (n + p + 1) ^ 3

/-- The power table written into array `g + 2` is table `0` of `envTA`. -/
theorem powL_envTA (n p i : ℕ) :
    (AsmT.powL (WTA9.bdP n p (RS.rCh n p) + 1)).getD i 0 = (WTA9.envTA n p (RS.rCh n p)).tz 0 i := by
  show _ = if 0 = 0 ∧ i ≤ WTA9.bdP n p (RS.rCh n p) then (2 : ℤ) ^ i else 0
  by_cases hi : i ≤ WTA9.bdP n p (RS.rCh n p)
  · simp only [true_and, hi, ↓reduceIte]
    exact AsmT.powL_get (by omega)
  · have hl : (AsmT.powL (WTA9.bdP n p (RS.rCh n p) + 1)).length ≤ i := by
      simp only [AsmT.powL, List.length_map, List.length_range]; omega
    simp only [true_and, hi, ↓reduceIte]
    exact List.getD_eq_default _ _ hl

/--  **The generator program**: atoms phase `wt1 b`, then the arrays `ta2 g b`. -/
def taGen (g b : ℕ) : Prog := .seq (wt1 b) (ta2 g b)

set_option maxHeartbeats 1000000 in
/--
**The generator of `envTA`, explicit** (stronger): the program `taGen g b`, the constant `KTA = 2^102`, the
budget `(n + p + 1)³`, every input (no promise), every array base `g` (no `4 ≤ g` needed), and the tape kept; the
body of the target `EnvGenZB`.
-/
theorem genTA_tape (T : ℕ) (hT : 1 ≤ T) (g : ℕ) :
    ∀ b a Zi, 8 ≤ b → g + 2 + 2 * T ≤ a → b + a < 2 ^ Zi → ∀ (n p : ℕ) (Uin : UM n p),
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ (∀ i, s.arr 0 i = (matCells Uin).getD i 0) ∧
          ∀ A, g ≤ A → A < g + 2 + 2 * T → ∀ i, s.arr A i = 0) (taGen g b)
        (fun s s' => EnvAt s' g T (WTA9.envTA n p (RS.rCh n p)) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
          (∀ A < a, (A < g ∨ g + 2 + 2 * T ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out)
        (KTA * BdTA n p * cB Zi) := by
  intro b a Zi hb ha hZ n p Uin s ⟨h0, h1, _, hz⟩
  rw [taGen, run_seq_val, run_seq_cost]
  have hp := pow20 Zi
  have hS := ScT_le
  have hY1 : b + 128 + scr rE < 2 ^ (Zi + 20) := by rw [scr_rE, hp]; omega
  have hY2 : b + 2 * g + 128 + ScT < 2 ^ (Zi + 20) := by rw [hp]; omega
  obtain ⟨⟨A1, lo1, ar1, ou1⟩, c1⟩ := wt1_spec b (Zi + 20) n p hb hY1 s h0 h1
  generalize (wt1 b).run s = R1 at A1 lo1 ar1 ou1 c1 ⊢
  obtain ⟨⟨e0, e2, eo, lo2, ou2⟩, c2⟩ := ta2_spec g b (Zi + 20) n p hb hY2 R1.val A1
    (fun i => by rw [ar1]; exact ⟨hz g le_rfl (by omega) i, hz (g + 2) (by omega) (by omega) i⟩)
  generalize (ta2 g b).run R1.val = R2 at e0 e2 eo lo2 ou2 c2 ⊢
  have keep : ∀ A, A ≠ g → A ≠ g + 2 → R2.val.arr A = s.arr A :=
    fun A a0 a2 => by rw [eo A a0 a2, ar1]
  have z0 : ∀ A, g ≤ A → A < g + 2 + 2 * T → A ≠ g → A ≠ g + 2 → ∀ i, R2.val.arr A i = 0 :=
    fun A l u a0 a2 i => by rw [keep A a0 a2]; exact hz A l u i
  have hen : ∀ i, R2.val.arr g i = (WTA9.envTA n p (RS.rCh n p)).en i := e0
  have hez : ∀ i, R2.val.arr (g + 1) i = (WTA9.envTA n p (RS.rCh n p)).ez i := fun i => by
    rw [z0 (g + 1) (by omega) (by omega) (by omega) (by omega) i]; rfl
  have htab : ∀ t < T, ∀ i, R2.val.arr (g + 2 + 2 * t) i = (WTA9.envTA n p (RS.rCh n p)).tz t i ∧
      R2.val.arr (g + 3 + 2 * t) i = (WTA9.envTA n p (RS.rCh n p)).tn t i := by
    intro t ht i
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · refine ⟨?_, ?_⟩
      · rw [show g + 2 + 2 * 0 = g + 2 by omega, e2 i]; exact powL_envTA n p i
      · rw [show g + 3 + 2 * 0 = g + 3 by omega, z0 (g + 3) (by omega) (by omega) (by omega) (by omega) i]; rfl
    · obtain ⟨hz1, hz2⟩ := WTA9.envTA_zero n p (RS.rCh n p) t htp i
      rw [hz1, hz2]
      exact ⟨z0 _ (by omega) (by omega) (by omega) (by omega) i, z0 _ (by omega) (by omega) (by omega) (by omega) i⟩
  have hzero : ∀ t, T ≤ t → ∀ i, (WTA9.envTA n p (RS.rCh n p)).tz t i = 0 ∧
      (WTA9.envTA n p (RS.rCh n p)).tn t i = 0 := fun t ht i => WTA9.envTA_zero n p _ t (by omega) i
  have hAt : EnvAt R2.val g T (WTA9.envTA n p (RS.rCh n p)) := ⟨hen, hez, htab, hzero⟩
  exact ⟨⟨hAt, fun j hj => (lo2 j hj).trans (lo1 j hj), fun A _ hor => keep A (by omega) (by omega),
    ou2.trans ou1⟩, (Nat.add_le_add c1 c2).trans (cost_ta n p Zi)⟩

/-- **The generator of `envTA` at the budget `(n + p + 1)³`** (`EnvGenZB`, including tape preservation
`s'.out = s.out`), for every `T ≥ 1`, proved via `genTA_tape`. -/
theorem genTA_cube (T : ℕ) (hT : 1 ≤ T) (g : ℕ) :
    W1jB.EnvGenZB BdTA (fun n p _ => WTA9.envTA n p (RS.rCh n p)) g T := by
  refine ⟨fun b _ => taGen g b, KTA, fun b a Zi hb ha _ hZ n p Uin s hs => ?_⟩
  -- `EnvGenZB` preserves the output tape (`s'.out = s.out`).
  exact genTA_tape T hT g b a Zi hb ha hZ n p Uin s hs

/-- The cube budget sits in Theorem A.2's generation budget: `(n + p + 1)³ ≤ SA2 · vA2²`. -/
theorem bdTA_le_bdA2 (n p : ℕ) : BdTA n p ≤ D12.BdA2 n p := by
  unfold BdTA D12.BdA2 SA2
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos n)
  have h3 : 1 ≤ vA2 n p ^ 2 := Nat.one_le_pow _ _ (by unfold vA2; omega)
  calc (n + p + 1) ^ 3 = 1 * ((n + p + 1) * (n + p + 1) ^ 2) * 1 := by ring
    _ ≤ (2 ^ n) ^ 2 * ((2 ^ n + p) * (n + p + 1) ^ 2) * vA2 n p ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ (by omega))) h3
    _ = (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 * vA2 n p ^ 2 := by ring

/--
 **The generator of the terminal environment at `BdA2`**: the hypothesis `hgen` of `tmplV2_term`,
`tmplV_term`, `stageInV2_term`, for every `T ≥ 1`.
-/
theorem genTA_A2 (T : ℕ) (hT : 1 ≤ T) :
    ∀ g, 4 ≤ g → W1jB.EnvGenZAB D12.BdA2 (fun n p _ => WTA9.envTA n p (RS.rCh n p)) g T :=
  fun g _ => W1jB.EnvGenZAB.mono bdTA_le_bdA2 (genTA_cube T hT g).toA

end W12m

end IBC

end LinearQuerySynthesis

