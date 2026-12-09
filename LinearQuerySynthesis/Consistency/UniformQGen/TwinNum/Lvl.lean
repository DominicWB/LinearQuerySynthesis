import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Xfer
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Aff
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.FrVal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `prmT`: a twin of a continuation on the table `W12` gives an `NPTwin`.
* `frOutT_twinP`, `frInT_twinP`: the tested wires of the ports (three, one progression).
* `cardWRE_twinP`, `s_twinP`, `dimR_twinP`: over `[n, p, i]`, the table entries brought in by
  `xfer_twin`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open IBC IBC.LP IBC.LP.TN Elem Elem.GenQ

theorem getD_gv (n p j : ℕ) : (W12 n p).getD j 0 = gv n p j := rfl

attribute [local irreducible] gv

/-- **A continuation on the table is an `NPTwin`.** -/
theorem prmT {T : LProg} (v : ℕ → ℕ → List ℤ) (WT : ℕ → ℕ → ℕ)
    (hWT : ∀ n p, WT n p ≤ 2 ^ 23 * (n + p + 1) ^ 3)
    (hT : ∀ n p B, 1024 * (n + p + 1) ≤ B → IsTwin T 152
      (fun ys _ => ys = (W12 n p).map (fun x : ℕ => (x : ℤ))) (fun _ _ => v n p) (fun _ => WT n p)
      (fun _ => B)) : NPTwin v := by
  refine ⟨prmP T, 2 ^ 24, 3, fun n p => ?_⟩
  have hs : 1 ≤ n + p + 1 := by omega
  have hs3 : n + p + 1 ≤ (n + p + 1) ^ 3 := by
    calc n + p + 1 = (n + p + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + p + 1) ^ 3 := Nat.pow_le_pow_right hs (by norm_num)
  have := hWT n p
  exact prmP_twin n p (hT n p (2 ^ 24 * (n + p + 1)) (by omega)) _ _ (by omega) le_rfl (by omega)

theorem gv_bd (n p j c d : ℕ) (h : b12.getD j (0, 0, 0) = (c, d, 0)) : gv n p j ≤ c * (n + p + 1) ^ d := by
  have := gv_le n p j
  rw [h] at this
  simpa [bev] using this

theorem sq_le_cube (s : ℕ) : s ^ 2 ≤ s ^ 3 ∨ s = 0 := by
  rcases Nat.eq_zero_or_pos s with h | h
  · exact Or.inr h
  · exact Or.inl (Nat.pow_le_pow_right h (by norm_num))

/-- **The tested wires of the input port.** -/
theorem frInT_twinP : NPTwin frInT := by
  refine prmT (T := .loop (.var 121) (affB 22 152)) _ (fun n p => 2 + gv n p 121 * (3 + 2))
    (fun n p => ?_) (fun n p B hB => ?_)
  · have h := gv_bd n p 121 10170 2 (by decide)
    have hs := sq_le_cube (n + p + 1)
    have : 1 ≤ (n + p + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rcases hs with hs | hs <;> [omega; omega]
  · have hW := W12_lt n p hB
    have hM := M_lt n p hB
    have m1 := gv_M n p 22
    have m2 := gv_M n p 121
    have hl := loopAff_twin (W12 n p) 22 121 (by rw [W12_len]; omega) (by rw [W12_len]; omega) B hW
      (by rw [getD_gv, getD_gv]; omega)
    rw [W12_len] at hl
    refine TW5.weaken hl (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by rw [getD_gv])
      (fun _ _ _ _ => le_rfl)
    rw [frInT_eq, getD_gv, getD_gv, v121, f22]
    rfl

/-! ### Over `[n, p, i]` -/

theorem map3 (n p i : ℕ) : ([n, p, i] : List ℕ).map (fun x : ℕ => (x : ℤ)) = [(n : ℤ), (p : ℤ), (i : ℤ)] := rfl

/-- The card of the register wires of level `i`. -/
def wreL : List Stp := [(.mul, .var 2, .var 3), (.add, .var 5, .var 4)]

theorem wre_env (n p i a b : ℕ) :
    nLets wreL [n, p, i, a, b] = [n, p, i, a, b, i * a, i * a + b] := rfl

theorem map5 (n p i a b : ℕ) : ([n, p, i, a, b] : List ℕ).map (fun x : ℕ => (x : ℤ)) =
    ([n, p, i, a] : List ℕ).map (fun x : ℕ => (x : ℤ)) ++ [(b : ℤ)] := rfl

theorem map4 (n p i a : ℕ) : ([n, p, i, a] : List ℕ).map (fun x : ℕ => (x : ℤ)) =
    ([n, p, i] : List ℕ).map (fun x : ℕ => (x : ℤ)) ++ [(a : ℤ)] := rfl

theorem cardWRE_twinP : NPITwin fun n p i _ => [(Enum.card (WRE n p i) : ℤ)] := by
  refine ⟨.count ((txP 69).call 2 4 [.var 0, .var 1]) (.count ((txP 71).call 2 5 [.var 0, .var 1])
    (letsP wreL (.out (.var 6)))), 2 ^ 20, 2, fun n p i hi => ?_⟩
  have hs : 1 ≤ n + p + 1 := by omega
  have hB : 1024 * (n + p + 1) ≤ 2 ^ 20 * (n + p + 1) := by omega
  have hW := W12_lt n p hB
  have hM := M_lt n p hB
  have m69 := gv_M n p 69
  have m71 := gv_M n p 71
  have m135 := gv_M n p 135
  have e135 : gv n p 135 = Prm.J n * gv n p 69 := by rw [gv_135, f6]
  have hle : i * gv n p 69 ≤ gv n p 135 := by rw [e135]; exact Nat.mul_le_mul_right _ hi
  have e := wre_env n p i (gv n p 69) (gv n p 71)
  have hO := outG_twin ((nLets wreL [n, p, i, gv n p 69, gv n p 71]).map (fun x : ℕ => (x : ℤ)))
    (show 6 < 5 + 2 by omega)
  have ht := tbl_twin wreL [n, p, i, gv n p 69, gv n p 71] rfl (by decide)
    (by simp [LetsWS, wreL, Atom.WS]) hO 4 (2 ^ 20 * (n + p + 1)) (by simp [wreL]) (Nat.zero_le _)
    (by
      rw [e]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have hn : n + p + 180 * n < 2 ^ (2 ^ 20 * (n + p + 1)) := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hJ := Prm.J_le n
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have h2 := xfer_twin (([n, p, i, gv n p 69] : List ℕ).map (fun x : ℕ => (x : ℤ))) rfl n p rfl rfl
    (by norm_num) 71 (by norm_num) (body := letsP wreL (.out (.var 6)))
    (TW5.weaken ht (fun _ _ _ hp => by rw [hp, map5]) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)) _ hB le_rfl
  have h1 := xfer_twin (([n, p, i] : List ℕ).map (fun x : ℕ => (x : ℤ))) rfl n p rfl rfl (by norm_num) 69
    (by norm_num) (TW5.weaken h2 (fun _ _ _ hp => by rw [hp, map4]) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) _ hB le_rfl
  have b69 := gv_bd n p 69 10363 2 (by decide)
  have b71 := gv_bd n p 71 4709 1 (by decide)
  simp only [pow_one] at b71
  have hsq : n + p + 1 ≤ (n + p + 1) ^ 2 := by nlinarith
  refine TW5.weaken h1 (fun _ _ _ hp => by rw [hp]; rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  · show [((nLets wreL [n, p, i, gv n p 69, gv n p 71]).map (fun x : ℕ => (x : ℤ))).getD 6 0] =
      [((Enum.card (WRE n p i) : ℕ) : ℤ)]
    rw [e, getD_map_cast, card_WRE, ← v69, ← v71]
    rfl
  · have hl2 : wreL.length = 2 := rfl
    omega

/-- `J - i`. -/
def jmL : List Stp := [(.monus, .var 3, .var 2)]

/-- The dimension of level `i`, `sched^[J - i] (2^n)`, then `T` (on `[n, p, i, J, J - i, 2^n, 0, dim, _]`). -/
def dimP (T : LProg) : LProg :=
  .count ((txP 6).call 2 4 [.var 0, .var 1]) (letsP jmL (powG 5 (.var 0) (schedG 7 (.var 5) (.var 4) T)))

theorem dimP_twin (n p i : ℕ) (hi : i ≤ Prm.J n) {T : LProg} {O : List ℤ} {WT : ℕ} (B : ℕ)
    (hB : 1024 * (n + p + 1) ≤ B)
    (hT : IsTwin T 9 (fun ys _ => ys = [(n : ℤ), (p : ℤ), (i : ℤ), (Prm.J n : ℤ), ((Prm.J n - i : ℕ) : ℤ),
      ((2 ^ n : ℕ) : ℤ), 0, (Prm.dim n i : ℤ), ((min (Prm.J n - i) (Prm.J n) : ℕ) : ℤ)])
      (fun _ _ => O) (fun _ => WT) (fun _ => B)) :
    IsTwin (dimP T) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)]) (fun _ _ => O)
      (fun _ => 4 + (2 ^ 16 * (n + p + 1) + (2 + gv n p 6 * (2 + 2))) +
        (1 + (13 + 14 * n + (13 + 18 * (Prm.J n - i) + WT)))) (fun _ => B) := by
  have hJ := Prm.J_le n
  have hs : 1 ≤ n + p + 1 := by omega
  have hBn : n + 1 ≤ B := by omega
  have h2n : 2 ^ n < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hJB : Prm.J n - i < 2 ^ B := lt_of_le_of_lt (by omega) (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (show 180 * n ≤ B by omega)))
  have t3 := schedGK_twin (x0 := .var 5) (c := .var 4) (T := T)
    [(n : ℤ), (p : ℤ), (i : ℤ), (Prm.J n : ℤ), ((Prm.J n - i : ℕ) : ℤ), ((2 ^ n : ℕ) : ℤ), 0] rfl n
    (Prm.J n - i) rfl rfl (show 5 < 7 by omega) rfl (show 4 < 7 by omega) rfl
    hT _ B le_rfl le_rfl h2n hJB (by omega)
  have t2 := powG_twin (c := .var 0) [(n : ℤ), (p : ℤ), (i : ℤ), (Prm.J n : ℤ), ((Prm.J n - i : ℕ) : ℤ)]
    rfl n rfl (show 0 < 5 by omega) rfl t3 _ B le_rfl le_rfl (by omega) (by omega)
  have e : nLets jmL [n, p, i, Prm.J n] = [n, p, i, Prm.J n, Prm.J n - i] := rfl
  have t1 := tbl_twin jmL [n, p, i, Prm.J n] rfl (by decide) (by simp [LetsWS, jmL, Atom.WS])
    (by rw [e]; exact t2) _ B le_rfl le_rfl (by
      rw [e]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have h1 : n + p + 180 * n < 2 ^ B := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)
  have t0 := xfer_twin (([n, p, i] : List ℕ).map (fun x : ℕ => (x : ℤ))) rfl n p rfl rfl (by norm_num) 6
    (by norm_num) (TW5.weaken t1 (fun _ _ _ hp => by rw [hp, gv_6]; rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) B hB le_rfl
  refine TW5.weaken t0 (fun _ _ _ hp => by rw [hp]; rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  simp only [jmL, List.length_cons, List.length_nil]
  omega

theorem dim_le (n i : ℕ) : Prm.dim n i ≤ 2 ^ n := TNA.sched_le n _

theorem s_env (V : List ℕ) (_hV : V.length = 9) :
    nLets [(.div, .var 7, .lit 128)] V = V ++ [V.getD 7 0 / 128] := by
  simp only [nLets, nOp, aN]
  rfl

theorem s_twinP : NPITwin fun n _ i _ => [(Prm.s n i : ℤ)] := by
  refine ⟨dimP (letsP [(.div, .var 7, .lit 128)] (.out (.var 9))), 2 ^ 18, 1, fun n p i hi => ?_⟩
  have hs : 1 ≤ n + p + 1 := by omega
  have hJ := Prm.J_le n
  have hB : 1024 * (n + p + 1) ≤ 2 ^ 18 * (n + p + 1) := by omega
  have h2n : 2 ^ n < 2 ^ (2 ^ 18 * (n + p + 1)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hd := dim_le n i
  have hO := outG_twin ((nLets [(.div, .var 7, .lit 128)] [n, p, i, Prm.J n, Prm.J n - i, 2 ^ n, 0,
    Prm.dim n i, min (Prm.J n - i) (Prm.J n)]).map (fun x : ℕ => (x : ℤ))) (show 9 < 9 + 1 by omega)
  have ht := tbl_twin [(.div, .var 7, .lit 128)] [n, p, i, Prm.J n, Prm.J n - i, 2 ^ n, 0, Prm.dim n i,
    min (Prm.J n - i) (Prm.J n)] rfl (by decide) (by simp [LetsWS, Atom.WS]) hO 3 (2 ^ 18 * (n + p + 1))
    (by simp) (Nat.zero_le _) (by
      rw [s_env _ rfl]
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.getD_cons_succ,
        List.getD_cons_zero] at hx
      have h1 : n + p + 180 * n < 2 ^ (2 ^ 18 * (n + p + 1)) := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3 : Prm.dim n i / 128 ≤ Prm.dim n i := Nat.div_le_self _ _
      have h4 := min_le_left (Prm.J n - i) (Prm.J n)
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> omega)
  have hd0 := dimP_twin n p i hi (2 ^ 18 * (n + p + 1)) hB
    (TW5.weaken ht (fun _ _ _ hp => by rw [hp]; rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl))
  have b6 := gv_bd n p 6 180 1 (by decide)
  refine TW5.weaken hd0 (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  simp only [pow_one] at b6 ⊢
  omega

theorem dimR_twinP : NPITwin fun n _ i _ => [(dimR (Prm.d₀ n) (Prm.s n) i : ℤ)] := by
  refine ⟨dimP (.out (.var 7)), 2 ^ 18, 1, fun n p i hi => ?_⟩
  have hs : 1 ≤ n + p + 1 := by omega
  have hJ := Prm.J_le n
  have hB : 1024 * (n + p + 1) ≤ 2 ^ 18 * (n + p + 1) := by omega
  have hd0 := dimP_twin n p i hi (2 ^ 18 * (n + p + 1)) hB
    (TW5.weaken (outG_twin [(n : ℤ), (p : ℤ), (i : ℤ), (Prm.J n : ℤ), ((Prm.J n - i : ℕ) : ℤ),
      ((2 ^ n : ℕ) : ℤ), 0, (Prm.dim n i : ℤ), ((min (Prm.J n - i) (Prm.J n) : ℕ) : ℤ)]
      (show 7 < 9 by omega)) (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => Nat.zero_le _))
  have b6 := gv_bd n p 6 180 1 (by decide)
  refine TW5.weaken hd0 (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  · show _ = [((dimR (Prm.d₀ n) (Prm.s n) i : ℕ) : ℤ)]
    rw [Prm.dimR_eq n i hi]
    rfl
  · simp only [pow_one] at b6 ⊢
    omega

/-! ### The tested wires of the output port -/

def frLx : List Stp := [(.add, .var 22, .var 59), (.add, .var 67, .lit 2)]

theorem frx_env (n p : ℕ) :
    nLets frLx (W12 n p) = W12 n p ++ [gv n p 22 + gv n p 59, gv n p 67 + 2] := by
  simp only [frLx, nLets, nOp, aN]
  rw [List.getD_append _ _ _ _ (show 67 < (W12 n p).length by rw [W12_len]; omega)]
  simp only [getD_gv]
  simp

theorem frx_len (n p : ℕ) : (nLets frLx (W12 n p)).length = 154 := by
  rw [frx_env]; simp [W12_len]

theorem frx_get (n p j : ℕ) (hj : j < 152) : (nLets frLx (W12 n p)).getD j 0 = gv n p j := by
  rw [frx_env, List.getD_append _ _ _ _ (by rw [W12_len]; exact hj), getD_gv]

theorem frx_get152 (n p : ℕ) : (nLets frLx (W12 n p)).getD 152 0 = gv n p 22 + gv n p 59 := by
  rw [frx_env, List.getD_append_right _ _ _ _ (by rw [W12_len]), W12_len]
  rfl

theorem frx_get153 (n p : ℕ) : (nLets frLx (W12 n p)).getD 153 0 = gv n p 67 + 2 := by
  rw [frx_env, List.getD_append_right _ _ _ _ (by rw [W12_len]; omega), W12_len]
  rfl

def frOutP : LProg :=
  letsP frLx (.seq (.loop (.var 22) (affB 3 154)) (.seq (.loop (.var 22) (affB 152 154))
    (.loop (.var 153) (affB 66 154))))

theorem frOutT_twinP : NPTwin frOutT := by
  refine prmT (T := frOutP) _ (fun n p => 2 + ((2 + gv n p 22 * (3 + 2)) + ((2 + gv n p 22 * (3 + 2)) +
    (2 + (gv n p 67 + 2) * (3 + 2))))) (fun n p => ?_) (fun n p B hB => ?_)
  · have h22 := gv_bd n p 22 193 1 (by decide)
    have h67 := gv_bd n p 67 8642 1 (by decide)
    simp only [pow_one] at h22 h67
    have hs := sq_le_cube (n + p + 1)
    have : n + p + 1 ≤ (n + p + 1) ^ 3 := by
      calc n + p + 1 = (n + p + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + p + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  · have hW := W12_lt n p hB
    have hM := M_lt n p hB
    have m22 := gv_M n p 22
    have m59 := gv_M n p 59
    have m66 := gv_M n p 66
    have m67 := gv_M n p 67
    have h4 : 4 ≤ 2 ^ B := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hV : ∀ x ∈ nLets frLx (W12 n p), x < 2 ^ B := by
      rw [frx_env]
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl
      · exact hW x hx
      · omega
      · omega
    have g3 : (nLets frLx (W12 n p)).getD 3 0 = 0 := by rw [frx_get n p 3 (by omega), gv_3]
    have l1 := loopAff_twin (nLets frLx (W12 n p)) 3 22 (by rw [frx_len]; omega) (by rw [frx_len]; omega) B hV
      (by rw [g3, frx_get n p 22 (by omega)]; omega)
    have l2 := loopAff_twin (nLets frLx (W12 n p)) 152 22 (by rw [frx_len]; omega) (by rw [frx_len]; omega) B
      hV (by rw [frx_get152, frx_get n p 22 (by omega)]; omega)
    have l3 := loopAff_twin (nLets frLx (W12 n p)) 66 153 (by rw [frx_len]; omega) (by rw [frx_len]; omega) B
      hV (by rw [frx_get153, frx_get n p 66 (by omega)]; omega)
    simp only [frx_len, g3, frx_get152, frx_get153, frx_get n p 22 (by omega), frx_get n p 66 (by omega)]
      at l1 l2 l3
    have s2 := seqF l2 l3 B ⟨le_rfl, le_rfl⟩
    have s1 := seqF l1 s2 B ⟨le_rfl, le_rfl⟩
    have t := tbl_twin frLx (W12 n p) (W12_len n p) (by decide) (by simp [LetsWS, frLx, Atom.WS]) s1 _ B
      le_rfl le_rfl hV
    refine TW5.weaken t (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
      (fun _ _ _ _ => le_rfl)
    · rw [frOutT_eq]
      have e66 : gv n p 66 = 3 * Prm.K₁ n p + gWN n p := by rw [gv_66, gv_65, v59, f22]
      have e69 : ewxN n p - (3 * Prm.K₁ n p + gWN n p) = gv n p 67 + 2 := by
        have := v69 n p
        rw [gv_69, gv_68, e66] at this
        omega
      rw [e69, ← e66, ← f22, ← v59]
      simp [encL, List.map_append, List.map_map, Function.comp_def]
    · have hl : frLx.length = 2 := rfl
      omega

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
