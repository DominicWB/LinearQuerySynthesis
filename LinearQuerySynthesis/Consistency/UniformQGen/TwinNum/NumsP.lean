import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.PrmVal
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.NumsP

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
On the scalar table `W12 n p` (`prmP`), `numsT` writes the ten numbers of `numsE`, the data wires
`0, …, n - 1`, the number of address wires and the address wires: the word buffer and the address
fields `card (WL J) + u`, then the history `(v / gW) sE + K₁ + v % gW` (`NumsVal.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen





/-! ### The bounds -/

section Vals

variable (n p : ℕ)

theorem gv_M (j : ℕ) : gv n p j ≤ 2 ^ 26 * (n + p + 1) ^ 3 * 2 ^ n := by
  have h := gv_le n p j
  by_cases hj : j < b12.length
  · have hb := b12_ok _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj] at h
    refine le_trans h ?_
    unfold bev
    have hs : 1 ≤ n + p + 1 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul hb.1 (Nat.pow_le_pow_right hs hb.2.1))
      (le_trans (Nat.pow_le_pow_right (Nat.one_le_two_pow) hb.2.2) (by simp))
  · rw [List.getD_eq_default _ _ (by omega)] at h
    simp [bev] at h
    omega

theorem M_lt {B : ℕ} (hB : 1024 * (n + p + 1) ≤ B) : 8 * (2 ^ 26 * (n + p + 1) ^ 3 * 2 ^ n) < 2 ^ B := by
  have h1 := cube_lt (n + p + 1)
  have h2 : 8 * (2 ^ 26 * (n + p + 1) ^ 3 * 2 ^ n) < 8 * (2 ^ 26 * 2 ^ (3 * (n + p + 1)) * 2 ^ n) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left h1 (by positivity)) (by positivity)) (by norm_num)
  refine lt_of_lt_of_le h2 ?_
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem getD_W12 (v : ℕ) {j : ℕ} (hj : j < 152) : (W12 n p ++ [v]).getD j 0 = gv n p j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [W12_len]; exact hj)]
  rfl

theorem getD_W12v (v : ℕ) : (W12 n p ++ [v]).getD 152 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [W12_len]), W12_len]
  rfl

theorem map_W12v (v : ℕ) : (W12 n p ++ [v]).map (fun x : ℕ => (x : ℤ)) =
    (W12 n p).map (fun x : ℕ => (x : ℤ)) ++ [(v : ℤ)] := by simp

/-! ### The loop bodies -/

def bodyA (a : ℕ) : LProg := letsP [(.add, .var a, .var 152)] (.out (.var 153))

theorem bodyA_twin (a : ℕ) (ha : a < 152) (u B : ℕ) (hu : gv n p a + u < 2 ^ B) (hW : ∀ x ∈ W12 n p, x < 2 ^ B) :
    IsTwin (bodyA a) 153 (fun ys _ => ys = (W12 n p).map (fun x : ℕ => (x : ℤ)) ++ [(u : ℤ)])
      (fun _ _ => [((gv n p a + u : ℕ) : ℤ)]) (fun _ => 3) (fun _ => B) := by
  have e : nLets [(.add, .var a, .var 152)] (W12 n p ++ [u]) = W12 n p ++ [u, gv n p a + u] := by
    simp only [nLets, nOp, aN]
    rw [getD_W12 n p u ha, getD_W12v]
    simp
  have hO := outG_twin ((nLets [(.add, .var a, .var 152)] (W12 n p ++ [u])).map (fun x : ℕ => (x : ℤ)))
    (show 153 < 152 + 1 + 1 by omega)
  have ht := tbl_twin [(.add, .var a, .var 152)] (W12 n p ++ [u]) (by simp [W12_len]) (by simp [stpOK, opOK, aOK])
    ⟨show a < 152 + 1 by omega, show 152 < 152 + 1 by omega, trivial⟩ hO 3 B le_rfl (Nat.zero_le _)
    (by
      rw [e]
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl
      · exact hW x hx
      · omega
      · exact hu)
  refine TW5.weaken ht (fun _ _ _ hp => by rw [hp, map_W12v]) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  rw [e, getD_map_cast, List.getD_append_right _ _ _ _ (by rw [W12_len]; omega), W12_len]
  rfl

def L3 : List Stp :=
  [(.div, .var 152, .var 59), (.mul, .var 153, .var 69), (.add, .var 154, .var 22), (.mod, .var 152, .var 59),
    (.add, .var 155, .var 156)]

def bodyH : LProg := letsP L3 (.out (.var 157))

theorem bodyH_twin (v B : ℕ) (hv : v < gv n p 149) (hB : 1024 * (n + p + 1) ≤ B) :
    IsTwin bodyH 153 (fun ys _ => ys = (W12 n p).map (fun x : ℕ => (x : ℤ)) ++ [(v : ℤ)])
      (fun _ _ => [((v / gv n p 59 * gv n p 69 + gv n p 22 + v % gv n p 59 : ℕ) : ℤ)]) (fun _ => 7)
      (fun _ => B) := by
  have e : nLets L3 (W12 n p ++ [v]) = W12 n p ++ [v, v / gv n p 59, v / gv n p 59 * gv n p 69,
      v / gv n p 59 * gv n p 69 + gv n p 22, v % gv n p 59,
      v / gv n p 59 * gv n p 69 + gv n p 22 + v % gv n p 59] := by
    simp only [L3, nLets, nOp, aN]
    simp (disch := simp [W12_len]) only [List.getD_append, List.getD_append_right, List.length_append,
      W12_len, List.length_cons, List.length_nil, getD_W12 n p v (by norm_num : 59 < 152),
      getD_W12 n p v (by norm_num : 69 < 152), getD_W12 n p v (by norm_num : 22 < 152)]
    simp
  have hM := M_lt n p hB
  have hW := W12_lt n p hB
  have h149 : gv n p 149 = gv n p 6 * gv n p 59 := gv_149 n p
  have h135 : gv n p 135 = gv n p 6 * gv n p 69 := gv_135 n p
  have hG : 0 < gv n p 59 := by
    rcases Nat.eq_zero_or_pos (gv n p 59) with h | h
    · rw [h149, h, Nat.mul_zero] at hv; omega
    · exact h
  have hq : v / gv n p 59 < gv n p 6 := (Nat.div_lt_iff_lt_mul hG).2 (by rw [← h149]; exact hv)
  have m1 : v / gv n p 59 * gv n p 69 ≤ gv n p 135 := by
    rw [h135]; exact Nat.mul_le_mul_right _ hq.le
  have m2 : v % gv n p 59 < gv n p 59 := Nat.mod_lt _ hG
  have M135 := gv_M n p 135
  have M149 := gv_M n p 149
  have M22 := gv_M n p 22
  have M59 := gv_M n p 59
  have d1 : v / gv n p 59 ≤ v := Nat.div_le_self _ _
  have hO := outG_twin ((nLets L3 (W12 n p ++ [v])).map (fun x : ℕ => (x : ℤ)))
    (show 157 < 153 + 5 by omega)
  have ht := tbl_twin L3 (W12 n p ++ [v]) (by simp [W12_len]) (by decide)
    (by simp [LetsWS, L3, Atom.WS]) hO 7 B (by simp [L3]) (Nat.zero_le _) (by
      rw [e]
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx | hx | hx | hx | hx
      · exact hW x hx
      all_goals (rw [hx]; omega))
  refine TW5.weaken ht (fun _ _ _ hp => by rw [hp, map_W12v]) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  rw [e, getD_map_cast, List.getD_append_right _ _ _ _ (by rw [W12_len]; omega), W12_len]
  simp only [Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero]

theorem bodyD_twin (u : ℕ) :
    IsTwin (.out (.var 152)) 153 (fun ys _ => ys = (W12 n p).map (fun x : ℕ => (x : ℤ)) ++ [(u : ℤ)])
      (fun _ _ => [(u : ℤ)]) (fun _ => 2) (fun _ => 0) := by
  refine TW5.weaken (outG_twin ((W12 n p).map (fun x : ℕ => (x : ℤ)) ++ [(u : ℤ)])
    (show 152 < 153 by omega)) (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  rw [List.getD_append_right _ _ _ _ (by simp [W12_len])]
  simp [W12_len]

end Vals

/-! ### The writing program -/

def numsT : LProg :=
  outsP [69, 144, 148, 143, 22, 11, 51, 48, 134, 0]
    (.seq (.loop (.var 0) (.out (.var 152))) (.seq (.out (.var 151))
      (.seq (.loop (.var 46) (bodyA 137)) (.seq (.loop (.var 141) (bodyA 142)) (.loop (.var 149) bodyH)))))

section Vals2

variable (n p : ℕ)

/-- The output of `numsT`. -/
def numsO : List ℤ :=
  [69, 144, 148, 143, 22, 11, 51, 48, 134, 0].map (fun j => ((gv n p j : ℕ) : ℤ)) ++
    ((List.range (gv n p 0)).flatMap (fun u : ℕ => [(u : ℤ)]) ++ ([((gv n p 151 : ℕ) : ℤ)] ++
      ((List.range (gv n p 46)).flatMap (fun u => [((gv n p 137 + u : ℕ) : ℤ)]) ++
        ((List.range (gv n p 141)).flatMap (fun u => [((gv n p 142 + u : ℕ) : ℤ)]) ++
          (List.range (gv n p 149)).flatMap
            (fun v => [((v / gv n p 59 * gv n p 69 + gv n p 22 + v % gv n p 59 : ℕ) : ℤ)])))))

/-- The work of `numsT`. -/
def numsW : ℕ :=
  2 * 10 + ((2 + gv n p 0 * (2 + 2)) + (2 + ((2 + gv n p 46 * (3 + 2)) + ((2 + gv n p 141 * (3 + 2)) +
    (2 + gv n p 149 * (7 + 2))))))

theorem numsT_twin (B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) :
    IsTwin numsT 152 (fun ys _ => ys = (W12 n p).map (fun x : ℕ => (x : ℤ))) (fun _ _ => numsO n p)
      (fun _ => numsW n p) (fun _ => B) := by
  have hW := W12_lt n p hB
  have hV : ((W12 n p).map (fun x : ℕ => (x : ℤ))).length = 152 := by simp [W12_len]
  have g : ∀ j, Atom.ev ((W12 n p).map (fun x : ℕ => (x : ℤ))) (.var j) = ((gv n p j : ℕ) : ℤ) :=
    fun j => getD_map_cast (W12 n p) j
  have hgv : ∀ j, j < 152 → gv n p j < 2 ^ B := fun j hj =>
    hW _ (getD_mem' (by rw [W12_len]; exact hj))
  have getD_gv : ∀ j, (W12 n p).getD j 0 = gv n p j := fun _ => rfl
  -- the history loop
  have l3 := loopG_twin (c := .var 149) (body := bodyH) ((W12 n p).map (fun x : ℕ => (x : ℤ))) hV
    (gv n p 149) (g 149) (show 149 < 152 by omega) rfl
    (fun v => [((v / gv n p 59 * gv n p 69 + gv n p 22 + v % gv n p 59 : ℕ) : ℤ)])
    (by simp [bodyH, L3, letsP, LProg.WS, Atom.WS]) (fun v hv => bodyH_twin n p v B hv hB)
    (2 + gv n p 149 * (7 + 2)) B le_rfl le_rfl
  -- the address fields
  have l2 := loopG_twin (c := .var 141) (body := bodyA 142) ((W12 n p).map (fun x : ℕ => (x : ℤ))) hV
    (gv n p 141) (g 141) (show 141 < 152 by omega) rfl (fun u => [((gv n p 142 + u : ℕ) : ℤ)])
    (by simp [bodyA, letsP, LProg.WS, Atom.WS])
    (fun u hu => bodyA_twin n p 142 (by omega) u B (by
      have := hgv 143 (by omega)
      have e := gv_143 n p
      omega) hW)
    (2 + gv n p 141 * (3 + 2)) B le_rfl le_rfl
  -- the word buffer
  have l1 := loopG_twin (c := .var 46) (body := bodyA 137) ((W12 n p).map (fun x : ℕ => (x : ℤ))) hV
    (gv n p 46) (g 46) (show 46 < 152 by omega) rfl (fun u => [((gv n p 137 + u : ℕ) : ℤ)])
    (by simp [bodyA, letsP, LProg.WS, Atom.WS])
    (fun u hu => bodyA_twin n p 137 (by omega) u B (by
      have := hgv 142 (by omega)
      have e := gv_142 n p
      omega) hW)
    (2 + gv n p 46 * (3 + 2)) B le_rfl le_rfl
  -- the number of address wires
  have lo := outG_twin ((W12 n p).map (fun x : ℕ => (x : ℤ))) (show 151 < 152 by omega)
  -- the data wires
  have l0 := loopG_twin (c := .var 0) (body := .out (.var 152)) ((W12 n p).map (fun x : ℕ => (x : ℤ))) hV
    (gv n p 0) (g 0) (show 0 < 152 by omega) rfl (fun u => [(u : ℤ)])
    (by simp [LProg.WS, Atom.WS]) (fun u _ => bodyD_twin n p u) (2 + gv n p 0 * (2 + 2)) B le_rfl
    (Nat.zero_le _)
  have s4 := seqF l2 l3 B ⟨le_rfl, le_rfl⟩
  have s3 := seqF l1 s4 B ⟨le_rfl, le_rfl⟩
  have s2 := seqF lo s3 B ⟨Nat.zero_le _, le_rfl⟩
  have s1 := seqF l0 s2 B ⟨le_rfl, le_rfl⟩
  have s0 := outsP_twin ((W12 n p).map (fun x : ℕ => (x : ℤ))) [69, 144, 148, 143, 22, 11, 51, 48, 134, 0]
    (by decide) B s1
  refine TW5.weaken s0 (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  simp only [numsO, List.map_cons, List.map_nil, getD_map_cast, getD_gv]

end Vals2


end TN

end LP

end IBC

end LinearQuerySynthesis
