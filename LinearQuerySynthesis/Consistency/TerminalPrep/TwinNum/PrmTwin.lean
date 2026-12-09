import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Prm
set_option autoImplicit false
set_option maxRecDepth 100000

/-!
`prmP_twin`: from `[n, p]`, `prmP T` runs `T` on the table `W12 n p`, with work `2^16 (n + p + 1)`
plus `T`'s and values below `2^B` for `B ≥ 1024 (n + p + 1)`. The values are bounded by
`c s^d t^e`, `s = n + p + 1`, `t = 2^n`, the triples computed from the binders (`bLets`) and checked
by `decide` (`c ≤ 2^26`, `d ≤ 3`, `e ≤ 1`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

/-! ### Bounds of the gadgets -/

section Glue

variable {s t : ℕ}

theorem bdOK_size {V : List ℕ} {bs : List Bd} (h : BdOK s t V bs) (x c : ℕ)
    (hx : V.getD x 0 < 2 ^ V.getD c 0) :
    BdOK s t (V ++ [0, Nat.size (V.getD x 0)]) (bs ++ [(0, 0, 0), bs.getD c (0, 0, 0)]) := by
  have h1 := bdOK_append h (x := 0) (b := (0, 0, 0)) (Nat.zero_le _)
  have h2 := bdOK_append h1 (x := Nat.size (V.getD x 0)) (b := bs.getD c (0, 0, 0))
    (le_trans (TNA.size_le_of_lt hx) (h.2 c))
  simpa using h2

theorem bdOK_hsum {V : List ℕ} {bs : List Bd} (h : BdOK s t V bs) (x c : ℕ) :
    BdOK s t (V ++ [V.getD x 0 / 2 ^ V.getD c 0, ∑ j ∈ Finset.range (V.getD c 0), V.getD x 0 / 2 ^ j])
      (bs ++ [bs.getD x (0, 0, 0), (2 * (bs.getD x (0, 0, 0)).1, (bs.getD x (0, 0, 0)).2.1,
        (bs.getD x (0, 0, 0)).2.2)]) := by
  have hx := h.2 x
  have h1 := bdOK_append h (x := V.getD x 0 / 2 ^ V.getD c 0) (b := bs.getD x (0, 0, 0))
    (le_trans (Nat.div_le_self _ _) hx)
  have hs := TNA.halv_sum_le (V.getD x 0) (V.getD c 0)
  have e : bev s t (2 * (bs.getD x (0, 0, 0)).1, (bs.getD x (0, 0, 0)).2.1, (bs.getD x (0, 0, 0)).2.2) =
      2 * bev s t (bs.getD x (0, 0, 0)) := by unfold bev; ring
  have h2 := bdOK_append h1
    (x := ∑ j ∈ Finset.range (V.getD c 0), V.getD x 0 / 2 ^ j)
    (b := (2 * (bs.getD x (0, 0, 0)).1, (bs.getD x (0, 0, 0)).2.1, (bs.getD x (0, 0, 0)).2.2))
    (by rw [e]; omega)
  simpa using h2

theorem two_pow_size_le' (x : ℕ) : 2 ^ Nat.size x ≤ 2 * x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have := TNA.two_pow_size_le hx; omega

theorem bdOK_pow (hs : 1 ≤ s) (ht : 1 ≤ t) {V : List ℕ} {bs : List Bd} (h : BdOK s t V bs) (c q : ℕ)
    (hc : V.getD c 0 = Nat.size (V.getD q 0)) :
    BdOK s t (V ++ [2 ^ V.getD c 0, 0])
      (bs ++ [(2 * (bs.getD q (0, 0, 0)).1 + 1, (bs.getD q (0, 0, 0)).2.1, (bs.getD q (0, 0, 0)).2.2),
        (0, 0, 0)]) := by
  have hq := h.2 q
  have hone : 1 ≤ s ^ (bs.getD q (0, 0, 0)).2.1 * t ^ (bs.getD q (0, 0, 0)).2.2 :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by positivity))
  have e : bev s t (2 * (bs.getD q (0, 0, 0)).1 + 1, (bs.getD q (0, 0, 0)).2.1, (bs.getD q (0, 0, 0)).2.2) =
      2 * bev s t (bs.getD q (0, 0, 0)) + s ^ (bs.getD q (0, 0, 0)).2.1 * t ^ (bs.getD q (0, 0, 0)).2.2 := by
    unfold bev; ring
  have h1 := bdOK_append h (x := 2 ^ V.getD c 0)
    (b := (2 * (bs.getD q (0, 0, 0)).1 + 1, (bs.getD q (0, 0, 0)).2.1, (bs.getD q (0, 0, 0)).2.2))
    (by rw [e, hc]; have := two_pow_size_le' (V.getD q 0); omega)
  have h2 := bdOK_append h1 (x := 0) (b := (0, 0, 0)) (Nat.zero_le _)
  simpa using h2

end Glue

/-! ### The bounds of the table -/

def b0 : List Bd := [(1, 1, 0), (1, 1, 0), (1, 0, 1), (0, 0, 0), (180, 1, 0), (1, 0, 1), (180, 1, 0),
  (0, 0, 0), (180, 1, 0), (11, 1, 0), (191, 1, 0), (190, 1, 0)]
def b1 : List Bd := bLets tbS1 b0
def b2 : List Bd := b1 ++ [(0, 0, 0), b1.getD 20 (0, 0, 0)]
def b3 : List Bd := bLets tbS2 b2
def b4 : List Bd := b3 ++ [(0, 0, 0), b3.getD 26 (0, 0, 0)]
def b5 : List Bd := bLets tbS3 b4
def b6 : List Bd := b5 ++ [(0, 0, 0), b5.getD 32 (0, 0, 0)]
def b7 : List Bd := bLets tbS4 b6
def b8 : List Bd := b7 ++ [(0, 0, 0), b7.getD 49 (0, 0, 0)]
def b9 : List Bd := b8 ++ [b8.getD 11 (0, 0, 0), (2 * (b8.getD 11 (0, 0, 0)).1, (b8.getD 11 (0, 0, 0)).2.1,
  (b8.getD 11 (0, 0, 0)).2.2)]
def b10 : List Bd := b9 ++ [(0, 0, 0), b9.getD 11 (0, 0, 0)]
def b11 : List Bd := b10 ++ [(2 * (b10.getD 26 (0, 0, 0)).1 + 1, (b10.getD 26 (0, 0, 0)).2.1,
  (b10.getD 26 (0, 0, 0)).2.2), (0, 0, 0)]
def b12 : List Bd := bLets tbS5 b11

theorem b12_ok : ∀ b ∈ b12, b.1 ≤ 2 ^ 26 ∧ b.2.1 ≤ 3 ∧ b.2.2 ≤ 1 := by decide

theorem b12_20 : b12.getD 20 (0, 0, 0) = (193, 1, 0) := by decide
theorem b12_26 : b12.getD 26 (0, 0, 0) = (746, 1, 0) := by decide
theorem b12_32 : b12.getD 32 (0, 0, 0) = (17, 1, 0) := by decide
theorem b12_49 : b12.getD 49 (0, 0, 0) = (380, 1, 0) := by decide
theorem b12_11 : b12.getD 11 (0, 0, 0) = (190, 1, 0) := by decide
theorem b12_28 : b12.getD 28 (0, 0, 0) = (746, 1, 0) := by decide

section Vals

variable (n p : ℕ)

theorem getD_mem' {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem W0_ok : BdOK (n + p + 1) (2 ^ n) (W0 n p) b0 := by
  refine ⟨rfl, fun i => ?_⟩
  have hJ := Prm.J_le n
  have hsJ := J_size_le n
  have hL : Prm.L n p ≤ 190 * (n + p + 1) := by rw [L_eq]; omega
  have hd := TNA.sched_le n (Prm.J n)
  have hd0 : Prm.d₀ n = scheduleNext^[Prm.J n] (2 ^ n) := by simp [Prm.d₀, Prm.dim]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [W0, b0, bev, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one,
      one_mul, le_refl, List.getD_nil] <;> omega

theorem hx1 : (W1 n p).getD 18 0 < 2 ^ (W1 n p).getD 20 0 := by
  rw [← gv_of n p (W1_pre n p) (j := 18) (by rw [W1_len]; omega),
    ← gv_of n p (W1_pre n p) (j := 20) (by rw [W1_len]; omega)]
  simp only [gv_18, gv_14, gv_13, gv_12, gv_17, gv_16, gv_15, gv_20, gv_19, gv_0, gv_1, gv_2, gv_8,
    gv_11]
  have hL : Prm.L n p = (p + 10 + Nat.size (Prm.J n)) / 2 := L_eq n p
  have h1 : Prm.L n p + 1 ≤ 2 ^ Prm.L n p := Nat.lt_two_pow_self
  have h2 : (Prm.L n p + 1) * 2 ^ n ≤ 2 ^ (n + Prm.L n p) := by
    rw [pow_add, mul_comm (2 ^ n)]; exact Nat.mul_le_mul_right _ h1
  have h3 : 2 ^ (n + Prm.L n p + 2) = 4 * 2 ^ (n + Prm.L n p) := by rw [pow_add]; ring
  have h4 : Prm.L n p < 2 ^ (n + Prm.L n p) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

theorem hx3 : (W5 n p).getD 31 0 < 2 ^ (W5 n p).getD 32 0 := by
  rw [← gv_of n p (W5_pre n p) (j := 31) (by rw [W5_len]; omega),
    ← gv_of n p (W5_pre n p) (j := 32) (by rw [W5_len]; omega)]
  simp only [gv_31, gv_30, gv_29, gv_32, gv_0, gv_1]
  have h1 : n + p + 1 ≤ 2 ^ (n + p) := Nat.lt_two_pow_self
  have h2 : 2 ^ (n + p + 15) = 32768 * 2 ^ (n + p) := by rw [pow_add]; ring
  omega

theorem hc28 : (W10 n p).getD 28 0 = Nat.size ((W10 n p).getD 26 0) := by
  rw [← gv_of n p (W10_pre n p) (j := 28) (by rw [W10_len]; omega),
    ← gv_of n p (W10_pre n p) (j := 26) (by rw [W10_len]; omega), gv_28]

theorem W12_ok : BdOK (n + p + 1) (2 ^ n) (W12 n p) b12 := by
  have hs : 1 ≤ n + p + 1 := by omega
  have ht : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have k1 : BdOK (n + p + 1) (2 ^ n) (W1 n p) b1 := bLets_ok hs ht tbS1 _ _ (W0_ok n p)
  have k2 : BdOK (n + p + 1) (2 ^ n) (W2 n p) b2 := bdOK_size k1 18 20 (hx1 n p)
  have k3 : BdOK (n + p + 1) (2 ^ n) (W3 n p) b3 := bLets_ok hs ht tbS2 _ _ k2
  have k4 : BdOK (n + p + 1) (2 ^ n) (W4 n p) b4 := bdOK_size k3 26 26 Nat.lt_two_pow_self
  have k5 : BdOK (n + p + 1) (2 ^ n) (W5 n p) b5 := bLets_ok hs ht tbS3 _ _ k4
  have k6 : BdOK (n + p + 1) (2 ^ n) (W6 n p) b6 := bdOK_size k5 31 32 (hx3 n p)
  have k7 : BdOK (n + p + 1) (2 ^ n) (W7 n p) b7 := bLets_ok hs ht tbS4 _ _ k6
  have k8 : BdOK (n + p + 1) (2 ^ n) (W8 n p) b8 := bdOK_size k7 49 49 Nat.lt_two_pow_self
  have k9 : BdOK (n + p + 1) (2 ^ n) (W9 n p) b9 := bdOK_hsum k8 11 11
  have k10 : BdOK (n + p + 1) (2 ^ n) (W10 n p) b10 := bdOK_size k9 11 11 Nat.lt_two_pow_self
  have k11 : BdOK (n + p + 1) (2 ^ n) (W11 n p) b11 := bdOK_pow hs ht k10 28 26 (hc28 n p)
  exact bLets_ok hs ht tbS5 _ _ k11

theorem gv_le (j : ℕ) : gv n p j ≤ bev (n + p + 1) (2 ^ n) (b12.getD j (0, 0, 0)) := (W12_ok n p).2 j

theorem cube_lt (s : ℕ) : s ^ 3 < 2 ^ (3 * s) := by
  have h : s < 2 ^ s := Nat.lt_two_pow_self
  rw [pow_mul', show (2 ^ s) ^ 3 = 2 ^ s * 2 ^ s * 2 ^ s by ring, show s ^ 3 = s * s * s by ring]
  exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h h) h

theorem W12_lt {B : ℕ} (hB : 1024 * (n + p + 1) ≤ B) : ∀ x ∈ W12 n p, x < 2 ^ B := by
  have hs : 1 ≤ n + p + 1 := by omega
  refine bdOK_lt hs Nat.one_le_two_pow (W12_ok n p) b12_ok ?_
  have h1 := cube_lt (n + p + 1)
  have h2 : 2 ^ 26 * (n + p + 1) ^ 3 * (2 ^ n) ^ 1 < 2 ^ 26 * 2 ^ (3 * (n + p + 1)) * 2 ^ n := by
    rw [pow_one]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h1 (by positivity)) (by positivity)
  refine lt_of_lt_of_le h2 ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)


theorem baseV_eq : baseV n p = (W0 n p).map (fun x : ℕ => (x : ℤ)) := by
  simp [baseV, W0]

theorem gvW {V : List ℕ} (h : V <+: W12 n p) (j : ℕ) (hj : j < V.length) : V.getD j 0 = gv n p j :=
  (gv_of n p h hj).symm

/-- **The scalar table is a twin.** -/
theorem prmP_twin {T : LProg} {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T 152 (fun ys _ => ys = (W12 n p).map (fun x : ℕ => (x : ℤ))) (fun _ _ => O)
      (fun _ => WT) (fun _ => BT))
    (W B : ℕ) (hW : 2 ^ 16 * (n + p + 1) + WT ≤ W) (hB : BT ≤ B) (hB1 : 1024 * (n + p + 1) ≤ B) :
    IsTwin (prmP T) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => O) (fun _ => W)
      (fun _ => B) := by
  have hval := W12_lt n p hB1
  have hm : ∀ {V : List ℕ}, V <+: W12 n p → ∀ x ∈ V, x < 2 ^ B := fun h x hx => hval x (h.subset hx)
  have hB2 : 2 ≤ B := by omega
  have b20 := gv_le n p 20
  have b26 := gv_le n p 26
  have b32 := gv_le n p 32
  have b49 := gv_le n p 49
  have b11 := gv_le n p 11
  have b28 := gv_le n p 28
  rw [b12_20] at b20
  rw [b12_26] at b26
  rw [b12_32] at b32
  rw [b12_49] at b49
  rw [b12_11] at b11
  rw [b12_28] at b28
  simp only [bev, pow_one, pow_zero, mul_one] at b20 b26 b32 b49 b11 b28
  -- the last table
  have t12 := tbl_twin tbS5 (W11 n p) (W11_len n p) (by decide) ws5 hT (94 + WT) B (by simp [tbS5]) hB
    hval
  -- `2^Kh`
  have e11 : (W11 n p).map (fun x : ℕ => (x : ℤ)) = (W10 n p).map (fun x : ℕ => (x : ℤ)) ++
      [((2 ^ (W10 n p).getD 28 0 : ℕ) : ℤ), 0] := by
    simp only [W11, List.map_append, List.map_cons, List.map_nil, Nat.cast_zero]
  rw [e11] at t12
  have v28 := gvW n p (W10_pre n p) 28 (by rw [W10_len]; omega)
  have t11 := powG_twin (c := .var 28) ((W10 n p).map (fun x : ℕ => (x : ℤ))) (by simp [W10_len])
    ((W10 n p).getD 28 0) (getD_map_cast _ _) (show 28 < 56 by omega) rfl t12
    (13 + 14 * (W10 n p).getD 28 0 + (94 + WT)) B le_rfl le_rfl (by rw [v28]; omega) hB2
  -- `⌈log₂(L + 1)⌉`
  have e10 : (W10 n p).map (fun x : ℕ => (x : ℤ)) = (W9 n p).map (fun x : ℕ => (x : ℤ)) ++
      [0, ((Nat.size ((W9 n p).getD 11 0) : ℕ) : ℤ)] := by
    simp only [W10, List.map_append, List.map_cons, List.map_nil, Nat.cast_zero]
  rw [e10] at t11
  have v11a := gvW n p (W9_pre n p) 11 (by rw [W9_len]; omega)
  have t10 := sizeG_twin (x0 := .var 11) (c := .var 11) ((W9 n p).map (fun x : ℕ => (x : ℤ)))
    (by simp [W9_len]) ((W9 n p).getD 11 0) ((W9 n p).getD 11 0) (getD_map_cast _ _) (getD_map_cast _ _)
    Nat.lt_two_pow_self (show 11 < 54 by omega) rfl (show 11 < 54 by omega) rfl t11
    (13 + 16 * (W9 n p).getD 11 0 + (13 + 14 * (W10 n p).getD 28 0 + (94 + WT))) B le_rfl le_rfl
    (hm (W9_pre n p) _ (getD_mem' (by rw [W9_len]; omega))) hB2
  -- `∑ e_{u+1}`
  have e9 : (W9 n p).map (fun x : ℕ => (x : ℤ)) = (W8 n p).map (fun x : ℕ => (x : ℤ)) ++
      [(((W8 n p).getD 11 0 / 2 ^ (W8 n p).getD 11 0 : ℕ) : ℤ),
        ((∑ j ∈ Finset.range ((W8 n p).getD 11 0), (W8 n p).getD 11 0 / 2 ^ j : ℕ) : ℤ)] := by
    simp only [W9, List.map_append, List.map_cons, List.map_nil]
  rw [e9] at t10
  have v11b := gvW n p (W8_pre n p) 11 (by rw [W8_len]; omega)
  have h2L : 2 * (W8 n p).getD 11 0 < 2 ^ B := by
    rw [v11b, ← gv_49]
    exact hval _ (getD_mem' (by rw [W12_len]; omega))
  have t9 := hsumG_twin (x0 := .var 11) (c := .var 11) ((W8 n p).map (fun x : ℕ => (x : ℤ)))
    (by simp [W8_len]) ((W8 n p).getD 11 0) ((W8 n p).getD 11 0) (getD_map_cast _ _) (getD_map_cast _ _)
    (show 11 < 52 by omega) rfl (show 11 < 52 by omega) rfl t10
    (13 + 15 * (W8 n p).getD 11 0 + (13 + 16 * (W9 n p).getD 11 0 + (13 + 14 * (W10 n p).getD 28 0 +
      (94 + WT)))) B le_rfl le_rfl h2L hB2
  -- `estar L`
  have e8 : (W8 n p).map (fun x : ℕ => (x : ℤ)) = (W7 n p).map (fun x : ℕ => (x : ℤ)) ++
      [0, ((Nat.size ((W7 n p).getD 49 0) : ℕ) : ℤ)] := by
    simp only [W8, List.map_append, List.map_cons, List.map_nil, Nat.cast_zero]
  rw [e8] at t9
  have v49 := gvW n p (W7_pre n p) 49 (by rw [W7_len]; omega)
  have t8 := sizeG_twin (x0 := .var 49) (c := .var 49) ((W7 n p).map (fun x : ℕ => (x : ℤ)))
    (by simp [W7_len]) ((W7 n p).getD 49 0) ((W7 n p).getD 49 0) (getD_map_cast _ _) (getD_map_cast _ _)
    Nat.lt_two_pow_self (show 49 < 50 by omega) rfl (show 49 < 50 by omega) rfl t9
    (13 + 16 * (W7 n p).getD 49 0 + (13 + 15 * (W8 n p).getD 11 0 + (13 + 16 * (W9 n p).getD 11 0 +
      (13 + 14 * (W10 n p).getD 28 0 + (94 + WT))))) B le_rfl le_rfl
    (hm (W7_pre n p) _ (getD_mem' (by rw [W7_len]; omega))) hB2
  -- table 4
  have t7 := tbl_twin tbS4 (W6 n p) (W6_len n p) (by decide) ws4 t8 _ B le_rfl le_rfl (hm (W7_pre n p))
  -- `size (16384 (n + p) + 16383)`
  have e6 : (W6 n p).map (fun x : ℕ => (x : ℤ)) = (W5 n p).map (fun x : ℕ => (x : ℤ)) ++
      [0, ((Nat.size ((W5 n p).getD 31 0) : ℕ) : ℤ)] := by
    simp only [W6, List.map_append, List.map_cons, List.map_nil, Nat.cast_zero]
  rw [e6] at t7
  have v32 := gvW n p (W5_pre n p) 32 (by rw [W5_len]; omega)
  have t6 := sizeG_twin (x0 := .var 31) (c := .var 32) ((W5 n p).map (fun x : ℕ => (x : ℤ)))
    (by simp [W5_len]) ((W5 n p).getD 31 0) ((W5 n p).getD 32 0) (getD_map_cast _ _) (getD_map_cast _ _)
    (hx3 n p) (show 31 < 33 by omega) rfl (show 32 < 33 by omega) rfl t7 _ B le_rfl le_rfl
    (hm (W5_pre n p) _ (getD_mem' (by rw [W5_len]; omega))) hB2
  -- table 3
  have t5 := tbl_twin tbS3 (W4 n p) (W4_len n p) (by decide) ws3 t6 _ B le_rfl le_rfl (hm (W5_pre n p))
  -- `Kh`
  have e4 : (W4 n p).map (fun x : ℕ => (x : ℤ)) = (W3 n p).map (fun x : ℕ => (x : ℤ)) ++
      [0, ((Nat.size ((W3 n p).getD 26 0) : ℕ) : ℤ)] := by
    simp only [W4, List.map_append, List.map_cons, List.map_nil, Nat.cast_zero]
  rw [e4] at t5
  have v26 := gvW n p (W3_pre n p) 26 (by rw [W3_len]; omega)
  have t4 := sizeG_twin (x0 := .var 26) (c := .var 26) ((W3 n p).map (fun x : ℕ => (x : ℤ)))
    (by simp [W3_len]) ((W3 n p).getD 26 0) ((W3 n p).getD 26 0) (getD_map_cast _ _) (getD_map_cast _ _)
    Nat.lt_two_pow_self (show 26 < 27 by omega) rfl (show 26 < 27 by omega) rfl t5 _ B le_rfl le_rfl
    (hm (W3_pre n p) _ (getD_mem' (by rw [W3_len]; omega))) hB2
  -- table 2
  have t3 := tbl_twin tbS2 (W2 n p) (W2_len n p) (by decide) ws2 t4 _ B le_rfl le_rfl (hm (W3_pre n p))
  -- `K₁`
  have e2 : (W2 n p).map (fun x : ℕ => (x : ℤ)) = (W1 n p).map (fun x : ℕ => (x : ℤ)) ++
      [0, ((Nat.size ((W1 n p).getD 18 0) : ℕ) : ℤ)] := by
    simp only [W2, List.map_append, List.map_cons, List.map_nil, Nat.cast_zero]
  rw [e2] at t3
  have v20 := gvW n p (W1_pre n p) 20 (by rw [W1_len]; omega)
  have t2 := sizeG_twin (x0 := .var 18) (c := .var 20) ((W1 n p).map (fun x : ℕ => (x : ℤ)))
    (by simp [W1_len]) ((W1 n p).getD 18 0) ((W1 n p).getD 20 0) (getD_map_cast _ _) (getD_map_cast _ _)
    (hx1 n p) (show 18 < 21 by omega) rfl (show 20 < 21 by omega) rfl t3 _ B le_rfl le_rfl
    (hm (W1_pre n p) _ (getD_mem' (by rw [W1_len]; omega))) hB2
  -- table 1
  have t1 := tbl_twin tbS1 (W0 n p) rfl (by decide) ws1 t2 _ B le_rfl le_rfl (hm (W1_pre n p))
  rw [← baseV_eq] at t1
  refine base_twin n p t1 W B ?_ le_rfl (by omega)
  rw [v28, v11a, v11b, v49, v32, v26, v20]
  have hJ := Prm.J_le n
  simp only [tbS1, tbS2, tbS3, tbS4, List.length_cons, List.length_nil]
  omega

end Vals

end TN

end LP

end IBC

end LinearQuerySynthesis

