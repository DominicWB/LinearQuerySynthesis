import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.LvlG

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Over `[n, p, i]`, `i ≤ J`: the table entries brought in (`lvlNPI`), the bases of the level computed by
binders, then progressions (`loopAff_twin`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open IBC IBC.LP IBC.LP.TN Elem Elem.GenQ

theorem getD_gv' (n p j : ℕ) : (W12 n p).getD j 0 = gv n p j := rfl

attribute [local irreducible] gv

theorem frOutL_eq (n p : ℕ) : frOutL n p = List.range (Prm.K₁ n p) ++
    ((List.range (Prm.K₁ n p)).map (fun u => Prm.K₁ n p + gWN n p + u) ++
      (List.range (ewxN n p - (3 * Prm.K₁ n p + gWN n p))).map (fun u => 3 * Prm.K₁ n p + gWN n p + u)) := by
  unfold frOutL
  rw [subList_map_num _ (fun t => t < Prm.K₁ n p ∨ (Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n *
      eSF (Prm.L n p)) ≤ t ∧ t < Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) +
      Prm.K₁ n p) ∨ Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) + Prm.K₁ n p +
      Prm.K₁ n p ≤ t)
    (frOut_iff (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)), card_EWXE]
  have h1 : ewxN n p = 3 * Prm.K₁ n p + gWN n p + (ewxN n p - (3 * Prm.K₁ n p + gWN n p)) := by
    simp only [ewxN, ewxF, gWN]; omega
  rw [range_filter3 _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [h1]; simp only [gWN]; omega)]
  have e1 : Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) + Prm.K₁ n p -
      (Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p))) = Prm.K₁ n p := by omega
  have e2 : Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) + Prm.K₁ n p + Prm.K₁ n p =
      3 * Prm.K₁ n p + gWN n p := by simp only [gWN]; omega
  have e3 : Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) = Prm.K₁ n p + gWN n p := rfl
  rw [e1, e2, e3]

theorem e66 (n p : ℕ) : gv n p 66 = 3 * Prm.K₁ n p + gWN n p := by rw [gv_66, gv_65, v59, f22]

theorem e67 (n p : ℕ) : ewxN n p - (3 * Prm.K₁ n p + gWN n p) = gv n p 67 + 2 := by
  have := v69 n p
  rw [gv_69, gv_68, e66] at this
  omega

/-- The binders of the output port: `0`, `K₁ + gW`, `2 swx + 2`, `i + 1`, then the base of the pool. -/
def outLb : List Stp := [(.monus, .var 0, .var 0), (.add, .var 3, .var 4), (.add, .var 6, .lit 2),
  (.add, .var 2, .lit 1), (.mul, .var 14, .var 7), (.add, .var 15, .var 8), (.monus, .var 16, .var 9),
  (.monus, .var 17, .var 10)]

theorem outLb_env (n p i a b c d e f g h : ℕ) :
    nLets outLb [n, p, i, a, b, c, d, e, f, g, h] = [n, p, i, a, b, c, d, e, f, g, h, n - n, a + b, d + 2,
      i + 1, (i + 1) * e, (i + 1) * e + f, (i + 1) * e + f - g, (i + 1) * e + f - g - h] := rfl

def outT : LProg :=
  .seq (.loop (.var 3) (affB 11 19)) (.seq (.loop (.var 3) (affB 12 19))
    (.seq (.loop (.var 13) (affB 5 19)) (.loop (.var 9) (affB 18 19))))

theorem oBase_eq (n p i : ℕ) : oBase n p i =
    (i + 1) * gv n p 69 + gv n p 134 - gv n p 123 - gv n p 126 := by
  rw [v69, v134, v123, v126]
  simp only [oBase, sBase, wreS, wpeN, stPartsN, stPartsF, List.sum_cons, List.sum_nil]
  omega

theorem mulJ (n p i : ℕ) (hi : i ≤ Prm.J n) : (i + 1) * gv n p 69 ≤ gv n p 135 + gv n p 69 := by
  rw [gv_135, f6, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _

theorem small_lt (n p B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) : n + p + 180 * n + 4 < 2 ^ B :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem outV_lt (n p i : ℕ) (hi : i ≤ Prm.J n) (B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) :
    ∀ x ∈ nLets outLb ([n, p, i] ++ [22, 59, 66, 67, 69, 134, 123, 126].map (gv n p)), x < 2 ^ B := by
  intro x hx
  have hl : ([n, p, i] : List ℕ) ++ [22, 59, 66, 67, 69, 134, 123, 126].map (gv n p) =
      [n, p, i, gv n p 22, gv n p 59, gv n p 66, gv n p 67, gv n p 69, gv n p 134, gv n p 123,
        gv n p 126] := rfl
  rw [hl, outLb_env] at hx
  have hM := M_lt n p hB
  have hJ := Prm.J_le n
  have hs := small_lt n p B hB
  have hm := mulJ n p i hi
  have m1 := gv_M n p 22; have m2 := gv_M n p 59; have m3 := gv_M n p 66; have m4 := gv_M n p 67
  have m5 := gv_M n p 69; have m6 := gv_M n p 134; have m7 := gv_M n p 123; have m8 := gv_M n p 126
  have m9 := gv_M n p 135
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> omega

/-- **The numbering of the output-port test, over `[n, p, i]`.** -/
theorem gOutT_twinP : NPITwin fun n p i _ => gOutT n p i := by
  refine lvlNPI [22, 59, 66, 67, 69, 134, 123, 126] (by decide) outLb (by decide)
    (by simp [LetsWS, outLb, Atom.WS]) (T := outT) _
    (fun n p i => 2 + gv n p 22 * (3 + 2) + (2 + gv n p 22 * (3 + 2) + (2 + (gv n p 67 + 2) * (3 + 2) +
      (2 + gv n p 123 * (3 + 2))))) (2 ^ 27) (by norm_num) outV_lt ?_ ?_
  · intro n p i hi B hB
    have hV := outV_lt n p i hi B hB
    have hl : ([n, p, i] : List ℕ) ++ [22, 59, 66, 67, 69, 134, 123, 126].map (gv n p) =
        [n, p, i, gv n p 22, gv n p 59, gv n p 66, gv n p 67, gv n p 69, gv n p 134, gv n p 123,
          gv n p 126] := rfl
    rw [hl, outLb_env] at hV ⊢
    have hM := M_lt n p hB
    have m1 := gv_M n p 22; have m2 := gv_M n p 59; have m3 := gv_M n p 66; have m4 := gv_M n p 67
    have m7 := gv_M n p 123
    have hm := mulJ n p i hi
    have m5 := gv_M n p 69; have m6 := gv_M n p 134; have m9 := gv_M n p 135
    have hs := small_lt n p B hB
    have l1 := loopAff_twin _ 11 3 (by simp) (by simp) B hV (by simp; omega)
    have l2 := loopAff_twin _ 12 3 (by simp) (by simp) B hV (by simp; omega)
    have l3 := loopAff_twin _ 5 13 (by simp) (by simp) B hV (by simp; omega)
    have l4 := loopAff_twin _ 18 9 (by simp) (by simp) B hV (by simp; omega)
    simp only [List.length_cons, List.length_nil, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd]
      at l1 l2 l3 l4
    have t := seqF l1 (seqF l2 (seqF l3 l4 B ⟨le_rfl, le_rfl⟩) B ⟨le_rfl, le_rfl⟩) B ⟨le_rfl, le_rfl⟩
    refine TW5.weaken t (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
    rw [gOutT_eq, frOutL_eq, e67, ← e66, oBase_eq, ← v123, ← f22, ← v59]
    simp [encL, List.map_append, List.map_map, Function.comp_def]
  · intro n p i hi
    have b1 := gv_bd n p 22 193 1 (by decide)
    have b2 := gv_bd n p 59 1140 2 (by decide)
    have b3 := gv_bd n p 66 1719 2 (by decide)
    have b4 := gv_bd n p 67 8642 1 (by decide)
    have b5 := gv_bd n p 69 10363 2 (by decide)
    have b6 := gv_bd n p 134 9812326 2 (by decide)
    have b7 := gv_bd n p 123 415524 1 (by decide)
    have b8 := gv_bd n p 126 476842 2 (by decide)
    simp only [pow_one] at b1 b4 b7
    have hsq : n + p + 1 ≤ (n + p + 1) ^ 2 := by nlinarith
    have hl : outLb.length = 8 := rfl
    simp only [costX, hl]
    omega

/-! ### The input port -/

def inLb : List Stp := [(.monus, .var 0, .var 0), (.add, .var 2, .lit 1), (.mul, .var 9, .var 5),
  (.add, .var 10, .var 6), (.monus, .var 11, .var 7)]

theorem inLb_env (n p i a b c d e : ℕ) :
    nLets inLb [n, p, i, a, b, c, d, e] = [n, p, i, a, b, c, d, e, n - n, i + 1, (i + 1) * c,
      (i + 1) * c + d, (i + 1) * c + d - e] := rfl

def inT : LProg :=
  .seq (.loop (.var 4) (affB 3 13)) (.seq (.loop (.var 3) (affB 8 13)) (.loop (.var 7) (affB 12 13)))

theorem iBase_eq (n p i : ℕ) : iBase n p i = (i + 1) * gv n p 69 + gv n p 134 - gv n p 126 := by
  rw [v69, v134, v126]
  simp only [iBase, oBase, sBase, wreS, wpeN, stPartsN, stPartsF, List.sum_cons, List.sum_nil]
  omega

theorem inV_lt (n p i : ℕ) (hi : i ≤ Prm.J n) (B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) :
    ∀ x ∈ nLets inLb ([n, p, i] ++ [22, 121, 69, 134, 126].map (gv n p)), x < 2 ^ B := by
  intro x hx
  have hl : ([n, p, i] : List ℕ) ++ [22, 121, 69, 134, 126].map (gv n p) =
      [n, p, i, gv n p 22, gv n p 121, gv n p 69, gv n p 134, gv n p 126] := rfl
  rw [hl, inLb_env] at hx
  have hM := M_lt n p hB
  have hJ := Prm.J_le n
  have hs := small_lt n p B hB
  have hm := mulJ n p i hi
  have m1 := gv_M n p 22; have m2 := gv_M n p 121; have m5 := gv_M n p 69; have m6 := gv_M n p 134
  have m8 := gv_M n p 126; have m9 := gv_M n p 135
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **The numbering of the input-port test, over `[n, p, i]`.** -/
theorem gInT_twinP : NPITwin fun n p i _ => gInT n p i := by
  refine lvlNPI [22, 121, 69, 134, 126] (by decide) inLb (by decide)
    (by simp [LetsWS, inLb, Atom.WS]) (T := inT) _
    (fun n p i => 2 + gv n p 121 * (3 + 2) + (2 + gv n p 22 * (3 + 2) + (2 + gv n p 126 * (3 + 2))))
    (2 ^ 27) (by norm_num) inV_lt ?_ ?_
  · intro n p i hi B hB
    have hV := inV_lt n p i hi B hB
    have hl : ([n, p, i] : List ℕ) ++ [22, 121, 69, 134, 126].map (gv n p) =
        [n, p, i, gv n p 22, gv n p 121, gv n p 69, gv n p 134, gv n p 126] := rfl
    rw [hl, inLb_env] at hV ⊢
    have hM := M_lt n p hB
    have m1 := gv_M n p 22; have m2 := gv_M n p 121; have m8 := gv_M n p 126
    have hm := mulJ n p i hi
    have m5 := gv_M n p 69; have m6 := gv_M n p 134; have m9 := gv_M n p 135
    have hs := small_lt n p B hB
    have l1 := loopAff_twin _ 3 4 (by simp) (by simp) B hV (by simp; omega)
    have l2 := loopAff_twin _ 8 3 (by simp) (by simp) B hV (by simp; omega)
    have l3 := loopAff_twin _ 12 7 (by simp) (by simp) B hV (by simp; omega)
    simp only [List.length_cons, List.length_nil, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd]
      at l1 l2 l3
    have t := seqF l1 (seqF l2 l3 B ⟨le_rfl, le_rfl⟩) B ⟨le_rfl, le_rfl⟩
    refine TW5.weaken t (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
    rw [gInT_eq, iBase_eq, ← v126, ← v121, ← f22]
    simp [encL, List.map_append, List.map_map, Function.comp_def]
  · intro n p i hi
    have b1 := gv_bd n p 22 193 1 (by decide)
    have b2 := gv_bd n p 121 10170 2 (by decide)
    have b5 := gv_bd n p 69 10363 2 (by decide)
    have b6 := gv_bd n p 134 9812326 2 (by decide)
    have b8 := gv_bd n p 126 476842 2 (by decide)
    simp only [pow_one] at b1
    have hsq : n + p + 1 ≤ (n + p + 1) ^ 2 := by nlinarith
    have hl : inLb.length = 5 := rfl
    simp only [costX, hl]
    omega

/-! ### The exchange with the child -/

def swLb : List Stp := [(.mul, .lit 2, .var 3), (.add, .var 10, .var 4), (.add, .var 2, .lit 1),
  (.mul, .var 12, .var 5), (.add, .var 13, .var 6), (.monus, .var 14, .var 7), (.monus, .var 15, .var 8),
  (.monus, .var 16, .var 9)]

theorem swLb_env (n p i a b c d e f g : ℕ) :
    nLets swLb [n, p, i, a, b, c, d, e, f, g] = [n, p, i, a, b, c, d, e, f, g, 2 * a, 2 * a + b, i + 1,
      (i + 1) * c, (i + 1) * c + d, (i + 1) * c + d - e, (i + 1) * c + d - e - f,
      (i + 1) * c + d - e - f - g] := rfl

def swT : LProg :=
  .seq (.loop (.var 3) (affB 11 18)) (.seq (.loop (.var 3) (affB 5 18)) (.loop (.var 9) (affB 17 18)))

theorem sBase_eq (n p i : ℕ) :
    sBase n p i = (i + 1) * gv n p 69 + gv n p 134 - gv n p 123 - gv n p 126 - gv n p 95 := by
  rw [v69, v134, v123, v126, v95]
  simp only [sBase, wreS, wpeN, stPartsN, stPartsF, List.sum_cons, List.sum_nil]
  omega

theorem swV_lt (n p i : ℕ) (hi : i ≤ Prm.J n) (B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) :
    ∀ x ∈ nLets swLb ([n, p, i] ++ [22, 59, 69, 134, 123, 126, 95].map (gv n p)), x < 2 ^ B := by
  intro x hx
  have hl : ([n, p, i] : List ℕ) ++ [22, 59, 69, 134, 123, 126, 95].map (gv n p) =
      [n, p, i, gv n p 22, gv n p 59, gv n p 69, gv n p 134, gv n p 123, gv n p 126, gv n p 95] := rfl
  rw [hl, swLb_env] at hx
  have hM := M_lt n p hB
  have hJ := Prm.J_le n
  have hs := small_lt n p B hB
  have hm := mulJ n p i hi
  have m1 := gv_M n p 22; have m2 := gv_M n p 59; have m5 := gv_M n p 69; have m6 := gv_M n p 134
  have m7 := gv_M n p 123; have m8 := gv_M n p 126; have m9 := gv_M n p 135; have m10 := gv_M n p 95
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> omega

/-- **The numbering of the exchange with the child, over `[n, p, i]`.** -/
theorem gSwT_twinP : NPITwin fun n p i hi => gSwT n p i hi := by
  refine lvlNPI [22, 59, 69, 134, 123, 126, 95] (by decide) swLb (by decide)
    (by simp [LetsWS, swLb, Atom.WS]) (T := swT) _
    (fun n p i => 2 + gv n p 22 * (3 + 2) + (2 + gv n p 22 * (3 + 2) + (2 + gv n p 95 * (3 + 2))))
    (2 ^ 27) (by norm_num) swV_lt ?_ ?_
  · intro n p i hi B hB
    have hV := swV_lt n p i hi B hB
    have hl : ([n, p, i] : List ℕ) ++ [22, 59, 69, 134, 123, 126, 95].map (gv n p) =
        [n, p, i, gv n p 22, gv n p 59, gv n p 69, gv n p 134, gv n p 123, gv n p 126, gv n p 95] := rfl
    rw [hl, swLb_env] at hV ⊢
    have hM := M_lt n p hB
    have m1 := gv_M n p 22; have m2 := gv_M n p 59; have m5 := gv_M n p 69; have m10 := gv_M n p 95
    have hm := mulJ n p i hi
    have m6 := gv_M n p 134; have m9 := gv_M n p 135
    have hs := small_lt n p B hB
    have l1 := loopAff_twin _ 11 3 (by simp) (by simp) B hV (by simp; omega)
    have l2 := loopAff_twin _ 5 3 (by simp) (by simp) B hV (by simp; omega)
    have l3 := loopAff_twin _ 17 9 (by simp) (by simp) B hV (by simp; omega)
    simp only [List.length_cons, List.length_nil, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd]
      at l1 l2 l3
    have t := seqF l1 (seqF l2 l3 B ⟨le_rfl, le_rfl⟩) B ⟨le_rfl, le_rfl⟩
    refine TW5.weaken t (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
    rw [gSwT_eq, sBase_eq, ← v95, ← v69, ← f22, ← v59]
    simp [encL, List.map_append, List.map_map, Function.comp_def]
  · intro n p i hi
    have b1 := gv_bd n p 22 193 1 (by decide)
    have b2 := gv_bd n p 59 1140 2 (by decide)
    have b5 := gv_bd n p 69 10363 2 (by decide)
    have b6 := gv_bd n p 134 9812326 2 (by decide)
    have b7 := gv_bd n p 123 415524 1 (by decide)
    have b8 := gv_bd n p 126 476842 2 (by decide)
    have b9 := gv_bd n p 95 4292 1 (by decide)
    simp only [pow_one] at b1 b7 b9
    have hsq : n + p + 1 ≤ (n + p + 1) ^ 2 := by nlinarith
    have hl : swLb.length = 8 := rfl
    simp only [costX, hl]
    omega

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
