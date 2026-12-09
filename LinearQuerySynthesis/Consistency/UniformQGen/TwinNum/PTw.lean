import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.PVal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Over `[n, p, i]`: the table entries brought in (`lvlNPI`), the bases by binders, then progressions. -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open IBC IBC.LP IBC.LP.TN Elem Elem.GenQ

attribute [local irreducible] gv

theorem offRS_eq (n p : ℕ) : offRS n p = 3 * gv n p 22 + gv n p 59 + 1 + gv n p 64 := by
  rw [f22, v59, v64]

theorem offRS_eq' (n p : ℕ) : offRS n p = gv n p 66 + 1 + gv n p 64 := by
  rw [e66, v64]

/-! ### The lookup targets -/

def tgLb : List Stp := [(.mul, .lit 3, .var 3), (.add, .var 7, .var 4), (.add, .var 8, .lit 1),
  (.add, .var 9, .var 5)]

theorem tgLb_env (n p i a b c d : ℕ) :
    nLets tgLb [n, p, i, a, b, c, d] = [n, p, i, a, b, c, d, 3 * a, 3 * a + b, 3 * a + b + 1,
      3 * a + b + 1 + c] := rfl

theorem tgV_lt (n p i : ℕ) (hi : i ≤ Prm.J n) (B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) :
    ∀ x ∈ nLets tgLb ([n, p, i] ++ [22, 59, 64, 46].map (gv n p)), x < 2 ^ B := by
  intro x hx
  have hl : ([n, p, i] : List ℕ) ++ [22, 59, 64, 46].map (gv n p) =
      [n, p, i, gv n p 22, gv n p 59, gv n p 64, gv n p 46] := rfl
  rw [hl, tgLb_env] at hx
  have hM := M_lt n p hB
  have hJ := Prm.J_le n
  have hs := small_lt n p B hB
  have m1 := gv_M n p 22; have m2 := gv_M n p 59; have m3 := gv_M n p 64; have m4 := gv_M n p 46
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **The lookup targets of the row permutation, over `[n, p, i]`.** -/
theorem pTgtT_twinP : NPITwin fun n p i _ => pTgtT n p i := by
  refine lvlNPI [22, 59, 64, 46] (by decide) tgLb (by decide)
    (by simp [LetsWS, tgLb, Atom.WS]) (T := .loop (.var 6) (affB 10 11)) _
    (fun n p _ => 2 + gv n p 46 * (3 + 2)) (2 ^ 27) (by norm_num) tgV_lt ?_ ?_
  · intro n p i hi B hB
    have hV := tgV_lt n p i hi B hB
    have hl : ([n, p, i] : List ℕ) ++ [22, 59, 64, 46].map (gv n p) =
        [n, p, i, gv n p 22, gv n p 59, gv n p 64, gv n p 46] := rfl
    rw [hl, tgLb_env] at hV ⊢
    have hM := M_lt n p hB
    have m1 := gv_M n p 22; have m2 := gv_M n p 59; have m3 := gv_M n p 64; have m4 := gv_M n p 46
    have hs := small_lt n p B hB
    have l1 := loopAff_twin _ 10 6 (by simp) (by simp) B hV (by simp; omega)
    simp only [List.length_cons, List.length_nil, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd]
      at l1
    refine TW5.weaken l1 (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
    rw [pTgtT_eq, offRS_eq, ← f46]
    simp [encL, List.map_map, Function.comp_def]
  · intro n p i _
    have b1 := gv_bd n p 22 193 1 (by decide)
    have b2 := gv_bd n p 59 1140 2 (by decide)
    have b3 := gv_bd n p 64 4321 1 (by decide)
    have b4 := gv_bd n p 46 3247 1 (by decide)
    simp only [pow_one] at b1 b3 b4
    have hsq : n + p + 1 ≤ (n + p + 1) ^ 2 := by nlinarith
    have hl : tgLb.length = 4 := rfl
    simp only [costX, hl]
    omega

/-! ### The label exchange -/

theorem nLets_app : ∀ (L₁ L₂ : List Stp) (V : List ℕ), nLets (L₁ ++ L₂) V = nLets L₂ (nLets L₁ V)
  | [], _, _ => rfl
  | (_, _, _) :: L₁, L₂, _ => nLets_app L₁ L₂ _

def nLb1 : List Stp := [(.add, .var 4, .lit 1), (.add, .var 13, .var 5), (.add, .var 14, .var 6),
  (.add, .var 15, .var 7), (.add, .var 16, .lit 2), (.monus, .var 0, .var 0)]

def nLb2 : List Stp := [(.add, .var 2, .lit 1), (.mul, .var 19, .var 8), (.add, .var 20, .var 9),
  (.monus, .var 21, .var 10), (.monus, .var 22, .var 11), (.monus, .var 23, .var 12), (.monus, .var 24, .var 12)]

def nLb : List Stp := nLb1 ++ nLb2

theorem nLb1_env (n p i a b c d e f g h k l : ℕ) :
    nLets nLb1 [n, p, i, a, b, c, d, e, f, g, h, k, l] = [n, p, i, a, b, c, d, e, f, g, h, k, l,
      b + 1, b + 1 + c, b + 1 + c + d, b + 1 + c + d + e, b + 1 + c + d + e + 2, n - n] := rfl

theorem nLb2_env (n p i a b c d e f g h k l x₁ x₂ x₃ x₄ x₅ x₆ : ℕ) :
    nLets nLb2 [n, p, i, a, b, c, d, e, f, g, h, k, l, x₁, x₂, x₃, x₄, x₅, x₆] =
      [n, p, i, a, b, c, d, e, f, g, h, k, l, x₁, x₂, x₃, x₄, x₅, x₆, i + 1, (i + 1) * f, (i + 1) * f + g,
        (i + 1) * f + g - h, (i + 1) * f + g - h - k, (i + 1) * f + g - h - k - l,
        (i + 1) * f + g - h - k - l - l] := rfl

def nT : LProg :=
  .seq (.loop (.var 3) (affB 18 26)) (.seq (.loop (.var 6) (affB 14 26))
    (.seq (.out (.var 17)) (.loop (.var 12) (affB 25 26))))

abbrev nJs : List ℕ := [22, 66, 64, 62, 37, 69, 134, 123, 126, 95]

theorem nl_eq (n p i : ℕ) : ([n, p, i] : List ℕ) ++ nJs.map (gv n p) =
    [n, p, i, gv n p 22, gv n p 66, gv n p 64, gv n p 62, gv n p 37, gv n p 69, gv n p 134, gv n p 123,
      gv n p 126, gv n p 95] := rfl

/-- The environment of the label exchange. -/
abbrev nEnv (n p i : ℕ) : List ℕ :=
  [n, p, i, gv n p 22, gv n p 66, gv n p 64, gv n p 62, gv n p 37, gv n p 69, gv n p 134, gv n p 123,
    gv n p 126, gv n p 95, gv n p 66 + 1, gv n p 66 + 1 + gv n p 64, gv n p 66 + 1 + gv n p 64 + gv n p 62,
    gv n p 66 + 1 + gv n p 64 + gv n p 62 + gv n p 37, gv n p 66 + 1 + gv n p 64 + gv n p 62 + gv n p 37 + 2,
    n - n, i + 1, (i + 1) * gv n p 69, (i + 1) * gv n p 69 + gv n p 134,
    (i + 1) * gv n p 69 + gv n p 134 - gv n p 123, (i + 1) * gv n p 69 + gv n p 134 - gv n p 123 - gv n p 126,
    (i + 1) * gv n p 69 + gv n p 134 - gv n p 123 - gv n p 126 - gv n p 95,
    (i + 1) * gv n p 69 + gv n p 134 - gv n p 123 - gv n p 126 - gv n p 95 - gv n p 95]

theorem nEnv_eq (n p i : ℕ) : nLets nLb ([n, p, i] ++ nJs.map (gv n p)) = nEnv n p i := by
  rw [nl_eq, nLb, nLets_app, nLb1_env, nLb2_env]

theorem nV_lt (n p i : ℕ) (hi : i ≤ Prm.J n) (B : ℕ) (hB : 1024 * (n + p + 1) ≤ B) :
    ∀ x ∈ nLets nLb ([n, p, i] ++ nJs.map (gv n p)), x < 2 ^ B := by
  intro x hx
  rw [nEnv_eq] at hx
  have hM := M_lt n p hB
  have hJ := Prm.J_le n
  have hs := small_lt n p B hB
  have hm := mulJ n p i hi
  have m1 := gv_M n p 22; have m2 := gv_M n p 66; have m3 := gv_M n p 64; have m4 := gv_M n p 62
  have m6 := gv_M n p 37; have m7 := gv_M n p 69; have m8 := gv_M n p 134
  have m9 := gv_M n p 123; have m10 := gv_M n p 126; have m11 := gv_M n p 95; have m12 := gv_M n p 135
  simp only [nEnv, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem dBase_eq (n p i : ℕ) : dBase n p i =
    (i + 1) * gv n p 69 + gv n p 134 - gv n p 123 - gv n p 126 - gv n p 95 - gv n p 95 := by
  rw [dBase, sBase_eq, v95]

theorem e62 (n p : ℕ) : gv n p 62 = 2 * Prm.K₁ n p + kwN n p + Prm.qQ n p := by
  rw [gv_62, gv_61, gv_60, f22, f45, f26]

/-- **The label exchange of the row permutation, over `[n, p, i]`.** -/
theorem gNT_twinP : NPITwin fun n p i _ => gNT n p i := by
  refine lvlNPI nJs (by decide) nLb (by decide) (by simp [LetsWS, nLb, nLb1, nLb2, Atom.WS]) (T := nT) _
    (fun n p _ => 2 + gv n p 22 * (3 + 2) + (2 + gv n p 62 * (3 + 2) + (2 + (2 + gv n p 95 * (3 + 2)))))
    (2 ^ 27) (by norm_num) nV_lt ?_ ?_
  · intro n p i hi B hB
    have hV := nV_lt n p i hi B hB
    rw [nEnv_eq] at hV ⊢
    have hM := M_lt n p hB
    have hs := small_lt n p B hB
    have hm := mulJ n p i hi
    have m1 := gv_M n p 22; have m2 := gv_M n p 66; have m3 := gv_M n p 64; have m4 := gv_M n p 62
    have m6 := gv_M n p 37; have m7 := gv_M n p 69; have m8 := gv_M n p 134
    have m9 := gv_M n p 123; have m10 := gv_M n p 126; have m11 := gv_M n p 95; have m12 := gv_M n p 135
    have l1 := loopAff_twin (nEnv n p i) 18 3 (by simp) (by simp) B hV (by simp; omega)
    have l2 := loopAff_twin (nEnv n p i) 14 6 (by simp) (by simp) B hV (by simp; omega)
    have l3 := outG_twin ((nEnv n p i).map (fun x : ℕ => (x : ℤ))) (show 17 < 26 by simp)
    have l4 := loopAff_twin (nEnv n p i) 25 12 (by simp) (by simp) B hV (by simp; omega)
    simp only [nEnv, List.length_cons, List.length_nil, List.getD_cons_succ, List.getD_cons_zero,
      Nat.reduceAdd, List.map_cons, List.map_nil] at l1 l2 l3 l4
    have t := seqF l1 (seqF l2 (seqF (TW5.weaken l3 (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le B)) l4 B ⟨le_rfl, le_rfl⟩) B ⟨le_rfl, le_rfl⟩) B
      ⟨le_rfl, le_rfl⟩
    refine TW5.weaken t (fun _ _ _ hp => by rw [hp]; simp [nEnv]) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
    rw [gNT_eq, dBase_eq, ← e62, offRS_eq', ← f37, ← v95, ← f22]
    simp [encL, List.map_append, List.map_map, Function.comp_def]
  · intro n p i _
    have b1 := gv_bd n p 22 193 1 (by decide)
    have b2 := gv_bd n p 66 1719 2 (by decide)
    have b3 := gv_bd n p 64 4321 1 (by decide)
    have b4 := gv_bd n p 62 4186 1 (by decide)
    have b6 := gv_bd n p 37 132 1 (by decide)
    have b7 := gv_bd n p 69 10363 2 (by decide)
    have b8 := gv_bd n p 134 9812326 2 (by decide)
    have b9 := gv_bd n p 123 415524 1 (by decide)
    have b10 := gv_bd n p 126 476842 2 (by decide)
    have b11 := gv_bd n p 95 4292 1 (by decide)
    simp only [pow_one] at b1 b3 b4 b6 b9 b11
    have hsq : n + p + 1 ≤ (n + p + 1) ^ 2 := by nlinarith
    have hl : nLb.length = 13 := rfl
    simp only [costX, hl]
    omega

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
