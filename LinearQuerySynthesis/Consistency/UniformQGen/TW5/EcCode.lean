import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcBuildP

set_option autoImplicit false

/-!
`codeP_ph`: over `cArgs` (the parameters of one address bit), `codeP` pushes `codeQ` and writes
nothing, with work `20`, every bound value below `2^B`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- An atom bound below the depth of an explicit level list. -/
macro "wst" : tactic => `(tactic| first | trivial | exact Nat.le_of_ble_eq_true rfl)

/-- A bound value `1` is not zero. -/
macro "nz1" : tactic => `(tactic| exact (by decide : ((1 : ℕ) : ℤ) ≠ 0))

/-! ### Operations on natural numbers -/

theorem app_add' (x y : ℕ) : Op.app .add (x : ℤ) (y : ℤ) = ((x + y : ℕ) : ℤ) := by simp [Op.app]

theorem app_mul' (x y : ℕ) : Op.app .mul (x : ℤ) (y : ℤ) = ((x * y : ℕ) : ℤ) := by simp [Op.app]

theorem app_sub' {x y : ℕ} (h : y ≤ x) : Op.app .sub (x : ℤ) (y : ℤ) = ((x - y : ℕ) : ℤ) := by
  simp [Op.app, Nat.cast_sub h]

theorem app_div' (x y : ℕ) : Op.app .div (x : ℤ) (y : ℤ) = ((x / y : ℕ) : ℤ) := by
  simp [Op.app]

theorem app_mod' (x y : ℕ) : Op.app .mod (x : ℤ) (y : ℤ) = ((x % y : ℕ) : ℤ) := by
  simp [Op.app]

theorem app_ltT {x y : ℕ} (h : x < y) : Op.app .lt (x : ℤ) (y : ℤ) = ((1 : ℕ) : ℤ) := by
  simp [Op.app, h]

theorem app_ltF {x y : ℕ} (h : ¬x < y) : Op.app .lt (x : ℤ) (y : ℤ) = ((0 : ℕ) : ℤ) := by
  simp [Op.app, h]

theorem app_eq' (x y : ℕ) : Op.app .eq (x : ℤ) (y : ℤ) = ((if x = y then 1 else 0 : ℕ) : ℤ) := by
  by_cases h : x = y <;> simp [Op.app, h]

/-! ### The parameters and the value -/

/-- The parameters of one address bit. -/
def cArgs (jW K h0 jW3 K3 K3q j k off z c2 c3 c4 s4 a : ℕ) : List ℤ :=
  [(jW : ℤ), (K : ℤ), (h0 : ℤ), (jW3 : ℤ), (K3 : ℤ), (K3q : ℤ), (j : ℤ), (k : ℤ), (off : ℤ), (z : ℤ),
    (c2 : ℤ), (c3 : ℤ), (c4 : ℤ), (s4 : ℤ), (a : ℤ)]

theorem length_pwL (jW : ℕ) : (pwL jW).length = jW + 1 := by simp [pwL]

theorem pwL_getD {jW i : ℕ} (hi : i < jW + 1) : (pwL jW).getD i 0 = ((2 ^ i : ℕ) : ℤ) := by
  simp [pwL, List.getD_eq_getElem?_getD, hi]

theorem codeP_ph {Q : Mem → Prop} {jW K q h0 j k off z c2 c3 c4 s4 a Bb : ℕ}
    (hpw : ∀ m, Q m → HeapAt m h0 (pwL jW)) (hz : z ≤ 1) (hs4 : s4 ≤ K + q)
    (hV : a + j + k + c2 + off + c3 + c4 + 16 < 2 ^ Bb) :
    PH codeP (cArgs jW K h0 (jW + 3) (K * 3) (K * 3 + q) j k off z c2 c3 c4 s4 a) Q [] 20 Bb
      [(codeQ jW K q j k off z c2 c3 c4 s4 a : ℤ)] := by
  have hb : ∀ x, x ≤ a + j + k + c2 + off + c3 + c4 + 16 → x < 2 ^ Bb := fun x hx => lt_of_le_of_lt hx hV
  have hB0 : (0 : ℕ) ≤ Bb := Nat.zero_le _
  unfold codeP
  by_cases h1 : a < jW
  · refine ph_mono (W := 1 + (1 + (1 + (2 + (1 + (1 + 2)))))) ?_ (by norm_num) le_rfl
    refine ph_bindN .lt (v 14) (v 0) (by wst) (by wst) (x := 1) (app_ltT h1) (hb _ (by omega)) ?_
    refine ph_iteT (v 15) (by wst) (by nz1) ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindP .add (v 2) (v 14) (by wst) (by wst) (x := h0 + a) (app_add' h0 a)
      (fun m hm => by have := (hpw m hm).1; rw [length_pwL] at this; omega) ?_
    refine ph_hget (v 16) (by wst) (x := ((2 ^ a : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
    · show m.heap.getD ((((h0 + a : ℕ) : ℤ)).toNat) 0 = _
      rw [Int.toNat_natCast, heapAt_read (hpw m hm) (by rw [length_pwL]; omega), pwL_getD (by omega)]
    · show (((h0 + a : ℕ) : ℤ)).toNat < _
      rw [Int.toNat_natCast]; exact heapAt_lt (hpw m hm) (by rw [length_pwL]; omega)
    refine ph_bindN .div (v 6) (v 17) (by wst) (by wst) (x := j / 2 ^ a) (app_div' j (2 ^ a))
      (hb _ (by have := Nat.div_le_self j (2 ^ a); omega)) ?_
    refine ph_bindN .mod (v 18) (c 2) (by wst) (by wst) (x := j / 2 ^ a % 2) (app_mod' _ 2)
      (hb _ (by have := Nat.mod_lt (j / 2 ^ a) (by norm_num : 2 > 0); omega)) ?_
    refine ph_eq (ph_mono (ph_push (v 19) (by wst) (x := ((j / 2 ^ a % 2 : ℕ) : ℤ)) rfl) le_rfl hB0) rfl ?_
    simp only [codeQ, h1, ite_true]
  by_cases h2 : a < jW + 3
  · refine ph_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2))))))))))) ?_
      (by norm_num) le_rfl
    refine ph_bindN .lt (v 14) (v 0) (by wst) (by wst) (x := 0) (app_ltF h1) (hb _ (by omega)) ?_
    refine ph_iteF (v 15) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 14) (v 3) (by wst) (by wst) (x := 1) (app_ltT h2) (hb _ (by omega)) ?_
    refine ph_iteT (v 16) (by wst) (by nz1) ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    have hd : a - jW < 3 := by omega
    refine ph_bindN .sub (v 14) (v 0) (by wst) (by wst) (x := a - jW) (app_sub' (by omega))
      (hb _ (by omega)) ?_
    have hdd : (a - jW) * (a - jW) ≤ 4 := by
      have : a - jW ≤ 2 := by omega
      calc (a - jW) * (a - jW) ≤ 2 * 2 := Nat.mul_le_mul this this
        _ = 4 := by norm_num
    refine ph_bindN .mul (v 17) (v 17) (by wst) (by wst) (x := (a - jW) * (a - jW)) (app_mul' _ _)
      (hb _ (by omega)) ?_
    refine ph_bindN .add (v 18) (v 17) (by wst) (by wst) (x := (a - jW) * (a - jW) + (a - jW))
      (app_add' _ _) (hb _ (by omega)) ?_
    refine ph_bindN .add (v 19) (c 2) (by wst) (by wst) (x := (a - jW) * (a - jW) + (a - jW) + 2)
      (app_add' _ 2) (hb _ (by omega)) ?_
    refine ph_bindN .div (v 20) (c 2) (by wst) (by wst)
      (x := ((a - jW) * (a - jW) + (a - jW) + 2) / 2) (app_div' _ 2) (hb _ (by omega)) ?_
    refine ph_bindN .div (v 7) (v 21) (by wst) (by wst)
      (x := k / (((a - jW) * (a - jW) + (a - jW) + 2) / 2)) (app_div' _ _)
      (hb _ (by have := Nat.div_le_self k (((a - jW) * (a - jW) + (a - jW) + 2) / 2); omega)) ?_
    refine ph_bindN .mod (v 22) (c 2) (by wst) (by wst)
      (x := k / (((a - jW) * (a - jW) + (a - jW) + 2) / 2) % 2) (app_mod' _ 2)
      (hb _ (by have := Nat.mod_lt (k / (((a - jW) * (a - jW) + (a - jW) + 2) / 2)) two_pos; omega)) ?_
    refine ph_eq (ph_mono (ph_push (v 23) (by wst) (x := ((k / (((a - jW) * (a - jW) + (a - jW) + 2) / 2) % 2 : ℕ) : ℤ)) rfl) le_rfl hB0) rfl ?_
    simp only [codeQ, h1, h2, ite_true, ite_false]
  have hu : jW + 3 ≤ a := by omega
  by_cases h3 : a - (jW + 3) < K
  · refine ph_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2)))))))) ?_ (by norm_num) le_rfl
    refine ph_bindN .lt (v 14) (v 0) (by wst) (by wst) (x := 0) (app_ltF h1) (hb _ (by omega)) ?_
    refine ph_iteF (v 15) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 14) (v 3) (by wst) (by wst) (x := 0) (app_ltF h2) (hb _ (by omega)) ?_
    refine ph_iteF (v 16) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .sub (v 14) (v 3) (by wst) (by wst) (x := a - (jW + 3)) (app_sub' hu)
      (hb _ (by omega)) ?_
    refine ph_bindN .lt (v 17) (v 1) (by wst) (by wst) (x := 1) (app_ltT h3) (hb _ (by omega)) ?_
    refine ph_iteT (v 18) (by wst) (by nz1) ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .add (v 17) (v 8) (by wst) (by wst) (x := a - (jW + 3) + off) (app_add' _ _)
      (hb _ (by omega)) ?_
    refine ph_eq (ph_mono (ph_push (v 19) (by wst) (x := ((a - (jW + 3) + off : ℕ) : ℤ)) rfl) le_rfl hB0) rfl ?_
    simp only [codeQ, h1, h2, h3, ite_true, ite_false]
  by_cases h4 : a - (jW + 3) < K * 3
  · refine ph_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2))))))))))) ?_
      (by norm_num) le_rfl
    refine ph_bindN .lt (v 14) (v 0) (by wst) (by wst) (x := 0) (app_ltF h1) (hb _ (by omega)) ?_
    refine ph_iteF (v 15) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 14) (v 3) (by wst) (by wst) (x := 0) (app_ltF h2) (hb _ (by omega)) ?_
    refine ph_iteF (v 16) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .sub (v 14) (v 3) (by wst) (by wst) (x := a - (jW + 3)) (app_sub' hu)
      (hb _ (by omega)) ?_
    refine ph_bindN .lt (v 17) (v 1) (by wst) (by wst) (x := 0) (app_ltF h3) (hb _ (by omega)) ?_
    refine ph_iteF (v 18) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 17) (v 4) (by wst) (by wst) (x := 1) (app_ltT h4) (hb _ (by omega)) ?_
    refine ph_iteT (v 19) (by wst) (by nz1) ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .add (v 17) (v 10) (by wst) (by wst) (x := a - (jW + 3) + c2) (app_add' _ _)
      (hb _ (by omega)) ?_
    have hzx : z * (a - (jW + 3) + c2) ≤ a - (jW + 3) + c2 := by
      calc z * (a - (jW + 3) + c2) ≤ 1 * (a - (jW + 3) + c2) := Nat.mul_le_mul_right _ hz
        _ = _ := Nat.one_mul _
    refine ph_bindN .mul (v 9) (v 20) (by wst) (by wst) (x := z * (a - (jW + 3) + c2))
      (app_mul' _ _) (hb _ (by omega)) ?_
    refine ph_eq (ph_mono (ph_push (v 21) (by wst) (x := ((z * (a - (jW + 3) + c2) : ℕ) : ℤ)) rfl) le_rfl hB0) rfl ?_
    simp only [codeQ, h1, h2, h3, h4, ite_true, ite_false]
  by_cases h5 : a - (jW + 3) < K * 3 + q
  · refine ph_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2))))))))))))
      ?_ (by norm_num) le_rfl
    refine ph_bindN .lt (v 14) (v 0) (by wst) (by wst) (x := 0) (app_ltF h1) (hb _ (by omega)) ?_
    refine ph_iteF (v 15) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 14) (v 3) (by wst) (by wst) (x := 0) (app_ltF h2) (hb _ (by omega)) ?_
    refine ph_iteF (v 16) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .sub (v 14) (v 3) (by wst) (by wst) (x := a - (jW + 3)) (app_sub' hu)
      (hb _ (by omega)) ?_
    refine ph_bindN .lt (v 17) (v 1) (by wst) (by wst) (x := 0) (app_ltF h3) (hb _ (by omega)) ?_
    refine ph_iteF (v 18) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 17) (v 4) (by wst) (by wst) (x := 0) (app_ltF h4) (hb _ (by omega)) ?_
    refine ph_iteF (v 19) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 17) (v 5) (by wst) (by wst) (x := 1) (app_ltT h5) (hb _ (by omega)) ?_
    refine ph_iteT (v 20) (by wst) (by nz1) ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .add (v 17) (v 11) (by wst) (by wst) (x := a - (jW + 3) + c3) (app_add' _ _)
      (hb _ (by omega)) ?_
    refine ph_eq (ph_mono (ph_push (v 21) (by wst) (x := ((a - (jW + 3) + c3 : ℕ) : ℤ)) rfl) le_rfl hB0) rfl ?_
    simp only [codeQ, h1, h2, h3, h4, h5, ite_true, ite_false]
  · refine ph_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2)))))))))))))
      ?_ (by norm_num) le_rfl
    refine ph_bindN .lt (v 14) (v 0) (by wst) (by wst) (x := 0) (app_ltF h1) (hb _ (by omega)) ?_
    refine ph_iteF (v 15) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 14) (v 3) (by wst) (by wst) (x := 0) (app_ltF h2) (hb _ (by omega)) ?_
    refine ph_iteF (v 16) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .sub (v 14) (v 3) (by wst) (by wst) (x := a - (jW + 3)) (app_sub' hu)
      (hb _ (by omega)) ?_
    refine ph_bindN .lt (v 17) (v 1) (by wst) (by wst) (x := 0) (app_ltF h3) (hb _ (by omega)) ?_
    refine ph_iteF (v 18) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 17) (v 4) (by wst) (by wst) (x := 0) (app_ltF h4) (hb _ (by omega)) ?_
    refine ph_iteF (v 19) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .lt (v 17) (v 5) (by wst) (by wst) (x := 0) (app_ltF h5) (hb _ (by omega)) ?_
    refine ph_iteF (v 20) (by wst) rfl ?_ (by simp [LProg.WS, Atom.WS, cArgs])
    refine ph_bindN .sub (v 17) (v 13) (by wst) (by wst) (x := a - (jW + 3) - s4)
      (app_sub' (by omega)) (hb _ (by omega)) ?_
    refine ph_bindN .add (v 21) (v 12) (by wst) (by wst) (x := a - (jW + 3) - s4 + c4)
      (app_add' _ _) (hb _ (by omega)) ?_
    refine ph_eq (ph_mono (ph_push (v 22) (by wst) (x := ((a - (jW + 3) - s4 + c4 : ℕ) : ℤ)) rfl) le_rfl hB0) rfl ?_
    simp only [codeQ, h1, h2, h3, h4, h5, ite_false]

end TW5

end LP

end IBC

end LinearQuerySynthesis

