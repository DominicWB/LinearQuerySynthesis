import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
set_option autoImplicit false

/-!
`gateP rv` over the parameters `[k, aP, aG, len, i]` writes the lowered gate `j` of `fwdRC pos k gs`
(`rv = false`, `j = i`) or of its reverse (`rv = true`, `j = len - 1 - i`, the gate reversed).
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC

/-- The gate `j` of the forward pass, reversed when `rv`. -/
def gp (rv : Bool) (pos : ℕ → ℕ) (k : ℕ) (g : Gt) : RCirc ℕ :=
  if rv then (gateRC pos k g).reverse else gateRC pos k g

/-- `const b` (depth 17): `xW (pos k')` when `b = 1`. -/
def gConst : LProg := .ite (V 11) (emit (tXW (V 16))) .skip

/-- `not x` (depth 18). -/
def gNot (rv : Bool) : LProg :=
  .bind .add (V 1) (V 11) (.hget (V 18)
    (emit (if rv then tXW (V 16) ++ tCX (V 19) (V 16) else tCX (V 19) (V 16) ++ tXW (V 16))))

/-- `and x y` (depth 19). -/
def gAnd : LProg :=
  .bind .add (V 1) (V 11) (.hget (V 19) (.bind .eq (V 11) (V 13) (.ite (V 21) (emit (tCX (V 20) (V 16)))
    (.bind .add (V 1) (V 13) (.hget (V 22) (.bind .eq (V 20) (V 16) (.ite (V 24) .skip
      (.bind .eq (V 23) (V 16) (.ite (V 25) .skip
        (.bind .eq (V 20) (V 23) (.ite (V 26) .skip (emit (tCCX (V 20) (V 23) (V 16))))))))))))))

/-- `xor x y` (depth 19). -/
def gXor (rv : Bool) : LProg :=
  .bind .eq (V 11) (V 13) (.ite (V 19) .skip
    (.bind .add (V 1) (V 11) (.hget (V 20) (.bind .add (V 1) (V 13) (.hget (V 22)
      (emit (if rv then tCX (V 23) (V 16) ++ tCX (V 21) (V 16) else tCX (V 21) (V 16) ++ tCX (V 23) (V 16))))))))

/-- The gate at index level 6 (depth 7). -/
def gateRest (rv : Bool) : LProg :=
  .bind .mul (L 3) (V 6) (.bind .add (V 2) (V 7) (.hget (V 8) (.bind .add (V 8) (L 1) (.hget (V 10)
    (.bind .add (V 8) (L 2) (.hget (V 12) (.bind .add (V 1) (V 0) (.bind .add (V 14) (V 6) (.hget (V 15)
      (.ite (V 9) (.bind .sub (V 9) (L 1) (.ite (V 17) (.bind .sub (V 17) (L 1) (.ite (V 18) (gXor rv) gAnd))
        (gNot rv))) gConst))))))))))

section Run

variable {pos : ℕ → ℕ} {N k len j aP aG : ℕ} {gs : List Gt} {m : Mem}

theorem gate_reads (hP : HeapAt m aP (tbl N pos)) (hG : HeapAt m aG (encGtL gs)) (hwf : WF k gs)
    (hN : k + gs.length ≤ N) (hj : j < gs.length) :
    (gs.getD j (.const 0)).Reads (k + j) ∧
    (∀ r < 3, aG + 3 * j + r < m.heap.length ∧
      m.heap.getD (aG + 3 * j + r) 0 = (encGt (gs.getD j (.const 0))).getD r 0) ∧
    (∀ x < k + j + 1, aP + x < m.heap.length ∧ m.heap.getD (aP + x) 0 = (pos x : ℤ)) := by
  refine ⟨?_, fun r hr => ?_, fun x hx => ?_⟩
  · have := hwf j hj
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using this
  · have h := HeapAt.read hG (j := 3 * j + r) (by rw [length_encGtL]; omega)
    rw [getD_encGtL gs hj hr, ← Nat.add_assoc] at h
    exact h
  · have h := HeapAt.read hP (j := x) (by rw [length_tbl]; omega)
    rw [getD_tbl N pos (by omega)] at h
    exact h

/-- What one gate does: its output, its work and its bit bounds. -/
def GSpec (rv : Bool) (E : List ℤ) (m : Mem) (out : List ℤ) : Prop :=
  (gateRest rv).run E m = ⟨m.buf ++ out, m.heap⟩ ∧ (gateRest rv).work E m ≤ 200 ∧
    ∀ Z : ℕ, 2 ≤ Z → m.heap.length < 2 ^ Z → m.buf.length + 60 < 2 ^ Z → (gateRest rv).Fits Z E m

attribute [local simp] fits_emit_iff tXW tH tT tTd tCX tCCX encC IBC.LP.encG xW gp gateRC RCirc.lower RG.lower
  ccxW cczW pairW tripW

theorem gate_const (rv : Bool) (i v5 : ℤ) {b : ZMod 2} (t8 : ((aG : ℤ) + 3 * (j : ℤ)).toNat = aG + 3 * j + 0)
    (t10 : ((aG : ℤ) + 3 * (j : ℤ) + 1).toNat = aG + 3 * j + 1)
    (t12 : ((aG : ℤ) + 3 * (j : ℤ) + 2).toNat = aG + 3 * j + 2)
    (t15 : ((aP : ℤ) + (k : ℤ) + (j : ℤ)).toNat = aP + (k + j))
    (a2 : aG + 3 * j + 2 < m.heap.length) (apk : aP + (k + j) < m.heap.length)
    (pk : m.heap.getD (aP + (k + j)) 0 = (pos (k + j) : ℤ))
    (g0 : m.heap.getD (aG + 3 * j + 0) 0 = (encGt (.const b)).getD 0 0)
    (g1 : m.heap.getD (aG + 3 * j + 1) 0 = (encGt (.const b)).getD 1 0)
    (g2 : m.heap.getD (aG + 3 * j + 2) 0 = (encGt (.const b)).getD 2 0) :
    GSpec rv [(k : ℤ), aP, aG, len, i, v5, j] m (encC (RCirc.lower (gp rv pos (k + j) (.const b)))) := by
  unfold GSpec
  rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) b with rfl | rfl
  · simp only [gateRest, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, t8, t10, t12, t15, g0, g1, g2, pk, encGt, gConst, zv0]
    refine ⟨?_, ?_, fun Z hZ hH hb => ?_⟩
    · cases rv <;> simp
    · cases rv <;> simp
    · have : 4 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
      cases rv <;> simp <;> omega
  · simp only [gateRest, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, t8, t10, t12, t15, g0, g1, g2, pk, encGt, gConst, zv1]
    refine ⟨?_, ?_, fun Z hZ hH hb => ?_⟩
    · cases rv <;> simp
    · cases rv <;> simp
    · have : 4 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
      cases rv <;> simp <;> omega

theorem gate_not (rv : Bool) (i v5 : ℤ) {x : ℕ} (t8 : ((aG : ℤ) + 3 * (j : ℤ)).toNat = aG + 3 * j + 0)
    (t10 : ((aG : ℤ) + 3 * (j : ℤ) + 1).toNat = aG + 3 * j + 1)
    (t12 : ((aG : ℤ) + 3 * (j : ℤ) + 2).toNat = aG + 3 * j + 2)
    (t15 : ((aP : ℤ) + (k : ℤ) + (j : ℤ)).toNat = aP + (k + j))
    (a2 : aG + 3 * j + 2 < m.heap.length) (apk : aP + (k + j) < m.heap.length)
    (pk : m.heap.getD (aP + (k + j)) 0 = (pos (k + j) : ℤ))
    (g0 : m.heap.getD (aG + 3 * j + 0) 0 = (encGt (.not x)).getD 0 0)
    (g1 : m.heap.getD (aG + 3 * j + 1) 0 = (encGt (.not x)).getD 1 0)
    (g2 : m.heap.getD (aG + 3 * j + 2) 0 = (encGt (.not x)).getD 2 0) (apx : aP + x < m.heap.length) (px : m.heap.getD (aP + x) 0 = (pos x : ℤ)) :
    GSpec rv [(k : ℤ), aP, aG, len, i, v5, j] m (encC (RCirc.lower (gp rv pos (k + j) (.not x)))) := by
  have tx : ((aP : ℤ) + (x : ℤ)).toNat = aP + x := by omega
  unfold GSpec
  simp only [gateRest, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, t8, t10, t12, t15, g0, g1, g2, pk, encGt, gNot, tx, px]
  refine ⟨?_, ?_, fun Z hZ hH hb => ?_⟩
  · cases rv <;> simp
  · cases rv <;> simp
  · have : 4 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
    cases rv <;> simp <;> omega

theorem gate_and (rv : Bool) (i v5 : ℤ) {x y : ℕ} (t8 : ((aG : ℤ) + 3 * (j : ℤ)).toNat = aG + 3 * j + 0)
    (t10 : ((aG : ℤ) + 3 * (j : ℤ) + 1).toNat = aG + 3 * j + 1)
    (t12 : ((aG : ℤ) + 3 * (j : ℤ) + 2).toNat = aG + 3 * j + 2)
    (t15 : ((aP : ℤ) + (k : ℤ) + (j : ℤ)).toNat = aP + (k + j))
    (a2 : aG + 3 * j + 2 < m.heap.length) (apk : aP + (k + j) < m.heap.length)
    (pk : m.heap.getD (aP + (k + j)) 0 = (pos (k + j) : ℤ))
    (g0 : m.heap.getD (aG + 3 * j + 0) 0 = (encGt (.and x y)).getD 0 0)
    (g1 : m.heap.getD (aG + 3 * j + 1) 0 = (encGt (.and x y)).getD 1 0)
    (g2 : m.heap.getD (aG + 3 * j + 2) 0 = (encGt (.and x y)).getD 2 0) (apx : aP + x < m.heap.length) (px : m.heap.getD (aP + x) 0 = (pos x : ℤ)) (apy : aP + y < m.heap.length) (py : m.heap.getD (aP + y) 0 = (pos y : ℤ)) :
    GSpec rv [(k : ℤ), aP, aG, len, i, v5, j] m (encC (RCirc.lower (gp rv pos (k + j) (.and x y)))) := by
  have tx : ((aP : ℤ) + (x : ℤ)).toNat = aP + x := by omega
  have ty : ((aP : ℤ) + (y : ℤ)).toNat = aP + y := by omega
  unfold GSpec
  simp only [gateRest, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, t8, t10, t12, t15, g0, g1, g2, pk, encGt, gAnd, tx, px, ty, py]
  refine ⟨?_, ?_, fun Z hZ hH hb => ?_⟩
  · cases rv <;> simp <;> split_ifs <;> simp_all
  · cases rv <;> simp <;> split_ifs <;> simp_all
  · have : 4 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
    cases rv <;> simp <;> split_ifs <;> omega

theorem gate_xor (rv : Bool) (i v5 : ℤ) {x y : ℕ} (t8 : ((aG : ℤ) + 3 * (j : ℤ)).toNat = aG + 3 * j + 0)
    (t10 : ((aG : ℤ) + 3 * (j : ℤ) + 1).toNat = aG + 3 * j + 1)
    (t12 : ((aG : ℤ) + 3 * (j : ℤ) + 2).toNat = aG + 3 * j + 2)
    (t15 : ((aP : ℤ) + (k : ℤ) + (j : ℤ)).toNat = aP + (k + j))
    (a2 : aG + 3 * j + 2 < m.heap.length) (apk : aP + (k + j) < m.heap.length)
    (pk : m.heap.getD (aP + (k + j)) 0 = (pos (k + j) : ℤ))
    (g0 : m.heap.getD (aG + 3 * j + 0) 0 = (encGt (.xor x y)).getD 0 0)
    (g1 : m.heap.getD (aG + 3 * j + 1) 0 = (encGt (.xor x y)).getD 1 0)
    (g2 : m.heap.getD (aG + 3 * j + 2) 0 = (encGt (.xor x y)).getD 2 0) (apx : aP + x < m.heap.length) (px : m.heap.getD (aP + x) 0 = (pos x : ℤ)) (apy : aP + y < m.heap.length) (py : m.heap.getD (aP + y) 0 = (pos y : ℤ)) :
    GSpec rv [(k : ℤ), aP, aG, len, i, v5, j] m (encC (RCirc.lower (gp rv pos (k + j) (.xor x y)))) := by
  have tx : ((aP : ℤ) + (x : ℤ)).toNat = aP + x := by omega
  have ty : ((aP : ℤ) + (y : ℤ)).toNat = aP + y := by omega
  unfold GSpec
  simp only [gateRest, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, t8, t10, t12, t15, g0, g1, g2, pk, encGt, gXor, tx, px, ty, py]
  refine ⟨?_, ?_, fun Z hZ hH hb => ?_⟩
  · cases rv <;> simp <;> split_ifs <;> simp_all
  · cases rv <;> simp <;> split_ifs <;> simp_all
  · have : 4 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
    cases rv <;> simp <;> split_ifs <;> omega

/-- **One gate, lowered**: its output, its work and its bit bounds. -/
theorem gateRest_spec (rv : Bool) (hP : HeapAt m aP (tbl N pos)) (hG : HeapAt m aG (encGtL gs)) (hwf : WF k gs)
    (hN : k + gs.length ≤ N) (hj : j < gs.length) (i v5 : ℤ) :
    GSpec rv [(k : ℤ), aP, aG, len, i, v5, j] m
      (encC (RCirc.lower (gp rv pos (k + j) (gs.getD j (.const 0))))) := by
  obtain ⟨hR, hg, hp⟩ := gate_reads hP hG hwf hN hj
  have t8 : ((aG : ℤ) + 3 * (j : ℤ)).toNat = aG + 3 * j + 0 := by omega
  have t10 : ((aG : ℤ) + 3 * (j : ℤ) + 1).toNat = aG + 3 * j + 1 := by omega
  have t12 : ((aG : ℤ) + 3 * (j : ℤ) + 2).toNat = aG + 3 * j + 2 := by omega
  have t15 : ((aP : ℤ) + (k : ℤ) + (j : ℤ)).toNat = aP + (k + j) := by omega
  obtain ⟨-, g0⟩ := hg 0 (by norm_num)
  obtain ⟨-, g1⟩ := hg 1 (by norm_num)
  obtain ⟨a2, g2⟩ := hg 2 (by norm_num)
  obtain ⟨apk, pk⟩ := hp (k + j) (by omega)
  generalize gs.getD j (.const 0) = g at hR g0 g1 g2
  cases g with
  | const b => exact gate_const rv i v5 t8 t10 t12 t15 a2 apk pk g0 g1 g2
  | not x =>
    obtain ⟨apx, px⟩ := hp x (by have : x < k + j := hR; omega)
    exact gate_not rv i v5 t8 t10 t12 t15 a2 apk pk g0 g1 g2 apx px
  | and x y =>
    obtain ⟨hx, hy⟩ : x < k + j ∧ y < k + j := hR
    obtain ⟨apx, px⟩ := hp x (by omega)
    obtain ⟨apy, py⟩ := hp y (by omega)
    exact gate_and rv i v5 t8 t10 t12 t15 a2 apk pk g0 g1 g2 apx px apy py
  | xor x y =>
    obtain ⟨hx, hy⟩ : x < k + j ∧ y < k + j := hR
    obtain ⟨apx, px⟩ := hp x (by omega)
    obtain ⟨apy, py⟩ := hp y (by omega)
    exact gate_xor rv i v5 t8 t10 t12 t15 a2 apk pk g0 g1 g2 apx px apy py

end Run

end TwinRC

end LinearQuerySynthesis
