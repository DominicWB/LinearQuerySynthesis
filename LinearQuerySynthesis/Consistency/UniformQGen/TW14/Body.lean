import LinearQuerySynthesis.Consistency.UniformQGen.TW14.Parts2

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`bodyP` over `[K, r, o, k, A, B]` computes the derived values (28 bindings: the starts of the runs, `G`,
`|A|`, `|B|`, the signs), copies `2^r` to the heap and reads it back, and writes the exchange, the Bennett
half, the round, the Bennett half, the exchange (`Parts`, `Parts2`).
**`body_twin`**: it writes `encC (ECirc.map (gvNum K r o) (gvC k A B))` for EVERY `K ≤ o`, `r`, `k`,
`A`, `B` (`gvC_enc`), from the exchange, Bennett-half, and coefficient-round twin hypotheses. Four stages (`body34_twin`, `body26_twin`,
`body16_twin`, `body_twin`), each a declaration of its own.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW14

open IBC IBC.LP IBC.LP.TW14 Elem Elem.GenQ PrepG PrepGW CoefG NatW TwinRC TwinLX

/-- **The five calls** at depth `38`: the exchange, the Bennett half, the round, the Bennett half, the
exchange. -/
def bodyC (Tl Tb Tr : LProg) : LProg :=
  .seq ((tcP Tl).call 10 38 [.var 0, .var 3, .var 18, .var 17, .var 10, .var 16, .var 8, .var 9, .var 11, .var 12])
    (.seq ((bP Tb).call 17 38 [.var 0, .var 3, .var 29, .var 37, .var 33, .var 26, .var 30, .var 1, .var 25, .var 14, .var 21, .var 16, .var 8, .var 19, .var 22, .var 24, .var 23])
      (.seq ((rP Tr).call 6 38 [.var 1, .var 2, .var 7, .var 21, .var 19, .var 8])
        (.seq ((bP Tb).call 17 38 [.var 0, .var 3, .var 29, .var 37, .var 33, .var 26, .var 30, .var 1, .var 25, .var 14, .var 21, .var 16, .var 8, .var 19, .var 22, .var 24, .var 23])
          ((tcP Tl).call 10 38 [.var 0, .var 3, .var 18, .var 17, .var 10, .var 16, .var 8, .var 9, .var 11, .var 12]))))

/-- From level `34`: `2^r` to the heap and back, then the calls. -/
def body34 (Tl Tb Tr : LProg) : LProg :=
  matP 34 (shiftP (p2P.call 1 34 [.var 1]) 34 1) <| .hget (.var 36) <| bodyC Tl Tb Tr

/-- From level `26`: the signs and magnitudes of `A`, `B`. -/
def body26 (Tl Tb Tr : LProg) : LProg :=
  .bind .lt (.var 4) (.lit 0) <|
  .bind .add (.var 26) (.var 26) <|
  .bind .sub (.lit 1) (.var 27) <|
  .bind .mul (.var 4) (.var 28) <|
  .bind .lt (.var 5) (.lit 0) <|
  .bind .add (.var 30) (.var 30) <|
  .bind .sub (.lit 1) (.var 31) <|
  .bind .mul (.var 5) (.var 32) <|
  body34 Tl Tb Tr

/-- From level `16`: the lengths and starts of the Bennett half. -/
def body16 (Tl Tb Tr : LProg) : LProg :=
  .bind .add (.var 15) (.lit 2) <|
  .bind .add (.var 0) (.lit 4) <|
  .bind .add (.var 3) (.lit 1) <|
  .bind .add (.var 12) (.var 16) <|
  .bind .add (.var 1) (.var 1) <|
  .bind .add (.var 20) (.lit 4) <|
  .bind .add (.var 19) (.var 21) <|
  .bind .add (.var 1) (.lit 4) <|
  .bind .add (.var 22) (.var 23) <|
  .bind .add (.var 1) (.lit 1) <|
  body26 Tl Tb Tr

/-- **The body** over `[K, r, o, k, A, B]`. -/
def bodyP (Tl Tb Tr : LProg) : LProg :=
  .bind .mul (.var 1) (.lit 10) <|
  .bind .add (.var 6) (.lit 13) <|
  .bind .add (.var 2) (.var 7) <|
  .bind .add (.var 8) (.lit 1) <|
  .bind .add (.var 0) (.lit 1) <|
  .bind .add (.var 9) (.var 10) <|
  .bind .add (.var 11) (.lit 3) <|
  .bind .add (.var 0) (.var 1) <|
  .bind .add (.var 13) (.lit 4) <|
  .bind .mul (.var 14) (.lit 89) <|
  body16 Tl Tb Tr

/-- The slots of the body (38 bound values). -/
def bodyS (K r o k : ℕ) (A B : ℤ) : List Slot :=
  ([(K : ℤ), (r : ℤ), (o : ℤ), (k : ℤ), A, B] : List ℤ).map Slot.val ++
    [.val ((10 * r : ℕ) : ℤ),
      .val ((nW r : ℕ) : ℤ),
      .val ((o + nW r : ℕ) : ℤ),
      .val ((o + nW r + 1 : ℕ) : ℤ),
      .val ((K + 1 : ℕ) : ℤ),
      .val ((o + nW r + 1 + (K + 1) : ℕ) : ℤ),
      .val ((o + nW r + K + 5 : ℕ) : ℤ),
      .val ((K + r : ℕ) : ℤ),
      .val ((K + r + 4 : ℕ) : ℤ),
      .val ((89 * (K + r + 4) : ℕ) : ℤ),
      .val ((gGv K r : ℕ) : ℤ),
      .val ((K + 4 : ℕ) : ℤ),
      .val ((k + 1 : ℕ) : ℤ),
      .val ((sO K r o : ℕ) : ℤ),
      .val ((2 * r : ℕ) : ℤ),
      .val ((2 * r + 4 : ℕ) : ℤ),
      .val ((sP K r o : ℕ) : ℤ),
      .val ((r + 4 : ℕ) : ℤ),
      .val ((sP K r o + (r + 4) : ℕ) : ℤ),
      .val ((r + 1 : ℕ) : ℤ),
      .val (if A < 0 then 1 else 0 : ℤ),
      .val ((if A < 0 then 1 else 0) + (if A < 0 then 1 else 0) : ℤ),
      .val (1 - ((if A < 0 then 1 else 0) + (if A < 0 then 1 else 0)) : ℤ),
      .val ((A.natAbs : ℕ) : ℤ),
      .val (if B < 0 then 1 else 0 : ℤ),
      .val ((if B < 0 then 1 else 0) + (if B < 0 then 1 else 0) : ℤ),
      .val (1 - ((if B < 0 then 1 else 0) + (if B < 0 then 1 else 0)) : ℤ),
      .val ((B.natAbs : ℕ) : ℤ),
      .any,
      .any,
      .tab [(2 : ℤ) ^ r] 0,
      .val ((2 : ℤ) ^ r)]

/-- The work of the calls. -/
def wC (K r CL jL CB jB CR : ℕ) : ℕ := 2 * wTC K r CL jL + 2 * wBen K r CB jB + wRd r CR

/-- The work of the body. -/
def wBody (K r CL jL CB jB CR : ℕ) : ℕ := wC K r CL jL CB jB CR + 44 * r + 140

theorem fit_nat {y : ℤ} {v Bc Z : ℕ} (h : y = (v : ℤ)) (hv : v < 2 ^ Bc) (hZ : Bc ≤ Z) : y.natAbs < 2 ^ Z := by
  rw [h]; exact natAbs_lt_of hv hZ

theorem fit_small {y : ℤ} {Z : ℕ} (hy : y.natAbs ≤ 2) (hZ : 9 ≤ Z) : y.natAbs < 2 ^ Z :=
  lt_of_le_of_lt hy (lt_of_lt_of_le (by norm_num : 2 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) hZ))

theorem absMul (A : ℤ) :
    A * (1 - ((if A < 0 then 1 else 0) + (if A < 0 then 1 else 0))) = ((A.natAbs : ℕ) : ℤ) := by
  rw [Int.natCast_natAbs]
  split_ifs with hA
  · rw [abs_of_neg hA]; ring
  · rw [abs_of_nonneg (not_lt.mp hA)]; ring

theorem sgn_small (A : ℤ) : ((if A < 0 then 1 else 0 : ℤ)).natAbs ≤ 2 ∧
    (((if A < 0 then 1 else 0) + (if A < 0 then 1 else 0) : ℤ)).natAbs ≤ 2 ∧
    ((1 - ((if A < 0 then 1 else 0) + (if A < 0 then 1 else 0)) : ℤ)).natAbs ≤ 2 := by
  split_ifs <;> simp

/-- The output of the body. -/
noncomputable abbrev outB (K r o k : ℕ) (A B : ℤ) : List ℤ := encC (ECirc.map (gvNum K r o) (gvC (K₁ := K) (r := r) k A B))

set_option maxHeartbeats 1000000 in
theorem body34_twin {Tl Tb Tr : LProg} {CL jL CB jB CR : ℕ} (hL : LPermSpec Tl CL jL) (hB : BenSpec Tb CB jB)
    (hR : RoundSpec Tr CR) (K r o k : ℕ) (A B : ℤ) (Bc : ℕ) (hK : K ≤ o) (hBc : o + cGv K r < 2 ^ Bc)
    (hr : r + 2 ≤ Bc) (_hk : k + 1 < 2 ^ Bc) (hCL : CL ≤ Bc) (hCB : CB ≤ Bc) (hCR : CR ≤ Bc)
    (h9 : 9 ≤ Bc) :
    IsTwin (body34 Tl Tb Tr) 34 (fun ys m => True ∧ SlotsOK ((bodyS K r o k A B).take 34) ys m)
      (fun _ _ => outB K r o k A B) (fun _ => wC K r CL jL CB jB CR + 44 * r + 68) (fun _ => Bc) := by
  have h5 : 5 ≤ Bc := by omega
  have hcg := cGv_ge K r
  have hsO : sO K r o = o + nW r + K + 5 + gGv K r := rfl
  have hsP : sP K r o = o + nW r + K + 5 + gGv K r + (2 * r + 4) := rfl
  have hN : nW r = 10 * r + 13 := rfl
  have hG : gGv K r = 2 + 89 * (K + r + 4) := rfl
  have cT := twin_call_slot (Q := True) (S := bodyS K r o k A B) (d := 38) (args := [.var 0, .var 3, .var 18, .var 17, .var 10, .var 16, .var 8, .var 9, .var 11, .var 12])
    (tc_twin hL K r o k Bc hBc hCL h9) rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e3 := slot_val h (j := 3) rfl
      have e8 := slot_val h (j := 8) rfl
      have e9 := slot_val h (j := 9) rfl
      have e10 := slot_val h (j := 10) rfl
      have e11 := slot_val h (j := 11) rfl
      have e12 := slot_val h (j := 12) rfl
      have e16 := slot_val h (j := 16) rfl
      have e17 := slot_val h (j := 17) rfl
      have e18 := slot_val h (j := 18) rfl
      simp only [argVals_cons, argVals_nil, Atom.ev, e0, e3, e8, e9, e10, e11, e12, e16, e17, e18]
      rfl)
    le_rfl (by simp [Atom.lmax]) h5
  have cB := twin_call_slot (Q := True) (S := bodyS K r o k A B) (d := 38) (args := [.var 0, .var 3, .var 29, .var 37, .var 33, .var 26, .var 30, .var 1, .var 25, .var 14, .var 21, .var 16, .var 8, .var 19, .var 22, .var 24, .var 23])
    (ben_twin hB K r o k A B Bc hK hBc hCB h9) rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e3 := slot_val h (j := 3) rfl
      have e8 := slot_val h (j := 8) rfl
      have e14 := slot_val h (j := 14) rfl
      have e16 := slot_val h (j := 16) rfl
      have e19 := slot_val h (j := 19) rfl
      have e21 := slot_val h (j := 21) rfl
      have e22 := slot_val h (j := 22) rfl
      have e23 := slot_val h (j := 23) rfl
      have e24 := slot_val h (j := 24) rfl
      have e25 := slot_val h (j := 25) rfl
      have e26 := slot_val h (j := 26) rfl
      have e29 := slot_val h (j := 29) rfl
      have e30 := slot_val h (j := 30) rfl
      have e33 := slot_val h (j := 33) rfl
      have e37 := slot_val h (j := 37) rfl
      simp only [argVals_cons, argVals_nil, Atom.ev, e0, e1, e3, e8, e14, e16, e19, e21, e22, e23, e24, e25, e26, e29, e30, e33, e37]
      rfl)
    le_rfl (by simp [Atom.lmax]) h5
  have cR := twin_call_slot (Q := True) (S := bodyS K r o k A B) (d := 38) (args := [.var 1, .var 2, .var 7, .var 21, .var 19, .var 8])
    (rd_twin hR K r o Bc hK hBc hCR h9) rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      have e7 := slot_val h (j := 7) rfl
      have e8 := slot_val h (j := 8) rfl
      have e19 := slot_val h (j := 19) rfl
      have e21 := slot_val h (j := 21) rfl
      simp only [argVals_cons, argVals_nil, Atom.ev, e1, e2, e7, e8, e19, e21]
      rfl)
    le_rfl (by simp [Atom.lmax]) h5
  have b38 := cT.seq (cB.seq (cR.seq (cB.seq cT (keep_slots _)) (keep_slots _)) (keep_slots _))
    (keep_slots _)
  have b37 := twin_hget_slot (S := (bodyS K r o k A B).take 37) (s := .val ((2 : ℤ) ^ r)) (a := .var 36)
    (by simp [Atom.WS]) b38
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 36) rfl (by simp)
      exact ⟨e1, e2⟩)
  have b34 := twin_mat_slot (Q := True) (S := (bodyS K r o k A B).take 34)
    (twin_call_slot (Q := True) (S := (bodyS K r o k A B).take 34) (d := 34) (args := [.var 1])
      (p2_twin r Bc hr) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e1 := slot_val h (j := 1) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e1]) le_rfl (by simp [Atom.lmax]) h5) b37
  refine IBC.LP.TW14.IsTwin.monoP b34 (fun _ _ _ h => h) (fun _ _ _ _ => (gvC_enc o k A B).symm)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  simp only [List.length_singleton]
  unfold wC
  omega

set_option maxHeartbeats 1000000 in
theorem body26_twin {Tl Tb Tr : LProg} {CL jL CB jB CR : ℕ} (hL : LPermSpec Tl CL jL) (hB : BenSpec Tb CB jB)
    (hR : RoundSpec Tr CR) (K r o k : ℕ) (A B : ℤ) (Bc : ℕ) (hK : K ≤ o) (hBc : o + cGv K r < 2 ^ Bc)
    (hr : r + 2 ≤ Bc) (hk : k + 1 < 2 ^ Bc) (hCL : CL ≤ Bc) (hCB : CB ≤ Bc) (hCR : CR ≤ Bc)
    (h9 : 9 ≤ Bc) :
    IsTwin (body26 Tl Tb Tr) 26 (fun ys m => True ∧ SlotsOK ((bodyS K r o k A B).take 26) ys m)
      (fun _ _ => outB K r o k A B) (fun _ => wC K r CL jL CB jB CR + 44 * r + 76) (fun _ => Bc) := by
  have h5 : 5 ≤ Bc := by omega
  have hcg := cGv_ge K r
  have hsO : sO K r o = o + nW r + K + 5 + gGv K r := rfl
  have hsP : sP K r o = o + nW r + K + 5 + gGv K r + (2 * r + 4) := rfl
  have hN : nW r = 10 * r + 13 := rfl
  have hG : gGv K r = 2 + 89 * (K + r + 4) := rfl
  have b34 := body34_twin hL hB hR K r o k A B Bc hK hBc hr hk hCL hCB hCR h9
  have ok33 : ∀ ys m, ys.length = 33 → True → SlotsOK ((bodyS K r o k A B).take 33) ys m →
      Op.mul.app (Atom.ev ys (.var 5)) (Atom.ev ys (.var 32)) = ((B.natAbs : ℕ) : ℤ) := fun ys m _ _ h => by
    have e5 := slot_val h (j := 5) rfl
    have e32 := slot_val h (j := 32) rfl
    simp only [Atom.ev, Op.app, e5, e32]
    exact absMul B
  have b33 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 33) (s := .val ((B.natAbs : ℕ) : ℤ))
    .mul (a := .var 5) (b := .var 32) (by simp [Atom.WS]) (by simp [Atom.WS]) b34 ok33
    (fun Z ys m hl q h hZ hE _ => by rw [ok33 ys m hl q h, Int.natAbs_natCast]; have e := slot_val h (j := 5) rfl; have := hE (ys.getD 5 0) (getD_mem_of_lt (by omega)); rw [e] at this; exact this)
  have ok32 : ∀ ys m, ys.length = 32 → True → SlotsOK ((bodyS K r o k A B).take 32) ys m →
      Op.sub.app (Atom.ev ys (.lit 1)) (Atom.ev ys (.var 31)) = (1 - ((if B < 0 then 1 else 0) + (if B < 0 then 1 else 0)) : ℤ) := fun ys m _ _ h => by
    have e31 := slot_val h (j := 31) rfl
    simp only [Atom.ev, Op.app, e31]
  have b32 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 32) (s := .val (1 - ((if B < 0 then 1 else 0) + (if B < 0 then 1 else 0)) : ℤ))
    .sub (a := .lit 1) (b := .var 31) (by simp [Atom.WS]) (by simp [Atom.WS]) b33 ok32
    (fun Z ys m hl q h hZ hE _ => by rw [ok32 ys m hl q h]; exact fit_small (sgn_small B).2.2 (h9.trans hZ))
  have ok31 : ∀ ys m, ys.length = 31 → True → SlotsOK ((bodyS K r o k A B).take 31) ys m →
      Op.add.app (Atom.ev ys (.var 30)) (Atom.ev ys (.var 30)) = ((if B < 0 then 1 else 0) + (if B < 0 then 1 else 0) : ℤ) := fun ys m _ _ h => by
    have e30 := slot_val h (j := 30) rfl
    simp only [Atom.ev, Op.app, e30]
  have b31 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 31) (s := .val ((if B < 0 then 1 else 0) + (if B < 0 then 1 else 0) : ℤ))
    .add (a := .var 30) (b := .var 30) (by simp [Atom.WS]) (by simp [Atom.WS]) b32 ok31
    (fun Z ys m hl q h hZ hE _ => by rw [ok31 ys m hl q h]; exact fit_small (sgn_small B).2.1 (h9.trans hZ))
  have ok30 : ∀ ys m, ys.length = 30 → True → SlotsOK ((bodyS K r o k A B).take 30) ys m →
      Op.lt.app (Atom.ev ys (.var 5)) (Atom.ev ys (.lit 0)) = (if B < 0 then 1 else 0 : ℤ) := fun ys m _ _ h => by
    have e5 := slot_val h (j := 5) rfl
    simp only [Atom.ev, Op.app, e5]
  have b30 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 30) (s := .val (if B < 0 then 1 else 0 : ℤ))
    .lt (a := .var 5) (b := .lit 0) (by simp [Atom.WS]) (by simp [Atom.WS]) b31 ok30
    (fun Z ys m hl q h hZ hE _ => by rw [ok30 ys m hl q h]; exact fit_small (sgn_small B).1 (h9.trans hZ))
  have ok29 : ∀ ys m, ys.length = 29 → True → SlotsOK ((bodyS K r o k A B).take 29) ys m →
      Op.mul.app (Atom.ev ys (.var 4)) (Atom.ev ys (.var 28)) = ((A.natAbs : ℕ) : ℤ) := fun ys m _ _ h => by
    have e4 := slot_val h (j := 4) rfl
    have e28 := slot_val h (j := 28) rfl
    simp only [Atom.ev, Op.app, e4, e28]
    exact absMul A
  have b29 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 29) (s := .val ((A.natAbs : ℕ) : ℤ))
    .mul (a := .var 4) (b := .var 28) (by simp [Atom.WS]) (by simp [Atom.WS]) b30 ok29
    (fun Z ys m hl q h hZ hE _ => by rw [ok29 ys m hl q h, Int.natAbs_natCast]; have e := slot_val h (j := 4) rfl; have := hE (ys.getD 4 0) (getD_mem_of_lt (by omega)); rw [e] at this; exact this)
  have ok28 : ∀ ys m, ys.length = 28 → True → SlotsOK ((bodyS K r o k A B).take 28) ys m →
      Op.sub.app (Atom.ev ys (.lit 1)) (Atom.ev ys (.var 27)) = (1 - ((if A < 0 then 1 else 0) + (if A < 0 then 1 else 0)) : ℤ) := fun ys m _ _ h => by
    have e27 := slot_val h (j := 27) rfl
    simp only [Atom.ev, Op.app, e27]
  have b28 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 28) (s := .val (1 - ((if A < 0 then 1 else 0) + (if A < 0 then 1 else 0)) : ℤ))
    .sub (a := .lit 1) (b := .var 27) (by simp [Atom.WS]) (by simp [Atom.WS]) b29 ok28
    (fun Z ys m hl q h hZ hE _ => by rw [ok28 ys m hl q h]; exact fit_small (sgn_small A).2.2 (h9.trans hZ))
  have ok27 : ∀ ys m, ys.length = 27 → True → SlotsOK ((bodyS K r o k A B).take 27) ys m →
      Op.add.app (Atom.ev ys (.var 26)) (Atom.ev ys (.var 26)) = ((if A < 0 then 1 else 0) + (if A < 0 then 1 else 0) : ℤ) := fun ys m _ _ h => by
    have e26 := slot_val h (j := 26) rfl
    simp only [Atom.ev, Op.app, e26]
  have b27 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 27) (s := .val ((if A < 0 then 1 else 0) + (if A < 0 then 1 else 0) : ℤ))
    .add (a := .var 26) (b := .var 26) (by simp [Atom.WS]) (by simp [Atom.WS]) b28 ok27
    (fun Z ys m hl q h hZ hE _ => by rw [ok27 ys m hl q h]; exact fit_small (sgn_small A).2.1 (h9.trans hZ))
  have ok26 : ∀ ys m, ys.length = 26 → True → SlotsOK ((bodyS K r o k A B).take 26) ys m →
      Op.lt.app (Atom.ev ys (.var 4)) (Atom.ev ys (.lit 0)) = (if A < 0 then 1 else 0 : ℤ) := fun ys m _ _ h => by
    have e4 := slot_val h (j := 4) rfl
    simp only [Atom.ev, Op.app, e4]
  have b26 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 26) (s := .val (if A < 0 then 1 else 0 : ℤ))
    .lt (a := .var 4) (b := .lit 0) (by simp [Atom.WS]) (by simp [Atom.WS]) b27 ok26
    (fun Z ys m hl q h hZ hE _ => by rw [ok26 ys m hl q h]; exact fit_small (sgn_small A).1 (h9.trans hZ))
  refine IBC.LP.TW14.IsTwin.monoP b26 (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  omega

set_option maxHeartbeats 1000000 in
theorem body16_twin {Tl Tb Tr : LProg} {CL jL CB jB CR : ℕ} (hL : LPermSpec Tl CL jL) (hB : BenSpec Tb CB jB)
    (hR : RoundSpec Tr CR) (K r o k : ℕ) (A B : ℤ) (Bc : ℕ) (hK : K ≤ o) (hBc : o + cGv K r < 2 ^ Bc)
    (hr : r + 2 ≤ Bc) (hk : k + 1 < 2 ^ Bc) (hCL : CL ≤ Bc) (hCB : CB ≤ Bc) (hCR : CR ≤ Bc)
    (h9 : 9 ≤ Bc) :
    IsTwin (body16 Tl Tb Tr) 16 (fun ys m => True ∧ SlotsOK ((bodyS K r o k A B).take 16) ys m)
      (fun _ _ => outB K r o k A B) (fun _ => wC K r CL jL CB jB CR + 44 * r + 86) (fun _ => Bc) := by
  have h5 : 5 ≤ Bc := by omega
  have hcg := cGv_ge K r
  have hsO : sO K r o = o + nW r + K + 5 + gGv K r := rfl
  have hsP : sP K r o = o + nW r + K + 5 + gGv K r + (2 * r + 4) := rfl
  have hN : nW r = 10 * r + 13 := rfl
  have hG : gGv K r = 2 + 89 * (K + r + 4) := rfl
  have b26 := body26_twin hL hB hR K r o k A B Bc hK hBc hr hk hCL hCB hCR h9
  have ok25 : ∀ ys m, ys.length = 25 → True → SlotsOK ((bodyS K r o k A B).take 25) ys m →
      Op.add.app (Atom.ev ys (.var 1)) (Atom.ev ys (.lit 1)) = ((r + 1 : ℕ) : ℤ) := fun ys m _ _ h => by
    have e1 := slot_val h (j := 1) rfl
    simp only [Atom.ev, Op.app, e1]
    push_cast; ring
  have b25 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 25) (s := .val ((r + 1 : ℕ) : ℤ))
    .add (a := .var 1) (b := .lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b26 ok25
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok25 ys m hl q h) (by omega) hZ)
  have ok24 : ∀ ys m, ys.length = 24 → True → SlotsOK ((bodyS K r o k A B).take 24) ys m →
      Op.add.app (Atom.ev ys (.var 22)) (Atom.ev ys (.var 23)) = ((sP K r o + (r + 4) : ℕ) : ℤ) := fun ys m _ _ h => by
    have e22 := slot_val h (j := 22) rfl
    have e23 := slot_val h (j := 23) rfl
    simp only [Atom.ev, Op.app, e22, e23]
    push_cast; ring
  have b24 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 24) (s := .val ((sP K r o + (r + 4) : ℕ) : ℤ))
    .add (a := .var 22) (b := .var 23) (by simp [Atom.WS]) (by simp [Atom.WS]) b25 ok24
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok24 ys m hl q h) (by omega) hZ)
  have ok23 : ∀ ys m, ys.length = 23 → True → SlotsOK ((bodyS K r o k A B).take 23) ys m →
      Op.add.app (Atom.ev ys (.var 1)) (Atom.ev ys (.lit 4)) = ((r + 4 : ℕ) : ℤ) := fun ys m _ _ h => by
    have e1 := slot_val h (j := 1) rfl
    simp only [Atom.ev, Op.app, e1]
    push_cast; ring
  have b23 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 23) (s := .val ((r + 4 : ℕ) : ℤ))
    .add (a := .var 1) (b := .lit 4) (by simp [Atom.WS]) (by simp [Atom.WS]) b24 ok23
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok23 ys m hl q h) (by omega) hZ)
  have ok22 : ∀ ys m, ys.length = 22 → True → SlotsOK ((bodyS K r o k A B).take 22) ys m →
      Op.add.app (Atom.ev ys (.var 19)) (Atom.ev ys (.var 21)) = ((sP K r o : ℕ) : ℤ) := fun ys m _ _ h => by
    have e19 := slot_val h (j := 19) rfl
    have e21 := slot_val h (j := 21) rfl
    simp only [Atom.ev, Op.app, e19, e21]
    simp only [sP, sO]; push_cast; ring
  have b22 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 22) (s := .val ((sP K r o : ℕ) : ℤ))
    .add (a := .var 19) (b := .var 21) (by simp [Atom.WS]) (by simp [Atom.WS]) b23 ok22
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok22 ys m hl q h) (by omega) hZ)
  have ok21 : ∀ ys m, ys.length = 21 → True → SlotsOK ((bodyS K r o k A B).take 21) ys m →
      Op.add.app (Atom.ev ys (.var 20)) (Atom.ev ys (.lit 4)) = ((2 * r + 4 : ℕ) : ℤ) := fun ys m _ _ h => by
    have e20 := slot_val h (j := 20) rfl
    simp only [Atom.ev, Op.app, e20]
    push_cast; ring
  have b21 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 21) (s := .val ((2 * r + 4 : ℕ) : ℤ))
    .add (a := .var 20) (b := .lit 4) (by simp [Atom.WS]) (by simp [Atom.WS]) b22 ok21
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok21 ys m hl q h) (by omega) hZ)
  have ok20 : ∀ ys m, ys.length = 20 → True → SlotsOK ((bodyS K r o k A B).take 20) ys m →
      Op.add.app (Atom.ev ys (.var 1)) (Atom.ev ys (.var 1)) = ((2 * r : ℕ) : ℤ) := fun ys m _ _ h => by
    have e1 := slot_val h (j := 1) rfl
    simp only [Atom.ev, Op.app, e1]
    push_cast; ring
  have b20 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 20) (s := .val ((2 * r : ℕ) : ℤ))
    .add (a := .var 1) (b := .var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b21 ok20
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok20 ys m hl q h) (by omega) hZ)
  have ok19 : ∀ ys m, ys.length = 19 → True → SlotsOK ((bodyS K r o k A B).take 19) ys m →
      Op.add.app (Atom.ev ys (.var 12)) (Atom.ev ys (.var 16)) = ((sO K r o : ℕ) : ℤ) := fun ys m _ _ h => by
    have e12 := slot_val h (j := 12) rfl
    have e16 := slot_val h (j := 16) rfl
    simp only [Atom.ev, Op.app, e12, e16]
    simp only [sO]; push_cast; ring
  have b19 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 19) (s := .val ((sO K r o : ℕ) : ℤ))
    .add (a := .var 12) (b := .var 16) (by simp [Atom.WS]) (by simp [Atom.WS]) b20 ok19
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok19 ys m hl q h) (by omega) hZ)
  have ok18 : ∀ ys m, ys.length = 18 → True → SlotsOK ((bodyS K r o k A B).take 18) ys m →
      Op.add.app (Atom.ev ys (.var 3)) (Atom.ev ys (.lit 1)) = ((k + 1 : ℕ) : ℤ) := fun ys m _ _ h => by
    have e3 := slot_val h (j := 3) rfl
    simp only [Atom.ev, Op.app, e3]
    push_cast; ring
  have b18 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 18) (s := .val ((k + 1 : ℕ) : ℤ))
    .add (a := .var 3) (b := .lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b19 ok18
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok18 ys m hl q h) (by omega) hZ)
  have ok17 : ∀ ys m, ys.length = 17 → True → SlotsOK ((bodyS K r o k A B).take 17) ys m →
      Op.add.app (Atom.ev ys (.var 0)) (Atom.ev ys (.lit 4)) = ((K + 4 : ℕ) : ℤ) := fun ys m _ _ h => by
    have e0 := slot_val h (j := 0) rfl
    simp only [Atom.ev, Op.app, e0]
    push_cast; ring
  have b17 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 17) (s := .val ((K + 4 : ℕ) : ℤ))
    .add (a := .var 0) (b := .lit 4) (by simp [Atom.WS]) (by simp [Atom.WS]) b18 ok17
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok17 ys m hl q h) (by omega) hZ)
  have ok16 : ∀ ys m, ys.length = 16 → True → SlotsOK ((bodyS K r o k A B).take 16) ys m →
      Op.add.app (Atom.ev ys (.var 15)) (Atom.ev ys (.lit 2)) = ((gGv K r : ℕ) : ℤ) := fun ys m _ _ h => by
    have e15 := slot_val h (j := 15) rfl
    simp only [Atom.ev, Op.app, e15]
    unfold gGv; push_cast; ring
  have b16 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 16) (s := .val ((gGv K r : ℕ) : ℤ))
    .add (a := .var 15) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b17 ok16
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok16 ys m hl q h) (by omega) hZ)
  refine IBC.LP.TW14.IsTwin.monoP b16 (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  omega

set_option maxHeartbeats 1000000 in
theorem body_twin {Tl Tb Tr : LProg} {CL jL CB jB CR : ℕ} (hL : LPermSpec Tl CL jL) (hB : BenSpec Tb CB jB)
    (hR : RoundSpec Tr CR) (K r o k : ℕ) (A B : ℤ) (Bc : ℕ) (hK : K ≤ o) (hBc : o + cGv K r < 2 ^ Bc)
    (hr : r + 2 ≤ Bc) (hk : k + 1 < 2 ^ Bc) (hCL : CL ≤ Bc) (hCB : CB ≤ Bc) (hCR : CR ≤ Bc)
    (h9 : 9 ≤ Bc) :
    IsTwin (bodyP Tl Tb Tr) 6 (fun xs _ => xs = [(K : ℤ), (r : ℤ), (o : ℤ), (k : ℤ), A, B])
      (fun _ _ => encC (ECirc.map (gvNum K r o) (gvC (K₁ := K) (r := r) k A B)))
      (fun _ => wBody K r CL jL CB jB CR) (fun _ => Bc) := by
  have h5 : 5 ≤ Bc := by omega
  have hcg := cGv_ge K r
  have hsO : sO K r o = o + nW r + K + 5 + gGv K r := rfl
  have hsP : sP K r o = o + nW r + K + 5 + gGv K r + (2 * r + 4) := rfl
  have hN : nW r = 10 * r + 13 := rfl
  have hG : gGv K r = 2 + 89 * (K + r + 4) := rfl
  have b16 := body16_twin hL hB hR K r o k A B Bc hK hBc hr hk hCL hCB hCR h9
  have ok15 : ∀ ys m, ys.length = 15 → True → SlotsOK ((bodyS K r o k A B).take 15) ys m →
      Op.mul.app (Atom.ev ys (.var 14)) (Atom.ev ys (.lit 89)) = ((89 * (K + r + 4) : ℕ) : ℤ) := fun ys m _ _ h => by
    have e14 := slot_val h (j := 14) rfl
    simp only [Atom.ev, Op.app, e14]
    push_cast; ring
  have b15 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 15) (s := .val ((89 * (K + r + 4) : ℕ) : ℤ))
    .mul (a := .var 14) (b := .lit 89) (by simp [Atom.WS]) (by simp [Atom.WS]) b16 ok15
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok15 ys m hl q h) (by omega) hZ)
  have ok14 : ∀ ys m, ys.length = 14 → True → SlotsOK ((bodyS K r o k A B).take 14) ys m →
      Op.add.app (Atom.ev ys (.var 13)) (Atom.ev ys (.lit 4)) = ((K + r + 4 : ℕ) : ℤ) := fun ys m _ _ h => by
    have e13 := slot_val h (j := 13) rfl
    simp only [Atom.ev, Op.app, e13]
    push_cast; ring
  have b14 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 14) (s := .val ((K + r + 4 : ℕ) : ℤ))
    .add (a := .var 13) (b := .lit 4) (by simp [Atom.WS]) (by simp [Atom.WS]) b15 ok14
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok14 ys m hl q h) (by omega) hZ)
  have ok13 : ∀ ys m, ys.length = 13 → True → SlotsOK ((bodyS K r o k A B).take 13) ys m →
      Op.add.app (Atom.ev ys (.var 0)) (Atom.ev ys (.var 1)) = ((K + r : ℕ) : ℤ) := fun ys m _ _ h => by
    have e0 := slot_val h (j := 0) rfl
    have e1 := slot_val h (j := 1) rfl
    simp only [Atom.ev, Op.app, e0, e1]
    push_cast; ring
  have b13 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 13) (s := .val ((K + r : ℕ) : ℤ))
    .add (a := .var 0) (b := .var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b14 ok13
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok13 ys m hl q h) (by omega) hZ)
  have ok12 : ∀ ys m, ys.length = 12 → True → SlotsOK ((bodyS K r o k A B).take 12) ys m →
      Op.add.app (Atom.ev ys (.var 11)) (Atom.ev ys (.lit 3)) = ((o + nW r + K + 5 : ℕ) : ℤ) := fun ys m _ _ h => by
    have e11 := slot_val h (j := 11) rfl
    simp only [Atom.ev, Op.app, e11]
    push_cast; ring
  have b12 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 12) (s := .val ((o + nW r + K + 5 : ℕ) : ℤ))
    .add (a := .var 11) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) b13 ok12
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok12 ys m hl q h) (by omega) hZ)
  have ok11 : ∀ ys m, ys.length = 11 → True → SlotsOK ((bodyS K r o k A B).take 11) ys m →
      Op.add.app (Atom.ev ys (.var 9)) (Atom.ev ys (.var 10)) = ((o + nW r + 1 + (K + 1) : ℕ) : ℤ) := fun ys m _ _ h => by
    have e9 := slot_val h (j := 9) rfl
    have e10 := slot_val h (j := 10) rfl
    simp only [Atom.ev, Op.app, e9, e10]
    push_cast; ring
  have b11 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 11) (s := .val ((o + nW r + 1 + (K + 1) : ℕ) : ℤ))
    .add (a := .var 9) (b := .var 10) (by simp [Atom.WS]) (by simp [Atom.WS]) b12 ok11
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok11 ys m hl q h) (by omega) hZ)
  have ok10 : ∀ ys m, ys.length = 10 → True → SlotsOK ((bodyS K r o k A B).take 10) ys m →
      Op.add.app (Atom.ev ys (.var 0)) (Atom.ev ys (.lit 1)) = ((K + 1 : ℕ) : ℤ) := fun ys m _ _ h => by
    have e0 := slot_val h (j := 0) rfl
    simp only [Atom.ev, Op.app, e0]
    push_cast; ring
  have b10 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 10) (s := .val ((K + 1 : ℕ) : ℤ))
    .add (a := .var 0) (b := .lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b11 ok10
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok10 ys m hl q h) (by omega) hZ)
  have ok9 : ∀ ys m, ys.length = 9 → True → SlotsOK ((bodyS K r o k A B).take 9) ys m →
      Op.add.app (Atom.ev ys (.var 8)) (Atom.ev ys (.lit 1)) = ((o + nW r + 1 : ℕ) : ℤ) := fun ys m _ _ h => by
    have e8 := slot_val h (j := 8) rfl
    simp only [Atom.ev, Op.app, e8]
    push_cast; ring
  have b9 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 9) (s := .val ((o + nW r + 1 : ℕ) : ℤ))
    .add (a := .var 8) (b := .lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b10 ok9
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok9 ys m hl q h) (by omega) hZ)
  have ok8 : ∀ ys m, ys.length = 8 → True → SlotsOK ((bodyS K r o k A B).take 8) ys m →
      Op.add.app (Atom.ev ys (.var 2)) (Atom.ev ys (.var 7)) = ((o + nW r : ℕ) : ℤ) := fun ys m _ _ h => by
    have e2 := slot_val h (j := 2) rfl
    have e7 := slot_val h (j := 7) rfl
    simp only [Atom.ev, Op.app, e2, e7]
    push_cast; ring
  have b8 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 8) (s := .val ((o + nW r : ℕ) : ℤ))
    .add (a := .var 2) (b := .var 7) (by simp [Atom.WS]) (by simp [Atom.WS]) b9 ok8
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok8 ys m hl q h) (by omega) hZ)
  have ok7 : ∀ ys m, ys.length = 7 → True → SlotsOK ((bodyS K r o k A B).take 7) ys m →
      Op.add.app (Atom.ev ys (.var 6)) (Atom.ev ys (.lit 13)) = ((nW r : ℕ) : ℤ) := fun ys m _ _ h => by
    have e6 := slot_val h (j := 6) rfl
    simp only [Atom.ev, Op.app, e6]
    unfold nW; push_cast; ring
  have b7 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 7) (s := .val ((nW r : ℕ) : ℤ))
    .add (a := .var 6) (b := .lit 13) (by simp [Atom.WS]) (by simp [Atom.WS]) b8 ok7
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok7 ys m hl q h) (by omega) hZ)
  have ok6 : ∀ ys m, ys.length = 6 → True → SlotsOK ((bodyS K r o k A B).take 6) ys m →
      Op.mul.app (Atom.ev ys (.var 1)) (Atom.ev ys (.lit 10)) = ((10 * r : ℕ) : ℤ) := fun ys m _ _ h => by
    have e1 := slot_val h (j := 1) rfl
    simp only [Atom.ev, Op.app, e1]
    push_cast; ring
  have b6 := twin_bind_slotE (Q := True) (S := (bodyS K r o k A B).take 6) (s := .val ((10 * r : ℕ) : ℤ))
    .mul (a := .var 1) (b := .lit 10) (by simp [Atom.WS]) (by simp [Atom.WS]) b7 ok6
    (fun Z ys m hl q h hZ hE _ => fit_nat (ok6 ys m hl q h) (by omega) hZ)
  refine IBC.LP.TW14.IsTwin.monoP b6
    (fun xs m _ hx => ⟨trivial, slotsOK_vals [(K : ℤ), (r : ℤ), (o : ℤ), (k : ℤ), A, B] xs m hx⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  unfold wBody
  omega

end TW14

end GenA2

end RS

end Refined

end LinearQuerySynthesis
