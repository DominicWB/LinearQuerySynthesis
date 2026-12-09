import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceB
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceC
import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.TW14.Body

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`leafP` over `[n, p, k, A, B]` copies TwinNum's `prmV n p` to the heap, reads `K₁`, `rCh` and the cards of
the terminal's wires and pool (entries `2`, `6`, `12`, `13`), computes the start `oG n p` of the Givens pool
(`|WRE 0| + |TPoolX| - |GvP|`, `|GvP| = 179 K₁ + 191 r + 742`), and runs the body (`Body`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW14

open IBC IBC.LP IBC.LP.TW14 Elem Elem.GenQ NumL Explicit PrepG PrepGW CoefG NatW TwinRC TwinLX

/-- **The leaf** over `[n, p, k, A, B]`. -/
def leafP (TP Tl Tb Tr : LProg) : LProg :=
  matP 5 (shiftP (TP.call 2 5 [.var 0, .var 1]) 5 1) <|
  .bind .add (.var 7) (.lit 2) <| .hget (.var 8) <|
  .bind .add (.var 7) (.lit 6) <| .hget (.var 10) <|
  .bind .add (.var 7) (.lit 12) <| .hget (.var 12) <|
  .bind .add (.var 7) (.lit 13) <| .hget (.var 14) <|
  .bind .mul (.var 9) (.lit 179) <|
  .bind .mul (.var 11) (.lit 191) <|
  .bind .add (.var 16) (.var 17) <|
  .bind .add (.var 18) (.lit 742) <|
  .bind .add (.var 13) (.var 15) <|
  .bind .sub (.var 20) (.var 19) <|
  (bodyP Tl Tb Tr).call 6 22 [.var 9, .var 11, .var 21, .var 2, .var 3, .var 4]

/-- The slots of the leaf (22 bound values). -/
noncomputable def leafS (n p k : ℕ) (A B : ℤ) : List Slot :=
  [.val (n : ℤ), .val (p : ℤ), .val (k : ℤ), .val A, .val B,
    .any, .any, .tab (prmV n p) 0,
    .tab (prmV n p) 2, .val (Prm.K₁ n p : ℤ),
    .tab (prmV n p) 6, .val (rCh n p : ℤ),
    .tab (prmV n p) 12, .val (Enum.card (WRE n p 0) : ℤ),
    .tab (prmV n p) 13, .val (Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) : ℤ),
    .val ((179 * Prm.K₁ n p : ℕ) : ℤ),
    .val ((191 * rCh n p : ℕ) : ℤ),
    .val ((179 * Prm.K₁ n p + 191 * rCh n p : ℕ) : ℤ),
    .val ((cGv (Prm.K₁ n p) (rCh n p) : ℕ) : ℤ),
    .val ((Enum.card (WRE n p 0) + Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) : ℕ) : ℤ),
    .val ((oG n p : ℕ) : ℤ)]

theorem prmV_length (n p : ℕ) : (prmV n p).length = 28 := rfl

/-- The statement of TwinNum's `prmV_twin` (`NPTwin prmV`) at a program `T`. -/
def PrmSpec (T : LProg) (C j : ℕ) : Prop :=
  ∀ n p : ℕ, IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

theorem cGv_le_card (n p : ℕ) : cGv (Prm.K₁ n p) (rCh n p) ≤ Enum.card (WRE n p 0) + Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) := by
  have := oG_add n p; omega

set_option maxHeartbeats 1000000 in
theorem leaf_twin {TP Tl Tb Tr : LProg} {CP jP CL jL CB jB CR : ℕ} (hP : PrmSpec TP CP jP)
    (hL : LPermSpec Tl CL jL) (hB : BenSpec Tb CB jB) (hR : RoundSpec Tr CR) (n p k : ℕ) (A B : ℤ)
    (Bc : ℕ) (hc : Enum.card (WRE n p 0) + Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) < 2 ^ Bc) (hr : rCh n p + 2 ≤ Bc) (hk : k + 1 < 2 ^ Bc)
    (hCP : CP * (n + p + 1) ≤ Bc) (hCL : CL ≤ Bc) (hCB : CB ≤ Bc) (hCR : CR ≤ Bc) (h9 : 9 ≤ Bc) :
    IsTwin (leafP TP Tl Tb Tr) 5 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (k : ℤ), A, B])
      (fun _ _ => encC (ECirc.map (νG n p) (gvC (K₁ := Prm.K₁ n p) (r := rCh n p) k A B)))
      (fun _ => CP * (n + p + 1) ^ jP + 230 + wBody (Prm.K₁ n p) (rCh n p) CL jL CB jB CR)
      (fun _ => Bc) := by
  have h5 : 5 ≤ Bc := by omega
  have hadd := oG_add n p
  have hcg := cGv_le_card n p
  have hpow : ∀ Z, Bc ≤ Z → 2 ^ Bc ≤ 2 ^ Z := fun Z hZ => Nat.pow_le_pow_right (by norm_num) hZ
  -- the body (22 bound values)
  have b22 := twin_call_slot (Q := True) (S := leafS n p k A B) (d := 22)
    (args := [.var 9, .var 11, .var 21, .var 2, .var 3, .var 4])
    (body_twin hL hB hR (Prm.K₁ n p) (rCh n p) (oG n p) k A B Bc (K₁_le_oG n p) (by omega) hr hk hCL hCB
      hCR h9) rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e9 := slot_val h (j := 9) rfl
      have e11 := slot_val h (j := 11) rfl
      have e21 := slot_val h (j := 21) rfl
      have e2 := slot_val h (j := 2) rfl
      have e3 := slot_val h (j := 3) rfl
      have e4 := slot_val h (j := 4) rfl
      simp only [argVals_cons, argVals_nil, Atom.ev, e9, e11, e21, e2, e3, e4])
    le_rfl (by simp [Atom.lmax]) h5
  -- `o = |WRE 0| + |TPoolX| - |GvP|`
  have b21 := twin_bind_slotE (Q := True) (S := (leafS n p k A B).take 21) (s := .val ((oG n p : ℕ) : ℤ))
    .sub (a := .var 20) (b := .var 19) (by simp [Atom.WS]) (by simp [Atom.WS]) b22
    (fun ys m _ _ h => by
      have e20 := slot_val h (j := 20) rfl
      have e19 := slot_val h (j := 19) rfl
      show Op.sub.app (ys.getD 20 0) (ys.getD 19 0) = _
      rw [e20, e19]
      simp only [Op.app]
      push_cast
      omega)
    (fun Z ys m _ _ h hZ _ _ => by
      have e20 := slot_val h (j := 20) rfl
      have e19 := slot_val h (j := 19) rfl
      show (Op.sub.app (ys.getD 20 0) (ys.getD 19 0)).natAbs < _
      rw [e20, e19]
      simp only [Op.app]
      rw [show ((Enum.card (WRE n p 0) + Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) : ℕ) : ℤ) - ((cGv (Prm.K₁ n p) (rCh n p) : ℕ) : ℤ) = ((oG n p : ℕ) : ℤ) by
        push_cast; omega]
      exact natAbs_lt_of (by omega) hZ)
  have b20 := twin_bind_slotE (Q := True) (S := (leafS n p k A B).take 20)
    (s := .val ((Enum.card (WRE n p 0) + Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) : ℕ) : ℤ))
    .add (a := .var 13) (b := .var 15) (by simp [Atom.WS]) (by simp [Atom.WS]) b21
    (fun ys m _ _ h => by
      have e13 := slot_val h (j := 13) rfl
      have e15 := slot_val h (j := 15) rfl
      show Op.add.app (ys.getD 13 0) (ys.getD 15 0) = _
      rw [e13, e15]; simp only [Op.app]; push_cast; ring)
    (fun Z ys m _ _ h hZ _ _ => by
      have e13 := slot_val h (j := 13) rfl
      have e15 := slot_val h (j := 15) rfl
      show (Op.add.app (ys.getD 13 0) (ys.getD 15 0)).natAbs < _
      rw [e13, e15]; simp only [Op.app]
      rw [show ((Enum.card (WRE n p 0) : ℕ) : ℤ) + ((Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) : ℕ) : ℤ) = ((Enum.card (WRE n p 0) + Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) : ℕ) : ℤ) by push_cast; ring]
      exact natAbs_lt_of hc hZ)
  have b19 := twin_bind_slotE (Q := True) (S := (leafS n p k A B).take 19)
    (s := .val ((cGv (Prm.K₁ n p) (rCh n p) : ℕ) : ℤ))
    .add (a := .var 18) (b := .lit 742) (by simp [Atom.WS]) (by simp [Atom.WS]) b20
    (fun ys m _ _ h => by
      have e18 := slot_val h (j := 18) rfl
      show Op.add.app (ys.getD 18 0) 742 = _
      rw [e18]; simp only [Op.app, cGv]; push_cast; ring)
    (fun Z ys m _ _ h hZ _ _ => by
      have e18 := slot_val h (j := 18) rfl
      show (Op.add.app (ys.getD 18 0) 742).natAbs < _
      rw [e18]; simp only [Op.app]
      rw [show ((179 * Prm.K₁ n p + 191 * rCh n p : ℕ) : ℤ) + 742 = ((cGv (Prm.K₁ n p) (rCh n p) : ℕ) : ℤ) by
        simp only [cGv]; push_cast; ring]
      exact natAbs_lt_of (by omega) hZ)
  have b18 := twin_bind_slotE (Q := True) (S := (leafS n p k A B).take 18)
    (s := .val ((179 * Prm.K₁ n p + 191 * rCh n p : ℕ) : ℤ))
    .add (a := .var 16) (b := .var 17) (by simp [Atom.WS]) (by simp [Atom.WS]) b19
    (fun ys m _ _ h => by
      have e16 := slot_val h (j := 16) rfl
      have e17 := slot_val h (j := 17) rfl
      show Op.add.app (ys.getD 16 0) (ys.getD 17 0) = _
      rw [e16, e17]; simp only [Op.app]; push_cast; ring)
    (fun Z ys m _ _ h hZ _ _ => by
      have e16 := slot_val h (j := 16) rfl
      have e17 := slot_val h (j := 17) rfl
      show (Op.add.app (ys.getD 16 0) (ys.getD 17 0)).natAbs < _
      rw [e16, e17]; simp only [Op.app]
      rw [show ((179 * Prm.K₁ n p : ℕ) : ℤ) + ((191 * rCh n p : ℕ) : ℤ) =
        ((179 * Prm.K₁ n p + 191 * rCh n p : ℕ) : ℤ) by push_cast; ring]
      exact natAbs_lt_of (by unfold cGv at hcg; omega) hZ)
  have b17 := twin_bind_slotE (Q := True) (S := (leafS n p k A B).take 17)
    (s := .val ((191 * rCh n p : ℕ) : ℤ))
    .mul (a := .var 11) (b := .lit 191) (by simp [Atom.WS]) (by simp [Atom.WS]) b18
    (fun ys m _ _ h => by
      have e11 := slot_val h (j := 11) rfl
      show Op.mul.app (ys.getD 11 0) 191 = _
      rw [e11]; simp only [Op.app]; push_cast; ring)
    (fun Z ys m _ _ h hZ _ _ => by
      have e11 := slot_val h (j := 11) rfl
      show (Op.mul.app (ys.getD 11 0) 191).natAbs < _
      rw [e11]; simp only [Op.app]
      rw [show ((rCh n p : ℕ) : ℤ) * 191 = ((191 * rCh n p : ℕ) : ℤ) by push_cast; ring]
      exact natAbs_lt_of (by unfold cGv at hcg; omega) hZ)
  have b16 := twin_bind_slotE (Q := True) (S := (leafS n p k A B).take 16)
    (s := .val ((179 * Prm.K₁ n p : ℕ) : ℤ))
    .mul (a := .var 9) (b := .lit 179) (by simp [Atom.WS]) (by simp [Atom.WS]) b17
    (fun ys m _ _ h => by
      have e9 := slot_val h (j := 9) rfl
      show Op.mul.app (ys.getD 9 0) 179 = _
      rw [e9]; simp only [Op.app]; push_cast; ring)
    (fun Z ys m _ _ h hZ _ _ => by
      have e9 := slot_val h (j := 9) rfl
      show (Op.mul.app (ys.getD 9 0) 179).natAbs < _
      rw [e9]; simp only [Op.app]
      rw [show ((Prm.K₁ n p : ℕ) : ℤ) * 179 = ((179 * Prm.K₁ n p : ℕ) : ℤ) by push_cast; ring]
      exact natAbs_lt_of (by unfold cGv at hcg; omega) hZ)
  -- the four reads from `prmV`
  have b15 := twin_hget_slot (S := (leafS n p k A B).take 15) (s := .val (Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) : ℤ)) (a := .var 14)
    (by simp [Atom.WS]) b16
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 14) rfl (by rw [prmV_length]; norm_num)
      exact ⟨e1, e2⟩)
  have b14 := twin_bind_slot (S := (leafS n p k A B).take 14) (s := .tab (prmV n p) 13) .add
    (a := .var 7) (b := .lit 13) (by simp [Atom.WS]) (by simp [Atom.WS]) b15
    (fun ys m _ _ h => (bind_tab h (j := 7) rfl 13).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le
      ((bind_tab h (j := 7) rfl 13).2 (by rw [prmV_length]; norm_num)) hM.2.2.2.le)
  have b13 := twin_hget_slot (S := (leafS n p k A B).take 13) (s := .val (Enum.card (WRE n p 0) : ℤ)) (a := .var 12)
    (by simp [Atom.WS]) b14
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 12) rfl (by rw [prmV_length]; norm_num)
      exact ⟨e1, e2⟩)
  have b12 := twin_bind_slot (S := (leafS n p k A B).take 12) (s := .tab (prmV n p) 12) .add
    (a := .var 7) (b := .lit 12) (by simp [Atom.WS]) (by simp [Atom.WS]) b13
    (fun ys m _ _ h => (bind_tab h (j := 7) rfl 12).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le
      ((bind_tab h (j := 7) rfl 12).2 (by rw [prmV_length]; norm_num)) hM.2.2.2.le)
  have b11 := twin_hget_slot (S := (leafS n p k A B).take 11) (s := .val (rCh n p : ℤ)) (a := .var 10)
    (by simp [Atom.WS]) b12
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 10) rfl (by rw [prmV_length]; norm_num)
      exact ⟨e1, e2⟩)
  have b10 := twin_bind_slot (S := (leafS n p k A B).take 10) (s := .tab (prmV n p) 6) .add
    (a := .var 7) (b := .lit 6) (by simp [Atom.WS]) (by simp [Atom.WS]) b11
    (fun ys m _ _ h => (bind_tab h (j := 7) rfl 6).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le
      ((bind_tab h (j := 7) rfl 6).2 (by rw [prmV_length]; norm_num)) hM.2.2.2.le)
  have b9 := twin_hget_slot (S := (leafS n p k A B).take 9) (s := .val (Prm.K₁ n p : ℤ)) (a := .var 8)
    (by simp [Atom.WS]) b10
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 8) rfl (by rw [prmV_length]; norm_num)
      exact ⟨e1, e2⟩)
  have b8 := twin_bind_slot (S := (leafS n p k A B).take 8) (s := .tab (prmV n p) 2) .add
    (a := .var 7) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b9
    (fun ys m _ _ h => (bind_tab h (j := 7) rfl 2).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le
      ((bind_tab h (j := 7) rfl 2).2 (by rw [prmV_length]; norm_num)) hM.2.2.2.le)
  -- `prmV` to the heap
  have b5 := twin_mat_slot (Q := True) (S := (leafS n p k A B).take 5)
    (twin_call_slot (Q := True) (S := (leafS n p k A B).take 5) (d := 5) (args := [.var 0, .var 1])
      (hP n p) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e0 := slot_val h (j := 0) rfl
        have e1 := slot_val h (j := 1) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e0, e1]) hCP (by simp [Atom.lmax]) h5) b8
  refine IBC.LP.TW14.IsTwin.monoP b5
    (fun xs m _ hx => ⟨trivial, slotsOK_vals [(n : ℤ), (p : ℤ), (k : ℤ), A, B] xs m hx⟩)
    (fun _ _ _ _ => by rw [νG_eq]) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  rw [prmV_length]
  omega

/-! ### The bounds -/

theorem mul_pow_lt' (C j N : ℕ) : C * N ^ j < 2 ^ (C + N * j) := by
  calc C * N ^ j ≤ C * 2 ^ (N * j) := by
        rw [pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ < 2 ^ C * 2 ^ (N * j) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 2 ^ (C + N * j) := (pow_add _ _ _).symm

/-- **The cards of the terminal's wires and pool**, from the twin of `prmV` (entries `12`, `13`): below
`2^((2 CP + jP + 2)(n + p + 1))`. -/
theorem card_lt {TP : LProg} {CP jP : ℕ} (hP : PrmSpec TP CP jP) (n p : ℕ) :
    Enum.card (WRE n p 0) + Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) < 2 ^ ((2 * CP + jP + 2) * (n + p + 1)) := by
  have hM1 : 1 ≤ n + p + 1 := by omega
  have hB : CP * (n + p + 1) ≤ (2 * CP + jP + 1) * (n + p + 1) := Nat.mul_le_mul_right _ (by omega)
  have hW : CP * (n + p + 1) ^ jP < 2 ^ ((2 * CP + jP + 1) * (n + p + 1)) := by
    refine lt_of_lt_of_le (mul_pow_lt' CP jP (n + p + 1)) (Nat.pow_le_pow_right (by norm_num) ?_)
    have h1 : CP ≤ CP * (n + p + 1) := Nat.le_mul_of_pos_right _ hM1
    have h2 : (2 * CP + jP + 1) * (n + p + 1) = CP * (n + p + 1) + CP * (n + p + 1) + jP * (n + p + 1) +
        (n + p + 1) := by ring
    have h3 : (n + p + 1) * jP = jP * (n + p + 1) := Nat.mul_comm _ _
    rw [h2, h3]
    omega
  have hM0 : n + p + 1 ≤ (2 * CP + jP + 1) * (n + p + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hE : EnvB ((2 * CP + jP + 1) * (n + p + 1)) [(n : ℤ), (p : ℤ)] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp only [Int.natAbs_natCast] <;>
      exact lt_of_lt_of_le (by omega) (le_trans hM0 Nat.lt_two_pow_self.le)
  have hv := (twin_vals (hP n p) rfl).2 _ hB hE hW
  have h12 := hv ((prmV n p).getD 12 0) (getD_mem_of_lt (by rw [prmV_length]; norm_num))
  have h13 := hv ((prmV n p).getD 13 0) (getD_mem_of_lt (by rw [prmV_length]; norm_num))
  have e12 : (prmV n p).getD 12 0 = (Enum.card (WRE n p 0) : ℤ) := rfl
  have e13 : (prmV n p).getD 13 0 = (Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) : ℤ) := rfl
  rw [e12, Int.natAbs_natCast] at h12
  rw [e13, Int.natAbs_natCast] at h13
  have e : (2 * CP + jP + 2) * (n + p + 1) = (2 * CP + jP + 1) * (n + p + 1) + (n + p + 1) := by ring
  rw [e, pow_add]
  have : 2 ≤ 2 ^ (n + p + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + p + 1) := Nat.pow_le_pow_right (by norm_num) hM1
  nlinarith

/-- The constant of the leaf. -/
def cLeaf (CP jP CL jL CB jB CR : ℕ) : ℕ :=
  3 * CP + jP + 2 * (CL * 31000 ^ jL) + CL + 2 * (CB * 31000 ^ jB) + CB + 128 * CR + 2000000

/-- The exponent of the leaf. -/
def jLeaf (jP jL jB : ℕ) : ℕ := jP + jL + jB + 1

set_option maxRecDepth 8000 in
theorem work_le (CP jP CL jL CB jB CR n p : ℕ) :
    CP * (n + p + 1) ^ jP + 230 + wBody (Prm.K₁ n p) (rCh n p) CL jL CB jB CR ≤
      cLeaf CP jP CL jL CB jB CR * (n + p + 1) ^ jLeaf jP jL jB := by
  set M := n + p + 1 with hM
  set P := M ^ jLeaf jP jL jB with hP
  set K := Prm.K₁ n p with hK
  set r := rCh n p with hr
  have hM1 : 1 ≤ M := by omega
  have hKM : K ≤ 195 * M := GateX.K₁_le n p
  have hrM : r ≤ 127 * M := by have := rCh_le n p; omega
  have hG : gGv K r = 2 + 89 * (K + r + 4) := rfl
  have hN : nW r = 10 * r + 13 := rfl
  have hpw : ∀ e, e ≤ jLeaf jP jL jB → M ^ e ≤ P := fun e he => Nat.pow_le_pow_right hM1 he
  have hMP : M ≤ P := by simpa using hpw 1 (by unfold jLeaf; omega)
  have f1 : CP * M ^ jP ≤ CP * P := Nat.mul_le_mul_left _ (hpw jP (by unfold jLeaf; omega))
  have hX1 : 3 * K + gGv K r + 290 ≤ 31000 * M := by omega
  have hX2 : 2 * K + 4 * r + gGv K r + 117 ≤ 31000 * M := by omega
  have f2 : CL * (3 * K + gGv K r + 290) ^ jL ≤ CL * 31000 ^ jL * P := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hX1 _) ?_)
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (hpw jL (by unfold jLeaf; omega))
  have f3 : CB * (2 * K + 4 * r + gGv K r + 117) ^ jB ≤ CB * 31000 ^ jB * P := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hX2 _) ?_)
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (hpw jB (by unfold jLeaf; omega))
  have f4 : CR * (r + 1) ≤ 128 * (CR * P) := by
    rw [show 128 * (CR * P) = CR * (128 * P) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hexp : cLeaf CP jP CL jL CB jB CR * P = 3 * (CP * P) + jP * P + 2 * (CL * 31000 ^ jL * P) +
      CL * P + 2 * (CB * 31000 ^ jB * P) + CB * P + 128 * (CR * P) + 2000000 * P := by
    unfold cLeaf; ring
  rw [hexp]
  unfold wBody wC wTC wBen wRd
  omega

/-! ### The leaf -/

set_option maxRecDepth 8000 in
/-- **The Givens leaf, stronger form**: any integer coefficients `A`, `B` (not only `gvAE`, `gvBE`), with
the constants explicit in the owners' constants. -/
theorem gvLeaf_strong : ∃ (T : LProg) (C j : ℕ), ∀ (n p k : ℕ) (A B : ℤ),
    IsTwin T 5 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (k : ℤ), A, B] ∧ k + 1 < Prm.d₀ n)
      (fun _ _ => encC (ECirc.map (νT n p ∘ ιGv (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
          (tpGvX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        (RS.gvC k A B)))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨TP, CP, jP, hP⟩ := prmV_twin
  obtain ⟨Tl, CL, jL, hL⟩ := TwinLX.lpermCan_twin
  obtain ⟨Tb, CB, jB, hB⟩ := TwinLX.lwordBen_twin.{0}
  obtain ⟨Tr, CR, hR⟩ := TwinRC.roundW_twin
  refine ⟨leafP TP Tl Tb Tr, cLeaf CP jP CL jL CB jB CR, jLeaf jP jL jB, fun n p k A B => ?_⟩
  set M := n + p + 1 with hM
  set Bc := cLeaf CP jP CL jL CB jB CR * M with hBc
  have hM1 : 1 ≤ M := by omega
  have hC : ∀ c, c ≤ cLeaf CP jP CL jL CB jB CR → c ≤ Bc := fun c hc =>
    le_trans hc (Nat.le_mul_of_pos_right _ hM1)
  have hCM : ∀ c, c ≤ cLeaf CP jP CL jL CB jB CR → c * M ≤ Bc := fun c hc => Nat.mul_le_mul_right _ hc
  have h9 : 9 ≤ Bc := hC 9 (by unfold cLeaf; omega)
  have hc : Enum.card (WRE n p 0) + Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) < 2 ^ Bc :=
    lt_of_lt_of_le (card_lt hP n p) (Nat.pow_le_pow_right (by norm_num) (hCM _ (by unfold cLeaf; omega)))
  have hr : rCh n p + 2 ≤ Bc := by
    have := rCh_le n p
    have := hCM 129 (by unfold cLeaf; omega)
    omega
  have hCP' := hCM CP (by unfold cLeaf; omega)
  have hCL' := hC CL (by unfold cLeaf; omega)
  have hCB' := hC CB (by unfold cLeaf; omega)
  have hCR' := hC CR (by unfold cLeaf; omega)
  have h29 : 2 ^ 9 ≤ 2 ^ Bc := Nat.pow_le_pow_right (by norm_num) h9
  have hws := (leaf_twin hP hL hB hR n p 0 A B Bc hc hr (by omega) hCP' hCL' hCB' hCR' h9).ws
  refine IBC.LP.TW14.IsTwin.monoP (IBC.LP.TW14.IsTwin.guard (Q := k + 1 < Prm.d₀ n)
      (pre := fun xs _ => xs = [(n : ℤ), (p : ℤ), (k : ℤ), A, B]) hws (fun hk => ?_))
    (fun xs m _ h => ⟨h.2, h.1⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => work_le CP jP CL jL CB jB CR n p)
    (fun _ _ _ _ => le_rfl)
  have hk' : k + 1 < 2 ^ Bc := by
    have := Elem.d₀_le n
    omega
  exact leaf_twin hP hL hB hR n p k A B Bc hc hr hk' hCP' hCL' hCB' hCR' h9

/--  **`GvLeaf` of `TrmIface`.** -/
theorem gvLeaf_pf : GvLeaf := by
  obtain ⟨T, C, j, h⟩ := gvLeaf_strong
  exact ⟨T, C, j, fun n p k => h n p k _ _⟩

end TW14

end GenA2

end RS

end Refined

end LinearQuerySynthesis

