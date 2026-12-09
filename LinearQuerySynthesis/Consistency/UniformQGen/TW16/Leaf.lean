import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Swp
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Port
import LinearQuerySynthesis.Consistency.UniformQGen.TW16.Tab

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `tswP TP TT Ts` over `[n, p]`: `prmV` and the table `swT` to the heap, `K₁` and `d₀` read from
  `prmV`, then TwinLX's canonical binary exchange `swp0_twin` on `[d₀, K₁, 0, a]`.
  **`tsw_core`** (from any twins of `prmV`, `swT`, `swp0`), **`tswLeaf_pf: TswLeaf`**.
* `trP TP TT Tp` over `[n, p, bZ neg]`: `prmV` and `ptT` to the heap, `K₁`, `d₀`, `|TWrX|` read,
  `nW = |TWrX| - K₁`, then TwinLX's canonical port test `port0_twin` on `[d₀, nW, K₁, bZ neg, 0, a]`.
  **`tr_core`**, **`trLeaf_pf: TrLeaf`**.

The values are `tsw_val`, `tr_val` (`Vals`): the numbered leaf is the canonical circuit
numbered by `νS`, `νP`, whose tables are `swT`, `ptT` (`Tab`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP IBC.LP.TW4 IBC.LP.TW16 Elem Elem.GenQ NumL NatW TwinLX TW11 PrepGW

/-! ### The programs -/

/-- **The program of `TswLeaf`** over `[n, p]`. -/
def tswP (TP TT Ts : LProg) : LProg :=
  matP 2 (shiftP TP 2 1) <|
  matP 5 (shiftP (TT.call 2 5 [.var 0, .var 1]) 5 1) <|
  .bind .add (.var 4) (.lit 2) <| .hget (.var 8) <|
  .bind .add (.var 4) (.lit 8) <| .hget (.var 10) <|
  Ts.call 4 12 [.var 11, .var 9, .lit 0, .var 7]

/-- **The program of `TrLeaf`** over `[n, p, bZ neg]`. -/
def trP (TP TT Tp : LProg) : LProg :=
  matP 3 (shiftP (TP.call 2 3 [.var 0, .var 1]) 3 1) <|
  matP 6 (shiftP (TT.call 2 6 [.var 0, .var 1]) 6 1) <|
  .bind .add (.var 5) (.lit 2) <| .hget (.var 9) <|
  .bind .add (.var 5) (.lit 8) <| .hget (.var 11) <|
  .bind .add (.var 5) (.lit 12) <| .hget (.var 13) <|
  .bind .sub (.var 14) (.var 10) <|
  Tp.call 6 16 [.var 12, .var 15, .var 10, .var 2, .lit 0, .var 8]

noncomputable section

variable (n p : ℕ)

/-- The 12 values of `tswP`. -/
def tswS : List Slot :=
  [.val n, .val p, .any, .any, .tab (prmV n p) 0, .any, .any, .tab (swT n p) 0,
    .tab (prmV n p) 2, .val (Prm.K₁ n p), .tab (prmV n p) 8, .val (Prm.d₀ n)]

/-- The 16 values of `trP`. -/
def trS (neg : Bool) : List Slot :=
  [.val n, .val p, .val (bZ neg), .any, .any, .tab (prmV n p) 0, .any, .any, .tab (ptT n p) 0,
    .tab (prmV n p) 2, .val (Prm.K₁ n p), .tab (prmV n p) 8, .val (Prm.d₀ n),
    .tab (prmV n p) 12, .val (cTW n p), .val (nW n p)]

theorem argVals_cons'' (ys : List ℤ) (b : Atom) (bs : List Atom) :
    argVals ys (b :: bs) = b.ev ys :: argVals ys bs := rfl

theorem argVals_nil'' (ys : List ℤ) : argVals ys [] = [] := rfl

theorem prmV_length : (prmV n p).length = 28 := rfl

/-! ### `TswLeaf` -/

section Tsw

variable {TP TT Ts : LProg} {CP jP CT jT Cs js Bc : ℕ}

/-- **`TswLeaf` from its component twins**, at a width `Bc`. -/
theorem tsw_core
    (hP : IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1)))
    (hT : IsTwin TT 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => swT n p)
      (fun _ => CT * (n + p + 1) ^ jT) (fun _ => CT * (n + p + 1)))
    (hs : ∀ (D K : ℕ) (ν : SwpW K → ℕ) (z aν : ℕ),
      IsTwin Ts 4 (fun ys m => ys = [(D : ℤ), (K : ℤ), (z : ℤ), (aν : ℤ)] ∧
          HeapAt m aν (encL ((Enum.labels (SwpW K)).map ν)))
        (fun _ _ => encCz z (ECirc.map ν (swp0 D K))) (fun _ => Cs * (K + z + 1) ^ js) (fun _ => Cs))
    (hB : CP * (n + p + 1) ≤ Bc ∧ CT * (n + p + 1) ≤ Bc ∧ Cs + 5 ≤ Bc) :
    IsTwin (tswP TP TT Ts) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encC (ECirc.map (νT n p)
        (RS.tswCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (tpBsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))))
      (fun _ => CP * (n + p + 1) ^ jP + CT * (n + p + 1) ^ jT + 7 * (swT n p).length +
        Cs * (Prm.K₁ n p + 0 + 1) ^ js + 250)
      (fun _ => Bc) := by
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have h5 : 5 ≤ Bc := by omega
  have hlen : ∀ c, c < 28 → c < (prmV n p).length := fun c hc => by rw [prmV_length]; exact hc
  have b12 := twin_call_slot (Q := True) (S := tswS n p) (d := 12)
    (args := [.var 11, .var 9, .lit 0, .var 7])
    (TW4.IsTwin.exists fun aν => hs (Prm.d₀ n) (Prm.K₁ n p) (νS n p) 0 aν) rfl
    (by simp [Atom.WS])
    (fun ys m _ _ h => by
      obtain ⟨a0, e7, h7⟩ := slot_tab h (j := 7) rfl
      have e9 := slot_val h (j := 9) rfl
      have e11 := slot_val h (j := 11) rfl
      refine ⟨a0, ?_, h7⟩
      simp only [argVals_cons'', argVals_nil'', Atom.ev, e7, e9, e11]
      simp only [Nat.cast_zero, add_zero])
    (by omega) (by simp [Atom.lmax]) h5
  have b11 := twin_hget_slot (S := (tswS n p).take 11) (s := .val (Prm.d₀ n)) (a := .var 10)
    (by simp [Atom.WS]) b12
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 10) rfl (hlen 8 (by norm_num))
      exact ⟨e1.trans (show (prmV n p).getD 8 0 = (Prm.d₀ n : ℤ) from rfl), e2⟩)
  have b10 := twin_bind_slot (S := (tswS n p).take 10) (s := .tab (prmV n p) 8) .add
    (a := .var 4) (b := .lit 8) (by simp [Atom.WS]) (by simp [Atom.WS]) b11
    (fun ys m _ _ h => (bind_tab h (j := 4) rfl 8).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le ((bind_tab h (j := 4) rfl 8).2 (hlen 8 (by norm_num)))
      hM.2.2.2.le)
  have b9 := twin_hget_slot (S := (tswS n p).take 9) (s := .val (Prm.K₁ n p)) (a := .var 8)
    (by simp [Atom.WS]) b10
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 8) rfl (hlen 2 (by norm_num))
      exact ⟨e1.trans (show (prmV n p).getD 2 0 = (Prm.K₁ n p : ℤ) from rfl), e2⟩)
  have b8 := twin_bind_slot (S := (tswS n p).take 8) (s := .tab (prmV n p) 2) .add
    (a := .var 4) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b9
    (fun ys m _ _ h => (bind_tab h (j := 4) rfl 2).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le ((bind_tab h (j := 4) rfl 2).2 (hlen 2 (by norm_num)))
      hM.2.2.2.le)
  have cT := twin_call_slot (Q := True) (S := (tswS n p).take 5) (d := 5) (args := [.var 0, .var 1])
    hT rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      simp only [argVals_cons'', argVals_nil'', Atom.ev, e0, e1])
    hB2 (by simp [Atom.lmax]) h5
  have b5 := twin_mat_slot cT b8
  have cP : IsTwin TP 2 (fun ys m => True ∧ SlotsOK ((tswS n p).take 2) ys m) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => Bc) :=
    TW4.IsTwin.monoP hP (fun _ _ _ h => slotsOK_two.1 h.2) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => hB1)
  have b2 := twin_mat_slot cP b5
  refine TW4.IsTwin.monoP b2 (fun xs m _ h => ⟨trivial, slotsOK_two.2 h⟩)
    (fun _ _ _ _ => (tsw_val n p).symm) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  rw [prmV_length]
  omega

end Tsw

/-! ### `TrLeaf` -/

section Tr

variable {TP TT Tp : LProg} {CP jP CT jT Cq jq Bc : ℕ}

/-- **`TrLeaf` from its component twins**, at a width `Bc`. -/
theorem tr_core (neg : Bool)
    (hP : IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1)))
    (hT : IsTwin TT 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => ptT n p)
      (fun _ => CT * (n + p + 1) ^ jT) (fun _ => CT * (n + p + 1)))
    (hq : ∀ (D n K : ℕ) (neg : Bool) (ν : PortW n K → ℕ) (z aν : ℕ),
      IsTwin Tp 6 (fun ys m => ys = [(D : ℤ), (n : ℤ), (K : ℤ), bZ neg, (z : ℤ), (aν : ℤ)] ∧
          HeapAt m aν (encL ((Enum.labels (PortW n K)).map ν)))
        (fun _ _ => encCz z (ECirc.map ν (port0 D n K neg))) (fun _ => Cq * (n + K + z + 1) ^ jq)
        (fun _ => Cq))
    (hB : CP * (n + p + 1) ≤ Bc ∧ CT * (n + p + 1) ≤ Bc ∧ Cq + 5 ≤ Bc) :
    IsTwin (trP TP TT Tp) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), bZ neg])
      (fun _ _ => encC (ECirc.map (νT n p)
        (Explicit.trCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (tpPtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) neg)))
      (fun _ => CP * (n + p + 1) ^ jP + CT * (n + p + 1) ^ jT + 7 * (ptT n p).length +
        Cq * (nW n p + Prm.K₁ n p + 0 + 1) ^ jq + 250)
      (fun _ => Bc) := by
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have h5 : 5 ≤ Bc := by omega
  have hlen : ∀ c, c < 28 → c < (prmV n p).length := fun c hc => by rw [prmV_length]; exact hc
  have hTW := cTW_eq n p
  have b16 := twin_call_slot (Q := True) (S := trS n p neg) (d := 16)
    (args := [.var 12, .var 15, .var 10, .var 2, .lit 0, .var 8])
    (TW4.IsTwin.exists fun aν => hq (Prm.d₀ n) (nW n p) (Prm.K₁ n p) neg (νP n p) 0 aν) rfl
    (by simp [Atom.WS])
    (fun ys m _ _ h => by
      obtain ⟨a0, e8, h8⟩ := slot_tab h (j := 8) rfl
      have e2 := slot_val h (j := 2) rfl
      have e10 := slot_val h (j := 10) rfl
      have e12 := slot_val h (j := 12) rfl
      have e15 := slot_val h (j := 15) rfl
      refine ⟨a0, ?_, h8⟩
      simp only [argVals_cons'', argVals_nil'', Atom.ev, e2, e8, e10, e12, e15]
      simp only [Nat.cast_zero, add_zero])
    (by omega) (by simp [Atom.lmax]) h5
  have b15 := twin_bind_slot (S := (trS n p neg).take 15) (s := .val (nW n p)) .sub
    (a := .var 14) (b := .var 10) (by simp [Atom.WS]) (by simp [Atom.WS]) b16
    (fun ys m _ _ h => by
      have e14 := slot_val h (j := 14) rfl
      have e10 := slot_val h (j := 10) rfl
      show Op.app .sub (ys.getD 14 0) (ys.getD 10 0) = _
      rw [e14, e10, hTW]
      simp only [Op.app]; push_cast; ring)
    (fun Z ys m _ _ h _ hM => by
      have e14 := slot_val h (j := 14) rfl
      have e10 := slot_val h (j := 10) rfl
      obtain ⟨a, -, hA⟩ := slot_tab h (j := 5) rfl
      have hc := getD_lt_of hM.2.1 (a + 12)
      rw [hA.2 12 (hlen 12 (by norm_num)), show (prmV n p).getD 12 0 = (cTW n p : ℤ) from rfl,
        Int.natAbs_natCast] at hc
      show (Op.app .sub (ys.getD 14 0) (ys.getD 10 0)).natAbs < 2 ^ Z
      rw [e14, e10]
      simp only [Op.app]
      rw [show ((cTW n p : ℕ) : ℤ) - (Prm.K₁ n p : ℤ) = ((nW n p : ℕ) : ℤ) by rw [hTW]; push_cast; ring,
        Int.natAbs_natCast]
      have := nW_le_cTW n p
      omega)
  have b14 := twin_hget_slot (S := (trS n p neg).take 14) (s := .val (cTW n p)) (a := .var 13)
    (by simp [Atom.WS]) b15
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 13) rfl (hlen 12 (by norm_num))
      exact ⟨e1.trans (show (prmV n p).getD 12 0 = (cTW n p : ℤ) from rfl), e2⟩)
  have b13 := twin_bind_slot (S := (trS n p neg).take 13) (s := .tab (prmV n p) 12) .add
    (a := .var 5) (b := .lit 12) (by simp [Atom.WS]) (by simp [Atom.WS]) b14
    (fun ys m _ _ h => (bind_tab h (j := 5) rfl 12).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le ((bind_tab h (j := 5) rfl 12).2 (hlen 12 (by norm_num)))
      hM.2.2.2.le)
  have b12 := twin_hget_slot (S := (trS n p neg).take 12) (s := .val (Prm.d₀ n)) (a := .var 11)
    (by simp [Atom.WS]) b13
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 11) rfl (hlen 8 (by norm_num))
      exact ⟨e1.trans (show (prmV n p).getD 8 0 = (Prm.d₀ n : ℤ) from rfl), e2⟩)
  have b11 := twin_bind_slot (S := (trS n p neg).take 11) (s := .tab (prmV n p) 8) .add
    (a := .var 5) (b := .lit 8) (by simp [Atom.WS]) (by simp [Atom.WS]) b12
    (fun ys m _ _ h => (bind_tab h (j := 5) rfl 8).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le ((bind_tab h (j := 5) rfl 8).2 (hlen 8 (by norm_num)))
      hM.2.2.2.le)
  have b10 := twin_hget_slot (S := (trS n p neg).take 10) (s := .val (Prm.K₁ n p)) (a := .var 9)
    (by simp [Atom.WS]) b11
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 9) rfl (hlen 2 (by norm_num))
      exact ⟨e1.trans (show (prmV n p).getD 2 0 = (Prm.K₁ n p : ℤ) from rfl), e2⟩)
  have b9 := twin_bind_slot (S := (trS n p neg).take 9) (s := .tab (prmV n p) 2) .add
    (a := .var 5) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b10
    (fun ys m _ _ h => (bind_tab h (j := 5) rfl 2).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le ((bind_tab h (j := 5) rfl 2).2 (hlen 2 (by norm_num)))
      hM.2.2.2.le)
  have cT := twin_call_slot (Q := True) (S := (trS n p neg).take 6) (d := 6) (args := [.var 0, .var 1])
    hT rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      simp only [argVals_cons'', argVals_nil'', Atom.ev, e0, e1])
    hB2 (by simp [Atom.lmax]) h5
  have b6 := twin_mat_slot cT b9
  have cP := twin_call_slot (Q := True) (S := (trS n p neg).take 3) (d := 3) (args := [.var 0, .var 1])
    hP rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      simp only [argVals_cons'', argVals_nil'', Atom.ev, e0, e1])
    hB1 (by simp [Atom.lmax]) h5
  have b3 := twin_mat_slot cP b6
  refine TW4.IsTwin.monoP b3 (fun xs m _ h => ⟨trivial, slotsOK_three.2 h⟩)
    (fun _ _ _ _ => (tr_val n p neg).symm) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  rw [prmV_length]
  omega

end Tr

/-! ### The polynomial bounds -/

theorem pow_le_pow_N {N a J : ℕ} (hN : 1 ≤ N) (h : a ≤ J) : N ^ a ≤ N ^ J := Nat.pow_le_pow_right hN h

theorem lin_pow_le {N x c js : ℕ} (hx : x + 1 ≤ c * N) :
    (x + 1) ^ js ≤ c ^ js * N ^ js := by
  rw [← mul_pow]; exact Nat.pow_le_pow_left hx js

/-- The work constant of the leaves. -/
def leafCW (CP CT Cs js : ℕ) : ℕ := CP + CT + Cs * 240000 ^ js + 4000000

/-- The exponent of the leaves. -/
def leafJ (jP jT js : ℕ) : ℕ := jP + jT + js + 1

theorem tsw_W_le {CP jP CT jT Cs js : ℕ} :
    CP * (n + p + 1) ^ jP + CT * (n + p + 1) ^ jT + 7 * (swT n p).length +
        Cs * (Prm.K₁ n p + 0 + 1) ^ js + 250 ≤
      leafCW CP CT Cs js * (n + p + 1) ^ leafJ jP jT js := by
  set N := n + p + 1
  have hN : 1 ≤ N := by omega
  set X := N ^ leafJ jP jT js
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ hN
  have hXN : N ≤ X := by
    have := pow_le_pow_N hN (show 1 ≤ leafJ jP jT js by unfold leafJ; omega)
    simpa using this
  have h1 : CP * N ^ jP ≤ CP * X := Nat.mul_le_mul_left _ (pow_le_pow_N hN (by unfold leafJ; omega))
  have h2 : CT * N ^ jT ≤ CT * X := Nat.mul_le_mul_left _ (pow_le_pow_N hN (by unfold leafJ; omega))
  have hK := K_le_cTW n p
  have hc := cTW_le n p
  have hs := swT_length n p
  have hbs := cBs_eq n p
  have h3 : Cs * (Prm.K₁ n p + 0 + 1) ^ js ≤ Cs * 240000 ^ js * X := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    calc (Prm.K₁ n p + 0 + 1) ^ js ≤ 240000 ^ js * N ^ js := lin_pow_le (by omega)
      _ ≤ 240000 ^ js * X := Nat.mul_le_mul_left _ (pow_le_pow_N hN (by unfold leafJ; omega))
  unfold leafCW
  simp only [Nat.add_mul]
  omega

theorem tr_W_le {CP jP CT jT Cq jq : ℕ} :
    CP * (n + p + 1) ^ jP + CT * (n + p + 1) ^ jT + 7 * (ptT n p).length +
        Cq * (nW n p + Prm.K₁ n p + 0 + 1) ^ jq + 250 ≤
      leafCW CP CT Cq jq * (n + p + 1) ^ leafJ jP jT jq := by
  set N := n + p + 1
  have hN : 1 ≤ N := by omega
  set X := N ^ leafJ jP jT jq
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ hN
  have hXN : N ≤ X := by
    have := pow_le_pow_N hN (show 1 ≤ leafJ jP jT jq by unfold leafJ; omega)
    simpa using this
  have h1 : CP * N ^ jP ≤ CP * X := Nat.mul_le_mul_left _ (pow_le_pow_N hN (by unfold leafJ; omega))
  have h2 : CT * N ^ jT ≤ CT * X := Nat.mul_le_mul_left _ (pow_le_pow_N hN (by unfold leafJ; omega))
  have hTW := cTW_eq n p
  have hc := cTW_le n p
  have hs := ptT_length n p
  have hpt := cPt_eq n p
  have h3 : Cq * (nW n p + Prm.K₁ n p + 0 + 1) ^ jq ≤ Cq * 240000 ^ jq * X := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    calc (nW n p + Prm.K₁ n p + 0 + 1) ^ jq ≤ 240000 ^ jq * N ^ jq := lin_pow_le (by omega)
      _ ≤ 240000 ^ jq * X := Nat.mul_le_mul_left _ (pow_le_pow_N hN (by unfold leafJ; omega))
  unfold leafCW
  simp only [Nat.add_mul]
  omega

/-! ### The leaves, with explicit constants and as target -/

/-- **`TswLeaf` with explicit constants** (from any twins of `prmV`, `swT`, `swp0`). -/
theorem tswLeaf_of {TP TT Ts : LProg} {CP jP CT jT Cs js : ℕ}
    (hP : ∀ n p : ℕ, IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1)))
    (hT : ∀ n p : ℕ, IsTwin TT 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => swT n p)
      (fun _ => CT * (n + p + 1) ^ jT) (fun _ => CT * (n + p + 1)))
    (hs : ∀ (D K : ℕ) (ν : SwpW K → ℕ) (z aν : ℕ),
      IsTwin Ts 4 (fun ys m => ys = [(D : ℤ), (K : ℤ), (z : ℤ), (aν : ℤ)] ∧
          HeapAt m aν (encL ((Enum.labels (SwpW K)).map ν)))
        (fun _ _ => encCz z (ECirc.map ν (swp0 D K))) (fun _ => Cs * (K + z + 1) ^ js) (fun _ => Cs))
    (n p : ℕ) :
    IsTwin (tswP TP TT Ts) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encC (ECirc.map (νT n p)
        (RS.tswCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (tpBsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))))
      (fun _ => leafCW CP CT Cs js * (n + p + 1) ^ leafJ jP jT js)
      (fun _ => (CP + CT + Cs + 5) * (n + p + 1)) := by
  have hN : 1 ≤ n + p + 1 := by omega
  refine TW4.IsTwin.monoP (tsw_core n p (hP n p) (hT n p) hs ⟨?_, ?_, ?_⟩) (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => tsw_W_le n p) (fun _ _ _ _ => le_rfl)
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)
  · have := Nat.le_mul_of_pos_right (CP + CT + Cs + 5) hN
    omega

/-- **`TrLeaf` with explicit constants** (from any twins of `prmV`, `ptT`, `port0`). -/
theorem trLeaf_of {TP TT Tp : LProg} {CP jP CT jT Cq jq : ℕ}
    (hP : ∀ n p : ℕ, IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1)))
    (hT : ∀ n p : ℕ, IsTwin TT 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => ptT n p)
      (fun _ => CT * (n + p + 1) ^ jT) (fun _ => CT * (n + p + 1)))
    (hq : ∀ (D n K : ℕ) (neg : Bool) (ν : PortW n K → ℕ) (z aν : ℕ),
      IsTwin Tp 6 (fun ys m => ys = [(D : ℤ), (n : ℤ), (K : ℤ), bZ neg, (z : ℤ), (aν : ℤ)] ∧
          HeapAt m aν (encL ((Enum.labels (PortW n K)).map ν)))
        (fun _ _ => encCz z (ECirc.map ν (port0 D n K neg))) (fun _ => Cq * (n + K + z + 1) ^ jq)
        (fun _ => Cq))
    (n p : ℕ) (neg : Bool) :
    IsTwin (trP TP TT Tp) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), bZ neg])
      (fun _ _ => encC (ECirc.map (νT n p)
        (Explicit.trCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (tpPtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) neg)))
      (fun _ => leafCW CP CT Cq jq * (n + p + 1) ^ leafJ jP jT jq)
      (fun _ => (CP + CT + Cq + 5) * (n + p + 1)) := by
  have hN : 1 ≤ n + p + 1 := by omega
  refine TW4.IsTwin.monoP (tr_core n p neg (hP n p) (hT n p) hq ⟨?_, ?_, ?_⟩) (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => tr_W_le n p) (fun _ _ _ _ => le_rfl)
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)
  · have := Nat.le_mul_of_pos_right (CP + CT + Cq + 5) hN
    omega

/--  **(T-trm/tsw) `TswLeaf`**, the interface statement of `TrmIface`. -/
theorem tswLeaf_pf : TswLeaf := by
  obtain ⟨TP, CP, jP, hP⟩ := prmV_twin
  obtain ⟨TT, CT, jT, hT⟩ := swT_twin
  obtain ⟨Ts, Cs, js, hs⟩ := TwinLX.TW4.swp0_twin
  refine ⟨tswP TP TT Ts, leafCW CP CT Cs js + (CP + CT + Cs + 5), leafJ jP jT js, fun n p => ?_⟩
  refine TW4.IsTwin.monoP (tswLeaf_of hP hT hs n p) (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => Nat.mul_le_mul_right _ (by omega)) (fun _ _ _ _ => Nat.mul_le_mul_right _ (by omega))

/--  **(T-trm/tr) `TrLeaf`**, the interface statement of `TrmIface`. -/
theorem trLeaf_pf : TrLeaf := by
  obtain ⟨TP, CP, jP, hP⟩ := prmV_twin
  obtain ⟨TT, CT, jT, hT⟩ := ptT_twin
  obtain ⟨Tp, Cq, jq, hq⟩ := TwinLX.TW4.port0_twin
  refine ⟨trP TP TT Tp, leafCW CP CT Cq jq + (CP + CT + Cq + 5), leafJ jP jT jq, fun n p neg => ?_⟩
  refine TW4.IsTwin.monoP (trLeaf_of hP hT hq n p neg) (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => Nat.mul_le_mul_right _ (by omega)) (fun _ _ _ _ => Nat.mul_le_mul_right _ (by omega))

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis

