import LinearQuerySynthesis.Consistency.UniformQGen.TW4.Vals
import LinearQuerySynthesis.Consistency.UniformQGen.TW4.Util

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`chP` copies to the heap the chain's scalar vector `prmV`, the exchange table `gSwT` and the number
`dimR i`, reads `K₁` and `dimR`, and then writes (`chBody`) the binary exchange (`swp0_twin`), the
child (a heap slice), the binary exchange (`chE_val`). `ch_core` proves it a twin from the component
twins, with the environment tracked by slots (`Util`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP IBC.LP.TW4 Elem Elem.GenQ NatW NumL TwinLX

/-- **The writing part of T-ch** (17 bound values; see `chS`). -/
def chBody (Ts : LProg) : LProg :=
  .seq (Ts.call 4 17 [.var 16, .var 15, .lit 0, .var 10])
    (.seq (outHP.call 2 17 [.var 3, .var 4]) (Ts.call 4 17 [.var 16, .var 15, .lit 0, .var 10]))

/-- **The program of T-ch** over `[n, p, i, a, len]`. -/
def chP (TP TW TR Ts : LProg) : LProg :=
  matP 5 (shiftP (TP.call 2 5 [.var 0, .var 1]) 5 1) <|
  matP 8 (shiftP (TW.call 3 8 [.var 0, .var 1, .var 2]) 8 1) <|
  matP 11 (shiftP (TR.call 3 11 [.var 0, .var 1, .var 2]) 11 1) <|
  .bind .add (.var 7) (.lit 2) <| .hget (.var 14) <|
  .hget (.var 13) <|
  chBody Ts

noncomputable section

/-- **The 17 bound values of T-ch.** -/
def chS (n p i : ℕ) (hi : i ≤ Prm.J n) (a : ℕ) (E : List ℤ) : List Slot :=
  [.val n, .val p, .val i, .adr a E, .val E.length,
    .any, .any, .tab (prmV n p) 0,
    .any, .any, .tab (gSwT n p i hi) 0,
    .any, .any, .tab [(dimR (Prm.d₀ n) (Prm.s n) i : ℤ)] 0,
    .tab (prmV n p) 2, .val (Prm.K₁ n p),
    .val (dimR (Prm.d₀ n) (Prm.s n) i)]

/-- The work of `chBody`. -/
def chWB (Cs js K len : ℕ) : ℕ := Cs * (K + 0 + 1) ^ js + ((7 * len + 2) + Cs * (K + 0 + 1) ^ js)

/-- The work of T-ch. -/
def chW (WP WW WR lP lW WB : ℕ) : ℕ :=
  WP + 7 * lP + (WW + 7 * lW + (WR + 7 * 1 + (1 + (2 + (2 + WB))) + 10) + 10) + 10

/-- The input of T-ch, encoded. -/
abbrev chU {n p i : ℕ} (eo : List (EOp (TgE n) (KE n p) (WL n p i))) : List ℤ :=
  encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))

theorem argVals_cons' (ys : List ℤ) (b : Atom) (bs : List Atom) :
    argVals ys (b :: bs) = b.ev ys :: argVals ys bs := rfl

theorem argVals_nil' (ys : List ℤ) : argVals ys [] = [] := rfl

section Core

variable {TP TW TR Ts : LProg} {CP jP CW jW CR jR Cs js : ℕ}

/-- **The writing part of T-ch is a twin.** -/
theorem chBody_twin
    (hs : ∀ (D K : ℕ) (ν : SwpW K → ℕ) (z aν : ℕ),
      IsTwin Ts 4 (fun ys m => ys = [(D : ℤ), (K : ℤ), (z : ℤ), (aν : ℤ)] ∧
          HeapAt m aν (encL ((Enum.labels (SwpW K)).map ν)))
        (fun _ _ => encCz z (ECirc.map ν (swp0 D K))) (fun _ => Cs * (K + z + 1) ^ js) (fun _ => Cs))
    (n p i : ℕ) (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) (a Bc : ℕ)
    (hBc : Cs + 5 ≤ Bc) :
    IsTwin (chBody Ts) 17 (fun ys m => True ∧ SlotsOK (chS n p i hi a (chU eo)) ys m)
      (fun _ _ => encNLU tgP ((chE n p i hi eo).map (EOp.num num)))
      (fun _ => chWB Cs js (Prm.K₁ n p) (chU eo).length) (fun _ => Bc) := by
  have hkeep : ∀ (P : LProg) xs m, xs.length = 17 →
      (True ∧ SlotsOK (chS n p i hi a (chU eo)) xs m) →
      True ∧ SlotsOK (chS n p i hi a (chU eo)) xs (P.run xs m) :=
    fun P xs m _ h => ⟨trivial, slotsOK_run h.2 P xs⟩
  have cH : IsTwin (outHP.call 2 17 [.var 3, .var 4]) 17
      (fun ys m => True ∧ SlotsOK (chS n p i hi a (chU eo)) ys m)
      (fun _ _ => chU eo) (fun _ => 7 * (chU eo).length + 2) (fun _ => Bc) :=
    (outH_twin _ a).callT rfl (by simp [Atom.WS]) _
      (fun ys m _ h => by
        obtain ⟨e3, h3⟩ := slot_adr h.2 (j := 3) rfl
        have e4 := slot_val h.2 (j := 4) rfl
        refine ⟨?_, h3⟩
        simp only [argVals_cons', argVals_nil', Atom.ev, e3, e4])
      _ _ (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ _ hZ => ⟨Nat.zero_le _, lits_of (by simp [Atom.lmax]) (by omega)⟩)
  have cS : IsTwin (Ts.call 4 17 [.var 16, .var 15, .lit 0, .var 10]) 17
      (fun ys m => True ∧ SlotsOK (chS n p i hi a (chU eo)) ys m)
      (fun _ _ => encCz 0 (ECirc.map (tw4_νS n p i hi)
        (swp0 (Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) i))) (Prm.K₁ n p))))
      (fun _ => Cs * (Prm.K₁ n p + 0 + 1) ^ js) (fun _ => Bc) :=
    (TW4.IsTwin.exists fun aν => hs (Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) i))) (Prm.K₁ n p)
      (tw4_νS n p i hi) 0 aν).callT rfl (by simp [Atom.WS]) _
      (fun ys m _ h => by
        obtain ⟨a0, e10, h10⟩ := slot_tab h.2 (j := 10) rfl
        have e15 := slot_val h.2 (j := 15) rfl
        have e16 := slot_val h.2 (j := 16) rfl
        refine ⟨a0, ?_, h10⟩
        simp only [argVals_cons', argVals_nil', Atom.ev, e10, e15, e16]
        simp only [Nat.cast_zero, add_zero]
        rfl)
      _ _ (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ _ hZ => ⟨by omega, lits_of (by simp [Atom.lmax]) (by omega)⟩)
  refine TW4.IsTwin.monoP (cS.seq (cH.seq cS (hkeep _)) (hkeep _))
    (fun _ _ _ h => h) (fun _ _ _ _ => (chE_val n p i hi eo).symm) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

/-- **T-ch from its component twins**, at a width bound `Bc`. -/
theorem ch_core
    (hP : ∀ n p : ℕ, IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1)))
    (hW : ∀ (n p i : ℕ) (hi : i ≤ Prm.J n), IsTwin TW 3
      (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => gSwT n p i hi) (fun _ => CW * (n + p + 1) ^ jW) (fun _ => CW * (n + p + 1)))
    (hR : ∀ n p i : ℕ, i ≤ Prm.J n → IsTwin TR 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => [(dimR (Prm.d₀ n) (Prm.s n) i : ℤ)]) (fun _ => CR * (n + p + 1) ^ jR)
      (fun _ => CR * (n + p + 1)))
    (hs : ∀ (D K : ℕ) (ν : SwpW K → ℕ) (z aν : ℕ),
      IsTwin Ts 4 (fun ys m => ys = [(D : ℤ), (K : ℤ), (z : ℤ), (aν : ℤ)] ∧
          HeapAt m aν (encL ((Enum.labels (SwpW K)).map ν)))
        (fun _ _ => encCz z (ECirc.map ν (swp0 D K))) (fun _ => Cs * (K + z + 1) ^ js) (fun _ => Cs))
    (n p i : ℕ) (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) (a Bc : ℕ)
    (hBc : CP * (n + p + 1) ≤ Bc ∧ CW * (n + p + 1) ≤ Bc ∧ CR * (n + p + 1) ≤ Bc ∧ Cs + 5 ≤ Bc) :
    IsTwin (chP TP TW TR Ts) 5 (fun xs m => True ∧ SlotsOK ((chS n p i hi a (chU eo)).take 5) xs m)
      (fun _ _ => encNLU tgP ((chE n p i hi eo).map (EOp.num num)))
      (fun _ => chW (CP * (n + p + 1) ^ jP) (CW * (n + p + 1) ^ jW) (CR * (n + p + 1) ^ jR)
        (prmV n p).length (gSwT n p i hi).length (chWB Cs js (Prm.K₁ n p) (chU eo).length))
      (fun _ => Bc) := by
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hBc
  have h5 : 5 ≤ Bc := by omega
  have b17 := chBody_twin hs n p i hi eo a Bc hB4
  have b16 := twin_hget_slot (S := (chS n p i hi a (chU eo)).take 16)
    (s := .val (dimR (Prm.d₀ n) (Prm.s n) i)) (a := .var 13) (by simp [Atom.WS]) b17
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 13) rfl (by simp)
      exact ⟨e1, e2⟩)
  have b15 := twin_hget_slot (S := (chS n p i hi a (chU eo)).take 15) (s := .val (Prm.K₁ n p))
    (a := .var 14) (by simp [Atom.WS]) b16
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 14) rfl (by rw [show (prmV n p).length = 28 from rfl]; norm_num)
      exact ⟨e1.trans (show (prmV n p).getD 2 0 = (Prm.K₁ n p : ℤ) from rfl), e2⟩)
  have b14 := twin_bind_slot (S := (chS n p i hi a (chU eo)).take 14) (s := .tab (prmV n p) 2) .add
    (a := .var 7) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b15
    (fun ys m _ _ h => (bind_tab h (j := 7) rfl 2).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le
      ((bind_tab h (j := 7) rfl 2).2 (by rw [show (prmV n p).length = 28 from rfl]; norm_num))
      hM.2.2.2.le)
  have cR := twin_call_slot (Q := True) (S := (chS n p i hi a (chU eo)).take 11) (d := 11)
    (args := [.var 0, .var 1, .var 2]) (hR n p i hi) rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      simp only [argVals_cons', argVals_nil', Atom.ev, e0, e1, e2])
    hB3 (by simp [Atom.lmax]) h5
  have b11 := twin_mat_slot cR b14
  have cW := twin_call_slot (Q := True) (S := (chS n p i hi a (chU eo)).take 8) (d := 8)
    (args := [.var 0, .var 1, .var 2]) (hW n p i hi) rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      simp only [argVals_cons', argVals_nil', Atom.ev, e0, e1, e2])
    hB2 (by simp [Atom.lmax]) h5
  have b8 := twin_mat_slot cW b11
  have cP := twin_call_slot (Q := True) (S := (chS n p i hi a (chU eo)).take 5) (d := 5)
    (args := [.var 0, .var 1]) (hP n p) rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      simp only [argVals_cons', argVals_nil', Atom.ev, e0, e1])
    hB1 (by simp [Atom.lmax]) h5
  exact twin_mat_slot cP b8

end Core

/-! ### The bounds -/

/-- The exponent of T-ch. -/
def chJ (jP jW jR js : ℕ) : ℕ := jP + jW + jR + jW * js + 1

/-- The work constant of T-ch. -/
def chCW (CP CW CR Cs js : ℕ) : ℕ := CP + 8 * CW + CR + 2 * (Cs * (CW + 1) ^ js) + 300

/-- The width constant of T-ch. -/
def chCB (CP CW CR Cs : ℕ) : ℕ := CP + CW + CR + Cs + 200

theorem ch_W_le {CP jP CW jW CR jR Cs js N1 N lP lW K len : ℕ}
    (hN : N1 ≤ N) (hN1 : 1 ≤ N1) (hlP : lP = 28) (hlW : lW ≤ CW * N1 ^ jW) (hK : K ≤ lW)
    (hlen : len ≤ N) :
    chW (CP * N1 ^ jP) (CW * N1 ^ jW) (CR * N1 ^ jR) lP lW (chWB Cs js K len) ≤
      chCW CP CW CR Cs js * N ^ chJ jP jW jR js := by
  subst hlP
  have hN0 : 1 ≤ N := by omega
  have hpw : ∀ e, e ≤ chJ jP jW jR js → N1 ^ e ≤ N ^ chJ jP jW jR js := fun e he =>
    (Nat.pow_le_pow_left hN e).trans (Nat.pow_le_pow_right hN0 he)
  have hX1 : 1 ≤ N ^ chJ jP jW jR js := Nat.one_le_pow _ _ hN0
  have hXN : N ≤ N ^ chJ jP jW jR js := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ chJ jP jW jR js := Nat.pow_le_pow_right hN0 (by unfold chJ; omega)
  have tP : CP * N1 ^ jP ≤ CP * N ^ chJ jP jW jR js :=
    Nat.mul_le_mul_left _ (hpw _ (by unfold chJ; omega))
  have tW : CW * N1 ^ jW ≤ CW * N ^ chJ jP jW jR js :=
    Nat.mul_le_mul_left _ (hpw _ (by unfold chJ; omega))
  have tR : CR * N1 ^ jR ≤ CR * N ^ chJ jP jW jR js :=
    Nat.mul_le_mul_left _ (hpw _ (by unfold chJ; omega))
  have tS : Cs * (K + 0 + 1) ^ js ≤ Cs * ((CW + 1) ^ js * N ^ chJ jP jW jR js) := by
    apply Nat.mul_le_mul_left
    have h1 : K + 0 + 1 ≤ (CW + 1) * N ^ jW := by
      have a1 : N1 ^ jW ≤ N ^ jW := Nat.pow_le_pow_left hN _
      have a2 : 1 ≤ N ^ jW := Nat.one_le_pow _ _ hN0
      have a3 : CW * N1 ^ jW ≤ CW * N ^ jW := Nat.mul_le_mul_left _ a1
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc (K + 0 + 1) ^ js ≤ ((CW + 1) * N ^ jW) ^ js := Nat.pow_le_pow_left h1 _
      _ = (CW + 1) ^ js * N ^ (jW * js) := by rw [mul_pow, ← pow_mul]
      _ ≤ (CW + 1) ^ js * N ^ chJ jP jW jR js :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN0 (by unfold chJ; omega))
  unfold chW chWB chCW
  nlinarith [hlW, hlen]

theorem gSwT_length (n p i : ℕ) (hi : i ≤ Prm.J n) :
    (gSwT n p i hi).length = Prm.K₁ n p + Prm.K₁ n p + Enum.card (LX.LBsA (Prm.K₁ n p)) := by
  rw [gSwT_eq]; simp [encL, Enum.labels]; rfl

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
