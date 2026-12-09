import LinearQuerySynthesis.Consistency.UniformQGen.TW4.Vals
import LinearQuerySynthesis.Consistency.UniformQGen.TW4.Util

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`ampP` copies to the heap the chain's scalar vector `prmV`, the port tables `gOutT`, `gInT` and the
numbers `dimR i`, `s (i + 1)`, reads `K₁`, `nOut`, `nIn`, `dimR`, `s`, adds `D = dimR + s`, and then
writes (`ampBody`) `u` (a heap slice), the output-port test (`port0_twin`), the adjoint of `u`
(`adjNLU_twin`), the input-port test, `u` (`ampE_val`). `amp_core` proves it a twin from the
component twins, with the environment tracked by slots (`Util`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP IBC.LP.TW4 Elem Elem.GenQ NatW NumL TwinLX

/-- **The writing part of T-amp** (30 bound values; see `ampS`). -/
def ampBody (Tp Ta : LProg) : LProg :=
  .seq (outHP.call 2 30 [.var 3, .var 4])
    (.seq (Tp.call 6 30 [.lit 1, .var 24, .lit 0, .lit 0, .lit 0, .var 10])
      (.seq (Ta.call 2 30 [.var 3, .var 4])
        (.seq (Tp.call 6 30 [.var 29, .var 26, .var 22, .lit 1, .lit 0, .var 13])
          (outHP.call 2 30 [.var 3, .var 4]))))

/-- **The program of T-amp** over `[n, p, i, a, len]`. -/
def ampP (TP TO TI TR TS Tp Ta : LProg) : LProg :=
  matP 5 (shiftP (TP.call 2 5 [.var 0, .var 1]) 5 1) <|
  matP 8 (shiftP (TO.call 3 8 [.var 0, .var 1, .var 2]) 8 1) <|
  matP 11 (shiftP (TI.call 3 11 [.var 0, .var 1, .var 2]) 11 1) <|
  matP 14 (shiftP (TR.call 3 14 [.var 0, .var 1, .var 2]) 14 1) <|
  .bind .add (.var 2) (.lit 1) <|
  matP 18 (shiftP (TS.call 3 18 [.var 0, .var 1, .var 17]) 18 1) <|
  .bind .add (.var 7) (.lit 2) <| .hget (.var 21) <|
  .bind .add (.var 7) (.lit 17) <| .hget (.var 23) <|
  .bind .add (.var 7) (.lit 18) <| .hget (.var 25) <|
  .hget (.var 16) <| .hget (.var 20) <|
  .bind .add (.var 27) (.var 28) <|
  ampBody Tp Ta

noncomputable section

/-- **The 30 bound values of T-amp**: the parameters; three per copy (two free, the address); `i + 1`;
the offsets into `prmV` and the values read there; `dimR i`, `s (i + 1)`, `D`. -/
def ampS (n p i a : ℕ) (U : List ℤ) : List Slot :=
  [.val n, .val p, .val i, .adr a U, .val U.length,
    .any, .any, .tab (prmV n p) 0,
    .any, .any, .tab (gOutT n p i) 0,
    .any, .any, .tab (gInT n p i) 0,
    .any, .any, .tab [(dimR (Prm.d₀ n) (Prm.s n) i : ℤ)] 0,
    .val ((i : ℤ) + 1),
    .any, .any, .tab [(Prm.s n (i + 1) : ℤ)] 0,
    .tab (prmV n p) 2, .val (Prm.K₁ n p),
    .tab (prmV n p) 17, .val (nO n p),
    .tab (prmV n p) 18, .val (nI n p),
    .val (dimR (Prm.d₀ n) (Prm.s n) i), .val (Prm.s n (i + 1)),
    .val (DIn n i)]

/-- The work of `ampBody`. -/
def ampWB (Cp jp nOv nIv K len k : ℕ) : ℕ :=
  (7 * len + 2) + (Cp * (nOv + 0 + 0 + 1) ^ jp + ((12 * len + 48 * k + 24) +
    (Cp * (nIv + K + 0 + 1) ^ jp + (7 * len + 2))))

/-- The work of the reads after the last copy. -/
def ampW21 (WB : ℕ) : ℕ := 1 + (2 + (1 + (2 + (1 + (2 + (2 + (2 + (1 + WB))))))))

/-- The work of T-amp. -/
def ampW (WP WO WI WR WS lP lO lI W21 : ℕ) : ℕ :=
  WP + 7 * lP + (WO + 7 * lO + (WI + 7 * lI + (WR + 7 * 1 + (1 + (WS + 7 * 1 + W21 + 10)) + 10) + 10) +
    10) + 10

theorem prmV_K₁ (n p : ℕ) : (prmV n p).getD 2 0 = (Prm.K₁ n p : ℤ) := rfl

theorem prmV_nO (n p : ℕ) : (prmV n p).getD 17 0 = (nO n p : ℤ) := rfl

theorem prmV_nI (n p : ℕ) : (prmV n p).getD 18 0 = (nI n p : ℤ) := rfl

theorem tw4_prmV_length (n p : ℕ) : (prmV n p).length = 28 := rfl

theorem argVals_cons (ys : List ℤ) (b : Atom) (bs : List Atom) :
    argVals ys (b :: bs) = b.ev ys :: argVals ys bs := rfl

theorem argVals_nil (ys : List ℤ) : argVals ys [] = [] := rfl

section Body

variable {Tp Ta : LProg} {Cp jp : ℕ}

/-- **The writing part of T-amp is a twin.** -/
theorem ampBody_twin
    (hp : ∀ (D n K : ℕ) (neg : Bool) (ν : PortW n K → ℕ) (z aν : ℕ),
      IsTwin Tp 6 (fun ys m => ys = [(D : ℤ), (n : ℤ), (K : ℤ), bZ neg, (z : ℤ), (aν : ℤ)] ∧
          HeapAt m aν (encL ((Enum.labels (PortW n K)).map ν)))
        (fun _ _ => encCz z (ECirc.map ν (port0 D n K neg)))
        (fun _ => Cp * (n + K + z + 1) ^ jp) (fun _ => Cp))
    (Q : Prop) (n p i : ℕ) (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) (a Bc : ℕ)
    (ha : IsTwin Ta 2 (fun xs m => xs = [(a : ℤ), ((encNLU tgP (u.map (EOp.num num))).length : ℤ)] ∧
        HeapAt m a (encNLU tgP (u.map (EOp.num num))))
      (fun _ _ => encNLU tgP (nopAdjL (u.map (EOp.num num))))
      (fun _ => 12 * (encNLU tgP (u.map (EOp.num num))).length + 48 * (u.map (EOp.num num)).length + 24)
      (fun _ => 3))
    (hBc : Cp + 5 ≤ Bc) :
    IsTwin (ampBody Tp Ta) 30
      (fun ys m => Q ∧ SlotsOK (ampS n p i a (encNLU tgP (u.map (EOp.num num)))) ys m)
      (fun _ _ => encNLU tgP ((ampE n p i u).map (EOp.num num)))
      (fun _ => ampWB Cp jp (nO n p) (nI n p) (Prm.K₁ n p) (encNLU tgP (u.map (EOp.num num))).length
        (u.map (EOp.num num)).length) (fun _ => Bc) := by
  have hkeep : ∀ (P : LProg) xs m, xs.length = 30 →
      (Q ∧ SlotsOK (ampS n p i a (encNLU tgP (u.map (EOp.num num)))) xs m) →
      Q ∧ SlotsOK (ampS n p i a (encNLU tgP (u.map (EOp.num num)))) xs (P.run xs m) :=
    fun P xs m _ h => ⟨h.1, slotsOK_run h.2 P xs⟩
  have hU : ∀ ys m, (Q ∧ SlotsOK (ampS n p i a (encNLU tgP (u.map (EOp.num num)))) ys m) →
      argVals ys [.var 3, .var 4] = [(a : ℤ), ((encNLU tgP (u.map (EOp.num num))).length : ℤ)] ∧
        HeapAt m a (encNLU tgP (u.map (EOp.num num))) := by
    intro ys m h
    obtain ⟨e3, h3⟩ := slot_adr h.2 (j := 3) rfl
    have e4 := slot_val h.2 (j := 4) rfl
    refine ⟨?_, h3⟩
    simp only [argVals_cons, argVals_nil, Atom.ev, e3, e4]
  have cH : IsTwin (outHP.call 2 30 [.var 3, .var 4]) 30
      (fun ys m => Q ∧ SlotsOK (ampS n p i a (encNLU tgP (u.map (EOp.num num)))) ys m)
      (fun _ _ => encNLU tgP (u.map (EOp.num num)))
      (fun _ => 7 * (encNLU tgP (u.map (EOp.num num))).length + 2) (fun _ => Bc) :=
    (outH_twin _ a).callT rfl (by simp [Atom.WS]) _ (fun ys m _ h => hU ys m h) _ _
      (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ _ hZ => ⟨Nat.zero_le _, lits_of (by simp [Atom.lmax]) (by omega)⟩)
  have cA : IsTwin (Ta.call 2 30 [.var 3, .var 4]) 30
      (fun ys m => Q ∧ SlotsOK (ampS n p i a (encNLU tgP (u.map (EOp.num num)))) ys m)
      (fun _ _ => encNLU tgP (nopAdjL (u.map (EOp.num num))))
      (fun _ => 12 * (encNLU tgP (u.map (EOp.num num))).length + 48 * (u.map (EOp.num num)).length + 24)
      (fun _ => Bc) :=
    ha.callT rfl (by simp [Atom.WS]) _ (fun ys m _ h => hU ys m h) _ _ (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ _ hZ => ⟨by omega,
        lits_of (by simp [Atom.lmax]) (by omega)⟩)
  have cO : IsTwin (Tp.call 6 30 [.lit 1, .var 24, .lit 0, .lit 0, .lit 0, .var 10]) 30
      (fun ys m => Q ∧ SlotsOK (ampS n p i a (encNLU tgP (u.map (EOp.num num)))) ys m)
      (fun _ _ => encCz 0 (ECirc.map (νO n p i) (port0 1 (nO n p) 0 false)))
      (fun _ => Cp * (nO n p + 0 + 0 + 1) ^ jp) (fun _ => Bc) :=
    (IsTwin.exists fun aν => hp 1 (nO n p) 0 false (νO n p i) 0 aν).callT rfl (by simp [Atom.WS]) _
      (fun ys m _ h => by
        obtain ⟨a0, e10, h10⟩ := slot_tab h.2 (j := 10) rfl
        have e24 := slot_val h.2 (j := 24) rfl
        refine ⟨a0, ?_, h10⟩
        simp only [argVals_cons, argVals_nil, Atom.ev, e10, e24, bZ]
        simp)
      _ _ (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ _ hZ => ⟨by omega,
        lits_of (by simp [Atom.lmax]) (by omega)⟩)
  have cI : IsTwin (Tp.call 6 30 [.var 29, .var 26, .var 22, .lit 1, .lit 0, .var 13]) 30
      (fun ys m => Q ∧ SlotsOK (ampS n p i a (encNLU tgP (u.map (EOp.num num)))) ys m)
      (fun _ _ => encCz 0 (ECirc.map (νI n p i) (port0 (DIn n i) (nI n p) (Prm.K₁ n p) true)))
      (fun _ => Cp * (nI n p + Prm.K₁ n p + 0 + 1) ^ jp) (fun _ => Bc) :=
    (IsTwin.exists fun aν => hp (DIn n i) (nI n p) (Prm.K₁ n p) true (νI n p i) 0 aν).callT rfl
      (by simp [Atom.WS]) _
      (fun ys m _ h => by
        obtain ⟨a0, e13, h13⟩ := slot_tab h.2 (j := 13) rfl
        have e29 := slot_val h.2 (j := 29) rfl
        have e26 := slot_val h.2 (j := 26) rfl
        have e22 := slot_val h.2 (j := 22) rfl
        refine ⟨a0, ?_, h13⟩
        simp only [argVals_cons, argVals_nil, Atom.ev, e13, e29, e26, e22, bZ]
        simp)
      _ _ (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ _ hZ => ⟨by omega,
        lits_of (by simp [Atom.lmax]) (by omega)⟩)
  refine TW4.IsTwin.monoP (cH.seq (cO.seq (cA.seq (cI.seq cH (hkeep _)) (hkeep _)) (hkeep _)) (hkeep _))
    (fun _ _ _ h => h) (fun _ _ _ _ => (ampE_val n p i u).symm) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

end Body

/-- The input of T-amp, encoded. -/
abbrev ampU {n p i : ℕ} (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) : List ℤ :=
  encNLU tgP (u.map (EOp.num num))

theorem DIn_eq (n i : ℕ) : DIn n i = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) := rfl

section Core

variable {TP TO TI TR TS Tp Ta : LProg} {CP jP CO jO CI jI CR jR CS jS Cp jp : ℕ}

/-- **T-amp from its component twins**, at a width bound `Bc` with the three facts it needs. -/
theorem amp_core
    (hP : ∀ n p : ℕ, IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1)))
    (hO : ∀ n p i : ℕ, i ≤ Prm.J n → IsTwin TO 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => gOutT n p i) (fun _ => CO * (n + p + 1) ^ jO) (fun _ => CO * (n + p + 1)))
    (hI : ∀ n p i : ℕ, i ≤ Prm.J n → IsTwin TI 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => gInT n p i) (fun _ => CI * (n + p + 1) ^ jI) (fun _ => CI * (n + p + 1)))
    (hR : ∀ n p i : ℕ, i ≤ Prm.J n → IsTwin TR 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => [(dimR (Prm.d₀ n) (Prm.s n) i : ℤ)]) (fun _ => CR * (n + p + 1) ^ jR)
      (fun _ => CR * (n + p + 1)))
    (hS : ∀ n p i : ℕ, i ≤ Prm.J n → IsTwin TS 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => [(Prm.s n i : ℤ)]) (fun _ => CS * (n + p + 1) ^ jS) (fun _ => CS * (n + p + 1)))
    (hp : ∀ (D n K : ℕ) (neg : Bool) (ν : PortW n K → ℕ) (z aν : ℕ),
      IsTwin Tp 6 (fun ys m => ys = [(D : ℤ), (n : ℤ), (K : ℤ), bZ neg, (z : ℤ), (aν : ℤ)] ∧
          HeapAt m aν (encL ((Enum.labels (PortW n K)).map ν)))
        (fun _ _ => encCz z (ECirc.map ν (port0 D n K neg)))
        (fun _ => Cp * (n + K + z + 1) ^ jp) (fun _ => Cp))
    (ha : ∀ {T : Type} (tg : T → ℤ) (os : List (NOp T)) (a : ℕ),
      IsTwin Ta 2 (fun xs m => xs = [(a : ℤ), ((encNLU tg os).length : ℤ)] ∧ HeapAt m a (encNLU tg os))
        (fun _ _ => encNLU tg (nopAdjL os)) (fun _ => 12 * (encNLU tg os).length + 48 * os.length + 24)
        (fun _ => 3))
    (n p i : ℕ) (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) (a Bc : ℕ)
    (hBc : CP * (n + p + 1) ≤ Bc ∧ CO * (n + p + 1) ≤ Bc ∧ CI * (n + p + 1) ≤ Bc ∧
      CR * (n + p + 1) ≤ Bc ∧ CS * (n + p + 1) ≤ Bc ∧ Cp + 5 ≤ Bc)
    (hQB : i + 1 ≤ Prm.J n → i + 1 ≤ Bc) (hD : i + 1 ≤ Prm.J n → DIn n i < 2 ^ Bc) :
    IsTwin (ampP TP TO TI TR TS Tp Ta) 5
      (fun xs m => i + 1 ≤ Prm.J n ∧ SlotsOK ((ampS n p i a (ampU u)).take 5) xs m)
      (fun _ _ => encNLU tgP ((ampE n p i u).map (EOp.num num)))
      (fun _ => ampW (CP * (n + p + 1) ^ jP) (CO * (n + p + 1) ^ jO) (CI * (n + p + 1) ^ jI)
        (CR * (n + p + 1) ^ jR) (CS * (n + p + 1) ^ jS) (prmV n p).length (gOutT n p i).length
        (gInT n p i).length
        (ampW21 (ampWB Cp jp (nO n p) (nI n p) (Prm.K₁ n p) (ampU u).length (u.map (EOp.num num)).length)))
      (fun _ => Bc) := by
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ := hBc
  have h5 : 5 ≤ Bc := by omega
  have hpow : ∀ Z, Bc ≤ Z → 2 ^ Bc ≤ 2 ^ Z := fun Z hZ => Nat.pow_le_pow_right (by norm_num) hZ
  have b30 := ampBody_twin hp (i + 1 ≤ Prm.J n) n p i u a Bc (ha tgP (u.map (EOp.num num)) a) hB6
  -- the reads after the last copy
  have b29 := twin_bind_slot (S := (ampS n p i a (ampU u)).take 29) (s := .val (DIn n i)) .add
    (a := .var 27) (b := .var 28) (by simp [Atom.WS]) (by simp [Atom.WS]) b30
    (fun ys m _ _ h => by
      have e27 := slot_val h (j := 27) rfl
      have e28 := slot_val h (j := 28) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e27, e28, DIn_eq]
      push_cast; rfl)
    (fun Z ys m _ hQ h hZ _ => by
      have e27 := slot_val h (j := 27) rfl
      have e28 := slot_val h (j := 28) rfl
      simp only [Atom.ev, Op.app, e27, e28]
      rw [show ((dimR (Prm.d₀ n) (Prm.s n) i : ℕ) : ℤ) + ((Prm.s n (i + 1) : ℕ) : ℤ) =
        ((DIn n i : ℕ) : ℤ) by rw [DIn_eq]; push_cast; rfl, Int.natAbs_natCast]
      exact lt_of_lt_of_le (hD hQ) (hpow Z hZ))
  have b28 := twin_hget_slot (S := (ampS n p i a (ampU u)).take 28) (s := .val (Prm.s n (i + 1)))
    (a := .var 20) (by simp [Atom.WS]) b29
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 20) rfl (by simp)
      exact ⟨e1, e2⟩)
  have b27 := twin_hget_slot (S := (ampS n p i a (ampU u)).take 27)
    (s := .val (dimR (Prm.d₀ n) (Prm.s n) i)) (a := .var 16) (by simp [Atom.WS]) b28
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 16) rfl (by simp)
      exact ⟨e1, e2⟩)
  have b26 := twin_hget_slot (S := (ampS n p i a (ampU u)).take 26) (s := .val (nI n p))
    (a := .var 25) (by simp [Atom.WS]) b27
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 25) rfl (by rw [tw4_prmV_length]; norm_num)
      exact ⟨e1.trans (prmV_nI n p), e2⟩)
  have b25 := twin_bind_slot (S := (ampS n p i a (ampU u)).take 25) (s := .tab (prmV n p) 18) .add
    (a := .var 7) (b := .lit 18) (by simp [Atom.WS]) (by simp [Atom.WS]) b26
    (fun ys m _ _ h => (bind_tab h (j := 7) rfl 18).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le
      ((bind_tab h (j := 7) rfl 18).2 (by rw [tw4_prmV_length]; norm_num)) hM.2.2.2.le)
  have b24 := twin_hget_slot (S := (ampS n p i a (ampU u)).take 24) (s := .val (nO n p))
    (a := .var 23) (by simp [Atom.WS]) b25
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 23) rfl (by rw [tw4_prmV_length]; norm_num)
      exact ⟨e1.trans (prmV_nO n p), e2⟩)
  have b23 := twin_bind_slot (S := (ampS n p i a (ampU u)).take 23) (s := .tab (prmV n p) 17) .add
    (a := .var 7) (b := .lit 17) (by simp [Atom.WS]) (by simp [Atom.WS]) b24
    (fun ys m _ _ h => (bind_tab h (j := 7) rfl 17).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le
      ((bind_tab h (j := 7) rfl 17).2 (by rw [tw4_prmV_length]; norm_num)) hM.2.2.2.le)
  have b22 := twin_hget_slot (S := (ampS n p i a (ampU u)).take 22) (s := .val (Prm.K₁ n p))
    (a := .var 21) (by simp [Atom.WS]) b23
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 21) rfl (by rw [tw4_prmV_length]; norm_num)
      exact ⟨e1.trans (prmV_K₁ n p), e2⟩)
  have b21 := twin_bind_slot (S := (ampS n p i a (ampU u)).take 21) (s := .tab (prmV n p) 2) .add
    (a := .var 7) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b22
    (fun ys m _ _ h => (bind_tab h (j := 7) rfl 2).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le
      ((bind_tab h (j := 7) rfl 2).2 (by rw [tw4_prmV_length]; norm_num)) hM.2.2.2.le)
  -- the copies
  have cS := twin_call_slot (Q := i + 1 ≤ Prm.J n) (S := (ampS n p i a (ampU u)).take 18) (d := 18)
    (args := [.var 0, .var 1, .var 17])
    (TW4.IsTwin.guard (Q := i + 1 ≤ Prm.J n) (hS 0 0 0 (Nat.zero_le _)).ws
      (fun hQ => hS n p (i + 1) hQ)) rfl (by simp [Atom.WS])
    (fun ys m _ hQ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e17 := slot_val h (j := 17) rfl
      refine ⟨hQ, ?_⟩
      simp only [argVals_cons, argVals_nil, Atom.ev, e0, e1, e17]
      push_cast; rfl)
    hB5 (by simp [Atom.lmax]) h5
  have b18 := twin_mat_slot cS b21
  have b17 := twin_bind_slot (S := (ampS n p i a (ampU u)).take 17) (s := .val ((i : ℤ) + 1)) .add
    (a := .var 2) (b := .lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b18
    (fun ys m _ _ h => by
      have e2 := slot_val h (j := 2) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e2])
    (fun Z ys m _ hQ h hZ _ => by
      have e2 := slot_val h (j := 2) rfl
      simp only [Atom.ev, Op.app, e2]
      rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
      exact lt_of_le_of_lt ((hQB hQ).trans hZ) Nat.lt_two_pow_self)
  have cR := twin_call_slot (Q := i + 1 ≤ Prm.J n) (S := (ampS n p i a (ampU u)).take 14) (d := 14)
    (args := [.var 0, .var 1, .var 2])
    (TW4.IsTwin.guard (Q := i + 1 ≤ Prm.J n) (hR 0 0 0 (Nat.zero_le _)).ws
      (fun hQ => hR n p i (by omega))) rfl (by simp [Atom.WS])
    (fun ys m _ hQ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      exact ⟨hQ, by simp only [argVals_cons, argVals_nil, Atom.ev, e0, e1, e2]⟩)
    hB4 (by simp [Atom.lmax]) h5
  have b14 := twin_mat_slot cR b17
  have cI := twin_call_slot (Q := i + 1 ≤ Prm.J n) (S := (ampS n p i a (ampU u)).take 11) (d := 11)
    (args := [.var 0, .var 1, .var 2])
    (TW4.IsTwin.guard (Q := i + 1 ≤ Prm.J n) (hI 0 0 0 (Nat.zero_le _)).ws
      (fun hQ => hI n p i (by omega))) rfl (by simp [Atom.WS])
    (fun ys m _ hQ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      exact ⟨hQ, by simp only [argVals_cons, argVals_nil, Atom.ev, e0, e1, e2]⟩)
    hB3 (by simp [Atom.lmax]) h5
  have b11 := twin_mat_slot cI b14
  have cO := twin_call_slot (Q := i + 1 ≤ Prm.J n) (S := (ampS n p i a (ampU u)).take 8) (d := 8)
    (args := [.var 0, .var 1, .var 2])
    (TW4.IsTwin.guard (Q := i + 1 ≤ Prm.J n) (hO 0 0 0 (Nat.zero_le _)).ws
      (fun hQ => hO n p i (by omega))) rfl (by simp [Atom.WS])
    (fun ys m _ hQ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      exact ⟨hQ, by simp only [argVals_cons, argVals_nil, Atom.ev, e0, e1, e2]⟩)
    hB2 (by simp [Atom.lmax]) h5
  have b8 := twin_mat_slot cO b11
  have cP := twin_call_slot (Q := i + 1 ≤ Prm.J n) (S := (ampS n p i a (ampU u)).take 5) (d := 5)
    (args := [.var 0, .var 1]) (hP n p) rfl (by simp [Atom.WS])
    (fun ys m _ hQ h => by
      have e0 := slot_val h (j := 0) rfl
      have e1 := slot_val h (j := 1) rfl
      simp only [argVals_cons, argVals_nil, Atom.ev, e0, e1])
    hB1 (by simp [Atom.lmax]) h5
  exact twin_mat_slot cP b8

end Core

/-! ### The bounds -/

/-- The exponent of T-amp. -/
def ampJ (jP jO jI jR jS jp : ℕ) : ℕ := jP + jO + jI + jR + jS + jO * jp + jI * jp + 1

/-- The work constant of T-amp. -/
def ampCW (CP CO CI CR CS Cp jp : ℕ) : ℕ :=
  CP + 8 * CO + 8 * CI + CR + CS + Cp * (CO + 1) ^ jp + Cp * (CI + 1) ^ jp + 600

/-- The width constant of T-amp. -/
def ampCB (CP CO CI CR jR CS jS Cp : ℕ) : ℕ :=
  CP + CO + CI + CR + CS + Cp + (CR + jR + 181) + (CS + jS + 181) + 200

theorem amp_W_le {CP jP CO jO CI jI CR jR CS jS Cp jp N1 N lP lO lI nOv nIv K len k : ℕ}
    (hN : N1 ≤ N) (hN1 : 1 ≤ N1) (hlP : lP = 28) (hlO : lO ≤ CO * N1 ^ jO) (hlI : lI ≤ CI * N1 ^ jI)
    (hnO : nOv ≤ lO) (hnI : nIv + K ≤ lI) (hlen : len ≤ N) (hk : k ≤ len) :
    ampW (CP * N1 ^ jP) (CO * N1 ^ jO) (CI * N1 ^ jI) (CR * N1 ^ jR) (CS * N1 ^ jS) lP lO lI
      (ampW21 (ampWB Cp jp nOv nIv K len k)) ≤
      ampCW CP CO CI CR CS Cp jp * N ^ ampJ jP jO jI jR jS jp := by
  subst hlP
  have hN0 : 1 ≤ N := by omega
  have hpw : ∀ e, e ≤ ampJ jP jO jI jR jS jp → N1 ^ e ≤ N ^ ampJ jP jO jI jR jS jp := fun e he =>
    (Nat.pow_le_pow_left hN e).trans (Nat.pow_le_pow_right hN0 he)
  have hX1 : 1 ≤ N ^ ampJ jP jO jI jR jS jp := Nat.one_le_pow _ _ hN0
  have hXN : N ≤ N ^ ampJ jP jO jI jR jS jp := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ ampJ jP jO jI jR jS jp := Nat.pow_le_pow_right hN0 (by unfold ampJ; omega)
  have tP : CP * N1 ^ jP ≤ CP * N ^ ampJ jP jO jI jR jS jp :=
    Nat.mul_le_mul_left _ (hpw _ (by unfold ampJ; omega))
  have tO : CO * N1 ^ jO ≤ CO * N ^ ampJ jP jO jI jR jS jp :=
    Nat.mul_le_mul_left _ (hpw _ (by unfold ampJ; omega))
  have tI : CI * N1 ^ jI ≤ CI * N ^ ampJ jP jO jI jR jS jp :=
    Nat.mul_le_mul_left _ (hpw _ (by unfold ampJ; omega))
  have tR : CR * N1 ^ jR ≤ CR * N ^ ampJ jP jO jI jR jS jp :=
    Nat.mul_le_mul_left _ (hpw _ (by unfold ampJ; omega))
  have tS : CS * N1 ^ jS ≤ CS * N ^ ampJ jP jO jI jR jS jp :=
    Nat.mul_le_mul_left _ (hpw _ (by unfold ampJ; omega))
  have tport : ∀ (C e x : ℕ), x ≤ C * N1 ^ e → e * jp ≤ ampJ jP jO jI jR jS jp →
      Cp * (x + 1) ^ jp ≤ Cp * ((C + 1) ^ jp * N ^ ampJ jP jO jI jR jS jp) := by
    intro C e x hx he
    apply Nat.mul_le_mul_left
    have h1 : x + 1 ≤ (C + 1) * N ^ e := by
      have a1 : N1 ^ e ≤ N ^ e := Nat.pow_le_pow_left hN _
      have a2 : 1 ≤ N ^ e := Nat.one_le_pow _ _ hN0
      have a3 : C * N1 ^ e ≤ C * N ^ e := Nat.mul_le_mul_left _ a1
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc (x + 1) ^ jp ≤ ((C + 1) * N ^ e) ^ jp := Nat.pow_le_pow_left h1 _
      _ = (C + 1) ^ jp * N ^ (e * jp) := by rw [mul_pow, ← pow_mul]
      _ ≤ (C + 1) ^ jp * N ^ ampJ jP jO jI jR jS jp :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN0 he)
  have pO := tport CO jO nOv (hnO.trans hlO) (by unfold ampJ; omega)
  have pI := tport CI jI (nIv + K) (hnI.trans hlI) (by unfold ampJ; omega)
  have e1 : nOv + 0 + 0 + 1 = nOv + 1 := by omega
  have e2 : nIv + K + 0 + 1 = nIv + K + 1 := by omega
  unfold ampW ampW21 ampWB ampCW
  rw [e1, e2]
  nlinarith [hlO, hlI, hlen, hk]

/-- The values `D = dimR + s` of a level `i + 1 ≤ J`. -/
theorem DIn_lt {TR TS : LProg} {CR jR CS jS : ℕ}
    (hR : ∀ n p i : ℕ, i ≤ Prm.J n → IsTwin TR 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => [(dimR (Prm.d₀ n) (Prm.s n) i : ℤ)]) (fun _ => CR * (n + p + 1) ^ jR)
      (fun _ => CR * (n + p + 1)))
    (hS : ∀ n p i : ℕ, i ≤ Prm.J n → IsTwin TS 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => [(Prm.s n i : ℤ)]) (fun _ => CS * (n + p + 1) ^ jS) (fun _ => CS * (n + p + 1)))
    {n p i Bc : ℕ} (hQ : i + 1 ≤ Prm.J n)
    (hBc : (CR + jR + 181) * (n + p + 1) + (CS + jS + 181) * (n + p + 1) ≤ Bc) :
    DIn n i < 2 ^ Bc := by
  have hJ := Prm.J_le n
  have h1 := npi_lt (x := dimR (Prm.d₀ n) (Prm.s n) i) (hR n p i (by omega)) (by nlinarith)
  have h2 := npi_lt (x := Prm.s n (i + 1)) (hS n p (i + 1) hQ) (by nlinarith)
  rw [DIn_eq]
  exact lt_of_lt_of_le (add_lt_two_pow h1 h2 (Nat.one_le_iff_ne_zero.2 (by positivity))
    (Nat.one_le_iff_ne_zero.2 (by positivity))) (Nat.pow_le_pow_right (by norm_num) hBc)

theorem gOutT_length (n p i : ℕ) :
    (gOutT n p i).length = nO n p + 0 + Enum.card (LX.LPtA (nO n p) 0) := by
  rw [gOutT_eq]; simp [encL, Enum.labels]; rfl

theorem gInT_length (n p i : ℕ) :
    (gInT n p i).length = nI n p + Prm.K₁ n p + Enum.card (LX.LPtA (nI n p) (Prm.K₁ n p)) := by
  rw [gInT_eq]; simp [encL, Enum.labels]; rfl

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
