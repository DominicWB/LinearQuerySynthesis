import LinearQuerySynthesis.Consistency.UniformQGen.TW16.Run
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`tabP TP R` copies the chain's scalar vector `prmV` to the heap (`TP`, TwinNum's `prmV_twin`), reads
`K₁`, `|TWrX|`, `|PrepA|`, `|LBsA K₁|` from it and computes (22 bindings, slots `tabS`) the run bounds
of the two tables: the tag exchange's card `cMix` (`cMix_eq`), the starts `oBs`, `oPt`, the port test's
size `nW = |TWrX| - K₁` and card `cPt = 46 |TWrX| + 144`; then `R` writes three runs.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP IBC.LP.TW4 IBC.LP.TW16 Elem Elem.GenQ NumL NatW TwinLX TW11 PrepGW

/-! ### The program -/

/-- Three runs over the 27 values of `tabS`. -/
def runs3 (s1 l1 s2 l2 s3 l3 : Atom) : LProg :=
  .seq (runP 27 s1 l1) (.seq (runP 27 s2 l2) (runP 27 s3 l3))

/-- **The table program** over `[n, p]`: `prmV` to the heap, 22 bindings, then `R`. -/
def tabP (TP R : LProg) : LProg :=
  matP 2 (shiftP TP 2 1) <|
  .bind .add (.var 4) (.lit 2) <| .hget (.var 5) <|
  .bind .add (.var 4) (.lit 12) <| .hget (.var 7) <|
  .bind .add (.var 4) (.lit 22) <| .hget (.var 9) <|
  .bind .add (.var 4) (.lit 25) <| .hget (.var 11) <|
  .bind .monus (.var 6) (.lit 8) <|
  .bind .sub (.var 6) (.var 13) <|
  .bind .mul (.lit 42) (.var 14) <|
  .bind .add (.var 15) (.lit 56) <|
  .bind .add (.var 6) (.var 6) <|
  .bind .add (.var 17) (.lit 4) <|
  .bind .mul (.var 16) (.var 18) <|
  .bind .add (.var 19) (.lit 2) <|
  .bind .add (.var 8) (.var 10) <|
  .bind .add (.var 21) (.var 20) <|
  .bind .sub (.var 8) (.var 6) <|
  .bind .add (.var 22) (.var 12) <|
  .bind .mul (.lit 46) (.var 8) <|
  .bind .add (.var 25) (.lit 144) <|
  R

/-- The program of `swT`: the runs `(K₁, K₁)`, `(0, K₁)`, `(oBs, cBs)`. -/
def swTP (TP : LProg) : LProg := tabP TP (runs3 (.var 6) (.var 6) (.lit 0) (.var 6) (.var 22) (.var 12))

/-- The program of `ptT`: the runs `(K₁, nW)`, `(0, K₁)`, `(oPt, cPt)`. -/
def ptTP (TP : LProg) : LProg := tabP TP (runs3 (.var 6) (.var 23) (.lit 0) (.var 6) (.var 24) (.var 26))

noncomputable section

variable (n p : ℕ)

/-- `min 8 K₁`, as the program computes it. -/
def lT : ℕ := Prm.K₁ n p - (Prm.K₁ n p - 8)

/-- **The 27 values of the table program.** -/
def tabS : List Slot :=
  [.val n, .val p, .any, .any, .tab (prmV n p) 0,
    .tab (prmV n p) 2, .val (Prm.K₁ n p),
    .tab (prmV n p) 12, .val (cTW n p),
    .tab (prmV n p) 22, .val (cPrep n p),
    .tab (prmV n p) 25, .val (cBs n p),
    .val ((Prm.K₁ n p - 8 : ℕ) : ℤ), .val (lT n p), .val ((42 * lT n p : ℕ) : ℤ),
    .val ((42 * lT n p + 56 : ℕ) : ℤ), .val ((Prm.K₁ n p + Prm.K₁ n p : ℕ) : ℤ),
    .val ((Prm.K₁ n p + Prm.K₁ n p + 4 : ℕ) : ℤ),
    .val (((42 * lT n p + 56) * (Prm.K₁ n p + Prm.K₁ n p + 4) : ℕ) : ℤ),
    .val (cMix n p), .val ((cTW n p + cPrep n p : ℕ) : ℤ), .val (oBs n p), .val (nW n p),
    .val (oPt n p), .val ((46 * cTW n p : ℕ) : ℤ), .val (cPt n p)]

theorem tabS_length : (tabS n p).length = 27 := rfl

/-! ### The values are small -/

/-- Every value the program computes is at most `64 (|TWrX| + |TPoolX|) + 256`. -/
theorem tab_vals_le :
    Prm.K₁ n p ≤ cTW n p ∧ lT n p ≤ cTW n p ∧ 42 * lT n p + 56 ≤ cTP n p ∧
      Prm.K₁ n p + Prm.K₁ n p + 4 ≤ cTP n p ∧
      (42 * lT n p + 56) * (Prm.K₁ n p + Prm.K₁ n p + 4) ≤ cTP n p ∧ cMix n p ≤ cTP n p ∧
      cPrep n p ≤ cTP n p ∧ cBs n p ≤ cTP n p ∧ cPt n p ≤ cTP n p ∧ nW n p ≤ cTW n p := by
  have hK := K_le_cTW n p
  have hm := cMix_eq n p
  have hT := cTP_eq n p
  have hX : 42 * lT n p + 56 ≤ (42 * lT n p + 56) * (Prm.K₁ n p + Prm.K₁ n p + 4) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hY : Prm.K₁ n p + Prm.K₁ n p + 4 ≤ (42 * lT n p + 56) * (Prm.K₁ n p + Prm.K₁ n p + 4) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have e : (56 + 42 * (Prm.K₁ n p - (Prm.K₁ n p - 8))) * (Prm.K₁ n p + Prm.K₁ n p + 4) =
      (42 * lT n p + 56) * (Prm.K₁ n p + Prm.K₁ n p + 4) := by
    rw [show 56 + 42 * (Prm.K₁ n p - (Prm.K₁ n p - 8)) = 42 * lT n p + 56 by unfold lT; omega]
  rw [e] at hm
  have hW := nW_le_cTW n p
  refine ⟨hK, by unfold lT; omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hW⟩

/-! ### The chain -/

section Chain

variable {TP R : LProg} {CP jP : ℕ} {O : List ℤ} {WR Bc : ℕ}

theorem v_lt {x : ℕ} (hx : x ≤ 64 * (cTW n p + cTP n p) + 256)
    (hV : 64 * (cTW n p + cTP n p) + 256 < 2 ^ Bc) : ((x : ℕ) : ℤ).natAbs < 2 ^ Bc :=
  natAbs_cast_lt (lt_of_le_of_lt hx hV)

/-- **The table program is a twin** when its runs part `R` is one on the slots `tabS`. -/
theorem chain_twin
    (hP : IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1)))
    (hR : IsTwin R 27 (fun ys m => True ∧ SlotsOK (tabS n p) ys m) (fun _ _ => O) (fun _ => WR)
      (fun _ => Bc))
    (hBc : CP * (n + p + 1) ≤ Bc)
    (hV : 64 * (cTW n p + cTP n p) + 256 < 2 ^ Bc) :
    IsTwin (tabP TP R) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => O)
      (fun _ => CP * (n + p + 1) ^ jP + WR + 250) (fun _ => Bc) := by
  obtain ⟨hK, hl, hX, hY, hXY, hMix, hPrep, hBs, hPt, hW⟩ := tab_vals_le n p
  have hm := cMix_eq n p
  have hTW := cTW_eq n p
  have hPtE := cPt_eq n p
  have hTP := cTP_eq n p
  have hoBs : oBs n p = cTW n p + (cPrep n p + cMix n p) := rfl
  have hoPt : oPt n p = cTW n p + (cPrep n p + (cMix n p + cBs n p)) := rfl
  have b26 := twin_bind_val (S := (tabS n p).take 26) .add (a := .var 25) (b := .lit 144)
    (by simp [Atom.WS]) (by simp [Atom.WS]) hR
    (fun ys m _ _ h => by
      have e := slot_val h (j := 25) rfl
      simp only [Atom.ev, Op.app, e, hPtE]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b25 := twin_bind_val (S := (tabS n p).take 25) .mul (a := .lit 46) (b := .var 8)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b26
    (fun ys m _ _ h => by
      have e := slot_val h (j := 8) rfl
      simp only [Atom.ev, Op.app, e]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b24 := twin_bind_val (S := (tabS n p).take 24) .add (a := .var 22) (b := .var 12)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b25
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 22) rfl
      have e2 := slot_val h (j := 12) rfl
      simp only [Atom.ev, Op.app, e1, e2, hoBs, hoPt]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b23 := twin_bind_val (S := (tabS n p).take 23) .sub (a := .var 8) (b := .var 6)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b24
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 8) rfl
      have e2 := slot_val h (j := 6) rfl
      simp only [Atom.ev, Op.app, e1, e2]
      rw [hTW]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b22 := twin_bind_val (S := (tabS n p).take 22) .add (a := .var 21) (b := .var 20)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b23
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 21) rfl
      have e2 := slot_val h (j := 20) rfl
      simp only [Atom.ev, Op.app, e1, e2, hoBs]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b21 := twin_bind_val (S := (tabS n p).take 21) .add (a := .var 8) (b := .var 10)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b22
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 8) rfl
      have e2 := slot_val h (j := 10) rfl
      simp only [Atom.ev, Op.app, e1, e2]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b20 := twin_bind_val (S := (tabS n p).take 20) .add (a := .var 19) (b := .lit 2)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b21
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 19) rfl
      simp only [Atom.ev, Op.app, e1]
      rw [hm]
      have : 56 + 42 * (Prm.K₁ n p - (Prm.K₁ n p - 8)) = 42 * lT n p + 56 := by unfold lT; omega
      rw [this]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b19 := twin_bind_val (S := (tabS n p).take 19) .mul (a := .var 16) (b := .var 18)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b20
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 16) rfl
      have e2 := slot_val h (j := 18) rfl
      simp only [Atom.ev, Op.app, e1, e2]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b18 := twin_bind_val (S := (tabS n p).take 18) .add (a := .var 17) (b := .lit 4)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b19
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 17) rfl
      simp only [Atom.ev, Op.app, e1]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b17 := twin_bind_val (S := (tabS n p).take 17) .add (a := .var 6) (b := .var 6)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b18
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 6) rfl
      simp only [Atom.ev, Op.app, e1]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b16 := twin_bind_val (S := (tabS n p).take 16) .add (a := .var 15) (b := .lit 56)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b17
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 15) rfl
      simp only [Atom.ev, Op.app, e1]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b15 := twin_bind_val (S := (tabS n p).take 15) .mul (a := .lit 42) (b := .var 14)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b16
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 14) rfl
      simp only [Atom.ev, Op.app, e1]; push_cast; ring)
    (v_lt n p (by omega) hV)
  have b14 := twin_bind_val (S := (tabS n p).take 14) .sub (a := .var 6) (b := .var 13)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b15
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 6) rfl
      have e2 := slot_val h (j := 13) rfl
      simp only [Atom.ev, Op.app, e1, e2]
      unfold lT
      omega)
    (v_lt n p (by omega) hV)
  have b13 := twin_bind_val (S := (tabS n p).take 13) .monus (a := .var 6) (b := .lit 8)
    (by simp [Atom.WS]) (by simp [Atom.WS]) b14
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 6) rfl
      simp only [Atom.ev, Op.app, e1]
      rw [max_def]
      split_ifs <;> omega)
    (v_lt n p (by omega) hV)
  have hlen : ∀ c, c < 28 → c < (prmV n p).length := fun c hc => by
    rw [show (prmV n p).length = 28 from rfl]; exact hc
  have b12 := twin_hget_slot (S := (tabS n p).take 12) (s := .val (cBs n p)) (a := .var 11)
    (by simp [Atom.WS]) b13
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 11) rfl (hlen 25 (by norm_num))
      exact ⟨e1.trans (show (prmV n p).getD 25 0 = (cBs n p : ℤ) from rfl), e2⟩)
  have b11 := twin_bind_slot (S := (tabS n p).take 11) (s := .tab (prmV n p) 25) .add
    (a := .var 4) (b := .lit 25) (by simp [Atom.WS]) (by simp [Atom.WS]) b12
    (fun ys m _ _ h => (bind_tab h (j := 4) rfl 25).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le ((bind_tab h (j := 4) rfl 25).2 (hlen 25 (by norm_num)))
      hM.2.2.2.le)
  have b10 := twin_hget_slot (S := (tabS n p).take 10) (s := .val (cPrep n p)) (a := .var 9)
    (by simp [Atom.WS]) b11
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 9) rfl (hlen 22 (by norm_num))
      exact ⟨e1.trans (show (prmV n p).getD 22 0 = (cPrep n p : ℤ) from rfl), e2⟩)
  have b9 := twin_bind_slot (S := (tabS n p).take 9) (s := .tab (prmV n p) 22) .add
    (a := .var 4) (b := .lit 22) (by simp [Atom.WS]) (by simp [Atom.WS]) b10
    (fun ys m _ _ h => (bind_tab h (j := 4) rfl 22).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le ((bind_tab h (j := 4) rfl 22).2 (hlen 22 (by norm_num)))
      hM.2.2.2.le)
  have b8 := twin_hget_slot (S := (tabS n p).take 8) (s := .val (cTW n p)) (a := .var 7)
    (by simp [Atom.WS]) b9
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 7) rfl (hlen 12 (by norm_num))
      exact ⟨e1.trans (show (prmV n p).getD 12 0 = (cTW n p : ℤ) from rfl), e2⟩)
  have b7 := twin_bind_slot (S := (tabS n p).take 7) (s := .tab (prmV n p) 12) .add
    (a := .var 4) (b := .lit 12) (by simp [Atom.WS]) (by simp [Atom.WS]) b8
    (fun ys m _ _ h => (bind_tab h (j := 4) rfl 12).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le ((bind_tab h (j := 4) rfl 12).2 (hlen 12 (by norm_num)))
      hM.2.2.2.le)
  have b6 := twin_hget_slot (S := (tabS n p).take 6) (s := .val (Prm.K₁ n p)) (a := .var 5)
    (by simp [Atom.WS]) b7
    (fun ys m _ _ h => by
      obtain ⟨e1, e2⟩ := hget_tab h (j := 5) rfl (hlen 2 (by norm_num))
      exact ⟨e1.trans (show (prmV n p).getD 2 0 = (Prm.K₁ n p : ℤ) from rfl), e2⟩)
  have b5 := twin_bind_slot (S := (tabS n p).take 5) (s := .tab (prmV n p) 2) .add
    (a := .var 4) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b6
    (fun ys m _ _ h => (bind_tab h (j := 4) rfl 2).1)
    (fun Z ys m _ _ h _ hM => lt_of_lt_of_le ((bind_tab h (j := 4) rfl 2).2 (hlen 2 (by norm_num)))
      hM.2.2.2.le)
  have hT : IsTwin TP 2 (fun ys m => True ∧ SlotsOK ((tabS n p).take 2) ys m) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => Bc) :=
    TW4.IsTwin.monoP hP (fun _ _ _ h => slotsOK_two.1 h.2) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => hBc)
  have b2 := twin_mat_slot hT b5
  refine TW4.IsTwin.monoP b2 (fun xs m _ h => ⟨trivial, slotsOK_two.2 h⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  rw [show (prmV n p).length = 28 from rfl]
  generalize CP * (n + p + 1) ^ jP = A
  clear * -
  omega

/-- **Three runs on the slots `tabS`**, each with its start and length named by a slot (or a literal). -/
theorem runs3_twin {s1 l1 s2 l2 s3 l3 : Atom} {a1 b1 a2 b2 a3 b3 : ℕ}
    (hws : s1.WS 27 ∧ l1.WS 27 ∧ s2.WS 27 ∧ l2.WS 27 ∧ s3.WS 27 ∧ l3.WS 27)
    (hev : ∀ ys m, ys.length = 27 → True ∧ SlotsOK (tabS n p) ys m →
      s1.ev ys = (a1 : ℤ) ∧ l1.ev ys = (b1 : ℤ) ∧ s2.ev ys = (a2 : ℤ) ∧ l2.ev ys = (b2 : ℤ) ∧
        s3.ev ys = (a3 : ℤ) ∧ l3.ev ys = (b3 : ℤ))
    (hfit : a1 + b1 ≤ 2 ^ Bc ∧ a2 + b2 ≤ 2 ^ Bc ∧ a3 + b3 ≤ 2 ^ Bc) :
    IsTwin (runs3 s1 l1 s2 l2 s3 l3) 27 (fun ys m => True ∧ SlotsOK (tabS n p) ys m)
      (fun _ _ => encL (List.range' a1 b1) ++ (encL (List.range' a2 b2) ++ encL (List.range' a3 b3)))
      (fun _ => (2 + b1 * (3 + 2)) + ((2 + b2 * (3 + 2)) + (2 + b3 * (3 + 2)))) (fun _ => Bc) := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hws
  have keep : ∀ (P : LProg) (env : List ℤ) ys m, True ∧ SlotsOK (tabS n p) ys m →
      True ∧ SlotsOK (tabS n p) ys (P.run env m) := fun P env _ _ h => ⟨trivial, slotsOK_run h.2 P env⟩
  have r1 := run_twin (k := 27) (pre := fun ys m => True ∧ SlotsOK (tabS n p) ys m) (Bc := Bc) w1 w2
    (fun ys m hl h => ⟨(hev ys m hl h).1, (hev ys m hl h).2.1⟩)
    (fun ys m i _ h => keep _ _ ys m h) hfit.1
  have r2 := run_twin (k := 27) (pre := fun ys m => True ∧ SlotsOK (tabS n p) ys m) (Bc := Bc) w3 w4
    (fun ys m hl h => ⟨(hev ys m hl h).2.2.1, (hev ys m hl h).2.2.2.1⟩)
    (fun ys m i _ h => keep _ _ ys m h) hfit.2.1
  have r3 := run_twin (k := 27) (pre := fun ys m => True ∧ SlotsOK (tabS n p) ys m) (Bc := Bc) w5 w6
    (fun ys m hl h => ⟨(hev ys m hl h).2.2.2.2.1, (hev ys m hl h).2.2.2.2.2⟩)
    (fun ys m i _ h => keep _ _ ys m h) hfit.2.2
  exact r1.seq (r2.seq r3 (fun xs m _ h => keep _ _ xs m h)) (fun xs m _ h => keep _ _ xs m h)

end Chain

/-! ### The two tables -/

/-- The width of the table twins, from the constants of the `prmV` twin. -/
def tabB (CP jP : ℕ) : ℕ := CP + jP + 10

/-- The values of `prmV` are below `2^((CP + jP + 1)(n + p + 1))`. -/
theorem prmV_lt {TP : LProg} {CP jP : ℕ}
    (hP : IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1))) :
    ∀ x ∈ prmV n p, x.natAbs < 2 ^ ((CP + jP + 1) * (n + p + 1)) := by
  set Z := (CP + jP + 1) * (n + p + 1)
  have hZ1 : CP * (n + p + 1) ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have hZ2 : n + p + 1 ≤ Z := Nat.le_mul_of_pos_left _ (by omega)
  have hZ3 : CP + (n + p + 1) * jP ≤ Z := by
    have : CP ≤ CP * (n + p + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have : (n + p + 1) * jP = jP * (n + p + 1) := Nat.mul_comm _ _
    have : CP * (n + p + 1) + jP * (n + p + 1) ≤ Z := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hlt : ∀ y, y ≤ Z → y < 2 ^ Z := fun y hy => lt_of_le_of_lt hy Nat.lt_two_pow_self
  have hE : EnvB Z [(n : ℤ), (p : ℤ)] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp only [Int.natAbs_natCast] <;> apply hlt <;> omega
  have hW : CP * (n + p + 1) ^ jP < 2 ^ Z :=
    lt_of_lt_of_le (mul_pow_lt CP jP _) (Nat.pow_le_pow_right (by norm_num) hZ3)
  exact (twin_vals hP rfl).2 Z hZ1 hE hW

theorem hV_of {TP : LProg} {CP jP : ℕ}
    (hP : IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1))) :
    64 * (cTW n p + cTP n p) + 256 < 2 ^ (tabB CP jP * (n + p + 1)) := by
  have h1 := getD_lt_of (prmV_lt n p hP) 12
  have h2 := getD_lt_of (prmV_lt n p hP) 13
  rw [show (prmV n p).getD 12 0 = (cTW n p : ℤ) from rfl, Int.natAbs_natCast] at h1
  rw [show (prmV n p).getD 13 0 = (cTP n p : ℤ) from rfl, Int.natAbs_natCast] at h2
  have hZ : (CP + jP + 1) * (n + p + 1) + 9 ≤ tabB CP jP * (n + p + 1) := by
    unfold tabB
    have : 9 ≤ 9 * (n + p + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have e : (CP + jP + 10) * (n + p + 1) = (CP + jP + 1) * (n + p + 1) + 9 * (n + p + 1) := by ring
    omega
  have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hZ
  rw [pow_add] at h3
  generalize 2 ^ ((CP + jP + 1) * (n + p + 1)) = X at h1 h2 h3
  generalize 2 ^ (tabB CP jP * (n + p + 1)) = Y at h3 ⊢
  norm_num at h3
  omega

/-- **The binary exchange's table** from any `prmV` twin, with explicit constants. -/
theorem swT_twin_of {TP : LProg} {CP jP : ℕ}
    (hP : ∀ n p : ℕ, IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1))) (n p : ℕ) :
    IsTwin (swTP TP) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => swT n p)
      (fun _ => (CP + 3000000) * (n + p + 1) ^ (jP + 1)) (fun _ => tabB CP jP * (n + p + 1)) := by
  have hBc : CP * (n + p + 1) ≤ tabB CP jP * (n + p + 1) := Nat.mul_le_mul_right _ (by unfold tabB; omega)
  have hV := hV_of n p (hP n p)
  have hpow : 1 ≤ 2 ^ (tabB CP jP * (n + p + 1)) := Nat.one_le_two_pow
  obtain ⟨hK, -, -, -, -, -, -, hBs, -, -⟩ := tab_vals_le n p
  have hR := runs3_twin n p (s1 := .var 6) (l1 := .var 6) (s2 := .lit 0) (l2 := .var 6) (s3 := .var 22)
    (l3 := .var 12) (a1 := Prm.K₁ n p) (b1 := Prm.K₁ n p) (a2 := 0) (b2 := Prm.K₁ n p) (a3 := oBs n p)
    (b3 := cBs n p) (Bc := tabB CP jP * (n + p + 1))
    (by simp [Atom.WS])
    (fun ys m _ h => by
      have e6 := slot_val h.2 (j := 6) rfl
      have e22 := slot_val h.2 (j := 22) rfl
      have e12 := slot_val h.2 (j := 12) rfl
      exact ⟨e6, e6, by simp [Atom.ev], e6, e22, e12⟩)
    ⟨by omega, by omega, by
      have := cTP_eq n p
      have e : oBs n p = cTW n p + (cPrep n p + cMix n p) := rfl
      omega⟩
  have hC := chain_twin n p (hP n p) hR hBc hV
  have hK' := cTW_le n p
  have hBs' := cBs_eq n p
  refine TW4.IsTwin.monoP hC (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  · rw [swT_eq]; simp only [encL, List.map_append, List.append_assoc]
  · set N := n + p + 1
    have hN : 1 ≤ N := by omega
    have p1 : N ^ jP ≤ N ^ (jP + 1) := Nat.pow_le_pow_right hN (by omega)
    have p2 : N ≤ N ^ (jP + 1) := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ (jP + 1) := Nat.pow_le_pow_right hN (by omega)
    have p3 : CP * N ^ jP ≤ CP * N ^ (jP + 1) := Nat.mul_le_mul_left _ p1
    have p4 : 3000000 * N ≤ 3000000 * N ^ (jP + 1) := Nat.mul_le_mul_left _ p2
    rw [Nat.add_mul]
    omega

/-- **The port test's table** from any `prmV` twin, with explicit constants. -/
theorem ptT_twin_of {TP : LProg} {CP jP : ℕ}
    (hP : ∀ n p : ℕ, IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1))) (n p : ℕ) :
    IsTwin (ptTP TP) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => ptT n p)
      (fun _ => (CP + 3000000) * (n + p + 1) ^ (jP + 1)) (fun _ => tabB CP jP * (n + p + 1)) := by
  have hBc : CP * (n + p + 1) ≤ tabB CP jP * (n + p + 1) := Nat.mul_le_mul_right _ (by unfold tabB; omega)
  have hV := hV_of n p (hP n p)
  have hpow : 1 ≤ 2 ^ (tabB CP jP * (n + p + 1)) := Nat.one_le_two_pow
  obtain ⟨hK, -, -, -, -, -, -, -, hPt, hW⟩ := tab_vals_le n p
  have hTW := cTW_eq n p
  have hR := runs3_twin n p (s1 := .var 6) (l1 := .var 23) (s2 := .lit 0) (l2 := .var 6) (s3 := .var 24)
    (l3 := .var 26) (a1 := Prm.K₁ n p) (b1 := nW n p) (a2 := 0) (b2 := Prm.K₁ n p) (a3 := oPt n p)
    (b3 := cPt n p) (Bc := tabB CP jP * (n + p + 1))
    (by simp [Atom.WS])
    (fun ys m _ h => by
      have e6 := slot_val h.2 (j := 6) rfl
      have e23 := slot_val h.2 (j := 23) rfl
      have e24 := slot_val h.2 (j := 24) rfl
      have e26 := slot_val h.2 (j := 26) rfl
      exact ⟨e6, e23, by simp [Atom.ev], e6, e24, e26⟩)
    ⟨by omega, by omega, by
      have := cTP_eq n p
      have e : oPt n p = cTW n p + (cPrep n p + (cMix n p + cBs n p)) := rfl
      omega⟩
  have hC := chain_twin n p (hP n p) hR hBc hV
  have hK' := cTW_le n p
  have hPtE := cPt_eq n p
  refine TW4.IsTwin.monoP hC (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  · rw [ptT_eq]; simp only [encL, List.map_append, List.append_assoc]
  · set N := n + p + 1
    have hN : 1 ≤ N := by omega
    have p1 : N ^ jP ≤ N ^ (jP + 1) := Nat.pow_le_pow_right hN (by omega)
    have p2 : N ≤ N ^ (jP + 1) := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ (jP + 1) := Nat.pow_le_pow_right hN (by omega)
    have p3 : CP * N ^ jP ≤ CP * N ^ (jP + 1) := Nat.mul_le_mul_left _ p1
    have p4 : 3000000 * N ≤ 3000000 * N ^ (jP + 1) := Nat.mul_le_mul_left _ p2
    rw [Nat.add_mul]
    omega

/-- Auxiliary specification `swT_twin`. -/
theorem swT_twin : NPTwin swT := by
  obtain ⟨TP, CP, jP, hP⟩ := prmV_twin
  exact ⟨swTP TP, CP + 3000000 + tabB CP jP, jP + 1, fun n p =>
    TW4.IsTwin.monoP (swT_twin_of hP n p) (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => Nat.mul_le_mul_right _ (by omega))
      (fun _ _ _ _ => Nat.mul_le_mul_right _ (by omega))⟩

/-- Auxiliary specification `ptT_twin`. -/
theorem ptT_twin : NPTwin ptT := by
  obtain ⟨TP, CP, jP, hP⟩ := prmV_twin
  exact ⟨ptTP TP, CP + 3000000 + tabB CP jP, jP + 1, fun n p =>
    TW4.IsTwin.monoP (ptT_twin_of hP n p) (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => Nat.mul_le_mul_right _ (by omega))
      (fun _ _ _ _ => Nat.mul_le_mul_right _ (by omega))⟩

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
