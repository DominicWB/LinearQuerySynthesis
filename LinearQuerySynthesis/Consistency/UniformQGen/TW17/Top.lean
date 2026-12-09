import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Core2
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`topP Tp Tw Te` over `[n, p, i]`: the scalar vector `prmV n p` (program `Tp`, TwinNum's `prmV_twin`)
copied to the heap, its entries `e_* = estar L`, `K₁`, `nR = fieldDeg n`, `L`, `card WPE` read; `i + 1`;
`card (WRE n p (i + 1))` (program `Tw`, TwinNum's `cardWRE_twin`) copied and read; the offset
`O = rOff n p (i + 1)`; the register sizes `eusL L` (program `Te`, `eus_twin`) copied; then `coreP`.
**`top_twin`**: given the three twins, `topP` writes `encC (coreN e_* O K₁ nR L (eusL L))`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open IBC IBC.LP IBC.LP.TW17 IBC.LP.TW17S Elem SLC TwinRC

/-- **The twin of row T-core5** over `[n, p, i]`, from the twins `Tp` (`prmV`), `Tw` (`card WRE`), `Te`
(`eusL`). -/
def topP (Tp Tw Te : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 10) <| .hget (.var 6) <|
  .bind .add (.var 5) (.lit 2) <| .hget (.var 8) <|
  .bind .add (.var 5) (.lit 9) <| .hget (.var 10) <|
  .bind .add (.var 5) (.lit 1) <| .hget (.var 12) <|
  .bind .add (.var 5) (.lit 15) <| .hget (.var 14) <|
  .bind .add (.var 2) (.lit 1) <|
  matP 17 (shiftP (Tw.call 3 17 [.var 0, .var 1, .var 16]) 17 1) <|
  .hget (.var 19) <|
  .bind .add (.var 20) (.var 15) <|
  matP 22 (shiftP (Te.call 2 22 [.var 0, .var 1]) 22 1) <|
  coreP.call 6 25 [.var 7, .var 9, .var 21, .var 11, .var 13, .var 24]

theorem bind_tab_lit {S : List Slot} {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) {j : ℕ} {t : List ℤ}
    (hs : S.getD j .any = .tab t 0) (c : ℕ) (hc : c < t.length) (Z : ℕ) (hM : MemB Z m) :
    (Slot.tab t c).ok (ys.getD j 0 + (c : ℤ)) m ∧ (ys.getD j 0 + (c : ℤ)).natAbs < 2 ^ Z := by
  obtain ⟨h1, h2⟩ := bind_tab h hs c
  exact ⟨h1, lt_trans (h2 hc) hM.2.2.2⟩

theorem prmV_len (n p : ℕ) : (prmV n p).length = 28 := rfl

section Top

variable (n p i Bc : ℕ) (Tp Tw Te : LProg) (WTp WTw WTe BTp BTw BTe : ℕ)

/-- The output of row T-core5 (by `c5E_eq`, its value). -/
noncomputable abbrev topOut : List ℤ :=
  encC (coreN (estar (Prm.L n p)) (rOff n p (i + 1)) (Prm.K₁ n p) (fieldDeg n) (Prm.L n p) (eusL (Prm.L n p)))

/-- The work of `topP`. -/
def Wtop : ℕ := WTp + WTw + WTe + 7 * Prm.L n p + Wcore (Prm.L n p) (fieldDeg n) (2 * Prm.L n p)
  (estar (Prm.L n p)) + 400

theorem eusL_le (L x : ℕ) (hx : x ∈ eusL L) : x ≤ 2 * L :=
  (List.le_sum_of_mem hx).trans (sum_eusL_le L)

/-! The slots of `topP`, level by level. -/
noncomputable abbrev T0 : List Slot := [.val (n : ℤ), .val (p : ℤ), .val (i : ℤ)]
noncomputable abbrev T1 : List Slot := T0 n p i ++ [.any, .any, .tab (prmV n p) 0]
noncomputable abbrev T2 : List Slot := T1 n p i ++ [.tab (prmV n p) 10]
noncomputable abbrev T3 : List Slot := T2 n p i ++ [.val (estar (Prm.L n p) : ℤ)]
noncomputable abbrev T4 : List Slot := T3 n p i ++ [.tab (prmV n p) 2]
noncomputable abbrev T5 : List Slot := T4 n p i ++ [.val (Prm.K₁ n p : ℤ)]
noncomputable abbrev T6 : List Slot := T5 n p i ++ [.tab (prmV n p) 9]
noncomputable abbrev T7 : List Slot := T6 n p i ++ [.val (fieldDeg n : ℤ)]
noncomputable abbrev T8 : List Slot := T7 n p i ++ [.tab (prmV n p) 1]
noncomputable abbrev T9 : List Slot := T8 n p i ++ [.val (Prm.L n p : ℤ)]
noncomputable abbrev T10 : List Slot := T9 n p i ++ [.tab (prmV n p) 15]
noncomputable abbrev T11 : List Slot := T10 n p i ++ [.val (Enum.card (WPE n p) : ℤ)]
noncomputable abbrev T12 : List Slot := T11 n p i ++ [.val ((i + 1 : ℕ) : ℤ)]
noncomputable abbrev T13 : List Slot :=
  T12 n p i ++ [.any, .any, .tab [(Enum.card (WRE n p (i + 1)) : ℤ)] 0]
noncomputable abbrev T14 : List Slot := T13 n p i ++ [.val (Enum.card (WRE n p (i + 1)) : ℤ)]
noncomputable abbrev T15 : List Slot := T14 n p i ++ [.val (rOff n p (i + 1) : ℤ)]
noncomputable abbrev T16 : List Slot := T15 n p i ++ [.any, .any, .tab (encL (eusL (Prm.L n p))) 0]

/-- Look up a slot of `T0 … T16`. -/
macro "slotEq" : tactic => `(tactic| (simp only [T16, T15, T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3,
  T2, T1, T0, List.cons_append, List.nil_append]; rfl))

/-! The slot lookups (one declaration each). -/

set_option linter.unusedSimpArgs false in
theorem lk16_7 (n p i : ℕ) : (T16 n p i).getD 7 .any = .val (estar (Prm.L n p) : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk16_9 (n p i : ℕ) : (T16 n p i).getD 9 .any = .val (Prm.K₁ n p : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk16_21 (n p i : ℕ) : (T16 n p i).getD 21 .any = .val (rOff n p (i + 1) : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk16_11 (n p i : ℕ) : (T16 n p i).getD 11 .any = .val (fieldDeg n : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk16_13 (n p i : ℕ) : (T16 n p i).getD 13 .any = .val (Prm.L n p : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk16_24 (n p i : ℕ) : (T16 n p i).getD 24 .any = .tab (encL (eusL (Prm.L n p))) 0 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk15_0 (n p i : ℕ) : (T15 n p i).getD 0 .any = .val (n : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk15_1 (n p i : ℕ) : (T15 n p i).getD 1 .any = .val (p : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk14_20 (n p i : ℕ) : (T14 n p i).getD 20 .any = .val (Enum.card (WRE n p (i + 1)) : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk14_15 (n p i : ℕ) : (T14 n p i).getD 15 .any = .val (Enum.card (WPE n p) : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk13_19 (n p i : ℕ) : (T13 n p i).getD 19 .any = .tab [(Enum.card (WRE n p (i + 1)) : ℤ)] 0 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk12_0 (n p i : ℕ) : (T12 n p i).getD 0 .any = .val (n : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk12_1 (n p i : ℕ) : (T12 n p i).getD 1 .any = .val (p : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk12_16 (n p i : ℕ) : (T12 n p i).getD 16 .any = .val ((i + 1 : ℕ) : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk11_2 (n p i : ℕ) : (T11 n p i).getD 2 .any = .val (i : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk10_14 (n p i : ℕ) : (T10 n p i).getD 14 .any = .tab (prmV n p) 15 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk9_5 (n p i : ℕ) : (T9 n p i).getD 5 .any = .tab (prmV n p) 0 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk8_12 (n p i : ℕ) : (T8 n p i).getD 12 .any = .tab (prmV n p) 1 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk7_5 (n p i : ℕ) : (T7 n p i).getD 5 .any = .tab (prmV n p) 0 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk6_10 (n p i : ℕ) : (T6 n p i).getD 10 .any = .tab (prmV n p) 9 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk5_5 (n p i : ℕ) : (T5 n p i).getD 5 .any = .tab (prmV n p) 0 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk4_8 (n p i : ℕ) : (T4 n p i).getD 8 .any = .tab (prmV n p) 2 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk3_5 (n p i : ℕ) : (T3 n p i).getD 5 .any = .tab (prmV n p) 0 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk2_6 (n p i : ℕ) : (T2 n p i).getD 6 .any = .tab (prmV n p) 10 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk1_5 (n p i : ℕ) : (T1 n p i).getD 5 .any = .tab (prmV n p) 0 := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk0_0 (n p i : ℕ) : (T0 n p i).getD 0 .any = .val (n : ℤ) := by slotEq

set_option linter.unusedSimpArgs false in
theorem lk0_1 (n p i : ℕ) : (T0 n p i).getD 1 .any = .val (p : ℤ) := by slotEq

set_option maxHeartbeats 1000000 in
theorem top_twin
    (hTp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p) (fun _ => WTp) (fun _ => BTp))
    (hTw : IsTwin Tw 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), ((i + 1 : ℕ) : ℤ)])
      (fun _ _ => [(Enum.card (WRE n p (i + 1)) : ℤ)]) (fun _ => WTw) (fun _ => BTw))
    (hTe : IsTwin Te 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => encL (eusL (Prm.L n p)))
      (fun _ => WTe) (fun _ => BTe))
    (hBp : BTp ≤ Bc) (hBw : BTw ≤ Bc) (hBe : BTe ≤ Bc) (hB9 : 900 ≤ Bc) (hi1 : i + 1 < 2 ^ Bc)
    (hO : rOff n p (i + 1) < 2 ^ Bc)
    (hVC : 64 * (VC (estar (Prm.L n p)) (Prm.K₁ n p) (rOff n p (i + 1)) (fieldDeg n) (Prm.L n p)
      (2 * Prm.L n p) + 1) ≤ 2 ^ Bc) :
    IsTwin (topP Tp Tw Te) 3 (fun xs m => True ∧ SlotsOK (T0 n p i) xs m)
      (fun _ _ => topOut n p i) (fun _ => Wtop n p WTp WTw WTe) (fun _ => Bc) := by
  have h5 : 5 ≤ Bc := by omega
  have hZ : ∀ Z, Bc ≤ Z → 2 ^ Bc ≤ 2 ^ Z := fun Z h => Nat.pow_le_pow_right (by norm_num) h
  -- the grid
  have hcore := TW17S.IsTwin.exists (α := ℕ) fun aE => core_twin (estar (Prm.L n p)) (Prm.K₁ n p)
    (rOff n p (i + 1)) (fieldDeg n) (Prm.L n p) aE Bc (2 * Prm.L n p) (eusL (Prm.L n p)) (by simp [eusL])
    (eusL_le (Prm.L n p)) hB9 hVC
  have t16 := twin_call_slot (Q := True) (S := T16 n p i) (d := 25) hcore
    (args := [.var 7, .var 9, .var 21, .var 11, .var 13, .var 24]) rfl (by simp [Atom.WS])
    (fun ys mem _ _ hS => by
      have v7 : ys.getD 7 0 = (estar (Prm.L n p) : ℤ) := slot_val hS (lk16_7 n p i)
      have v9 : ys.getD 9 0 = (Prm.K₁ n p : ℤ) := slot_val hS (lk16_9 n p i)
      have v21 : ys.getD 21 0 = (rOff n p (i + 1) : ℤ) := slot_val hS (lk16_21 n p i)
      have v11 : ys.getD 11 0 = (fieldDeg n : ℤ) := slot_val hS (lk16_11 n p i)
      have v13 : ys.getD 13 0 = (Prm.L n p : ℤ) := slot_val hS (lk16_13 n p i)
      obtain ⟨a, e24, hA⟩ := slot_tab hS (j := 24) (c := 0) (t := encL (eusL (Prm.L n p))) (lk16_24 n p i)
      refine ⟨a, ?_, hA⟩
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, v7, v9, v21, v11, v13, e24, Nat.add_zero])
    le_rfl (by simp [Atom.lmax]) h5
  -- the register sizes
  have hTe' := twin_call_slot (Q := True) (S := T15 n p i) (d := 22) hTe (args := [.var 0, .var 1]) rfl
    (by simp [Atom.WS])
    (fun ys mem _ _ hS => by
      have v0 : ys.getD 0 0 = (n : ℤ) := slot_val hS (lk15_0 n p i)
      have v1 : ys.getD 1 0 = (p : ℤ) := slot_val hS (lk15_1 n p i)
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, v0, v1])
    hBe (by simp [Atom.lmax]) h5
  have t15 := twin_mat_slot hTe' t16
  -- the offset O
  have t14 := twin_bind_slot (s := .val (rOff n p (i + 1) : ℤ)) .add (a := .var 20) (b := .var 15)
    (show 20 < 21 by omega) (show 15 < 21 by omega) t15
    (fun ys mem _ _ hS => by
      have v20 : ys.getD 20 0 = (Enum.card (WRE n p (i + 1)) : ℤ) := slot_val hS (lk14_20 n p i)
      have v15 : ys.getD 15 0 = (Enum.card (WPE n p) : ℤ) := slot_val hS (lk14_15 n p i)
      show _ = _
      simp only [Atom.ev, Op.app, v20, v15, rOff]
      push_cast
      rfl)
    (fun Z ys mem _ _ hS hBZ _ => by
      have v20 : ys.getD 20 0 = (Enum.card (WRE n p (i + 1)) : ℤ) := slot_val hS (lk14_20 n p i)
      have v15 : ys.getD 15 0 = (Enum.card (WPE n p) : ℤ) := slot_val hS (lk14_15 n p i)
      simp only [Atom.ev, Op.app, v20, v15]
      have : ((Enum.card (WRE n p (i + 1)) : ℤ) + (Enum.card (WPE n p) : ℤ)) = ((rOff n p (i + 1) : ℕ) : ℤ) := by
        simp [rOff]
      rw [this, Int.natAbs_natCast]
      exact lt_of_lt_of_le hO (hZ Z hBZ))
  have t13 := twin_hget_slot (s := .val (Enum.card (WRE n p (i + 1)) : ℤ)) (a := .var 19)
    (show 19 < 20 by omega) t14
    (fun ys mem _ _ hS => by
      obtain ⟨g, hg⟩ := hget_tab hS (j := 19) (c := 0) (t := [(Enum.card (WRE n p (i + 1)) : ℤ)]) (lk13_19 n p i)
        (by simp)
      exact ⟨by rw [Atom.ev, g]; rfl, by rw [Atom.ev]; exact hg⟩)
  have hTw' := twin_call_slot (Q := True) (S := T12 n p i) (d := 17) hTw (args := [.var 0, .var 1, .var 16])
    rfl (by simp [Atom.WS])
    (fun ys mem _ _ hS => by
      have v0 : ys.getD 0 0 = (n : ℤ) := slot_val hS (lk12_0 n p i)
      have v1 : ys.getD 1 0 = (p : ℤ) := slot_val hS (lk12_1 n p i)
      have v16 : ys.getD 16 0 = ((i + 1 : ℕ) : ℤ) := slot_val hS (lk12_16 n p i)
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, v0, v1, v16])
    hBw (by simp [Atom.lmax]) h5
  have t12 := twin_mat_slot hTw' t13
  -- i + 1
  have t11 := twin_bind_slot (s := .val ((i + 1 : ℕ) : ℤ)) .add (a := .var 2) (b := .lit 1)
    (show 2 < 16 by omega) trivial t12
    (fun ys mem _ _ hS => by
      have v2 : ys.getD 2 0 = (i : ℤ) := slot_val hS (lk11_2 n p i)
      show _ = _
      simp only [Atom.ev, Op.app, v2]
      push_cast
      rfl)
    (fun Z ys mem _ _ hS hBZ _ => by
      have v2 : ys.getD 2 0 = (i : ℤ) := slot_val hS (lk11_2 n p i)
      simp only [Atom.ev, Op.app, v2]
      have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
      rw [this]
      exact lt_of_lt_of_le hi1 (hZ Z hBZ))
  -- the entries of prmV
  have hget_prm : ∀ (k : ℕ) (S : List Slot) (j c : ℕ) (v : ℤ) (body : LProg) {out : List ℤ → Mem → List ℤ}
      {W : ℕ}, (S.getD j .any = .tab (prmV n p) c) → c < 28 → (prmV n p).getD c 0 = v →
      IsTwin body (k + 1) (fun ys m => True ∧ SlotsOK (S ++ [.val v]) ys m) out (fun _ => W) (fun _ => Bc) →
      j < k → IsTwin (.hget (.var j) body) k (fun ys m => True ∧ SlotsOK S ys m)
        (fun ys m => out (ys ++ [m.heap.getD ((Atom.var j).ev ys).toNat 0]) m) (fun _ => 2 + W) (fun _ => Bc) := by
    intro k S j c v body out W hs hc hv hb hj
    refine twin_hget_slot (s := .val v) hj hb fun ys mem _ _ hS => ?_
    obtain ⟨g, hg⟩ := hget_tab hS (j := j) (c := c) (t := prmV n p) hs (by rw [prmV_len]; exact hc)
    exact ⟨by rw [Atom.ev, g, hv]; rfl, by rw [Atom.ev]; exact hg⟩
  have bind_prm : ∀ (k : ℕ) (S : List Slot) (c : ℕ) (body : LProg) {out : List ℤ → Mem → List ℤ} {W : ℕ},
      (S.getD 5 .any = .tab (prmV n p) 0) → c < 28 → 5 < k →
      IsTwin body (k + 1) (fun ys m => True ∧ SlotsOK (S ++ [.tab (prmV n p) c]) ys m) out (fun _ => W)
        (fun _ => Bc) →
      IsTwin (.bind .add (.var 5) (.lit (c : ℤ)) body) k (fun ys m => True ∧ SlotsOK S ys m)
        (fun ys m => out (ys ++ [Op.app .add ((Atom.var 5).ev ys) ((Atom.lit (c : ℤ)).ev ys)]) m)
        (fun _ => 1 + W) (fun _ => Bc) := by
    intro k S c body out W hs hc hk hb
    refine twin_bind_slot (s := .tab (prmV n p) c) .add (show 5 < k from hk) trivial hb ?_ ?_
    · intro ys mem _ _ hS
      have h1 := (bind_tab hS hs c).1
      simpa [Atom.ev, Op.app] using h1
    · intro Z ys mem _ _ hS _ hM
      have h1 := (bind_tab_lit hS hs c (by rw [prmV_len]; exact hc) Z hM).2
      simpa [Atom.ev, Op.app] using h1
  have t10 := hget_prm 15 (T10 n p i) 14 15 (Enum.card (WPE n p) : ℤ) _ (lk10_14 n p i) (by norm_num) rfl t11
    (by norm_num)
  have t9 := bind_prm 14 (T9 n p i) 15 _ (lk9_5 n p i) (by norm_num) (by norm_num) t10
  have t8 := hget_prm 13 (T8 n p i) 12 1 (Prm.L n p : ℤ) _ (lk8_12 n p i) (by norm_num) rfl t9 (by norm_num)
  have t7 := bind_prm 12 (T7 n p i) 1 _ (lk7_5 n p i) (by norm_num) (by norm_num) t8
  have t6 := hget_prm 11 (T6 n p i) 10 9 (fieldDeg n : ℤ) _ (lk6_10 n p i) (by norm_num) rfl t7 (by norm_num)
  have t5 := bind_prm 10 (T5 n p i) 9 _ (lk5_5 n p i) (by norm_num) (by norm_num) t6
  have t4 := hget_prm 9 (T4 n p i) 8 2 (Prm.K₁ n p : ℤ) _ (lk4_8 n p i) (by norm_num) rfl t5 (by norm_num)
  have t3 := bind_prm 8 (T3 n p i) 2 _ (lk3_5 n p i) (by norm_num) (by norm_num) t4
  have t2 := hget_prm 7 (T2 n p i) 6 10 (estar (Prm.L n p) : ℤ) _ (lk2_6 n p i) (by norm_num) rfl t3 (by norm_num)
  have t1 := bind_prm 6 (T1 n p i) 10 _ (lk1_5 n p i) (by norm_num) (by norm_num) t2
  -- prmV
  have hTp' := twin_call_slot (Q := True) (S := T0 n p i) (d := 3) hTp (args := [.var 0, .var 1]) rfl
    (by simp [Atom.WS])
    (fun ys mem _ _ hS => by
      have v0 : ys.getD 0 0 = (n : ℤ) := slot_val hS (lk0_0 n p i)
      have v1 : ys.getD 1 0 = (p : ℤ) := slot_val hS (lk0_1 n p i)
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, v0, v1])
    hBp (by simp [Atom.lmax]) h5
  have t0 := twin_mat_slot hTp' t1
  refine t0.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => le_rfl)
  simp only [prmV_len, Wtop, encL, List.length_map, eusL, List.length_range, List.length_cons, List.length_nil]
  omega

end Top

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
