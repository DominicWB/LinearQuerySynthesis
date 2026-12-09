import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafCol

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `offP`, **`off_twinG`**: `prtOff` from TwinNum Iface4's table `ptOff` and TwinRC's `onWs_twin` (the
  word `[H]` written as a one-atom template; the number of wires read off the table's length);
* `flipP`, **`flip_twinG`**: `prtFlip`, the six gates `H T T T T H` on the flag's number (entry `2` of
  Iface4's `ptScal`);
* **`partsOff`**, **`partsFlip`**: `partsOf prtOff`, `partsOf prtFlip`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem qQ_le_lin (n p : ℕ) : Prm.qQ n p ≤ 1000 * (n + p + 1) := by
  have h1 := Elem.K₁_le_lin n p
  have h2 := Elem.D_le_lin n p
  have h3 := Elem.L_le_lin n p
  unfold Prm.qQ
  omega

/-! ### The offset Hadamards -/

/-- The offset Hadamards: the table of the offset wires, the word `[H]`, `onWs`. -/
def offP (Tt To : LProg) : LProg :=
  matP 3 (shiftP (Tt.call 3 3 [.var 0, .var 1, .var 2]) 3 1) <|
  matP 6 (shiftP ((outsP [.lit 0]).call 0 6 []) 6 1) <|
  To.call 4 9 [.var 3, .var 5, .var 8, .var 6]

theorem off_twinG {K₁ q Kh r β : ℕ} {WT : Type} [Fintype WT] [DecidableEq WT]
    (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ) {n p i J Wt B Co : ℕ} {Tt To : LProg}
    (hB : Co + 10 ≤ B)
    (hT : IsTwin Tt 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptOff K₁ q Kh r β WT ν) (fun _ => Wt) (fun _ => B))
    (hO : ∀ (k : ℕ) (w : List OG) (ρ : Fin k → ℕ) (aT aW : ℕ),
      IsTwin To 4 (fun xs m => xs = [(k : ℤ), (aT : ℤ), (aW : ℤ), (w.length : ℤ)] ∧
        HeapAt m aT (encL (List.ofFn ρ)) ∧ HeapAt m aW (encOGL w))
      (fun _ _ => encC (ECirc.map ρ (onWs fun _ : Fin k => w)))
      (fun _ => Co * ((k + 1) * (w.length + 1))) (fun _ => Co)) :
    ∃ W, W ≤ 8 * Wt + 2 * Co * (q + 1) + 100 ∧ IsTwin (offP Tt To) 3
      (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => prtOff K₁ q Kh r β WT ν) (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have hH : IsTwin (outsP [.lit 0]) 0 (fun xs m => xs = [] ∧ (fun _ => True) m) (fun _ _ => encOGL [OG.H])
      (fun _ => 2 * [Atom.lit 0].length) (fun _ => B) :=
    outs_K [.lit 0] (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ)) rfl
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold offP
    exact mat_A (by stab) (call_A hT (atoms_ws (by rfl)) (fun _ hq => hq) B le_rfl
      (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))) fun hTa =>
    mat_A (by stab) (call_A hH (args := []) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))) fun hWa =>
    call_A (mono_K (hO q [OG.H] (fun j => ν (Sum.inl (pOffW WT (ppW K₁ q Kh r β) j))) hTa hWa) le_rfl
        (by omega)) (atoms_ws (by rfl)) (fun _ hq => ⟨hq.1.2, hq.2⟩) B le_rfl
      (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
      (hv := by evs; simp [ptOff, encL, encOGL])
  case bound =>
    simp only [List.length_cons, List.length_nil]
    nlinarith

/-! ### The flag flip -/

/-- The flag flip: the number of the flag (`ptScal` entry `2`), then the six gates. -/
def flipP (Tt : LProg) : LProg :=
  matP 3 (shiftP (Tt.call 3 3 [.var 0, .var 1, .var 2]) 3 1) <|
  .bind .add (.var 5) (.lit 2) <| .hget (.var 6) <|
  outsP [.lit 0, .var 7, .lit 0, .lit 1, .var 7, .lit 0, .lit 1, .var 7, .lit 0, .lit 1, .var 7, .lit 0,
    .lit 1, .var 7, .lit 0, .lit 0, .var 7, .lit 0]

theorem prtFlip_eq {K₁ q Kh r β : ℕ} {WT : Type} [Fintype WT] [DecidableEq WT]
    (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ) :
    prtFlip K₁ q Kh r β WT ν =
      let w : ℤ := (ν (Sum.inl (pFlagW WT (ppW K₁ q Kh r β) (P := PrepA K₁ q Kh r β) 0)) : ℤ)
      [0, w, 0, 1, w, 0, 1, w, 0, 1, w, 0, 1, w, 0, 0, w, 0] := by
  simp [prtFlip, PrepGW.flipC, xW, ECirc.map, EG.map, encC, IBC.LP.encG]

theorem flip_twinG {K₁ q Kh r β : ℕ} {WT : Type} [Fintype WT] [DecidableEq WT]
    (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ) {n p i J Wt B : ℕ} {Tt : LProg}
    (hB : 5 ≤ B)
    (hT : IsTwin Tt 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptScal K₁ q Kh r β WT ν) (fun _ => Wt) (fun _ => B)) :
    ∃ W, W ≤ 8 * Wt + 100 ∧ IsTwin (flipP Tt) 3
      (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => prtFlip K₁ q Kh r β WT ν) (fun _ => W) (fun _ => B) := by
  have hl : 2 < (ptScal K₁ q Kh r β WT ν).length := by simp [ptScal]
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold flipP
    rw [prtFlip_eq]
    exact mat_A (by stab) (call_A hT (atoms_ws (by rfl)) (fun _ hq => hq) B le_rfl
      (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))) fun hS =>
    bind_A (x := ((hS + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hl hM) <|
    hget_A (A := hS + 2) (x := (ν (Sum.inl (pFlagW WT (ppW K₁ q Kh r β) (P := PrepA K₁ q Kh r β) 0)) : ℤ))
      (ws_var (by norm_num)) (fun m hq => heapAt_read hq.2 hl (by simp [ptScal])) <|
    outs_K _ (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ)) (by evx)
  case bound =>
    simp only [List.length_cons, List.length_nil]
    omega

/-! ### The column and row twins -/

theorem partsOff : partsOf prtOff := by
  obtain ⟨⟨Tc, Cc, jc, hTc⟩, ⟨Tr, Cr, jr, hTr⟩⟩ := TW11.ptOff_twin
  obtain ⟨To, Co, hO⟩ := onWs_twin
  constructor
  · refine ⟨offP Tc To, 8 * Cc + 2002 * Co + 200, jc + 1, fun n p i => ?_⟩
    have hN1 : 1 ≤ n + p + 1 := by omega
    have hq := qQ_le_lin n p
    obtain ⟨W, hW, hT⟩ := off_twinG (νc n p i) (n := n) (p := p) (i := i) (J := Prm.J n)
      (B := (8 * Cc + 2002 * Co + 200) * (n + p + 1)) (Co := Co) (by nlinarith)
      (tab_mono (by omega) (hTc n p i) (hTc 0 0 0 (Nat.zero_le _)).ws) hO
    refine mono_K hT ?_ le_rfl
    have e1 : (n + p + 1) ^ jc ≤ (n + p + 1) ^ (jc + 1) := pow_mono_le hN1 (by omega)
    have e2 : n + p + 1 ≤ (n + p + 1) ^ (jc + 1) := by
      calc n + p + 1 = (n + p + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + p + 1) ^ (jc + 1) := pow_mono_le hN1 (by omega)
    have e3 : 1 ≤ (n + p + 1) ^ (jc + 1) := Nat.one_le_pow _ _ hN1
    have h1 := Nat.mul_le_mul_left Cc e1
    have h2 : Co * (Prm.qQ n p + 1) ≤ Co * (1001 * (n + p + 1) ^ (jc + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : (8 * Cc + 2002 * Co + 200) * (n + p + 1) ^ (jc + 1) = 8 * (Cc * (n + p + 1) ^ (jc + 1)) +
        2002 * (Co * (n + p + 1) ^ (jc + 1)) + 200 * (n + p + 1) ^ (jc + 1) := by ring
    have e' : Co * (1001 * (n + p + 1) ^ (jc + 1)) = 1001 * (Co * (n + p + 1) ^ (jc + 1)) := by ring
    rw [e]
    rw [e'] at h2
    have : 2 * Co * (Prm.qQ n p + 1) = 2 * (Co * (Prm.qQ n p + 1)) := by ring
    omega
  · refine ⟨offP Tr To, 8 * Cr + 2002 * Co + 200, jr + 1, fun n p i => ?_⟩
    have hN1 : 1 ≤ n + p + 1 := by omega
    have hq := qQ_le_lin n p
    obtain ⟨W, hW, hT⟩ := off_twinG (νr n p i) (n := n) (p := p) (i := i) (J := Prm.J n)
      (B := (8 * Cr + 2002 * Co + 200) * (n + p + 1)) (Co := Co) (by nlinarith)
      (tab_mono (by omega) (hTr n p i) (hTr 0 0 0 (Nat.zero_le _)).ws) hO
    refine mono_K hT ?_ le_rfl
    have e1 : (n + p + 1) ^ jr ≤ (n + p + 1) ^ (jr + 1) := pow_mono_le hN1 (by omega)
    have e2 : n + p + 1 ≤ (n + p + 1) ^ (jr + 1) := by
      calc n + p + 1 = (n + p + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + p + 1) ^ (jr + 1) := pow_mono_le hN1 (by omega)
    have e3 : 1 ≤ (n + p + 1) ^ (jr + 1) := Nat.one_le_pow _ _ hN1
    have h1 := Nat.mul_le_mul_left Cr e1
    have h2 : Co * (Prm.qQ n p + 1) ≤ Co * (1001 * (n + p + 1) ^ (jr + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : (8 * Cr + 2002 * Co + 200) * (n + p + 1) ^ (jr + 1) = 8 * (Cr * (n + p + 1) ^ (jr + 1)) +
        2002 * (Co * (n + p + 1) ^ (jr + 1)) + 200 * (n + p + 1) ^ (jr + 1) := by ring
    have e' : Co * (1001 * (n + p + 1) ^ (jr + 1)) = 1001 * (Co * (n + p + 1) ^ (jr + 1)) := by ring
    rw [e]
    rw [e'] at h2
    have : 2 * Co * (Prm.qQ n p + 1) = 2 * (Co * (Prm.qQ n p + 1)) := by ring
    omega

theorem partsFlip : partsOf prtFlip := by
  obtain ⟨⟨Tc, Cc, jc, hTc⟩, ⟨Tr, Cr, jr, hTr⟩⟩ := TW11.ptScal_twin
  constructor
  · refine ⟨flipP Tc, 8 * Cc + 200, jc, fun n p i => ?_⟩
    have hN1 : 1 ≤ n + p + 1 := by omega
    obtain ⟨W, hW, hT⟩ := flip_twinG (νc n p i) (n := n) (p := p) (i := i) (J := Prm.J n)
      (B := (8 * Cc + 200) * (n + p + 1)) (by nlinarith)
      (tab_mono (by omega) (hTc n p i) (hTc 0 0 0 (Nat.zero_le _)).ws)
    refine mono_K hT ?_ le_rfl
    have e3 : 1 ≤ (n + p + 1) ^ jc := Nat.one_le_pow _ _ hN1
    nlinarith
  · refine ⟨flipP Tr, 8 * Cr + 200, jr, fun n p i => ?_⟩
    have hN1 : 1 ≤ n + p + 1 := by omega
    obtain ⟨W, hW, hT⟩ := flip_twinG (νr n p i) (n := n) (p := p) (i := i) (J := Prm.J n)
      (B := (8 * Cr + 200) * (n + p + 1)) (by nlinarith)
      (tab_mono (by omega) (hTr n p i) (hTr 0 0 0 (Nat.zero_le _)).ws)
    refine mono_K hT ?_ le_rfl
    have e3 : 1 ≤ (n + p + 1) ^ jr := Nat.one_le_pow _ _ hN1
    nlinarith

end GenA2

end RS

end Refined

end LinearQuerySynthesis
