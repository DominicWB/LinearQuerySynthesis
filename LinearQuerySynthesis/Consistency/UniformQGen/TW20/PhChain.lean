import LinearQuerySynthesis.Consistency.UniformQGen.TW20.ActDefs

set_option autoImplicit false
set_option synthInstance.maxSize 262144
set_option synthInstance.maxHeartbeats 1000000

/-!
* `phOw_twin`: the output map `phO r` written (`oP`);
* `phP`: the program; **`ph_chainG`**: its twin for any tables and called twins, writing
  `prtPh K₁ q Kh r β WT ν` (`prtPh_eq`: the Bennett circuit, the round `PK.ph`, the Bennett circuit).

Variables of `phP` (levels): `0 n, 1 p, 2 i`; `3 4 5` the copy of `prmV`; `7 r`, `8 r + 1`; `9 10 11` the
let-program `phProg r` (112 atoms); `12 13 14` the output map; `15`–`36` the tables `ptPhD`, `ptPhP`,
`ptPhW`, `ptPo`, `ptScal` (`30`: the default wire's number), `ptRwC`, `ptRwG`; `37 Wd`, `38 K`, `40 m`,
`42 G`; then the calls of the Bennett twin, the round twin and the Bennett twin at depth `43`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW20

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW NatW CopyW

theorem phOw_twin (r B : ℕ) (hB : 5 ≤ B) :
    IsTwin (oP 4 9 6 11) 2 (fun xs _ => xs = [((r + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (PrepGW.phO r)))
      (fun _ => 2 + (r + 1) * (4 + 2) + (2 + (r + 1) * (4 + 2) + 8)) (fun _ => B) :=
  (oP_twin 4 9 6 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (r + 1) B hB).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => by rw [encPr_o4 4 9 6 11 r (PrepGW.phO r) (phO_o4 r)])
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- The arguments of the Bennett twin. -/
def phBenArgs : List Atom :=
  [.var 37, .var 38, .lit 2, .var 40, .var 42, .var 30, .var 17, .var 20, .var 23, .var 26, .var 11, .var 9,
    .var 14]

/-- **The phase gate's program.** -/
def phP (Tp TD TP TW TO TS TC TG TB TR : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 6) <| .hget (.var 6) <|
  .bind .add (.var 7) (.lit 1) <|
  matP 9 (shiftP ((outsP phAtoms).call 1 9 [.var 8]) 9 1) <|
  matP 12 (shiftP ((oP 4 9 6 11).call 2 12 [.var 8, .var 8]) 12 1) <|
  matP 15 (shiftP (TD.call 3 15 [.var 0, .var 1, .var 2]) 15 1) <|
  matP 18 (shiftP (TP.call 3 18 [.var 0, .var 1, .var 2]) 18 1) <|
  matP 21 (shiftP (TW.call 3 21 [.var 0, .var 1, .var 2]) 21 1) <|
  matP 24 (shiftP (TO.call 3 24 [.var 0, .var 1, .var 2]) 24 1) <|
  matP 27 (shiftP (TS.call 3 27 [.var 0, .var 1, .var 2]) 27 1) <|
  .hget (.var 29) <|
  matP 31 (shiftP (TC.call 3 31 [.var 0, .var 1, .var 2]) 31 1) <|
  matP 34 (shiftP (TG.call 3 34 [.var 0, .var 1, .var 2]) 34 1) <|
  .bind .add (.var 7) (.lit 4) <|
  .bind .add (.var 7) (.lit 2) <|
  .bind .mul (.var 7) (.lit 2) <|
  .bind .add (.var 39) (.lit 4) <|
  .bind .mul (.var 37) (.lit 48) <|
  .bind .add (.var 41) (.lit 2) <|
  .seq (TB.call 13 43 phBenArgs) (.seq (TR.call 4 43 [.var 7, .lit 2, .var 33, .var 36]) (TB.call 13 43 phBenArgs))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The phase gate's twin**, for any tables and called twins. -/
theorem ph_chainG {Tp TD TP TW TO TS TC TG TB TR : LProg} {CB jB CR : ℕ} {K₁ q Kh r β : ℕ}
    {WT : Type} [Fintype WT] [DecidableEq WT] (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ)
    (n p i J : ℕ) (vP : List ℤ) (hvP6 : vP.getD 6 0 = (r : ℤ))
    (hvPl : 6 < vP.length) {Wp WD WP WW WO WS WC WG B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp) (fun _ => B))
    (hD : IsTwin TD 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptPhD K₁ q Kh r β WT ν) (fun _ => WD) (fun _ => B))
    (hP : IsTwin TP 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptPhP K₁ q Kh r β WT ν) (fun _ => WP) (fun _ => B))
    (hW : IsTwin TW 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptPhW K₁ q Kh r β WT ν) (fun _ => WW) (fun _ => B))
    (hO : IsTwin TO 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptPo K₁ q Kh r β WT ν) (fun _ => WO) (fun _ => B))
    (hS : IsTwin TS 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptScal K₁ q Kh r β WT ν) (fun _ => WS) (fun _ => B))
    (hC : IsTwin TC 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptRwC K₁ q Kh r β WT ν) (fun _ => WC) (fun _ => B))
    (hG : IsTwin TG 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptRwG K₁ q Kh r β WT ν) (fun _ => WG) (fun _ => B))
    (hinj : i + 1 ≤ J → Function.Injective ν)
    (hB : BenT TB CB jB) (hR : RndT TR CR) (hCB : CB ≤ B) (hCR : CR ≤ B) (hBv : 1000 * (r + 1) ≤ B) :
    ∃ W : ℕ, W ≤ 8 * (Wp + WD + WP + WW + WO + WS + WC + WG) +
        2 * (CB * (2 * (r + 4) + (r + 4) + (2 * r + 4) + gPh r + (encLEs (PrepGW.phProg r)).length + 1) ^ jB) +
        CR * (r + 1) + 100 * r + 20000 ∧
      IsTwin (phP Tp TD TP TW TO TS TC TG TB TR) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
        (fun _ _ => prtPh K₁ q Kh r β WT ν) (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hSl : 0 < (ptScal K₁ q Kh r β WT ν).length := by simp [ptScal]
  have hGp : gPh r = 2 + 48 * (r + 4) := rfl
  rw [prtPh_eq]
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold phP
    exact mat_A (by stab) (call_A hp (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hPa =>
    -- 6, 7: r; 8: r + 1
    bind_A (x := ((hPa + 6 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvPl hM) <|
    hget_A (A := hPa + 6) (x := (r : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvPl hvP6) <|
    bind_A (x := ((r + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    -- 9 10 11: the let-program; 12 13 14: the output map
    mat_A (by stab) (call_A (phT_twin r B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (litH _ (by rfl))) fun hXa =>
    mat_A (by stab) (call_A (phOw_twin r B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (litH _ (by rfl))) fun hQa =>
    -- 15 … 36: the tables
    mat_A (by stab) (call_A hD (atoms_ws (by rfl)) (fun m hq => hq.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hDa =>
    mat_A (by stab) (call_A hP (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hPd =>
    mat_A (by stab) (call_A hW (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hWk =>
    mat_A (by stab) (call_A hO (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1.1) B le_rfl
      (litH _ (by rfl))) fun hOa =>
    mat_A (by stab) (call_A hS (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1.1.1) B le_rfl
      (litH _ (by rfl))) fun hSa =>
    hget_A (A := hSa) (x := ((ν dfltW : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read (j := 0) hq.2 hSl rfl) <|
    mat_A (by stab) (call_A hC (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1.1.1.1) B le_rfl
      (litH _ (by rfl))) fun hCa =>
    mat_A (by stab) (call_A hG (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1.1.1.1.1) B le_rfl
      (litH _ (by rfl))) fun hGa =>
    -- 37 Wd, 38 K, 40 m, 42 G
    bind_A (x := ((r + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((r + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((r * 2 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((2 * r + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((r + 4) * 48 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((gPh r : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by rw [hGp]; omega) hZ)
      (hx := by evs; rw [hGp]; push_cast; ring) <|
    -- the Bennett circuit, the round, the Bennett circuit
    seqK (by stab)
      (call_A (hB (XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β)) (r + 4) (r + 2) 2 (2 * r + 4) (gPh r)
          (PrepGW.phIn K₁ q Kh r β WT (PrepA K₁ q Kh r β))
          (poW K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
          (padPh K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
          (workPh K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))) dfltW (PrepGW.phProg r)
          (PrepGW.phO r) ν hDa hPd hWk hOa hXa hQa) (atoms_ws (by rfl))
        (fun m hq => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, -⟩, hHX⟩, hHQ⟩, hHD⟩, hHP⟩, hHW⟩, hHO⟩, -⟩, -⟩, -⟩ := hq
          exact ⟨hHD, hHP, hHW, hHO, hHX, hHQ, phProg_ok r, by omega, fun j => phO_ok r j, hinj hA⟩)
        B hCB (litH _ (by rfl))) <|
    seqK (by stab)
      (call_A (hR (Comp (gwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))) r
          (gcwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))) CoefG.PK.ph
          (ν ∘ gψF (gwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))) hCa hGa)
        (atoms_ws (by rfl))
        (fun m hq => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hHC⟩, hHG⟩ := hq
          exact ⟨hHC, hHG, (hinj hA).comp (gψF_inj _)⟩)
        B hCR (litH _ (by rfl)))
      (call_A (hB (XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β)) (r + 4) (r + 2) 2 (2 * r + 4) (gPh r)
          (PrepGW.phIn K₁ q Kh r β WT (PrepA K₁ q Kh r β))
          (poW K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
          (padPh K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
          (workPh K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))) dfltW (PrepGW.phProg r)
          (PrepGW.phO r) ν hDa hPd hWk hOa hXa hQa) (atoms_ws (by rfl))
        (fun m hq => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, -⟩, hHX⟩, hHQ⟩, hHD⟩, hHP⟩, hHW⟩, hHO⟩, -⟩, -⟩, -⟩ := hq
          exact ⟨hHD, hHP, hHW, hHO, hHX, hHQ, phProg_ok r, by omega, fun j => phO_ok r j, hinj hA⟩)
        B hCB (litH _ (by rfl)))
  case bound =>
    simp only [phAtoms_length, ← Nat.add_assoc, Nat.reduceAdd]
    omega

end TW20

end GenA2

end RS

end Refined

end LinearQuerySynthesis
