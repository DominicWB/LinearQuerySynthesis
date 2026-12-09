import LinearQuerySynthesis.Consistency.UniformQGen.TW20.ActDefs

set_option autoImplicit false
set_option synthInstance.maxSize 262144
set_option synthInstance.maxHeartbeats 1000000

/-!
* `crOw_twin`: the output map `crO r` written (`oP`);
* `crP`: the program; **`cr_chainG`**: its twin for any tables and called twins, writing
  `prtCr K₁ q Kh r β WT ν` (`prtCr_eq`: the Bennett circuit, the round `PK.y`, the Bennett circuit).

Variables of `crP` (levels): `0 n, 1 p, 2 i`; `3 4 5` the copy of `prmV`; `7 q`, `9 r`; `10 11 12` the
copy of the powers of two (`pw2e` at `r`); `14 2^r`; `15 q + 1`, `16 r + 1`, `17 r + 2`; `18 19 20` the
let-program `crProg q r` (224 atoms); `21 22 23` the output map; `24`–`45` the tables `ptCrD`, `ptCrP`,
`ptCrW`, `ptPo`, `ptScal` (`39`: the default wire's number), `ptRwC`, `ptRwG`; `48 K`, `49 Wd`,
`51 G`, `53 m`; then the calls of the Bennett twin, the round twin and the Bennett twin at depth `54`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW20

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW NatW CopyW

theorem crOw_twin (r B : ℕ) (hB : 5 ≤ B) :
    IsTwin (oP 23 24 25 26) 2 (fun xs _ => xs = [((r + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (crO r)))
      (fun _ => 2 + (r + 1) * (4 + 2) + (2 + (r + 1) * (4 + 2) + 8)) (fun _ => B) :=
  (oP_twin 23 24 25 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (r + 1) B hB).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => by rw [encPr_o4 23 24 25 26 r (crO r) (crO_o4 r)])
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- The arguments of the Bennett twin. -/
def crBenArgs : List Atom :=
  [.var 49, .var 48, .lit 1, .var 53, .var 51, .var 39, .var 26, .var 29, .var 32, .var 35, .var 20, .var 18,
    .var 23]

/-- **The flag rotation's program.** -/
def crP (Tp Tw TD TP TW TO TS TC TG TB TR : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 4) <| .hget (.var 6) <|
  .bind .add (.var 5) (.lit 6) <| .hget (.var 8) <|
  matP 10 (shiftP (Tw.call 1 10 [.var 9]) 10 1) <|
  .bind .add (.var 12) (.var 9) <| .hget (.var 13) <|
  .bind .add (.var 7) (.lit 1) <|
  .bind .add (.var 9) (.lit 1) <|
  .bind .add (.var 9) (.lit 2) <|
  matP 18 (shiftP ((outsP crAtoms).call 6 18 [.var 7, .var 9, .var 15, .var 16, .var 17, .var 14]) 18 1) <|
  matP 21 (shiftP ((oP 23 24 25 26).call 2 21 [.var 16, .var 16]) 21 1) <|
  matP 24 (shiftP (TD.call 3 24 [.var 0, .var 1, .var 2]) 24 1) <|
  matP 27 (shiftP (TP.call 3 27 [.var 0, .var 1, .var 2]) 27 1) <|
  matP 30 (shiftP (TW.call 3 30 [.var 0, .var 1, .var 2]) 30 1) <|
  matP 33 (shiftP (TO.call 3 33 [.var 0, .var 1, .var 2]) 33 1) <|
  matP 36 (shiftP (TS.call 3 36 [.var 0, .var 1, .var 2]) 36 1) <|
  .hget (.var 38) <|
  matP 40 (shiftP (TC.call 3 40 [.var 0, .var 1, .var 2]) 40 1) <|
  matP 43 (shiftP (TG.call 3 43 [.var 0, .var 1, .var 2]) 43 1) <|
  .bind .add (.var 7) (.var 9) <|
  .bind .mul (.var 46) (.lit 2) <|
  .bind .add (.var 47) (.lit 5) <|
  .bind .add (.var 48) (.lit 2) <|
  .bind .mul (.var 49) (.lit 100) <|
  .bind .add (.var 50) (.lit 2) <|
  .bind .mul (.var 9) (.lit 2) <|
  .bind .add (.var 52) (.lit 4) <|
  .seq (TB.call 13 54 crBenArgs) (.seq (TR.call 4 54 [.var 9, .lit 0, .var 42, .var 45]) (TB.call 13 54 crBenArgs))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The flag rotation's twin**, for any tables and called twins. -/
theorem cr_chainG {Tp Tw TD TP TW TO TS TC TG TB TR : LProg} {CB jB CR : ℕ} {K₁ q Kh r β : ℕ}
    {WT : Type} [Fintype WT] [DecidableEq WT] (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ)
    (n p i J : ℕ) (vP : List ℤ) (hvP4 : vP.getD 4 0 = (q : ℤ)) (hvP6 : vP.getD 6 0 = (r : ℤ))
    (hvPl : 6 < vP.length) {Wp Ww WD WP WW WO WS WC WG B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp) (fun _ => B))
    (hw : IsTwin Tw 1 (fun xs _ => xs = [(r : ℤ)] ∧ True) (fun _ _ => encL ((List.range (r + 1)).map (2 ^ ·)))
      (fun _ => Ww) (fun _ => B))
    (hD : IsTwin TD 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptCrD K₁ q Kh r β WT ν) (fun _ => WD) (fun _ => B))
    (hP : IsTwin TP 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptCrP K₁ q Kh r β WT ν) (fun _ => WP) (fun _ => B))
    (hW : IsTwin TW 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptCrW K₁ q Kh r β WT ν) (fun _ => WW) (fun _ => B))
    (hO : IsTwin TO 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptPo K₁ q Kh r β WT ν) (fun _ => WO) (fun _ => B))
    (hS : IsTwin TS 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptScal K₁ q Kh r β WT ν) (fun _ => WS) (fun _ => B))
    (hC : IsTwin TC 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptRwC K₁ q Kh r β WT ν) (fun _ => WC) (fun _ => B))
    (hG : IsTwin TG 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => ptRwG K₁ q Kh r β WT ν) (fun _ => WG) (fun _ => B))
    (hinj : i + 1 ≤ J → Function.Injective ν)
    (hB : BenT TB CB jB) (hR : RndT TR CR) (hCB : CB ≤ B) (hCR : CR ≤ B) (hBv : 1000 * (q + r + 1) ≤ B) :
    ∃ W : ℕ, W ≤ 8 * (Wp + Ww + WD + WP + WW + WO + WS + WC + WG) +
        2 * (CB * (1 * crWd q r + crWd q r + (2 * r + 4) + gCr q r + (encLEs (crProg q r)).length + 1) ^ jB) +
        CR * (r + 1) + 100 * r + 20000 ∧
      IsTwin (crP Tp Tw TD TP TW TO TS TC TG TB TR) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
        (fun _ _ => prtCr K₁ q Kh r β WT ν) (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hT : IsTwin (outsP crAtoms) 6 (fun xs m => xs = [(q : ℤ), (r : ℤ), ((q + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ),
      ((r + 2 : ℕ) : ℤ), ((2 ^ r : ℕ) : ℤ)] ∧ (fun _ => True) m)
      (fun _ _ => encLEs (crProg q r)) (fun _ => 2 * crAtoms.length) (fun _ => B) := crT_twin q r B hB5
  have hWl : r < (encL ((List.range (r + 1)).map (2 ^ ·))).length := pw2_len r
  have hWr : (encL ((List.range (r + 1)).map (2 ^ ·))).getD r 0 = ((2 ^ r : ℕ) : ℤ) := pw2_get r
  have hSl : 0 < (ptScal K₁ q Kh r β WT ν).length := by simp [ptScal]
  have hWd : crWd q r = 2 * q + 2 * r + 7 := rfl
  have hG' : gCr q r = 2 + 100 * crWd q r := rfl
  rw [prtCr_eq]
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold crP
    exact mat_A (by stab) (call_A hp (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hPa =>
    -- 6, 7: q
    bind_A (x := ((hPa + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 (by omega) hM) <|
    hget_A (A := hPa + 4) (x := (q : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 (by omega) hvP4) <|
    -- 8, 9: r
    bind_A (x := ((hPa + 6 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvPl hM) <|
    hget_A (A := hPa + 6) (x := (r : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvPl hvP6) <|
    -- 10 11 12: the powers of two; 13, 14: 2^r
    mat_A (by stab) (call_A hw (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hWa =>
    bind_A (x := ((hWa + r : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m _ hq hM => heapAt_addr hq.2 hWl hM) <|
    hget_A (A := hWa + r) (x := ((2 ^ r : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hWl hWr) <|
    -- 15 q + 1, 16 r + 1, 17 r + 2
    bind_A (x := ((q + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((r + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((r + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    -- 18 19 20: the let-program; 21 22 23: the output map
    mat_A (by stab) (call_A hT (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hXa =>
    mat_A (by stab) (call_A (crOw_twin r B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (litH _ (by rfl))) fun hQa =>
    -- 24 … 45: the tables
    mat_A (by stab) (call_A hD (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hDa =>
    mat_A (by stab) (call_A hP (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hPd =>
    mat_A (by stab) (call_A hW (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hWk =>
    mat_A (by stab) (call_A hO (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1.1.1) B le_rfl
      (litH _ (by rfl))) fun hOa =>
    mat_A (by stab) (call_A hS (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1.1.1.1) B le_rfl
      (litH _ (by rfl))) fun hSa =>
    hget_A (A := hSa) (x := ((ν dfltW : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read (j := 0) hq.2 hSl rfl) <|
    mat_A (by stab) (call_A hC (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1.1.1.1.1) B le_rfl
      (litH _ (by rfl))) fun hCa =>
    mat_A (by stab) (call_A hG (atoms_ws (by rfl)) (fun m hq => hq.1.1.1.1.1.1.1.1.1.1) B le_rfl
      (litH _ (by rfl))) fun hGa =>
    -- 46 … 53: K, Wd, G, m
    bind_A (x := ((q + r : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((q + r) * 2 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((2 * q + 2 * r + 5 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((crWd q r : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by rw [hWd]; omega) hZ)
      (hx := by evs; ring) <|
    bind_A (x := ((crWd q r * 100 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by rw [hWd]; omega) hZ) <|
    bind_A (x := ((gCr q r : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by rw [hG', hWd]; omega) hZ)
      (hx := by evs; rw [hG']; push_cast; ring) <|
    bind_A (x := ((r * 2 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((2 * r + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    -- the Bennett circuit, the round, the Bennett circuit
    seqK (by stab)
      (call_A (hB (XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β)) (crWd q r) (2 * q + 2 * r + 5) 1 (2 * r + 4) (gCr q r)
          (crIn1 K₁ q Kh r β WT (PrepA K₁ q Kh r β))
          (poW K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
          (padCr K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
          (workCr K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))) dfltW (crProg q r) (crO r) ν
          hDa hPd hWk hOa hXa hQa) (atoms_ws (by rfl))
        (fun m hq => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, -⟩, -⟩, hHX⟩, hHQ⟩, hHD⟩, hHP⟩, hHW⟩, hHO⟩, -⟩, -⟩, -⟩ := hq
          exact ⟨hHD, hHP, hHW, hHO, hHX, hHQ, crProg_ok q r, by rw [hWd]; omega, fun j => crO_ok q r j,
            hinj hA⟩)
        B hCB (litH _ (by rfl))) <|
    seqK (by stab)
      (call_A (hR (Comp (gwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))) r
          (gcwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))) CoefG.PK.y
          (ν ∘ gψF (gwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))) hCa hGa)
        (atoms_ws (by rfl))
        (fun m hq => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hHC⟩, hHG⟩ := hq
          exact ⟨hHC, hHG, (hinj hA).comp (gψF_inj _)⟩)
        B hCR (litH _ (by rfl)))
      (call_A (hB (XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β)) (crWd q r) (2 * q + 2 * r + 5) 1 (2 * r + 4) (gCr q r)
          (crIn1 K₁ q Kh r β WT (PrepA K₁ q Kh r β))
          (poW K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
          (padCr K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
          (workCr K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))) dfltW (crProg q r) (crO r) ν
          hDa hPd hWk hOa hXa hQa) (atoms_ws (by rfl))
        (fun m hq => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, -⟩, -⟩, hHX⟩, hHQ⟩, hHD⟩, hHP⟩, hHW⟩, hHO⟩, -⟩, -⟩, -⟩ := hq
          exact ⟨hHD, hHP, hHW, hHO, hHX, hHQ, crProg_ok q r, by rw [hWd]; omega, fun j => crO_ok q r j,
            hinj hA⟩)
        B hCB (litH _ (by rfl)))
  case bound =>
    simp only [crAtoms_length, ← Nat.add_assoc, Nat.reduceAdd]
    omega

end TW20

end GenA2

end RS

end Refined

end LinearQuerySynthesis
