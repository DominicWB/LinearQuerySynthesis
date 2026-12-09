import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafG4T

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `LPT T C j`: the body of TwinLX IfaceB's `lpermCan_twin`;
* `g4P`: the program; **`g4_chainG`**: its twin for any parameter values `k mb L`, tables `vP vW vN`
  and called twins (work at most `8 (W_P + W_W + W_N) + 48 (k + mb) + W_l + 7000`);
* Downstream in `TW3/LeafG4F.lean`: `g4Leaf` (`G4Leaf`, instantiated from `g4_chainG`).

Variables of `g4P` (levels): `0 n, 1 p, 2 i`; `3 4 5` the copy of `prmV` (address `hP` at 5); `7 L`,
`9 K₁`, `11 k = estar L`; `14` the copy of `pw2`; `16 2^k`; `19` the copy of `nuDtT`; `20 L + 1`,
`21 k + K₁`, `22 k + K₁ + 1`; `25`, `28` the two let-programs; `31` the output map; `32 Wd`, `34 G`,
`36` the default wire's index; the call of `lpermCan_twin` at depth `37`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-- The arguments of the templates. -/
def dtArgs : List Atom := [.var 11, .var 9, .var 7, .var 16, .var 20, .var 22]

/-- **The degree-test leaf's program.** -/
def g4P (Tp Tw Tn Tl : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 1) <| .hget (.var 6) <|
  .bind .add (.var 5) (.lit 2) <| .hget (.var 8) <|
  .bind .add (.var 5) (.lit 10) <| .hget (.var 10) <|
  matP 12 (shiftP (Tw.call 2 12 [.var 0, .var 1]) 12 1) <|
  .bind .add (.var 14) (.var 11) <| .hget (.var 15) <|
  matP 17 (shiftP (Tn.call 3 17 [.var 0, .var 1, .var 2]) 17 1) <|
  .bind .add (.var 7) (.lit 1) <|
  .bind .add (.var 11) (.var 9) <|
  .bind .add (.var 21) (.lit 1) <|
  matP 23 (shiftP ((outsP (dtAtoms 3)).call 6 23 dtArgs) 23 1) <|
  matP 26 (shiftP ((outsP (dtAtoms 2)).call 6 26 dtArgs) 26 1) <|
  matP 29 (shiftP (dtOP.call 2 29 [.var 11, .var 9]) 29 1) <|
  .bind .add (.var 21) (.lit 4) <|
  .bind .mul (.var 32) (.lit 117) <|
  .bind .add (.var 33) (.lit 2) <|
  .bind .mul (.var 22) (.lit 2) <|
  .bind .add (.var 35) (.lit 3) <|
  Tl.call 13 37 [.var 32, .var 22, .lit 1, .var 34, .var 36, .lit 0, .var 19, .var 25, .var 23, .var 28,
    .var 26, .var 31, .var 31]

/-! ### Small facts -/

theorem dtO_ok (k mb L : ℕ) (σ : ℤ) (q : Fin (1 * (k + mb + 1))) :
    (ldtO k mb q).1 < 1 + (ldtProg k mb L σ).length ∧ (ldtO k mb q).2 < k + mb + 4 := by
  have hq := q.2
  rw [ldtProg_length]
  unfold ldtO
  split_ifs <;> simp <;> omega

/-! ### The chain -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The degree-test leaf's twin**, for any values. -/
theorem g4_chainG {Tp Tw Tn Tl : LProg} {Cl jl : ℕ} (n p i : ℕ) (A : Prop) (vP vW vN : List ℤ)
    (k mb L : ℕ) (ν : LocW (k + mb + 4) (k + mb + 1) 1 (ldtG k mb) → ℕ)
    (hvP1 : vP.getD 1 0 = (L : ℤ)) (hvP2 : vP.getD 2 0 = (mb : ℤ)) (hvP10 : vP.getD 10 0 = (k : ℤ))
    (hvPl : 10 < vP.length) (hvW : vW.getD k 0 = ((2 ^ k : ℕ) : ℤ)) (hvWl : k < vW.length)
    (hvN : vN = encL ((Enum.labels (LocW (k + mb + 4) (k + mb + 1) 1 (ldtG k mb))).map ν))
    {Wp Ww Wn B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp) (fun _ => B))
    (hw : IsTwin Tw 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vW) (fun _ => Ww) (fun _ => B))
    (hnws : Tn.WS 3)
    (hn : A → IsTwin Tn 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ True) (fun _ _ => vN) (fun _ => Wn)
      (fun _ => B))
    (hl : LPT Tl Cl jl) (hCl : Cl ≤ B) (hBv : 100000 * (k + mb + L + 1) ≤ B) :
    ∃ W : ℕ, W ≤ 8 * Wp + 8 * Ww + 8 * Wn + 48 * (k + mb) +
        Cl * (1 * ((k + mb + 4) + (k + mb + 1)) + (k + mb + 4) + ldtG k mb +
          (encLEs (ldtProg k mb L (-1))).length + (encLEs (ldtProg k mb L 1)).length + 0 + 1) ^ jl + 7000 ∧
      IsTwin (g4P Tp Tw Tn Tl) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ A)
        (fun _ _ => encCz 0 (ECirc.map ν (lpermCan (k + mb + 4) (k + mb + 1) 1 (ldtG k mb) (dtDflt k mb)
          (ldtProg k mb L (-1)) (ldtProg k mb L 1) (ldtO k mb) (ldtO k mb))))
        (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold g4P
    exact mat_A (by stab) (call_A hp (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hP =>
    -- 6: hP + 1, 7: L
    bind_A (x := ((hP + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 (by omega) hM) <|
    hget_A (A := hP + 1) (x := (L : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 (by omega) hvP1) <|
    -- 8: hP + 2, 9: mb
    bind_A (x := ((hP + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 (by omega) hM) <|
    hget_A (A := hP + 2) (x := (mb : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 (by omega) hvP2) <|
    -- 10: hP + 10, 11: k
    bind_A (x := ((hP + 10 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvPl hM) <|
    hget_A (A := hP + 10) (x := (k : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvPl hvP10) <|
    -- 12 13 14: pw2
    mat_A (by stab) (call_A hw (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hW =>
    -- 15: hW + k, 16: 2^k
    bind_A (x := ((hW + k : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m _ hq hM => heapAt_addr hq.2 hvWl hM) <|
    hget_A (A := hW + k) (x := ((2 ^ k : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvWl hvW) <|
    -- 17 18 19: nuDtT
    mat_A (by stab) (call_A (IsTwin.of_imp hnws hn) (atoms_ws (by rfl))
      (fun m hq => ⟨hq.1.1, trivial⟩) B le_rfl (litH _ (by rfl))) fun hN =>
    -- 20: L + 1, 21: k + mb, 22: k + mb + 1
    bind_A (x := ((L + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((k + mb : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((k + mb + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    -- 23 24 25, 26 27 28: the let-programs; 29 30 31: the output map
    mat_A (by stab) (call_A (dtTm_twin k mb L B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (litH _ (by rfl))) fun hF =>
    mat_A (by stab) (call_A (dtTp_twin k mb L B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (litH _ (by rfl))) fun hI =>
    mat_A (by stab) (call_A (dtO_twin k mb B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (litH _ (by rfl))) fun hO =>
    -- 32: Wd, 33, 34: G, 35, 36: the default wire
    bind_A (x := ((k + mb + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((k + mb + 4) * 117 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((ldtG k mb : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by unfold ldtG; omega) hZ)
      (hx := by evs; unfold ldtG; push_cast; ring) <|
    bind_A (x := (((k + mb + 1) * 2 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((Enum.equiv (dtDflt k mb) : Fin (Enum.card (LocW (k + mb + 4) (k + mb + 1) 1
        (ldtG k mb)))) : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by rw [dt_dflt]; omega) hZ)
      (hx := by evs; rw [dt_dflt]; push_cast; ring) <|
    -- the call
    call_A (hl (k + mb + 4) (k + mb + 1) 1 (ldtG k mb) (dtDflt k mb) (ldtProg k mb L (-1))
      (ldtProg k mb L 1) (ldtO k mb) (ldtO k mb) ν 0 hN hF hI hO hO) (atoms_ws (by rfl))
      (fun m hq => by
        obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hHN⟩, hHF⟩, hHI⟩, hHO⟩ := hq
        rw [hvN] at hHN
        exact ⟨hHN, hHF, hHI, hHO, hHO, ldtProg_ok _ _ _ _, ldtProg_ok _ _ _ _, by omega,
          fun q => dtO_ok k mb L (-1) q, fun q => dtO_ok k mb L 1 q⟩)
      B hCl (litH _ (by rfl))
  case bound =>
    simp only [← Nat.add_assoc, Nat.reduceAdd]
    omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis
