import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafG4T
import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafDecV

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `decP`: the program; **`dec_chainG`**: its twin for any values (work at most
  `8 (W_P + W_D + W_S + W_N) + 96 K + W_l + 2000`).

Variables of `decP` (levels): `0 n, 1 p, 2 i`; `3 4 5` the copy of `prmV`; `7 L`, `9 K`; `10 11 12` the
copy of `dimR` (one value), `13 c = dimR`; `14 i + 1`; `15 16 17` the copy of `s (i + 1)`, `18 s`;
`19 c + s`, `20 D = c + s + L`; `21 22 23` the copy of `nuDcT`; `24 25 26` the let-program (32 atoms);
`27 28 29` the output map; `30 Wd = K + 2`, `31`, `32` the default wire's index `4 K + 4`, `33`, `34 G`;
the call of `lpermCan_twin` at depth `35`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-- **The label exchange's program.** -/
def decP (Tp Td Ts Tn Tl : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 1) <| .hget (.var 6) <|
  .bind .add (.var 5) (.lit 2) <| .hget (.var 8) <|
  matP 10 (shiftP (Td.call 3 10 [.var 0, .var 1, .var 2]) 10 1) <| .hget (.var 12) <|
  .bind .add (.var 2) (.lit 1) <|
  matP 15 (shiftP (Ts.call 3 15 [.var 0, .var 1, .var 14]) 15 1) <| .hget (.var 17) <|
  .bind .add (.var 13) (.var 18) <|
  .bind .add (.var 19) (.var 7) <|
  matP 21 (shiftP (Tn.call 3 21 [.var 0, .var 1, .var 2]) 21 1) <|
  matP 24 (shiftP ((outsP decAtoms).call 2 24 [.var 9, .var 20]) 24 1) <|
  matP 27 (shiftP (decOP.call 2 27 [.var 9, .var 20]) 27 1) <|
  .bind .add (.var 9) (.lit 2) <|
  .bind .mul (.var 9) (.lit 4) <|
  .bind .add (.var 31) (.lit 4) <|
  .bind .mul (.var 30) (.lit 20) <|
  .bind .add (.var 33) (.lit 2) <|
  Tl.call 13 35 [.var 30, .var 9, .lit 2, .var 34, .var 32, .lit 0, .var 23, .var 26, .var 24, .var 26,
    .var 24, .var 29, .var 29]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The label exchange's twin**, for any values. -/
theorem dec_chainG {Tp Td Ts Tn Tl : LProg} {Cl jl : ℕ} (n p i J : ℕ) (vP vD vS vN : List ℤ)
    (K L c s : ℕ) (ν : LocW (K + 2) K 2 (2 + 20 * (K + 2)) → ℕ)
    (hvP1 : vP.getD 1 0 = (L : ℤ)) (hvP2 : vP.getD 2 0 = (K : ℤ)) (hvPl : 2 < vP.length)
    (hvD : vD = [(c : ℤ)]) (hvS : vS = [(s : ℤ)])
    (hvN : vN = encL ((Enum.labels (LocW (K + 2) K 2 (2 + 20 * (K + 2)))).map ν))
    {Wp Wd Ws Wn B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp) (fun _ => B))
    (hdws : Td.WS 3)
    (hd : i + 1 ≤ J → IsTwin Td 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ True) (fun _ _ => vD)
      (fun _ => Wd) (fun _ => B))
    (hs : IsTwin Ts 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), ((i + 1 : ℕ) : ℤ)] ∧ (i + 1 ≤ J ∧ True))
      (fun _ _ => vS) (fun _ => Ws) (fun _ => B))
    (hnws : Tn.WS 3)
    (hn : i + 1 ≤ J → IsTwin Tn 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ True) (fun _ _ => vN)
      (fun _ => Wn) (fun _ => B))
    (hl : LPT Tl Cl jl) (hCl : Cl ≤ B) (hBv : 100000 * (K + J + 1) ≤ B)
    (hDB : i + 1 ≤ J → c + s + L < 2 ^ B) :
    ∃ W : ℕ, W ≤ 8 * Wp + 8 * Wd + 8 * Ws + 8 * Wn + 96 * K +
        Cl * (2 * ((K + 2) + K) + (K + 2) + (2 + 20 * (K + 2)) + (encLEs (ldecProg K (c + s + L))).length +
          (encLEs (ldecProg K (c + s + L))).length + 0 + 1) ^ jl + 2000 ∧
      IsTwin (decP Tp Td Ts Tn Tl) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
        (fun _ _ => encCz 0 (ECirc.map ν (lpermCan (K + 2) K 2 (2 + 20 * (K + 2)) (decDflt K)
          (ldecProg K (c + s + L)) (ldecProg K (c + s + L)) (ldecO K) (ldecO K))))
        (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold decP
    exact mat_A (by stab) (call_A hp (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hP =>
    -- 6: hP + 1, 7: L
    bind_A (x := ((hP + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 (by omega) hM) <|
    hget_A (A := hP + 1) (x := (L : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 (by omega) hvP1) <|
    -- 8: hP + 2, 9: K
    bind_A (x := ((hP + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvPl hM) <|
    hget_A (A := hP + 2) (x := (K : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvPl hvP2) <|
    -- 10 11 12: dimR; 13: c
    mat_A (by stab) (call_A (IsTwin.of_imp hdws hd) (atoms_ws (by rfl))
      (fun m hq => ⟨hq.1, trivial⟩) B le_rfl (litH _ (by rfl))) fun hD =>
    hget_A (A := hD) (x := (c : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read (j := 0) hq.2 (by rw [hvD]; simp) (by rw [hvD]; rfl)) <|
    -- 14: i + 1
    bind_A (x := ((i + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ hq _ => val_lt (by have := hq.1.1; omega) hZ) <|
    -- 15 16 17: s (i + 1); 18: s
    mat_A (by stab) (call_A hs (atoms_ws (by rfl))
      (fun m hq => ⟨hq.1.1, trivial⟩) B le_rfl (litH _ (by rfl))) fun hS =>
    hget_A (A := hS) (x := (s : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read (j := 0) hq.2 (by rw [hvS]; simp) (by rw [hvS]; rfl)) <|
    -- 19: c + s, 20: D
    bind_A (x := ((c + s : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ hq _ => by
        have h1 := hDB hq.1.1.1
        rw [Int.natAbs_natCast]
        exact lt_of_le_of_lt (by omega) (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hZ))) <|
    bind_A (x := ((c + s + L : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ hq _ => by
        have h1 := hDB hq.1.1.1
        rw [Int.natAbs_natCast]
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hZ)) <|
    -- 21 22 23: nuDcT
    mat_A (by stab) (call_A (IsTwin.of_imp hnws hn) (atoms_ws (by rfl))
      (fun m hq => ⟨hq.1.1.1, trivial⟩) B le_rfl (litH _ (by rfl))) fun hN =>
    -- 24 25 26: the let-program; 27 28 29: the output map
    mat_A (by stab) (call_A (decT_twin K (c + s + L) B hB5) (atoms_ws (by rfl))
      (fun _ _ => trivial) B le_rfl (litH _ (by rfl))) fun hF =>
    mat_A (by stab) (call_A (decO_twin K (c + s + L) B hB5) (atoms_ws (by rfl))
      (fun _ _ => trivial) B le_rfl (litH _ (by rfl))) fun hO =>
    -- 30: Wd, 31, 32: the default wire, 33, 34: G
    bind_A (x := ((K + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((K * 4 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((Enum.equiv (decDflt K) : Fin (Enum.card (LocW (K + 2) K 2 (2 + 20 * (K + 2))))) :
        ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by rw [dec_dflt]; omega) hZ)
      (hx := by evs; rw [dec_dflt]; push_cast; ring) <|
    bind_A (x := (((K + 2) * 20 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((2 + 20 * (K + 2) : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    -- the call
    call_A (hl (K + 2) K 2 (2 + 20 * (K + 2)) (decDflt K) (ldecProg K (c + s + L))
      (ldecProg K (c + s + L)) (ldecO K) (ldecO K) ν 0 hN hF hF hO hO) (atoms_ws (by rfl))
      (fun m hq => by
        obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hHN⟩, hHF⟩, hHO⟩ := hq
        rw [hvN] at hHN
        exact ⟨hHN, hHF, hHF, hHO, hHO, ldecProg_ok _ _, ldecProg_ok _ _, by omega,
          fun q => decO_ok K _ q, fun q => decO_ok K _ q⟩)
      B hCl (litH _ (by rfl))
  case bound =>
    simp only [← Nat.add_assoc, Nat.reduceAdd]
    omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis
