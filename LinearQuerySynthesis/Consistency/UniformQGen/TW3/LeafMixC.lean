import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafMixO

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `mixP`: the program; **`mix_chainG`**: its twin for any values.

Variables of `mixP` (levels): `0 n, 1 p, 2 i`; `3 4 5` the copy of `prmV`; `7 L`, `9 K`, `11 e = e_*(L)`,
`12 ℓ = e - 1`; `13 14 15` the copy of `dimR`, `16 c`; `17 18 19` the copy of `pw2`; `20 21 22` the copy of
`nuMxT`; `23 L + 1`, `24`, `25 D = 2 (L + 1) c`; `26 27 28` the let-program (`mixWP`); `29 30 31` the output
map (`mixOP`); `32`, `33 Wd`, `34 K'`, `35 … 38 G`, `39`, `40` the default wire's index; the call of
`lpermCan_twin` at depth `41`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

theorem encLEs_lmixProg_len (K ℓ c D : ℕ) (hℓ : 1 ≤ ℓ) :
    (encLEs (lmixProg K K K ℓ c D)).length = 140 + 96 * ℓ := by
  rw [lmixProg_enc K ℓ c D hℓ]
  have hm : ∀ j : ℕ, (encLEs (LX.mulStep (6 * j + 11) (mxi j) (6 * j + 10) 10 c j)).length = 40 := fun j => by
    rw [← mulAtoms_ev ([] : List ℤ), List.length_map]
    rfl
  have hd : ∀ j : ℕ, (encLEs (divStep (6 * ℓ + 7 * j + 20) (6 * ℓ + 7 * j + 17) (dqv ℓ j) 10 c (K + K)
      (ℓ - 1 - j))).length = 56 := fun j => by
    rw [← divAtoms_ev ([] : List ℤ), List.length_map]
    rfl
  have hmid : (encLEs (lmixMid K D (6 * ℓ + 10) (6 * ℓ + 11))).length = 72 := by
    rw [← midAtoms_ev ([] : List ℤ), List.length_map]
    rfl
  have hh : (encLEs (lmixHead K K)).length = 68 := by
    rw [← headAtoms_ev K, List.length_map]
    rfl
  simp only [List.length_append, List.length_flatMap, hm, hd, hmid, hh, List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]
  ring

/-- **The mixed exchange's program.** -/
def mixP (Tp Td Tw Tn Tl : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 1) <| .hget (.var 6) <|
  .bind .add (.var 5) (.lit 2) <| .hget (.var 8) <|
  .bind .add (.var 5) (.lit 10) <| .hget (.var 10) <|
  .bind .sub (.var 11) (.lit 1) <|
  matP 13 (shiftP (Td.call 3 13 [.var 0, .var 1, .var 2]) 13 1) <| .hget (.var 15) <|
  matP 17 (shiftP (Tw.call 2 17 [.var 0, .var 1]) 17 1) <|
  matP 20 (shiftP (Tn.call 3 20 [.var 0, .var 1, .var 2]) 20 1) <|
  .bind .add (.var 7) (.lit 1) <|
  .bind .mul (.var 23) (.var 16) <|
  .bind .mul (.var 24) (.lit 2) <|
  matP 26 (shiftP (mixWP.call 5 26 [.var 9, .var 12, .var 16, .var 25, .var 19]) 26 1) <|
  matP 29 (shiftP (mixOP.call 2 29 [.var 9, .var 12]) 29 1) <|
  .bind .mul (.var 9) (.lit 3) <|
  .bind .add (.var 32) (.lit 4) <|
  .bind .add (.var 32) (.lit 1) <|
  .bind .mul (.var 12) (.lit 42) <|
  .bind .add (.var 35) (.lit 55) <|
  .bind .mul (.var 36) (.var 33) <|
  .bind .add (.var 37) (.lit 2) <|
  .bind .mul (.var 34) (.lit 2) <|
  .bind .add (.var 39) (.lit 3) <|
  Tl.call 13 41 [.var 33, .var 34, .lit 1, .var 38, .var 40, .lit 0, .var 22, .var 28, .var 26, .var 28,
    .var 26, .var 31, .var 31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The mixed exchange's twin**, for any values. -/
theorem mix_chainG {Tp Td Tw Tn Tl : LProg} {Cl jl : ℕ} (n p i J : ℕ) (vP vD vW vN : List ℤ)
    (K L e ℓ c : ℕ) (ν : LocW (K + K + K + 4) (K + K + 1 + K) 1 (2 + (55 + 42 * ℓ) * (K + K + K + 4)) → ℕ)
    (hvP1 : vP.getD 1 0 = (L : ℤ)) (hvP2 : vP.getD 2 0 = (K : ℤ)) (hvP10 : vP.getD 10 0 = (e : ℤ))
    (hvPl : 10 < vP.length) (hℓe : ℓ + 1 = e) (hℓ : 1 ≤ ℓ) (hvD : vD = [(c : ℤ)])
    (hvW : ∀ t ≤ ℓ, vW.getD t 0 = ((2 ^ t : ℕ) : ℤ)) (hvWl : ℓ < vW.length)
    (hvN : vN = encL ((Enum.labels (LocW (K + K + K + 4) (K + K + 1 + K) 1
      (2 + (55 + 42 * ℓ) * (K + K + K + 4)))).map ν))
    {Wp Wd Ww Wn B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp) (fun _ => B))
    (hdws : Td.WS 3)
    (hd : i + 1 ≤ J → IsTwin Td 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ True) (fun _ _ => vD)
      (fun _ => Wd) (fun _ => B))
    (hw : IsTwin Tw 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vW) (fun _ => Ww) (fun _ => B))
    (hnws : Tn.WS 3)
    (hn : i + 1 ≤ J → IsTwin Tn 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ True) (fun _ _ => vN)
      (fun _ => Wn) (fun _ => B))
    (hl : LPT Tl Cl jl) (hCl : Cl ≤ B) (hBv : 100000 * (K + L + e + 1) ≤ B)
    (hDB : i + 1 ≤ J → (L + 1) * c * 2 < 2 ^ B) (hcB : i + 1 ≤ J → c * 2 ^ ℓ < 2 ^ B)
    (hGB : 2 + (55 + 42 * ℓ) * (K + K + K + 4) < 2 ^ B) :
    ∃ W : ℕ, W ≤ 8 * Wp + 8 * Wd + 8 * Ww + 8 * Wn + 10000 * (K + ℓ + 1) +
        Cl * (1 * ((K + K + K + 4) + (K + K + 1 + K)) + (K + K + K + 4) + (2 + (55 + 42 * ℓ) * (K + K + K + 4)) +
          (encLEs (lmixProg K K K ℓ c ((L + 1) * c * 2))).length +
          (encLEs (lmixProg K K K ℓ c ((L + 1) * c * 2))).length + 0 + 1) ^ jl ∧
      IsTwin (mixP Tp Td Tw Tn Tl) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
        (fun _ _ => encCz 0 (ECirc.map ν (lpermCan (K + K + K + 4) (K + K + 1 + K) 1
          (2 + (55 + 42 * ℓ) * (K + K + K + 4)) (mixDflt K ℓ)
          (lmixProg K K K ℓ c ((L + 1) * c * 2)) (lmixProg K K K ℓ c ((L + 1) * c * 2))
          (lmixO K K K ℓ) (lmixO K K K ℓ))))
        (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hpow : ∀ {x Z : ℕ}, x < 2 ^ B → B ≤ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := fun hx hZ => by
    rw [Int.natAbs_natCast]
    exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hZ)
  obtain ⟨Wo, hWo, hO⟩ := mixO_twin K ℓ B hℓ (by omega)
  have hwsW : mixWP.WS 5 := (mixWP_twin 0 1 0 0 0 200 [1, 2] le_rfl (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num)).ws
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold mixP
    exact mat_A (by stab) (call_A hp (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hP =>
    -- 6, 7: L
    bind_A (x := ((hP + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 (by omega) hM) <|
    hget_A (A := hP + 1) (x := (L : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 (by omega) hvP1) <|
    -- 8, 9: K
    bind_A (x := ((hP + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 (by omega) hM) <|
    hget_A (A := hP + 2) (x := (K : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 (by omega) hvP2) <|
    -- 10, 11: e; 12: ℓ
    bind_A (x := ((hP + 10 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvPl hM) <|
    hget_A (A := hP + 10) (x := (e : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvPl hvP10) <|
    bind_A (x := (ℓ : ℤ)) .sub (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    -- 13 14 15: dimR; 16: c
    mat_A (by stab) (call_A (IsTwin.of_imp hdws hd) (atoms_ws (by rfl))
      (fun m hq => ⟨hq.1, trivial⟩) B le_rfl (litH _ (by rfl))) fun hD =>
    hget_A (A := hD) (x := (c : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read (j := 0) hq.2 (by rw [hvD]; simp) (by rw [hvD]; rfl)) <|
    -- 17 18 19: pw2
    mat_A (by stab) (call_A hw (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hW =>
    -- 20 21 22: nuMxT
    mat_A (by stab) (call_A (IsTwin.of_imp hnws hn) (atoms_ws (by rfl))
      (fun m hq => ⟨hq.1.1.1, trivial⟩) B le_rfl (litH _ (by rfl))) fun hN =>
    -- 23: L + 1, 24, 25: D
    bind_A (x := ((L + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((L + 1) * c : ℕ) : ℤ)) .mul (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ hq _ => hpow (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by norm_num))
        (hDB hq.1.1.1.1)) hZ) <|
    bind_A (x := (((L + 1) * c * 2 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ hq _ => hpow (hDB hq.1.1.1.1) hZ) <|
    -- 26 27 28: the let-program
    mat_A (by stab) (call_A (IsTwin.of_imp hwsW (fun hA => mixWP_twin K ℓ c ((L + 1) * c * 2) hW B vW hℓ hvW
        hvWl (by omega) (hcB hA) (hDB hA))) (atoms_ws (by rfl)) (fun m hq => ⟨hq.1.1.1.1, hq.1.2⟩) B le_rfl
        (litH _ (by rfl))) fun hF =>
    -- 29 30 31: the output map
    mat_A (by stab) (call_A (mono_K hO hWo le_rfl) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (litH _ (by rfl))) fun hO' =>
    -- 32, 33: Wd, 34: K', 35 36 37 38: G, 39 40: the default wire
    bind_A (x := ((K * 3 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((K + K + K + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((K + K + 1 + K : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((ℓ * 42 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((55 + 42 * ℓ : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((55 + 42 * ℓ) * (K + K + K + 4) : ℕ) : ℤ)) .mul (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => hpow (lt_of_le_of_lt (by omega) hGB) hZ) <|
    bind_A (x := ((2 + (55 + 42 * ℓ) * (K + K + K + 4) : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => hpow hGB hZ) <|
    bind_A (x := (((K + K + 1 + K) * 2 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((Enum.equiv (mixDflt K ℓ) : Fin (Enum.card (LocW (K + K + K + 4) (K + K + 1 + K) 1
        (2 + (55 + 42 * ℓ) * (K + K + K + 4))))) : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by rw [mix_dflt]; omega) hZ)
      (hx := by evs; rw [mix_dflt]; push_cast; ring) <|
    -- the call
    call_A (hl (K + K + K + 4) (K + K + 1 + K) 1 (2 + (55 + 42 * ℓ) * (K + K + K + 4)) (mixDflt K ℓ)
      (lmixProg K K K ℓ c ((L + 1) * c * 2)) (lmixProg K K K ℓ c ((L + 1) * c * 2)) (lmixO K K K ℓ)
      (lmixO K K K ℓ) ν 0 hN hF hF hO' hO') (atoms_ws (by rfl))
      (fun m hq => by
        obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hHN⟩, hHF⟩, hHO⟩ := hq
        rw [hvN] at hHN
        exact ⟨hHN, hHF, hHF, hHO, hHO, lmixProg_ok _ _ _ _ _ _, lmixProg_ok _ _ _ _ _ _, by omega,
          fun q => mixO_ok K ℓ c _ hℓ q, fun q => mixO_ok K ℓ c _ hℓ q⟩)
      B hCl (litH _ (by rfl))
  case bound =>
    simp only [headAtoms, List.length_cons, List.length_nil, ← Nat.add_assoc, Nat.reduceAdd]
    omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis
