import LinearQuerySynthesis.Consistency.UniformQGen.TW3.PartsA
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Pw2e
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceC
import LinearQuerySynthesis.Consistency.UniformQGen.TW10.EqPf

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`prtSub` is the canonical permutation circuit `lpermCan (q + 3) q 2 (sG q)` of the two let-programs
`subWProg q true/false` and the output map `subWO q`, numbered by Iface4's table `ptSub`
(`TW10.pSubWC0_eq`). `subP`: the program (TwinNum's `prmV` for `q`, `pw2e_twin` for
`2^q`, the table, the two templates, the output map, the call of `lpermCan_twin`); **`sub_twinG`**;
**`partsSub`**: `partsOf prtSub`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- `subWProg q true` encoded, over `[2^q]`. -/
def subTAtoms : List Atom :=
  [.lit 3, .lit 1, .lit 0, .lit 0, .lit 1, .var 0, .lit 0, .lit 0, .lit 2, .lit (-2), .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0]

/-- `subWProg q false` encoded. -/
def subIAtoms : List Atom := [.lit 2, .lit 1, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

theorem subTAtoms_ev (q : ℕ) :
    subTAtoms.map (Atom.ev [((2 ^ q : ℕ) : ℤ)]) = encLEs (subWProg q true) := by
  simp [subTAtoms, Atom.ev, encLEs, subWProg, encLE, encWE, opd, WExp.size]

theorem subIAtoms_ev (q : ℕ) : subIAtoms.map (Atom.ev []) = encLEs (subWProg q false) := by
  simp [subIAtoms, Atom.ev, encLEs, subWProg, encLE, encWE, opd]

theorem encPr_subWO (q : ℕ) :
    TwinRC.encPr (List.ofFn (subWO q)) =
      ((List.range q).flatMap fun j : ℕ => [(0 : ℤ), (j : ℤ)]) ++
        ((List.range q).flatMap fun j : ℕ => [(2 : ℤ), (j : ℤ)]) := by
  rw [ofFn_eq_range (subWO q) (fun x : ℕ => if x < q then (0, x) else (2, x - q)) (fun _ => rfl),
    two_mul, List.range_add, List.map_append, encPr_append]
  congr 1
  · rw [List.map_congr_left (g := fun x : ℕ => ((0 : ℕ), x)) (fun x hx => by
      simp [List.mem_range.1 hx])]
    simp [TwinRC.encPr, List.flatMap_map]
  · rw [List.map_map, List.map_congr_left (g := fun x : ℕ => ((2 : ℕ), x)) (fun x hx => by simp)]
    simp [TwinRC.encPr, List.flatMap_map]

/-- The writer of `subWO q` over `[q, q]`. -/
def subOP : LProg :=
  .seq (.loop (.var 0) (outsP [.lit 0, .var 2])) (.loop (.var 0) (outsP [.lit 2, .var 2]))

theorem subO_twin (q B : ℕ) (hB : 5 ≤ B) :
    IsTwin subOP 2 (fun xs _ => xs = [(q : ℤ), (q : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (subWO q))) (fun _ => 2 + q * (4 + 2) + (2 + q * (4 + 2)))
      (fun _ => B) := by
  have h0 := pairLoop_twin 0 (by norm_num) (v := 0) (by norm_num) [(q : ℤ), (q : ℤ)] rfl q rfl B hB
  have h1 := pairLoop_twin 2 (by norm_num) (v := 0) (by norm_num) [(q : ℤ), (q : ℤ)] rfl q rfl B hB
  refine (h0.seq h1 (fun xs m _ hp => hp)).mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _)
    (fun _ => le_refl _)
  intro xs m _ _
  rw [encPr_subWO]

theorem subO_ok (q : ℕ) (b : Bool) (j : Fin (2 * q)) :
    (subWO q j).1 < 2 + (subWProg q b).length ∧ (subWO q j).2 < q + 3 := by
  have hj := j.2
  unfold subWO subWProg
  split_ifs <;> simp <;> omega

/-- The default wire of the subtraction exchange. -/
def subDflt (q : ℕ) : LocW (q + 3) q 2 (2 + 12 * (q + 3)) := .inr (.inr (.inr ⟨0, by omega⟩))

theorem sub_dflt (q : ℕ) :
    ((Enum.equiv (subDflt q) : Fin (Enum.card (LocW (q + 3) q 2 (2 + 12 * (q + 3))))) : ℕ) = 4 * q + 6 := by
  simp [subDflt, Enum.equiv, Enum.card]
  omega

/-- **The subtraction exchange's program.** -/
def subP (Tp Tw Tt Tl : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 4) <| .hget (.var 6) <|
  matP 8 (shiftP (Tw.call 1 8 [.var 7]) 8 1) <|
  .bind .add (.var 10) (.var 7) <| .hget (.var 11) <|
  matP 13 (shiftP (Tt.call 3 13 [.var 0, .var 1, .var 2]) 13 1) <|
  matP 16 (shiftP ((outsP subTAtoms).call 1 16 [.var 12]) 16 1) <|
  matP 19 (shiftP ((outsP subIAtoms).call 0 19 []) 19 1) <|
  matP 22 (shiftP (subOP.call 2 22 [.var 7, .var 7]) 22 1) <|
  .bind .add (.var 7) (.lit 3) <|
  .bind .mul (.var 25) (.lit 12) <| .bind .add (.var 26) (.lit 2) <|
  .bind .mul (.var 7) (.lit 4) <| .bind .add (.var 28) (.lit 6) <|
  Tl.call 13 30 [.var 25, .var 7, .lit 2, .var 27, .var 29, .lit 0, .var 15, .var 18, .var 16, .var 21,
    .var 19, .var 24, .var 24]

set_option maxHeartbeats 4000000 in
theorem sub_twinG {Tp Tw Tt Tl : LProg} {Cl jl : ℕ} (n p i J q : ℕ) (vP vW : List ℤ)
    (ν : LocW (q + 3) q 2 (2 + 12 * (q + 3)) → ℕ)
    (hvP4 : vP.getD 4 0 = (q : ℤ)) (hvPl : 4 < vP.length) (hvW : vW.getD q 0 = ((2 ^ q : ℕ) : ℤ))
    (hvWl : q < vW.length) {Wp Ww Wt B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp) (fun _ => B))
    (hw : IsTwin Tw 1 (fun xs _ => xs = [(q : ℤ)] ∧ True) (fun _ _ => vW) (fun _ => Ww) (fun _ => B))
    (ht : IsTwin Tt 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => encL ((Enum.labels (LocW (q + 3) q 2 (2 + 12 * (q + 3)))).map ν)) (fun _ => Wt) (fun _ => B))
    (hl : LPT Tl Cl jl) (hCl : Cl ≤ B) (hBv : 1000 * (q + 1) ≤ B) :
    ∃ W : ℕ, W ≤ 8 * Wp + 8 * Ww + 8 * Wt + 200 * q + 1000 +
        Cl * (2 * ((q + 3) + q) + (q + 3) + (2 + 12 * (q + 3)) + (encLEs (subWProg q true)).length +
          (encLEs (subWProg q false)).length + 0 + 1) ^ jl ∧
      IsTwin (subP Tp Tw Tt Tl) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
        (fun _ _ => encCz 0 (ECirc.map ν (lpermCan (q + 3) q 2 (2 + 12 * (q + 3)) (subDflt q)
          (subWProg q true) (subWProg q false) (subWO q) (subWO q))))
        (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hT : IsTwin (outsP subTAtoms) 1 (fun xs m => xs = [((2 ^ q : ℕ) : ℤ)] ∧ (fun _ => True) m)
      (fun _ _ => encLEs (subWProg q true)) (fun _ => 2 * subTAtoms.length) (fun _ => B) :=
    outs_K subTAtoms (atoms_ws (by rfl)) (litH _ (by rfl)) (subTAtoms_ev q)
  have hI : IsTwin (outsP subIAtoms) 0 (fun xs m => xs = [] ∧ (fun _ => True) m)
      (fun _ _ => encLEs (subWProg q false)) (fun _ => 2 * subIAtoms.length) (fun _ => B) :=
    outs_K subIAtoms (atoms_ws (by rfl)) (litH _ (by rfl)) (subIAtoms_ev q)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold subP
    exact mat_A (by stab) (call_A hp (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hP =>
    bind_A (x := ((hP + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvPl hM) <|
    hget_A (A := hP + 4) (x := (q : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvPl hvP4) <|
    mat_A (by stab) (call_A hw (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hW =>
    bind_A (x := ((hW + q : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m _ hq hM => heapAt_addr hq.2 hvWl hM) <|
    hget_A (A := hW + q) (x := ((2 ^ q : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvWl hvW) <|
    mat_A (by stab) (call_A ht (atoms_ws (by rfl)) (fun m hq => hq.1.1) B le_rfl (litH _ (by rfl)))
      fun hN =>
    mat_A (by stab) (call_A hT (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hF =>
    mat_A (by stab) (call_A hI (args := []) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (litH _ (by rfl))) fun hI' =>
    mat_A (by stab) (call_A (subO_twin q B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (litH _ (by rfl))) fun hO =>
    bind_A (x := ((q + 3 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((q + 3) * 12 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((2 + 12 * (q + 3) : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((q * 4 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((Enum.equiv (subDflt q) : Fin (Enum.card (LocW (q + 3) q 2 (2 + 12 * (q + 3))))) : ℕ) : ℤ))
      .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by rw [sub_dflt]; omega) hZ)
      (hx := by evs; rw [sub_dflt]; push_cast; ring) <|
    call_A (hl (q + 3) q 2 (2 + 12 * (q + 3)) (subDflt q) (subWProg q true) (subWProg q false) (subWO q)
      (subWO q) ν 0 hN hF hI' hO hO) (atoms_ws (by rfl))
      (fun m hq => by
        obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hHN⟩, hHF⟩, hHI⟩, hHO⟩ := hq
        exact ⟨hHN, hHF, hHI, hHO, hHO, subWProg_ok _ _, subWProg_ok _ _, by omega,
          fun j => subO_ok q true j, fun j => subO_ok q false j⟩)
      B hCl (litH _ (by rfl))
  case bound =>
    simp only [subTAtoms, subIAtoms, List.length_cons, List.length_nil, ← Nat.add_assoc, Nat.reduceAdd]
    omega

theorem prtSub_eq {K₁ q Kh r β : ℕ} {WT : Type} [Fintype WT] [DecidableEq WT]
    (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ) :
    prtSub K₁ q Kh r β WT ν = encCz 0 (ECirc.map (ν ∘ Sum.inl ∘
      (Sum.elim (sIn K₁ q Kh r β WT) (Sum.inr ∘ paS (Function.Embedding.refl (PrepA K₁ q Kh r β))) :
        LocW (q + 3) q 2 (2 + 12 * (q + 3)) → _))
      (lpermCan (q + 3) q 2 (2 + 12 * (q + 3)) (subDflt q) (subWProg q true) (subWProg q false) (subWO q)
        (subWO q))) := by
  rw [tw3_encCz_zero, prtSub, TW10.pSubWC0_eq, ecirc_map_map]
  rfl

theorem sub_work_le {N Cp Cw Ct Cl jp jw jt jl j q a Wch : ℕ} (hN : 1 ≤ N) (hj : jp + jw + jt + jl + 1 ≤ j)
    (hq : q ≤ 1000 * N) (ha : a ≤ 20000 * N)
    (hW : Wch ≤ 8 * (Cp * N ^ jp) + 8 * (Cw * (q + 1) ^ jw) + 8 * (Ct * N ^ jt) + 200 * q + 1000 +
      Cl * a ^ jl) :
    Wch ≤ (8 * Cp + 8 * Cw * 1001 ^ jw + 8 * Ct + Cl * 20000 ^ jl + Cl + 300000000) * N ^ j := by
  have e1 : N ^ jp ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e2 : N ^ jw ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e3 : N ^ jt ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e4 : N ^ jl ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e6 : N ≤ N ^ j := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e7 : 1 ≤ N ^ j := Nat.one_le_pow _ _ hN
  have h1 : Cp * N ^ jp ≤ Cp * N ^ j := Nat.mul_le_mul_left _ e1
  have h3 : Ct * N ^ jt ≤ Ct * N ^ j := Nat.mul_le_mul_left _ e3
  have h2 : Cw * (q + 1) ^ jw ≤ Cw * 1001 ^ jw * N ^ j := by
    calc Cw * (q + 1) ^ jw ≤ Cw * (1001 * N) ^ jw := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = Cw * 1001 ^ jw * N ^ jw := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ Cw * 1001 ^ jw * N ^ j := Nat.mul_le_mul_left _ e2
  have h4 : Cl * a ^ jl ≤ Cl * 20000 ^ jl * N ^ j := by
    calc Cl * a ^ jl ≤ Cl * (20000 * N) ^ jl := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      _ = Cl * 20000 ^ jl * N ^ jl := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ Cl * 20000 ^ jl * N ^ j := Nat.mul_le_mul_left _ e4
  have e : (8 * Cp + 8 * Cw * 1001 ^ jw + 8 * Ct + Cl * 20000 ^ jl + Cl + 300000000) * N ^ j =
      8 * (Cp * N ^ j) + 8 * (Cw * 1001 ^ jw * N ^ j) + 8 * (Ct * N ^ j) + Cl * 20000 ^ jl * N ^ j +
        Cl * N ^ j + 300000000 * N ^ j := by ring
  rw [e]
  have : 0 ≤ Cl * N ^ j := Nat.zero_le _
  omega

theorem sub_arg_le (q N : ℕ) (hq : q ≤ 1000 * N) (hN : 1 ≤ N) :
    2 * ((q + 3) + q) + (q + 3) + (2 + 12 * (q + 3)) + 16 + 8 + 0 + 1 ≤ 20000 * N := by
  omega

theorem sub_len (q : ℕ) :
    (encLEs (subWProg q true)).length = 16 ∧ (encLEs (subWProg q false)).length = 8 := by
  constructor
  · rw [← subTAtoms_ev, List.length_map]
    rfl
  · rw [← subIAtoms_ev q, List.length_map]
    rfl

theorem partsSub : partsOf prtSub := by
  obtain ⟨⟨Tc, Cc, jc, hTc⟩, ⟨Tr, Cr, jr, hTr⟩⟩ := TW11.ptSub_twin
  obtain ⟨Tp, Cp, jp, hP⟩ := prmV_twin
  obtain ⟨Tw, Cw, jw, hW⟩ := pw2e_twin
  obtain ⟨Tl, Cl, jl, hL⟩ := lpermCan_twin'
  have key : ∀ (Ct jt : ℕ) (Tt : LProg) (WT : ℕ → ℕ → Type) [∀ n p, Fintype (WT n p)]
      [∀ n p, DecidableEq (WT n p)]
      (ν : ∀ (n p i : ℕ), XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) → ℕ),
      (∀ (n p i : ℕ), i ≤ Prm.J n → IsTwin Tt 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
        (fun _ _ => ptSub (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
        (fun _ => Ct * (n + p + 1) ^ jt) (fun _ => Ct * (n + p + 1))) →
      PartTwin fun n p i => prtSub (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (ν n p i) := by
    intro Ct jt Tt WT _ _ ν hT
    refine ⟨subP Tp Tw Tt Tl,
      8 * Cp + 8 * Cw * 1001 ^ jw + 8 * Ct + Cl * 20000 ^ jl + Cl + 300000000 + 1001 * Cw + Ct,
      jp + jw + jt + jl + 1, fun n p i => ?_⟩
    set C := 8 * Cp + 8 * Cw * 1001 ^ jw + 8 * Ct + Cl * 20000 ^ jl + Cl + 300000000 + 1001 * Cw + Ct
      with hC
    have hN1 : 1 ≤ n + p + 1 := by omega
    have hq := qQ_le_lin n p
    have hB : ∀ X, X ≤ C → X * (n + p + 1) ≤ C * (n + p + 1) := fun X hX => Nat.mul_le_mul_right _ hX
    have hBig : 300000000 * (n + p + 1) ≤ C * (n + p + 1) := hB _ (by omega)
    have hBw : Cw * (Prm.qQ n p + 1) ≤ C * (n + p + 1) := by
      have h1 : Cw * (Prm.qQ n p + 1) ≤ Cw * (1001 * (n + p + 1)) := Nat.mul_le_mul_left _ (by omega)
      have h2 : Cw * (1001 * (n + p + 1)) = (1001 * Cw) * (n + p + 1) := by ring
      have h3 := hB (1001 * Cw) (by omega)
      omega
    have hCl : Cl ≤ C * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
    obtain ⟨W, hWle, hT'⟩ := sub_twinG (Tp := Tp) (Tw := Tw) (Tt := Tt) (Tl := Tl) (Cl := Cl) (jl := jl) n p i
      (Prm.J n) (Prm.qQ n p) (prmV n p) (encL ((List.range (Prm.qQ n p + 1)).map (2 ^ ·)))
      (ν n p i ∘ Sum.inl ∘ (Sum.elim (sIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p))
        (Sum.inr ∘ paS (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
          (Prm.D n p + 3)))) : LocW (Prm.qQ n p + 3) (Prm.qQ n p) 2 (2 + 12 * (Prm.qQ n p + 3)) → _))
      rfl (by have := prmV_len n p; omega) (pw2_getD le_rfl) (by simp [encL])
      (mono_K (np_and (hP n p)) le_rfl (hB _ (by omega)))
      (mono_K (np_and (hW (Prm.qQ n p))) le_rfl hBw)
      (tab_mono (by omega) (hT n p i) (hT 0 0 0 (Nat.zero_le _)).ws) hL hCl (by omega)
    refine (mono_K hT' ?_ le_rfl).mono (fun _ _ _ h => h) (fun _ _ _ _ => (prtSub_eq _).symm)
      (fun _ => le_rfl) (fun _ => le_rfl)
    have hS := sub_len (Prm.qQ n p)
    rw [hS.1, hS.2] at hWle
    have h := sub_work_le (Cw := Cw) (jw := jw) hN1 le_rfl hq (sub_arg_le _ _ hq hN1) hWle
    have : (8 * Cp + 8 * Cw * 1001 ^ jw + 8 * Ct + Cl * 20000 ^ jl + Cl + 300000000) * (n + p + 1) ^
        (jp + jw + jt + jl + 1) ≤ C * (n + p + 1) ^ (jp + jw + jt + jl + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨key _ _ Tc (fun n p => MixW (Prm.K₁ n p) (Prm.K₁ n p)) νc hTc,
    key _ _ Tr (fun n p => Fin (Prm.K₁ n p)) νr hTr⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis
