import LinearQuerySynthesis.Consistency.UniformQGen.TW3.PartsB
import LinearQuerySynthesis.Consistency.UniformQGen.TW20.Parts

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`nRιC` and `rυC` are phase oracles `lwordPhaseC` of the let-programs `nzProg (q + (r + 2) + 1)` and
`eqProg ((r + 2) + 1) (2^(r + 2))`, on the wires tabulated by Iface4's `ptNiD/P/W`, `ptRuD/P/W` and
`ptScal` (entry `1`, the phase target). `niP`/`ruP`, **`ni_chainG`**/**`ru_chainG`**: the chains (TwinLX
`lwordPhaseC_twin` and `TW11.inj_twin`); `partsNi` and `partsRu` are proved downstream in `TW3/PartsC2.lean`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- The body of `lwordPhaseC_twin` (TwinLX IfaceC) at a type `W`. -/
def LPh (T : LProg) (C j : ℕ) (W : Type) [DecidableEq W] : Prop :=
  ∀ (Wd K n G : ℕ) (inW : Fin (n * K) ↪ W) (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W)
    (dflt a : W) (xs : List LE) (o : ℕ × ℕ) (ν : W → ℕ) (aD aP aW aX : ℕ),
    IsTwin T 13 (fun ys M => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ), ((ν dflt : ℕ) : ℤ),
        ((ν a : ℕ) : ℤ), (aD : ℤ), (aP : ℤ), (aW : ℤ), (aX : ℤ), ((encLEs xs).length : ℤ),
        (o.1 : ℤ), (o.2 : ℤ)] ∧
        HeapAt M aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))) ∧
        HeapAt M aP (encL ((List.finRange n).flatMap fun i =>
          (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) ∧
        HeapAt M aW (encL (List.ofFn fun g : Fin G => ν (work g))) ∧
        HeapAt M aX (encLEs xs) ∧
        LLetsOK xs n ∧ 1 ≤ Wd ∧ o.1 < n + xs.length ∧ o.2 < Wd ∧ Function.Injective ν)
      (fun _ _ => encC (ECirc.map ν (lwordPhaseC Wd K inW pad work dflt a xs o)))
      (fun _ => C * (n * Wd + Wd + G + (encLEs xs).length + 1) ^ j) (fun _ => C)

theorem lwordPhaseC_twin' : ∃ (T : LProg) (C j : ℕ), ∀ (W : Type) [DecidableEq W], LPh T C j W := by
  obtain ⟨T, C, j, h⟩ := lwordPhaseC_twin
  exact ⟨T, C, j, fun W _ => h W⟩

/-- `nzProg N` encoded, over `[N]`. -/
def nzAtoms : List Atom :=
  [.lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 3, .lit 0, .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 0, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

theorem nzAtoms_ev (N : ℕ) : nzAtoms.map (Atom.ev [(N : ℤ)]) = encLEs (nzProg N) := by
  simp [nzAtoms, Atom.ev, encLEs, nzProg, encLE, encWE, opd, WExp.size]

/-- `eqProg N c` encoded, over `[c, c + 1, N]`. -/
def eqAtoms : List Atom :=
  [.lit 1, .var 0, .lit 0, .lit 0, .lit 3, .lit 0, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 2, .lit 0,
    .lit 1, .var 1, .lit 0, .lit 0, .lit 3, .lit 0, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 2, .lit 0,
    .lit 3, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

theorem eqAtoms_ev (N c : ℕ) :
    eqAtoms.map (Atom.ev [(c : ℤ), ((c + 1 : ℕ) : ℤ), (N : ℤ)]) = encLEs (eqProg N c) := by
  simp [eqAtoms, Atom.ev, encLEs, eqProg, encLE, encWE, opd, WExp.size]

/-! ### `-R_ι` -/

/-- **The first reflection's program.** -/
def niP (Tp Tsc TD TP TW Tl : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 4) <| .hget (.var 6) <|
  .bind .add (.var 5) (.lit 6) <| .hget (.var 8) <|
  matP 10 (shiftP (Tsc.call 3 10 [.var 0, .var 1, .var 2]) 10 1) <|
  .bind .add (.var 12) (.lit 1) <| .hget (.var 13) <|
  matP 15 (shiftP (TD.call 3 15 [.var 0, .var 1, .var 2]) 15 1) <|
  matP 18 (shiftP (TP.call 3 18 [.var 0, .var 1, .var 2]) 18 1) <|
  matP 21 (shiftP (TW.call 3 21 [.var 0, .var 1, .var 2]) 21 1) <|
  .bind .add (.var 7) (.var 9) <| .bind .add (.var 24) (.lit 3) <| .bind .add (.var 25) (.lit 2) <|
  .bind .mul (.var 26) (.lit 13) <| .bind .add (.var 27) (.lit 2) <|
  matP 29 (shiftP ((outsP nzAtoms).call 1 29 [.var 25]) 29 1) <|
  Tl.call 13 32 [.var 26, .var 25, .lit 1, .var 28, .var 14, .var 14, .var 17, .var 20, .var 23, .var 31,
    .var 29, .lit 1, .lit 0]

set_option maxHeartbeats 4000000 in
theorem ni_chainG {W : Type} [DecidableEq W] {Tp Tsc TD TP TW Tl : LProg} {Cl jl : ℕ} (n p i J q r : ℕ)
    (vP vS : List ℤ) (inW : Fin (1 * (q + (r + 2) + 1)) ↪ W)
    (pad : Fin 1 × Fin ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1)) → W) (work : Fin (gNι q r) → W) (a : W)
    (ν : W → ℕ) (hvP4 : vP.getD 4 0 = (q : ℤ)) (hvP6 : vP.getD 6 0 = (r : ℤ)) (hvPl : 6 < vP.length)
    (hvS : vS.getD 1 0 = ((ν a : ℕ) : ℤ)) (hvSl : 1 < vS.length)
    {Wp Ws Wd Wpd Ww B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp) (fun _ => B))
    (hs : IsTwin Tsc 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => vS)
      (fun _ => Ws) (fun _ => B))
    (hd : IsTwin TD 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => encL (List.ofFn fun d : Fin (1 * (q + (r + 2) + 1)) => ν (inW d))) (fun _ => Wd) (fun _ => B))
    (hpd : IsTwin TP 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => encL ((List.finRange 1).flatMap fun i =>
        (List.finRange ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1))).map fun j => ν (pad (i, j))))
      (fun _ => Wpd) (fun _ => B))
    (hw : IsTwin TW 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => encL (List.ofFn fun g : Fin (gNι q r) => ν (work g))) (fun _ => Ww) (fun _ => B))
    (hl : LPh Tl Cl jl W) (hCl : Cl ≤ B) (hBv : 1000 * (q + r + 10) ≤ B)
    (hinj : i + 1 ≤ J → Function.Injective ν) :
    ∃ Wt : ℕ, Wt ≤ 8 * Wp + 8 * Ws + 8 * Wd + 8 * Wpd + 8 * Ww + 1000 +
        Cl * (1 * ((q + (r + 2) + 1) + 2) + ((q + (r + 2) + 1) + 2) + gNι q r +
          (encLEs (nzProg (q + (r + 2) + 1))).length + 1) ^ jl ∧
      IsTwin (niP Tp Tsc TD TP TW Tl) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
        (fun _ _ => encC (ECirc.map ν (lwordPhaseC ((q + (r + 2) + 1) + 2) (q + (r + 2) + 1) inW pad work a a
          (nzProg (q + (r + 2) + 1)) (1, 0))))
        (fun _ => Wt) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hX : IsTwin (outsP nzAtoms) 1 (fun xs m => xs = [((q + (r + 2) + 1 : ℕ) : ℤ)] ∧ (fun _ => True) m)
      (fun _ _ => encLEs (nzProg (q + (r + 2) + 1))) (fun _ => 2 * nzAtoms.length) (fun _ => B) :=
    outs_K nzAtoms (atoms_ws (by rfl)) (litH _ (by rfl)) (nzAtoms_ev _)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold niP
    exact mat_A (by stab) (call_A hp (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hP =>
    bind_A (x := ((hP + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 (by omega) hM) <|
    hget_A (A := hP + 4) (x := (q : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 (by omega) hvP4) <|
    bind_A (x := ((hP + 6 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvPl hM) <|
    hget_A (A := hP + 6) (x := (r : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvPl hvP6) <|
    mat_A (by stab) (call_A hs (atoms_ws (by rfl)) (fun _ hq => hq.1) B le_rfl (litH _ (by rfl))) fun hS =>
    bind_A (x := ((hS + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvSl hM) <|
    hget_A (A := hS + 1) (x := ((ν a : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvSl hvS) <|
    mat_A (by stab) (call_A hd (atoms_ws (by rfl)) (fun _ hq => hq.1.1) B le_rfl (litH _ (by rfl))) fun hD =>
    mat_A (by stab) (call_A hpd (atoms_ws (by rfl)) (fun _ hq => hq.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hPd =>
    mat_A (by stab) (call_A hw (atoms_ws (by rfl)) (fun _ hq => hq.1.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hW =>
    bind_A (x := ((q + r : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((q + (r + 2) + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((q + (r + 2) + 1) + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((((q + (r + 2) + 1) + 2) * 13 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((gNι q r : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by unfold gNι; omega) hZ)
      (hx := by evs; unfold gNι; push_cast; ring) <|
    mat_A (by stab) (call_A hX (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))) fun hXa =>
    call_A (mono_K (hl ((q + (r + 2) + 1) + 2) (q + (r + 2) + 1) 1 (gNι q r) inW pad work a a
        (nzProg (q + (r + 2) + 1)) (1, 0) ν hD hPd hW hXa) le_rfl hCl) (atoms_ws (by rfl))
      (fun m hq => by
        obtain ⟨⟨⟨⟨⟨⟨hA, -⟩, -⟩, hHD⟩, hHP⟩, hHW⟩, hHX⟩ := hq
        exact ⟨hHD, hHP, hHW, hHX, nzProg_ok _, by omega, by simp [nzProg], by simp, hinj hA⟩)
      B le_rfl (litH _ (by rfl))
  case bound =>
    simp only [nzAtoms, List.length_cons, List.length_nil, ← Nat.add_assoc, Nat.reduceAdd]
    omega

/-! ### `R_υ` -/

/-- **The second reflection's program.** -/
def ruP (Tp Tw Tsc TD TP TW Tl : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 6) <| .hget (.var 6) <|
  .bind .add (.var 7) (.lit 2) <|
  matP 9 (shiftP (Tw.call 1 9 [.var 8]) 9 1) <|
  .bind .add (.var 11) (.var 8) <| .hget (.var 12) <|
  .bind .add (.var 13) (.lit 1) <|
  .bind .add (.var 8) (.lit 1) <|
  matP 16 (shiftP (Tsc.call 3 16 [.var 0, .var 1, .var 2]) 16 1) <|
  .bind .add (.var 18) (.lit 1) <| .hget (.var 19) <|
  matP 21 (shiftP (TD.call 3 21 [.var 0, .var 1, .var 2]) 21 1) <|
  matP 24 (shiftP (TP.call 3 24 [.var 0, .var 1, .var 2]) 24 1) <|
  matP 27 (shiftP (TW.call 3 27 [.var 0, .var 1, .var 2]) 27 1) <|
  .bind .add (.var 15) (.lit 2) <|
  .bind .mul (.var 30) (.lit 20) <| .bind .add (.var 31) (.lit 2) <|
  matP 33 (shiftP ((outsP eqAtoms).call 3 33 [.var 13, .var 14, .var 15]) 33 1) <|
  Tl.call 13 36 [.var 30, .var 15, .lit 1, .var 32, .var 20, .var 20, .var 23, .var 26, .var 29, .var 35,
    .var 33, .lit 1, .lit 0]

set_option maxHeartbeats 4000000 in
theorem ru_chainG {W : Type} [DecidableEq W] {Tp Tw Tsc TD TP TW Tl : LProg} {Cl jl : ℕ} (n p i J r : ℕ)
    (vP vW vS : List ℤ) (inW : Fin (1 * ((r + 2) + 1)) ↪ W)
    (pad : Fin 1 × Fin (((r + 2) + 1) + 2 - ((r + 2) + 1)) → W) (work : Fin (gNυ r) → W) (a : W)
    (ν : W → ℕ) (hvP6 : vP.getD 6 0 = (r : ℤ)) (hvPl : 6 < vP.length)
    (hvW : vW.getD (r + 2) 0 = ((2 ^ (r + 2) : ℕ) : ℤ)) (hvWl : r + 2 < vW.length)
    (hvS : vS.getD 1 0 = ((ν a : ℕ) : ℤ)) (hvSl : 1 < vS.length)
    {Wp Ww2 Ws Wd Wpd Ww B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp) (fun _ => B))
    (hw2 : IsTwin Tw 1 (fun xs _ => xs = [((r + 2 : ℕ) : ℤ)] ∧ True) (fun _ _ => vW) (fun _ => Ww2)
      (fun _ => B))
    (hs : IsTwin Tsc 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => vS)
      (fun _ => Ws) (fun _ => B))
    (hd : IsTwin TD 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => encL (List.ofFn fun d : Fin (1 * ((r + 2) + 1)) => ν (inW d))) (fun _ => Wd) (fun _ => B))
    (hpd : IsTwin TP 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => encL ((List.finRange 1).flatMap fun i =>
        (List.finRange (((r + 2) + 1) + 2 - ((r + 2) + 1))).map fun j => ν (pad (i, j))))
      (fun _ => Wpd) (fun _ => B))
    (hw : IsTwin TW 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => encL (List.ofFn fun g : Fin (gNυ r) => ν (work g))) (fun _ => Ww) (fun _ => B))
    (hl : LPh Tl Cl jl W) (hCl : Cl ≤ B) (hBv : 1000 * (r + 10) ≤ B)
    (hcB : 2 ^ (r + 2) + 1 < 2 ^ B)
    (hinj : i + 1 ≤ J → Function.Injective ν) :
    ∃ Wt : ℕ, Wt ≤ 8 * Wp + 8 * Ww2 + 8 * Ws + 8 * Wd + 8 * Wpd + 8 * Ww + 1000 +
        Cl * (1 * (((r + 2) + 1) + 2) + (((r + 2) + 1) + 2) + gNυ r +
          (encLEs (eqProg ((r + 2) + 1) (2 ^ (r + 2)))).length + 1) ^ jl ∧
      IsTwin (ruP Tp Tw Tsc TD TP TW Tl) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J)
        (fun _ _ => encC (ECirc.map ν (lwordPhaseC (((r + 2) + 1) + 2) ((r + 2) + 1) inW pad work a a
          (eqProg ((r + 2) + 1) (2 ^ (r + 2))) (1, 0))))
        (fun _ => Wt) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hX : IsTwin (outsP eqAtoms) 3 (fun xs m => xs = [((2 ^ (r + 2) : ℕ) : ℤ), ((2 ^ (r + 2) + 1 : ℕ) : ℤ),
      (((r + 2) + 1 : ℕ) : ℤ)] ∧ (fun _ => True) m)
      (fun _ _ => encLEs (eqProg ((r + 2) + 1) (2 ^ (r + 2)))) (fun _ => 2 * eqAtoms.length) (fun _ => B) :=
    outs_K eqAtoms (atoms_ws (by rfl)) (litH _ (by rfl)) (eqAtoms_ev _ _)
  have hpow : ∀ {x Z : ℕ}, x < 2 ^ B → B ≤ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := fun hx hZ => by
    rw [Int.natAbs_natCast]
    exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hZ)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold ruP
    exact mat_A (by stab) (call_A hp (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hP =>
    bind_A (x := ((hP + 6 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvPl hM) <|
    hget_A (A := hP + 6) (x := (r : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvPl hvP6) <|
    bind_A (x := ((r + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    mat_A (by stab) (call_A hw2 (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hW2 =>
    bind_A (x := ((hW2 + (r + 2) : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m _ hq hM => heapAt_addr hq.2 hvWl hM) <|
    hget_A (A := hW2 + (r + 2)) (x := ((2 ^ (r + 2) : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvWl hvW) <|
    bind_A (x := ((2 ^ (r + 2) + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => hpow hcB hZ) <|
    bind_A (x := (((r + 2) + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    mat_A (by stab) (call_A hs (atoms_ws (by rfl)) (fun _ hq => hq.1.1) B le_rfl (litH _ (by rfl))) fun hS =>
    bind_A (x := ((hS + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvSl hM) <|
    hget_A (A := hS + 1) (x := ((ν a : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvSl hvS) <|
    mat_A (by stab) (call_A hd (atoms_ws (by rfl)) (fun _ hq => hq.1.1.1) B le_rfl (litH _ (by rfl))) fun hD =>
    mat_A (by stab) (call_A hpd (atoms_ws (by rfl)) (fun _ hq => hq.1.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hPd =>
    mat_A (by stab) (call_A hw (atoms_ws (by rfl)) (fun _ hq => hq.1.1.1.1.1) B le_rfl (litH _ (by rfl)))
      fun hW =>
    bind_A (x := ((((r + 2) + 1) + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (((((r + 2) + 1) + 2) * 20 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((gNυ r : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by unfold gNυ; omega) hZ)
      (hx := by evs; unfold gNυ; push_cast; ring) <|
    mat_A (by stab) (call_A hX (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))) fun hXa =>
    call_A (mono_K (hl (((r + 2) + 1) + 2) ((r + 2) + 1) 1 (gNυ r) inW pad work a a
        (eqProg ((r + 2) + 1) (2 ^ (r + 2))) (1, 0) ν hD hPd hW hXa) le_rfl hCl) (atoms_ws (by rfl))
      (fun m hq => by
        obtain ⟨⟨⟨⟨⟨⟨⟨hA, -⟩, -⟩, -⟩, hHD⟩, hHP⟩, hHW⟩, hHX⟩ := hq
        exact ⟨hHD, hHP, hHW, hHX, eqProg_ok _ _, by omega, by simp [eqProg], by simp, hinj hA⟩)
      B le_rfl (litH _ (by rfl))
  case bound =>
    simp only [eqAtoms, List.length_cons, List.length_nil, ← Nat.add_assoc, Nat.reduceAdd]
    omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis
