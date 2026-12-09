import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Chains
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Two levels each: an outer chain reads the parameters and the default wire's number (the scalar table,
index `iS`) and calls an inner chain over `[n, p, parameters, ν dflt]`, which copies the tables to the
heap and calls TwinLX's `lwordBen_twin` (`ben_chain`) or `lwordPhaseC_twin` (`phs_chain`, default
wire = phase target, output bit `(1, 0)`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-! ### The Bennett circuit -/

def benInP (TD TP TW TO TX TQ Tb : LProg) : LProg :=
  matP 8 (shiftP (TD.call 2 8 [.var 0, .var 1]) 8 1) <|
  matP 11 (shiftP (TP.call 2 11 [.var 0, .var 1]) 11 1) <|
  matP 14 (shiftP (TW.call 2 14 [.var 0, .var 1]) 14 1) <|
  matP 17 (shiftP (TO.call 2 17 [.var 0, .var 1]) 17 1) <|
  matP 20 (shiftP (TX.call 2 20 [.var 0, .var 1]) 20 1) <|
  matP 23 (shiftP (TQ.call 2 23 [.var 0, .var 1]) 23 1) <|
  Tb.call 13 26 [.var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 10, .var 13, .var 16, .var 19,
    .var 22, .var 20, .var 25]

set_option maxHeartbeats 2000000 in
theorem benIn_chain {TD TP TW TO TX TQ Tb : LProg} {Cb jb : ℕ} (n p Wd K nn m G : ℕ)
    (Wt : Type) [DecidableEq Wt] (inW : Fin (nn * K) ↪ Wt) (outW : Fin m ↪ Wt)
    (pad : Fin nn × Fin (Wd - K) → Wt) (work : Fin G → Wt) (dflt : Wt) (xs : List LE)
    (o : Fin m → ℕ × ℕ) (ν : Wt → ℕ) {WD WP WW WO WX WQ B : ℕ}
    (hD : IsTwin TD 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun d : Fin (nn * K) => ν (inW d))) (fun _ => WD) (fun _ => B))
    (hP : IsTwin TP 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL ((List.finRange nn).flatMap fun i =>
        (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) (fun _ => WP) (fun _ => B))
    (hW : IsTwin TW 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun g : Fin G => ν (work g))) (fun _ => WW) (fun _ => B))
    (hO : IsTwin TO 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun j : Fin m => ν (outW j))) (fun _ => WO) (fun _ => B))
    (hX : IsTwin TX 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encLEs xs)
      (fun _ => WX) (fun _ => B))
    (hQ : IsTwin TQ 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn o)) (fun _ => WQ) (fun _ => B))
    (hb : BenT Tb Cb jb) (hCb : Cb ≤ B) (hB5 : 5 ≤ B)
    (hok : LLetsOK xs nn) (hWd : 1 ≤ Wd) (ho : ∀ q, (o q).1 < nn + xs.length ∧ (o q).2 < Wd)
    (hinj : Function.Injective ν) :
    IsTwin (benInP TD TP TW TO TX TQ Tb) 8 (fun ys _ => ys = [(n : ℤ), (p : ℤ), (Wd : ℤ), (K : ℤ),
        (nn : ℤ), (m : ℤ), (G : ℤ), ((ν dflt : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encC (ECirc.map ν (RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o))))
      (fun _ => 8 * WD + (8 * WP + (8 * WW + (8 * WO + (8 * WX + (8 * WQ +
        Cb * (nn * Wd + Wd + m + G + (encLEs xs).length + 1) ^ jb + 10) + 10) + 10) + 10) + 10) + 10)
      (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  unfold benInP
  refine mat_A (by stab13) (call_A hD (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hDa => ?_
  refine mat_A (by stab13) (call_A hP (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hPd => ?_
  refine mat_A (by stab13) (call_A hW (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hWa => ?_
  refine mat_A (by stab13) (call_A hO (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hOa => ?_
  refine mat_A (by stab13) (call_A hX (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hXa => ?_
  refine mat_A (by stab13) (call_A hQ (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hQa => ?_
  exact call_A (hb Wt Wd K nn m G inW outW pad work dflt xs o ν hDa hPd hWa hOa hXa hQa) (atoms_ws (by rfl))
    (fun M hq => by
      obtain ⟨⟨⟨⟨⟨⟨-, hHD⟩, hHP⟩, hHW⟩, hHO⟩, hHX⟩, hHQ⟩ := hq
      exact ⟨hHD, hHP, hHW, hHO, hHX, hHQ, hok, hWd, ho, hinj⟩)
    B hCb (litH _ (by rfl))

def benP (Tpar TS TIn : LProg) (iS : ℤ) : LProg :=
  matP 2 (shiftP Tpar 2 1) <|
  .bind .add (.var 4) (.lit 0) <| .hget (.var 5) <|
  .bind .add (.var 4) (.lit 1) <| .hget (.var 7) <|
  .bind .add (.var 4) (.lit 2) <| .hget (.var 9) <|
  .bind .add (.var 4) (.lit 3) <| .hget (.var 11) <|
  .bind .add (.var 4) (.lit 4) <| .hget (.var 13) <|
  matP 15 (shiftP (TS.call 2 15 [.var 0, .var 1]) 15 1) <|
  .bind .add (.var 17) (.lit iS) <| .hget (.var 18) <|
  TIn.call 8 20 [.var 0, .var 1, .var 6, .var 8, .var 10, .var 12, .var 14, .var 19]

set_option maxHeartbeats 2000000 in
theorem ben_chain {Tpar TS TD TP TW TO TX TQ Tb : LProg} {Cb jb : ℕ} (n p Wd K nn m G : ℕ)
    (Wt : Type) [DecidableEq Wt] (inW : Fin (nn * K) ↪ Wt) (outW : Fin m ↪ Wt)
    (pad : Fin nn × Fin (Wd - K) → Wt) (work : Fin G → Wt) (dflt : Wt) (xs : List LE)
    (o : Fin m → ℕ × ℕ) (ν : Wt → ℕ) (vS : List ℤ) (iS : ℕ) (hiS : iS < vS.length)
    (hS : vS.getD iS 0 = ((ν dflt : ℕ) : ℤ)) {Wpar WS WD WP WW WO WX WQ B : ℕ}
    (hpar : IsTwin Tpar 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => [(Wd : ℤ), (K : ℤ), (nn : ℤ), (m : ℤ), (G : ℤ)]) (fun _ => Wpar) (fun _ => B))
    (hs : IsTwin TS 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vS) (fun _ => WS)
      (fun _ => B))
    (hD : IsTwin TD 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun d : Fin (nn * K) => ν (inW d))) (fun _ => WD) (fun _ => B))
    (hP : IsTwin TP 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL ((List.finRange nn).flatMap fun i =>
        (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) (fun _ => WP) (fun _ => B))
    (hW : IsTwin TW 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun g : Fin G => ν (work g))) (fun _ => WW) (fun _ => B))
    (hO : IsTwin TO 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun j : Fin m => ν (outW j))) (fun _ => WO) (fun _ => B))
    (hX : IsTwin TX 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encLEs xs)
      (fun _ => WX) (fun _ => B))
    (hQ : IsTwin TQ 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn o)) (fun _ => WQ) (fun _ => B))
    (hb : BenT Tb Cb jb) (hCb : Cb ≤ B) (hB5 : 5 ≤ B)
    (hok : LLetsOK xs nn) (hWd : 1 ≤ Wd) (ho : ∀ q, (o q).1 < nn + xs.length ∧ (o q).2 < Wd)
    (hinj : Function.Injective ν) :
    ∃ W : ℕ, W ≤ 8 * Wpar + 8 * WS + 8 * WD + 8 * WP + 8 * WW + 8 * WO + 8 * WX + 8 * WQ +
        Cb * (nn * Wd + Wd + m + G + (encLEs xs).length + 1) ^ jb + 300 ∧
      IsTwin (benP Tpar TS (benInP TD TP TW TO TX TQ Tb) (iS : ℤ)) 2
        (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
        (fun _ _ => encC (ECirc.map ν (RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o))))
        (fun _ => W) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hIn := benIn_chain n p Wd K nn m G Wt inW outW pad work dflt xs o ν hD hP hW hO hX hQ hb hCb hB5
    hok hWd ho hinj
  refine ⟨8 * Wpar + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (8 * WS + (1 + (2 + ((8 * WD + (8 * WP + (8 * WW + (8 * WO + (8 * WX + (8 * WQ + Cb * (nn * Wd + Wd + m + G + (encLEs xs).length + 1) ^ jb + 10) + 10) + 10) + 10) + 10) + 10)))) + 10))))))))))) + 10, by omega, ?_⟩
  unfold benP
  refine mat_A (by stab13) hpar fun hPa => ?_
  refine bind_A (x := ((hPa + 0 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := 0) (by simp) hM) ?_
  refine hget_A (A := hPa + 0) (x := (Wd : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => readK hq.2 0 (by simp)) ?_
  refine bind_A (x := ((hPa + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := 1) (by simp) hM) ?_
  refine hget_A (A := hPa + 1) (x := (K : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => readK hq.2 1 (by simp)) ?_
  refine bind_A (x := ((hPa + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := 2) (by simp) hM) ?_
  refine hget_A (A := hPa + 2) (x := (nn : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => readK hq.2 2 (by simp)) ?_
  refine bind_A (x := ((hPa + 3 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := 3) (by simp) hM) ?_
  refine hget_A (A := hPa + 3) (x := (m : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => readK hq.2 3 (by simp)) ?_
  refine bind_A (x := ((hPa + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := 4) (by simp) hM) ?_
  refine hget_A (A := hPa + 4) (x := (G : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => readK hq.2 4 (by simp)) ?_
  refine mat_A (by stab13) (call_A hs (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hSa => ?_
  refine bind_A (x := ((hSa + iS : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := iS) hiS hM) ?_
  refine hget_A (A := hSa + iS) (x := ((ν dflt : ℕ) : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => by rw [← hS]; exact readK hq.2 iS hiS) ?_
  exact call_A hIn (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))

/-! ### The phase oracle -/

def phsInP (TD TP TW TX Tph : LProg) : LProg :=
  matP 7 (shiftP (TD.call 2 7 [.var 0, .var 1]) 7 1) <|
  matP 10 (shiftP (TP.call 2 10 [.var 0, .var 1]) 10 1) <|
  matP 13 (shiftP (TW.call 2 13 [.var 0, .var 1]) 13 1) <|
  matP 16 (shiftP (TX.call 2 16 [.var 0, .var 1]) 16 1) <|
  Tph.call 13 19 [.var 2, .var 3, .var 4, .var 5, .var 6, .var 6, .var 9, .var 12, .var 15, .var 18,
    .var 16, .lit 1, .lit 0]

set_option maxHeartbeats 2000000 in
theorem phsIn_chain {TD TP TW TX Tph : LProg} {Cp jp : ℕ} (n p Wd K nn G : ℕ)
    (Wt : Type) [DecidableEq Wt] (inW : Fin (nn * K) ↪ Wt) (pad : Fin nn × Fin (Wd - K) → Wt)
    (work : Fin G → Wt) (a : Wt) (xs : List LE) (ν : Wt → ℕ) {WD WP WW WX B : ℕ}
    (hD : IsTwin TD 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun d : Fin (nn * K) => ν (inW d))) (fun _ => WD) (fun _ => B))
    (hP : IsTwin TP 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL ((List.finRange nn).flatMap fun i =>
        (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) (fun _ => WP) (fun _ => B))
    (hW : IsTwin TW 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun g : Fin G => ν (work g))) (fun _ => WW) (fun _ => B))
    (hX : IsTwin TX 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encLEs xs)
      (fun _ => WX) (fun _ => B))
    (hph : PhsT Tph Cp jp) (hCp : Cp ≤ B) (hB5 : 5 ≤ B)
    (hok : LLetsOK xs nn) (hWd : 2 ≤ Wd) (hxs : 1 < nn + xs.length) (hinj : Function.Injective ν) :
    IsTwin (phsInP TD TP TW TX Tph) 7 (fun ys _ => ys = [(n : ℤ), (p : ℤ), (Wd : ℤ), (K : ℤ), (nn : ℤ),
        (G : ℤ), ((ν a : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encC (ECirc.map ν (lwordPhaseC Wd K inW pad work a a xs (1, 0))))
      (fun _ => 8 * WD + (8 * WP + (8 * WW + (8 * WX +
        Cp * (nn * Wd + Wd + G + (encLEs xs).length + 1) ^ jp + 10) + 10) + 10) + 10) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  unfold phsInP
  refine mat_A (by stab13) (call_A hD (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hDa => ?_
  refine mat_A (by stab13) (call_A hP (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hPd => ?_
  refine mat_A (by stab13) (call_A hW (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hWa => ?_
  refine mat_A (by stab13) (call_A hX (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hXa => ?_
  exact call_A (hph Wt Wd K nn G inW pad work a a xs (1, 0) ν hDa hPd hWa hXa) (atoms_ws (by rfl))
    (fun M hq => by
      obtain ⟨⟨⟨⟨-, hHD⟩, hHP⟩, hHW⟩, hHX⟩ := hq
      exact ⟨hHD, hHP, hHW, hHX, hok, by omega, hxs, by simp; omega, hinj⟩)
    B hCp (litH _ (by rfl))

def phsP (Tpar TS TIn : LProg) (iS : ℤ) : LProg :=
  matP 2 (shiftP Tpar 2 1) <|
  .bind .add (.var 4) (.lit 0) <| .hget (.var 5) <|
  .bind .add (.var 4) (.lit 1) <| .hget (.var 7) <|
  .bind .add (.var 4) (.lit 2) <| .hget (.var 9) <|
  .bind .add (.var 4) (.lit 3) <| .hget (.var 11) <|
  matP 13 (shiftP (TS.call 2 13 [.var 0, .var 1]) 13 1) <|
  .bind .add (.var 15) (.lit iS) <| .hget (.var 16) <|
  TIn.call 7 18 [.var 0, .var 1, .var 6, .var 8, .var 10, .var 12, .var 17]

set_option maxHeartbeats 2000000 in
theorem phs_chain {Tpar TS TD TP TW TX Tph : LProg} {Cp jp : ℕ} (n p Wd K nn G : ℕ)
    (Wt : Type) [DecidableEq Wt] (inW : Fin (nn * K) ↪ Wt) (pad : Fin nn × Fin (Wd - K) → Wt)
    (work : Fin G → Wt) (a : Wt) (xs : List LE) (ν : Wt → ℕ) (vS : List ℤ) (iS : ℕ)
    (hiS : iS < vS.length) (hS : vS.getD iS 0 = ((ν a : ℕ) : ℤ))
    {Wpar WS WD WP WW WX B : ℕ}
    (hpar : IsTwin Tpar 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => [(Wd : ℤ), (K : ℤ), (nn : ℤ), (G : ℤ)]) (fun _ => Wpar) (fun _ => B))
    (hs : IsTwin TS 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vS) (fun _ => WS)
      (fun _ => B))
    (hD : IsTwin TD 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun d : Fin (nn * K) => ν (inW d))) (fun _ => WD) (fun _ => B))
    (hP : IsTwin TP 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL ((List.finRange nn).flatMap fun i =>
        (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) (fun _ => WP) (fun _ => B))
    (hW : IsTwin TW 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL (List.ofFn fun g : Fin G => ν (work g))) (fun _ => WW) (fun _ => B))
    (hX : IsTwin TX 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encLEs xs)
      (fun _ => WX) (fun _ => B))
    (hph : PhsT Tph Cp jp) (hCp : Cp ≤ B) (hB5 : 5 ≤ B)
    (hok : LLetsOK xs nn) (hWd : 2 ≤ Wd) (hxs : 1 < nn + xs.length) (hinj : Function.Injective ν) :
    ∃ W : ℕ, W ≤ 8 * Wpar + 8 * WS + 8 * WD + 8 * WP + 8 * WW + 8 * WX +
        Cp * (nn * Wd + Wd + G + (encLEs xs).length + 1) ^ jp + 300 ∧
      IsTwin (phsP Tpar TS (phsInP TD TP TW TX Tph) (iS : ℤ)) 2
        (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True)
        (fun _ _ => encC (ECirc.map ν (lwordPhaseC Wd K inW pad work a a xs (1, 0))))
        (fun _ => W) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hIn := phsIn_chain n p Wd K nn G Wt inW pad work a xs ν hD hP hW hX hph hCp hB5 hok hWd hxs hinj
  refine ⟨8 * Wpar + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (8 * WS + (1 + (2 + ((8 * WD + (8 * WP + (8 * WW + (8 * WX + Cp * (nn * Wd + Wd + G + (encLEs xs).length + 1) ^ jp + 10) + 10) + 10) + 10)))) + 10))))))))) + 10, by omega, ?_⟩
  unfold phsP
  refine mat_A (by stab13) hpar fun hPa => ?_
  refine bind_A (x := ((hPa + 0 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := 0) (by simp) hM) ?_
  refine hget_A (A := hPa + 0) (x := (Wd : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => readK hq.2 0 (by simp)) ?_
  refine bind_A (x := ((hPa + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := 1) (by simp) hM) ?_
  refine hget_A (A := hPa + 1) (x := (K : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => readK hq.2 1 (by simp)) ?_
  refine bind_A (x := ((hPa + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := 2) (by simp) hM) ?_
  refine hget_A (A := hPa + 2) (x := (nn : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => readK hq.2 2 (by simp)) ?_
  refine bind_A (x := ((hPa + 3 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := 3) (by simp) hM) ?_
  refine hget_A (A := hPa + 3) (x := (G : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => readK hq.2 3 (by simp)) ?_
  refine mat_A (by stab13) (call_A hs (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
    fun hSa => ?_
  refine bind_A (x := ((hSa + iS : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
    (fun Z m _ hq hM => heapAt_addr hq.2 (j := iS) hiS hM) ?_
  refine hget_A (A := hSa + iS) (x := ((ν a : ℕ) : ℤ)) (ws_var (by norm_num)) (by bx13)
    (fun m hq => by rw [← hS]; exact readK hq.2 iS hiS) ?_
  exact call_A hIn (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
