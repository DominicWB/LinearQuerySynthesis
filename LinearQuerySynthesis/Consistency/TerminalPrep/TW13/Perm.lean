import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Params
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`permP`: the parameters `[Wd, K, n, G, dflt]`, the numbering table, the two let-programs, the output map
(each a twin over `[n, p]`, copied to the heap), then `lpermCan_twin`. Proves `perm_chain` here;
`perm_np` (`NPTwin` form) is proved downstream in `TW13/Np.lean`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- **The canonical permutation circuit's program** over `[n, p]`. -/
def permP (Tpar Tn Tf Ti To Tl : LProg) : LProg :=
  matP 2 (shiftP Tpar 2 1) <|
  .bind .add (.var 4) (.lit 0) <| .hget (.var 5) <|
  .bind .add (.var 4) (.lit 1) <| .hget (.var 7) <|
  .bind .add (.var 4) (.lit 2) <| .hget (.var 9) <|
  .bind .add (.var 4) (.lit 3) <| .hget (.var 11) <|
  .bind .add (.var 4) (.lit 4) <| .hget (.var 13) <|
  matP 15 (shiftP (Tn.call 2 15 [.var 0, .var 1]) 15 1) <|
  matP 18 (shiftP (Tf.call 2 18 [.var 0, .var 1]) 18 1) <|
  matP 21 (shiftP (Ti.call 2 21 [.var 0, .var 1]) 21 1) <|
  matP 24 (shiftP (To.call 2 24 [.var 0, .var 1]) 24 1) <|
  Tl.call 13 27 [.var 6, .var 8, .var 10, .var 12, .var 14, .lit 0, .var 17, .var 20, .var 18, .var 23,
    .var 21, .var 26, .var 26]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- **The canonical permutation circuit over `[n, p]`**, for any values. -/
theorem perm_chain {Tpar Tn Tf Ti To Tl : LProg} {Cl jl : ℕ} (n p Wd K nn G : ℕ) (dflt : LocW Wd K nn G)
    (xsF xsI : List LE) (o : Fin (nn * K) → ℕ × ℕ) (ν : LocW Wd K nn G → ℕ) {Wpar Wn Wf Wi Wo B : ℕ}
    (hpar : IsTwin Tpar 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => [(Wd : ℤ), (K : ℤ), (nn : ℤ), (G : ℤ),
        (((Enum.equiv dflt : Fin (Enum.card (LocW Wd K nn G))) : ℕ) : ℤ)]) (fun _ => Wpar) (fun _ => B))
    (hn : IsTwin Tn 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => encL ((Enum.labels (LocW Wd K nn G)).map ν)) (fun _ => Wn) (fun _ => B))
    (hf : IsTwin Tf 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encLEs xsF)
      (fun _ => Wf) (fun _ => B))
    (hi : IsTwin Ti 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encLEs xsI)
      (fun _ => Wi) (fun _ => B))
    (ho : IsTwin To 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => TwinRC.encPr (List.ofFn o))
      (fun _ => Wo) (fun _ => B))
    (hl : LPT Tl Cl jl) (hCl : Cl ≤ B) (hB5 : 5 ≤ B)
    (hF : LLetsOK xsF nn) (hI : LLetsOK xsI nn) (hWd : 1 ≤ Wd)
    (hoF : ∀ q, (o q).1 < nn + xsF.length ∧ (o q).2 < Wd)
    (hoI : ∀ q, (o q).1 < nn + xsI.length ∧ (o q).2 < Wd) :
    ∃ W : ℕ, W ≤ 8 * Wpar + 8 * Wn + 8 * Wf + 8 * Wi + 8 * Wo +
        Cl * (nn * (Wd + K) + Wd + G + (encLEs xsF).length + (encLEs xsI).length + 0 + 1) ^ jl + 200 ∧
      IsTwin (permP Tpar Tn Tf Ti To Tl) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True)
        (fun _ _ => encCz 0 (ECirc.map ν (lpermCan Wd K nn G dflt xsF xsI o o))) (fun _ => W)
        (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  refine ⟨8 * Wpar + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (8 * Wn + (8 * Wf + (8 * Wi + (8 * Wo + (Cl * (nn * (Wd + K) + Wd + G + (encLEs xsF).length + (encLEs xsI).length + 0 + 1) ^ jl) + 10) + 10) + 10) + 10))))))))))) + 10, ?bound, ?twin⟩
  case twin =>
    unfold permP
    refine mat_A (by stab13) hpar fun hP => ?_
    refine bind_A (x := ((hP + 0 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13) (fun Z m _ hq hM => heapAt_addr hq.2 (j := 0) (by simp) hM) ?_
    refine hget_A (A := hP + 0) (x := (Wd : ℤ)) (ws_var (by norm_num)) (by bx13) (fun m hq => readK hq.2 0 (by simp)) ?_
    refine bind_A (x := ((hP + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13) (fun Z m _ hq hM => heapAt_addr hq.2 (j := 1) (by simp) hM) ?_
    refine hget_A (A := hP + 1) (x := (K : ℤ)) (ws_var (by norm_num)) (by bx13) (fun m hq => readK hq.2 1 (by simp)) ?_
    refine bind_A (x := ((hP + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13) (fun Z m _ hq hM => heapAt_addr hq.2 (j := 2) (by simp) hM) ?_
    refine hget_A (A := hP + 2) (x := (nn : ℤ)) (ws_var (by norm_num)) (by bx13) (fun m hq => readK hq.2 2 (by simp)) ?_
    refine bind_A (x := ((hP + 3 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13) (fun Z m _ hq hM => heapAt_addr hq.2 (j := 3) (by simp) hM) ?_
    refine hget_A (A := hP + 3) (x := (G : ℤ)) (ws_var (by norm_num)) (by bx13) (fun m hq => readK hq.2 3 (by simp)) ?_
    refine bind_A (x := ((hP + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13) (fun Z m _ hq hM => heapAt_addr hq.2 (j := 4) (by simp) hM) ?_
    refine hget_A (A := hP + 4) (x := (((Enum.equiv dflt : Fin (Enum.card (LocW Wd K nn G))) : ℕ) : ℤ)) (ws_var (by norm_num)) (by bx13) (fun m hq => readK hq.2 4 (by simp)) ?_
    refine mat_A (by stab13) (call_A hn (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))) fun hN => ?_
    refine mat_A (by stab13) (call_A hf (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))) fun hF' => ?_
    refine mat_A (by stab13) (call_A hi (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))) fun hI' => ?_
    refine mat_A (by stab13) (call_A ho (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))) fun hO => ?_
    exact call_A (hl Wd K nn G dflt xsF xsI o o ν 0 hN hF' hI' hO hO) (atoms_ws (by rfl)) (fun m hq => by obtain ⟨⟨⟨⟨⟨-, -⟩, hHN⟩, hHF⟩, hHI⟩, hHO⟩ := hq; exact ⟨hHN, hHF, hHI, hHO, hHO, hF, hI, hWd, hoF, hoI⟩) B hCl (litH _ (by rfl))
  case bound =>
    simp only [← Nat.add_assoc, Nat.reduceAdd]
    omega

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
