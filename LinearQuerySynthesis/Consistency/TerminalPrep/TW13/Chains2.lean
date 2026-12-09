import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Chains
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`on_chain` (TwinRC `onWs_twin`), `look_chain` (a lookup entry), `flip_chain` (the flag flip),
`adj_chain` (`adjC_twin`), `rnd_chain` (TwinRC `roundW_twin`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW Refined.CoefG

/-! ### One-qubit words on numbered wires -/

def onP (Tt Tw To : LProg) : LProg :=
  matP 2 (shiftP Tt 2 1) <|
  matP 5 (shiftP (Tw.call 2 5 [.var 0, .var 1]) 5 1) <|
  To.call 4 8 [.var 2, .var 4, .var 7, .var 5]

set_option maxHeartbeats 2000000 in
theorem on_chain {Tt Tw To : LProg} {Co : ℕ} (n p kk : ℕ) (w : List OG) (ρ : Fin kk → ℕ) {Wt Ww B : ℕ}
    (ht : IsTwin Tt 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encL (List.ofFn ρ))
      (fun _ => Wt) (fun _ => B))
    (hw : IsTwin Tw 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encOGL w)
      (fun _ => Ww) (fun _ => B))
    (ho : OnT To Co) (hCo : Co ≤ B) (hB5 : 5 ≤ B) :
    ∃ W : ℕ, W ≤ 8 * Wt + 8 * Ww + Co * ((kk + 1) * (w.length + 1)) + 30 ∧
      IsTwin (onP Tt Tw To) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True)
        (fun _ _ => encC (ECirc.map ρ (onWs fun _ : Fin kk => w))) (fun _ => W) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold onP
    exact mat_A (by stab13) ht fun hT =>
    mat_A (by stab13) (call_A hw (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hW =>
    call_A (ho kk w ρ hT hW) (atoms_ws (by rfl)) (fun m hq => ⟨hq.1.2, hq.2⟩) B hCo (litH _ (by rfl)) rfl
      (by simp [argVals, Atom.ev, encL, encOGL])
  case bound =>
    omega

/-! ### A lookup entry -/

def lookP (Tt : LProg) (tg : ℤ) : LProg :=
  matP 2 (shiftP Tt 2 1) (.seq (outsP [.lit 4, .lit tg, .var 2]) (outHP.call 2 5 [.var 4, .var 2]))

set_option maxHeartbeats 2000000 in
theorem look_chain {Tt : LProg} (n p : ℕ) (l : List ℕ) (tg : ℤ) (htg : tg.natAbs < 32) {Wt B : ℕ}
    (ht : IsTwin Tt 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encL l)
      (fun _ => Wt) (fun _ => B)) (hB5 : 5 ≤ B) :
    ∃ W : ℕ, W ≤ 8 * Wt + 7 * l.length + 30 ∧
      IsTwin (lookP Tt tg) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True)
        (fun _ _ => [4, tg, (l.length : ℤ)] ++ encL l) (fun _ => W) (fun _ => B) := by
  have hlen : (encL l).length = l.length := by simp [encL]
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold lookP
    exact mat_A (by stab13) ht fun h =>
      seqK (by stab13)
        (outsK (k := 5) [.lit 4, .lit tg, .var 2] (v := [4, tg, (l.length : ℤ)])
          (by simp [Atom.ev, hlen]) B hB5 rfl (by simp [Atom.litb, htg]))
        (call_A (outH_twin (encL l) h) (atoms_ws (by rfl)) (fun m hq => hq.2) B (Nat.zero_le _)
          (fun Z _ a ha => by simp at ha; rcases ha with rfl | rfl <;> trivial))
  case bound =>
    simp only [hlen, List.length_cons, List.length_nil]
    omega

/-! ### The flag flip -/

/-- `encC [H f, T f, T f, T f, T f, H f]` over the flag at variable `6`. -/
def flipAtoms : List Atom :=
  [.lit 0, .var 6, .lit 0, .lit 1, .var 6, .lit 0, .lit 1, .var 6, .lit 0, .lit 1, .var 6, .lit 0,
    .lit 1, .var 6, .lit 0, .lit 0, .var 6, .lit 0]

def flipP (TS : LProg) : LProg :=
  matP 2 (shiftP TS 2 1) <| .bind .add (.var 4) (.lit 2) <| .hget (.var 5) <| outsP flipAtoms

set_option maxHeartbeats 2000000 in
theorem flip_chain {TS : LProg} (n p f : ℕ) (vS : List ℤ) (hS : vS.getD 2 0 = (f : ℤ))
    (hSl : 2 < vS.length) {WS B : ℕ}
    (hs : IsTwin TS 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vS) (fun _ => WS)
      (fun _ => B)) (hB5 : 5 ≤ B) :
    ∃ W : ℕ, W ≤ 8 * WS + 60 ∧
      IsTwin (flipP TS) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True)
        (fun _ _ => encC [EG.H f, EG.T f, EG.T f, EG.T f, EG.T f, EG.H f]) (fun _ => W) (fun _ => B) := by
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold flipP
    exact mat_A (by stab13) hs fun h =>
      bind_A (x := ((h + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
        (fun Z m _ hq hM => heapAt_addr hq.2 (j := 2) hSl hM) <|
      hget_A (A := h + 2) (x := (f : ℤ)) (ws_var (by norm_num)) (by bx13)
        (fun m hq => by rw [← hS]; exact readK hq.2 2 hSl) <|
      outsK flipAtoms (by simp [flipAtoms, Atom.ev, encC, IBC.LP.encG]) B hB5 rfl rfl
  case bound =>
    simp only [flipAtoms, List.length_cons, List.length_nil, ← Nat.add_assoc, Nat.reduceAdd]
    omega

/-! ### The adjoint of a numbered circuit -/

def adjP (Tc : LProg) : LProg :=
  matP 2 (shiftP Tc 2 1) <| .bind .div (.var 2) (.lit 3) <| adjCP.call 2 6 [.var 4, .var 5]

set_option maxHeartbeats 2000000 in
theorem adj_chain {Tc : LProg} (n p : ℕ) (c : List (EG ℕ)) {Wc B : ℕ}
    (hc : IsTwin Tc 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encC c) (fun _ => Wc)
      (fun _ => B)) (hB5 : 5 ≤ B) :
    ∃ W : ℕ, W ≤ 8 * Wc + 36 * c.length + 20 ∧
      IsTwin (adjP Tc) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True)
        (fun _ _ => encC (ECirc.adj c)) (fun _ => W) (fun _ => B) := by
  have hlen : (encC c).length = 3 * c.length := encC_len c
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold adjP
    exact mat_A (by stab13) hc fun h =>
      bind_A (x := (c.length : ℤ)) .div (ws_var (by norm_num)) trivial
        (by
          show (((encC c).length : ℕ) : ℤ) / 3 = _
          rw [hlen]; push_cast; omega)
        (fun Z m _ hq hM => by
          have h1 := hq.2.1
          have h2 := hM.2.2.2
          rw [Int.natAbs_natCast]; omega) <|
      call_A (adjC_twin c h) (atoms_ws (by rfl)) (fun m hq => hq.2) B (by omega)
        (fun Z _ a ha => by simp at ha; rcases ha with rfl | rfl <;> trivial)
  case bound =>
    omega

/-! ### One amplification round -/

def rndP (Tp TC TG Tr : LProg) (pk : ℤ) : LProg :=
  matP 2 (shiftP Tp 2 1) <|
  .bind .add (.var 4) (.lit 6) <| .hget (.var 5) <|
  matP 7 (shiftP (TC.call 2 7 [.var 0, .var 1]) 7 1) <|
  matP 10 (shiftP (TG.call 2 10 [.var 0, .var 1]) 10 1) <|
  Tr.call 4 13 [.var 6, .lit pk, .var 9, .var 12]

set_option maxHeartbeats 2000000 in
theorem rnd_chain {Tp TC TG Tr : LProg} {Cr : ℕ} (n p r : ℕ) (X : Type) [Fintype X] [DecidableEq X]
    (cw : Fin (2 * r + 5) ↪ X) (k : PK) (ρ : Wg X r → ℕ) (vP : List ℤ) (hvP : vP.getD 6 0 = (r : ℤ))
    (hvPl : 6 < vP.length) {Wp WC WG B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp)
      (fun _ => B))
    (hC : IsTwin TC 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => tblC cw ρ) (fun _ => WC)
      (fun _ => B))
    (hG : IsTwin TG 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => tblG ρ) (fun _ => WG)
      (fun _ => B))
    (hr : RndT Tr Cr) (hCr : Cr ≤ B) (hB5 : 5 ≤ B) (hinj : Function.Injective ρ) :
    ∃ W : ℕ, W ≤ 8 * Wp + 8 * WC + 8 * WG + Cr * (r + 1) + 60 ∧
      IsTwin (rndP Tp TC TG Tr (pkN k)) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True)
        (fun _ _ => encC (ECirc.map ρ (roundW cw k))) (fun _ => W) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hk : (pkN k : ℤ).natAbs < 32 := by cases k <;> simp [pkN]
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold rndP
    exact mat_A (by stab13) hp fun hP =>
      bind_A (x := ((hP + 6 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
        (fun Z m _ hq hM => heapAt_addr hq.2 (j := 6) hvPl hM) <|
      hget_A (A := hP + 6) (x := (r : ℤ)) (ws_var (by norm_num)) (by bx13)
        (fun m hq => by rw [← hvP]; exact readK hq.2 6 hvPl) <|
      mat_A (by stab13) (call_A hC (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
        fun hCa =>
      mat_A (by stab13) (call_A hG (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
        fun hGa =>
      call_A (hr X r cw k ρ hCa hGa) (atoms_ws (by rfl)) (fun m hq => ⟨hq.1.2, hq.2, hinj⟩) B hCr
        (fun Z hZ a ha => by
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl <;> first | trivial | exact
            (show ((pkN k : ℤ)).natAbs < 2 ^ Z from lt_of_lt_of_le hk
              (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (le_trans hB5 hZ)))))
  case bound =>
    omega

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
