import LinearQuerySynthesis.Consistency.UniformQGen.TW3.PrepParts
import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafMixF
import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafDecF
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLibC

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `lookP`, **`lookA_twin`**, **`lookB_twin`**: a lookup entry `[4, 8 (i + 1) + t, |tgt|] ++ tgt` from a twin
  of its target table;
* `adjP`, **`adjP_twin`**: the adjoint of a numbered circuit from a twin writing it (`adjC_twin`);
* `prepP`, **`prep_twinG`**: the encoded numbered preparation from the twins of its parts;
* Downstream in `TW3/LeafCol.lean`: `colLeaf_of` and `rowLeaf_of` (`ColLeaf` and `RowLeaf`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem tw3_length_encC (c : List (EG ℕ)) : (encC c).length = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    simp only [encC, List.flatMap_cons, List.length_append, length_encG, List.length_cons] at ih ⊢
    rw [ih]
    ring

/-! ### Lookup entries -/

/-- A lookup entry with the tag `8 (i + 1) + t`, `t` the parameter `a`. -/
def lookP (Tt : LProg) (a : ℕ) : LProg :=
  matP 5 (shiftP (Tt.call 3 5 [.var 0, .var 1, .var 2]) 5 1) <|
  .bind .add (.var 2) (.lit 1) <| .bind .mul (.var 8) (.lit 8) <| .bind .add (.var 9) (.var a) <|
  .seq (outsP [.lit 4, .var 10, .var 5]) (Tt.call 3 11 [.var 0, .var 1, .var 2])

theorem lookA_twin {Tt : LProg} {n p i ta tb J Wt B : ℕ} {tgt : List ℕ} (hta : ta < 8)
    (hBJ : 8 * J + 8 ≤ B)
    (hT : IsTwin Tt 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => encL tgt)
      (fun _ => Wt) (fun _ => B)) :
    ∃ W, W ≤ 9 * Wt + 30 ∧ IsTwin (lookP Tt 3) 5
      (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (ta : ℤ), (tb : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => [4, ((8 * (i + 1) + ta : ℕ) : ℤ), ((encL tgt).length : ℤ)] ++ encL tgt)
      (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold lookP
    exact mat_A (by stab) (call_A hT (atoms_ws (by rfl)) (fun _ hq => hq) B le_rfl
      (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))) fun hL =>
    bind_A (x := ((i + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ hq _ => val_lt (by have := hq.1; omega) hZ) <|
    bind_A (x := ((8 * (i + 1) : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ hq _ => val_lt (by have := hq.1; omega) hZ) <|
    bind_A (x := ((8 * (i + 1) + ta : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ hq _ => val_lt (by have := hq.1; omega) hZ) <|
    seqK (by stab) (outs_K [.lit 4, .var 10, .var 5] (atoms_ws (by rfl))
        (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ)) (by evx))
      (call_A hT (atoms_ws (by rfl)) (fun _ hq => hq.1) B le_rfl
        (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ)))
  case bound =>
    simp only [List.length_cons, List.length_nil]
    omega

theorem lookB_twin {Tt : LProg} {n p i ta tb J Wt B : ℕ} {tgt : List ℕ} (htb : tb < 8)
    (hBJ : 8 * J + 8 ≤ B)
    (hT : IsTwin Tt 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => encL tgt)
      (fun _ => Wt) (fun _ => B)) :
    ∃ W, W ≤ 9 * Wt + 30 ∧ IsTwin (lookP Tt 4) 5
      (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (ta : ℤ), (tb : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => [4, ((8 * (i + 1) + tb : ℕ) : ℤ), ((encL tgt).length : ℤ)] ++ encL tgt)
      (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold lookP
    exact mat_A (by stab) (call_A hT (atoms_ws (by rfl)) (fun _ hq => hq) B le_rfl
      (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))) fun hL =>
    bind_A (x := ((i + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ hq _ => val_lt (by have := hq.1; omega) hZ) <|
    bind_A (x := ((8 * (i + 1) : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ hq _ => val_lt (by have := hq.1; omega) hZ) <|
    bind_A (x := ((8 * (i + 1) + tb : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ hq _ => val_lt (by have := hq.1; omega) hZ) <|
    seqK (by stab) (outs_K [.lit 4, .var 10, .var 5] (atoms_ws (by rfl))
        (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ)) (by evx))
      (call_A hT (atoms_ws (by rfl)) (fun _ hq => hq.1) B le_rfl
        (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ)))
  case bound =>
    simp only [List.length_cons, List.length_nil]
    omega

/-! ### The adjoint of a numbered circuit -/

/-- The adjoint of the circuit written by `Tc`. -/
def adjP (Tc : LProg) : LProg :=
  matP 5 (shiftP (Tc.call 3 5 [.var 0, .var 1, .var 2]) 5 1) <|
  .bind .div (.var 5) (.lit 3) <|
  adjCP.call 2 9 [.var 7, .var 8]

theorem adjP_twin {Tc : LProg} {n p i ta tb J Wc B : ℕ} {c : List (EG ℕ)} (hB : 5 ≤ B)
    (hT : IsTwin Tc 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => encC c)
      (fun _ => Wc) (fun _ => B)) :
    ∃ W, W ≤ 8 * Wc + 36 * c.length + 30 ∧ IsTwin (adjP Tc) 5
      (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (ta : ℤ), (tb : ℤ)] ∧ i + 1 ≤ J)
      (fun _ _ => encC (ECirc.adj c)) (fun _ => W) (fun _ => B) := by
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold adjP
    exact mat_A (by stab) (call_A hT (atoms_ws (by rfl)) (fun _ hq => hq) B le_rfl
      (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))) fun hC =>
    bind_A (x := ((c.length : ℕ) : ℤ)) .div (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => by
        have h1 := hq.2.1
        have h2 := hM.2.2.2
        rw [tw3_length_encC] at h1
        rw [Int.natAbs_natCast]
        omega)
      (hx := by evs; rw [tw3_length_encC]; push_cast; omega) <|
    call_A (mono_K (adjC_twin c hC) le_rfl (by omega)) (atoms_ws (by rfl)) (fun _ hq => hq.2) B le_rfl
      (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))
  case bound =>
    omega

/-! ### The preparation from its parts -/

/-- **The preparation's program**: its parts (each called on `[n, p, i]`) in order. -/
def prepP (Toff Tsub Tflip Tcr Thh Tni Tru Tph TtL TtP : LProg) : LProg :=
  .seq (Toff.call 3 5 [.var 0, .var 1, .var 2]) <| .seq (lookP TtL 3) <|
  .seq (Tsub.call 3 5 [.var 0, .var 1, .var 2]) <| .seq (Tflip.call 3 5 [.var 0, .var 1, .var 2]) <|
  .seq (adjP Tcr) <| .seq (Thh.call 3 5 [.var 0, .var 1, .var 2]) <|
  .seq (Tni.call 3 5 [.var 0, .var 1, .var 2]) <| .seq (Thh.call 3 5 [.var 0, .var 1, .var 2]) <|
  .seq (Tcr.call 3 5 [.var 0, .var 1, .var 2]) <| .seq (Tru.call 3 5 [.var 0, .var 1, .var 2]) <|
  .seq (adjP Tcr) <| .seq (Thh.call 3 5 [.var 0, .var 1, .var 2]) <|
  .seq (Tph.call 3 5 [.var 0, .var 1, .var 2]) <| lookP TtP 4

theorem prep_twinG {Toff Tsub Tflip Tcr Thh Tni Tru Tph TtL TtP : LProg} {n p i ta tb J B : ℕ}
    {vOff vSub vFlip vHh vNi vRu vPh : List ℤ} {c : List (EG ℕ)} {tgtL tgtP : List ℕ}
    {Woff Wsub Wflip Wcr Whh Wni Wru Wph WtL WtP : ℕ} (hta : ta < 8) (htb : tb < 8) (hBJ : 8 * J + 8 ≤ B)
    (hOff : IsTwin Toff 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => vOff)
      (fun _ => Woff) (fun _ => B))
    (hSub : IsTwin Tsub 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => vSub)
      (fun _ => Wsub) (fun _ => B))
    (hFlip : IsTwin Tflip 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => vFlip)
      (fun _ => Wflip) (fun _ => B))
    (hCr : IsTwin Tcr 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => encC c)
      (fun _ => Wcr) (fun _ => B))
    (hHh : IsTwin Thh 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => vHh)
      (fun _ => Whh) (fun _ => B))
    (hNi : IsTwin Tni 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => vNi)
      (fun _ => Wni) (fun _ => B))
    (hRu : IsTwin Tru 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => vRu)
      (fun _ => Wru) (fun _ => B))
    (hPh : IsTwin Tph 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => vPh)
      (fun _ => Wph) (fun _ => B))
    (hTL : IsTwin TtL 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => encL tgtL)
      (fun _ => WtL) (fun _ => B))
    (hTP : IsTwin TtP 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => encL tgtP)
      (fun _ => WtP) (fun _ => B)) :
    ∃ W, W ≤ Woff + Wsub + Wflip + 18 * Wcr + 4 * Whh + Wni + Wru + Wph + 9 * WtL + 9 * WtP +
        72 * c.length + 200 ∧
      IsTwin (prepP Toff Tsub Tflip Tcr Thh Tni Tru Tph TtL TtP) 5
        (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (ta : ℤ), (tb : ℤ)] ∧ i + 1 ≤ J)
        (fun _ _ => vOff ++ (([4, ((8 * (i + 1) + ta : ℕ) : ℤ), ((encL tgtL).length : ℤ)] ++ encL tgtL) ++
          (vSub ++ (vFlip ++ (encC (ECirc.adj c) ++ (vHh ++ (vNi ++ (vHh ++ (encC c ++ (vRu ++
          (encC (ECirc.adj c) ++ (vHh ++ (vPh ++
          ([4, ((8 * (i + 1) + tb : ℕ) : ℤ), ((encL tgtP).length : ℤ)] ++ encL tgtP))))))))))))))
        (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have hQ : StableH fun _ : Mem => i + 1 ≤ J := stableH_const _
  have cl : ∀ {T : LProg} {v : List ℤ} {Wx : ℕ},
      IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ J) (fun _ _ => v) (fun _ => Wx)
        (fun _ => B) →
      IsTwin (T.call 3 5 [.var 0, .var 1, .var 2]) 5
        (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (ta : ℤ), (tb : ℤ)] ∧ (fun _ => i + 1 ≤ J) m)
        (fun _ _ => v) (fun _ => Wx) (fun _ => B) := fun h =>
    call_A h (atoms_ws (by rfl)) (fun _ hq => hq) B le_rfl (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
  obtain ⟨WL, hWL, hL⟩ := lookA_twin (ta := ta) (tb := tb) hta hBJ hTL
  obtain ⟨WP, hWP, hP⟩ := lookB_twin (ta := ta) (tb := tb) htb hBJ hTP
  obtain ⟨WA, hWA, hA⟩ := adjP_twin (ta := ta) (tb := tb) hB5 hCr
  refine ⟨_, ?_, seqK hQ (cl hOff) <| seqK hQ hL <| seqK hQ (cl hSub) <| seqK hQ (cl hFlip) <| seqK hQ hA <|
    seqK hQ (cl hHh) <| seqK hQ (cl hNi) <| seqK hQ (cl hHh) <| seqK hQ (cl hCr) <| seqK hQ (cl hRu) <|
    seqK hQ hA <| seqK hQ (cl hHh) <| seqK hQ (cl hPh) hP⟩
  omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis
