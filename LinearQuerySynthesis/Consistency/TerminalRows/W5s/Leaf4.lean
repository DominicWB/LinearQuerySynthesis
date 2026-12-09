import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.Gen.CompileCost
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib3
set_option autoImplicit false

/-!
* `wout_length`: every register word of `wcirc` has the word width.
* `word_twin`: the register word `wout W n (letsProg n es) (letsReg n es u)` of a let-program held on
 the heap (TwinLX encoding), through `compLetsOut_twin` at the canonical numbering
 (`srcTab n (inWords W) (n W) (n W + 1) = [0, …, n W + 1]`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5

/-! ## Register widths -/

theorem compIns_len' {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hRl : ∀ i, (R i).length = W) (ins : WIns) :
    (compIns W z0 z1 k R ins).2.length = W := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.compIns_snd_length, *]

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (comp_len)

theorem wout_length : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.wout_len :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.wout_len

/-! ## The canonical source table -/

theorem flatMap_inWords (W : ℕ) : ∀ n : ℕ, (List.range n).flatMap (inWords W) = List.range (n * W)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_inWords W n, List.flatMap_singleton, inWords,
      show (n + 1) * W = n * W + W by ring, List.range_add]
    simp [List.range'_eq_map_range]

theorem srcTab_inWords (W n : ℕ) :
    GateTwin.srcTab n (inWords W) (n * W) (n * W + 1) = (List.range (n * W + 2)).map fun i => 0 + 1 * i := by
  simp only [GateTwin.srcTab, flatMap_inWords, zero_add, one_mul, List.map_id']
  rw [show n * W + 2 = n * W + 1 + 1 by rfl, List.range_succ, List.range_succ, List.append_assoc]
  rfl

/-! ## The word twin -/

/-- `[W, n, aE, |E|, u]`: the register word of variable `u`. -/
def wordP (TA TC : LProg) : LProg :=
  .bind .mul (av 1) (av 0) (.bind .add (av 5) (al 2) (.bind .add (av 5) (al 1)
    (matP 8 (shiftP (TA.call 3 8 [al 0, al 1, av 6]) 8 1)
      (matP 11 (shiftP (outs [av 4]) 11 1)
        (TC.call 10 14 [av 0, av 1, av 6, av 5, av 7, av 2, av 3, av 10, av 13, av 11])))))

theorem word_twin : ∃ (T : LProg) (C : ℕ), ∀ (Wd n u aE : ℕ) (es : List WExp), LetsOK es n → 1 ≤ Wd →
    u < n + es.length →
    IsTwin T 5 (fun xs m => xs = [(Wd : ℤ), (n : ℤ), (aE : ℤ),
        ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (u : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)))
      (fun _ _ => encL (wout Wd n (letsProg n es) (letsReg n es u)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 2) * (Wd + 1) ^ 3)
      (fun _ => (n * Wd + C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 2) * (Wd + 1) ^ 3).size +
        C) := by
  obtain ⟨TA, CA, hA⟩ := GateTwin.affine_twin
  obtain ⟨TC, CC, hC⟩ := GateTwin.compLetsOut_twin
  refine ⟨wordP TA TC, CA + CC + 64, fun Wd n u aE es hok hW hu => ?_⟩
  set Ex := TwinLX.encLEs (es.map Refined.LX.LE.e) with hEx
  let N := n * Wd
  let S : List ℤ := encL ((List.range (N + 2)).map fun i => 0 + 1 * i)
  let E0 : List ℤ := [(Wd : ℤ), (n : ℤ), (aE : ℤ), (Ex.length : ℤ), (u : ℤ)]
  let E8 : List ℤ := E0 ++ [((N : ℕ) : ℤ)] ++ [((N + 2 : ℕ) : ℤ)] ++ [((N + 1 : ℕ) : ℤ)]
  let H0 : Mem → Prop := fun m => HeapAt m aE Ex
  have hH0 : HM H0 := hm_heapAt _ _
  -- the source table
  have hS : IsTwin (TA.call 3 8 [al 0, al 1, av 6]) 8 (Pin E8 H0) (fun _ _ => S)
      (fun _ => CA * (N + 2 + 1)) (fun _ => max ((0 + 1 * (N + 2)).size + CA) (TW5.argsLmax [al 0, al 1, av 6])) :=
    callP (TW5.weaken (hA 0 1 (N + 2)) (pre' := Pin [((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((N + 2 : ℕ) : ℤ)] (fun _ => True))
      (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      [al 0, al 1, av 6] rfl (by simp [Atom.WS]) (fun _ _ => ⟨by simp [argVals, Atom.ev, E8, E0], trivial⟩)
  -- the variable list `[u]`
  have hU : ∀ a1 : ℕ, IsTwin (outs [av 4]) 11 (Pin (E8 ++ [(S.length : ℤ), ((a1 + S.length : ℕ) : ℤ), (a1 : ℤ)])
      (fun m => H0 m ∧ HeapAt m a1 S)) (fun _ _ => [(u : ℤ)]) (fun _ => 2) (fun _ => 0) := fun a1 =>
    weakC (outsP [av 4] (by simp [Atom.WS])) (fun _ _ _ hp => hp) (by simp [Atom.ev, E8, E0])
      (by simp) (by simp [TW5.argsLmax, Atom.lmax])
  -- the words
  have hW' : ∀ a1 a2 : ℕ, IsTwin (TC.call 10 14 [av 0, av 1, av 6, av 5, av 7, av 2, av 3, av 10, av 13, av 11]) 14
      (Pin (E8 ++ [(S.length : ℤ), ((a1 + S.length : ℕ) : ℤ), (a1 : ℤ)] ++ [(([(u : ℤ)] : List ℤ).length : ℤ),
        ((a2 + ([(u : ℤ)] : List ℤ).length : ℕ) : ℤ), (a2 : ℤ)])
        (fun m => (H0 m ∧ HeapAt m a1 S) ∧ HeapAt m a2 [(u : ℤ)]))
      (fun _ _ => encL (wout Wd n (letsProg n es) (letsReg n es u)))
      (fun _ => CC * (n + Ex.length + 1 + 1) * (Wd + 1) ^ 3)
      (fun _ => max ((N + 2 + CC * (n + Ex.length + 1 + 1) * (Wd + 1) ^ 3).size + CC)
        (TW5.argsLmax [av 0, av 1, av 6, av 5, av 7, av 2, av 3, av 10, av 13, av 11])) := by
    intro a1 a2
    have h := hC Wd n (N + 2) N (N + 1) (inWords Wd) es [u] aE a1 a2
    refine weakC (callP (pin_of h) [av 0, av 1, av 6, av 5, av 7, av 2, av 3, av 10, av 13, av 11] rfl
      (by simp [Atom.WS]) ?_) (fun _ _ _ hp => hp) ?_ (by exact le_of_eq rfl) (by exact le_of_eq rfl)
    · rintro m ⟨⟨hE, hSa⟩, hUa⟩
      refine ⟨by simp [argVals, Atom.ev, E8, E0, S, N, hEx], hE, ?_, by simpa [encL] using hUa, hok, hW,
        fun i _ => by simp [inWords], by simpa using hu⟩
      rw [srcTab_inWords]; exact hSa
    · simp [wout, N]
  have hL2 := fun a1 => letP (hH := hH0.and a1 S) (hU a1) (hW' a1)
  have hL1 := letP (hH := hH0) hS hL2
  refine weakC (bindP (E := E0) (H := H0) .mul (av 1) (av 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
    (s := ((N : ℕ) : ℤ)) (by exact op_mul n Wd) (fit_sz (y := N + 2) (c := 0) (by omega))
    (bindP .add (av 5) (al 2) (by simp [Atom.WS]) trivial (by rfl) (s := ((N + 2 : ℕ) : ℤ))
      (by exact op_add N 2) (fit_sz (y := N + 2) (c := 0) le_rfl)
    (bindP .add (av 5) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((N + 1 : ℕ) : ℤ))
      (by exact op_add N 1) (fit_sz (y := N + 2) (c := 0) (by omega)) hL1)))
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · have hW3 : Wd ≤ (Wd + 1) ^ 3 := le_trans (Nat.le_succ Wd) (Nat.le_self_pow (by norm_num) _)
    have h8 : 8 ≤ (Wd + 1) ^ 3 := by
      calc 8 = (1 + 1) ^ 3 := by norm_num
        _ ≤ (Wd + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    generalize hP : (n + Ex.length + 2) * (Wd + 1) ^ 3 = P
    have hNP : N + 16 ≤ P := by
      rw [← hP]
      have : n * Wd ≤ n * (Wd + 1) ^ 3 := Nat.mul_le_mul_left _ hW3
      have : 2 * 8 ≤ 2 * (Wd + 1) ^ 3 := Nat.mul_le_mul_left _ h8
      have : n * (Wd + 1) ^ 3 + 2 * (Wd + 1) ^ 3 ≤ (n + Ex.length + 2) * (Wd + 1) ^ 3 := by nlinarith
      show n * Wd + 16 ≤ _
      omega
    have h16 : 16 ≤ P := by rw [← hP]; nlinarith
    have e1 : (CA + CC + 64) * (n + Ex.length + 2) * (Wd + 1) ^ 3 = (CA + CC + 64) * P := by rw [← hP]; ring
    have e2 : CC * (n + Ex.length + 1 + 1) * (Wd + 1) ^ 3 = CC * P := by rw [← hP]; ring
    simp only [List.length_map, List.length_range, encL, S, List.length_cons, List.length_nil, e1, e2]
    nlinarith [Nat.mul_le_mul_left CA (show N + 2 + 1 ≤ P by omega)]
  · have hW3 : 1 ≤ (Wd + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    generalize hP : (n + Ex.length + 2) * (Wd + 1) ^ 3 = P
    have h2 : 2 ≤ P := by rw [← hP]; nlinarith
    have e2 : CC * (n + Ex.length + 1 + 1) * (Wd + 1) ^ 3 = CC * P := by rw [← hP]; ring
    have e1 : (CA + CC + 64) * (n + Ex.length + 2) * (Wd + 1) ^ 3 = (CA + CC + 64) * P := by rw [← hP]; ring
    rw [e1]
    simp only [e2]
    have hN : N = n * Wd := rfl
    have hc : CC * P + 64 * P ≤ (CA + CC + 64) * P := by nlinarith
    have s1 : (0 + 1 * (N + 2)).size ≤ (n * Wd + (CA + CC + 64) * P).size := size_mono (by omega)
    have s2 : (N + 2 + CC * P).size ≤ (n * Wd + (CA + CC + 64) * P).size := size_mono (by omega)
    have s3 : (N + 2).size ≤ (n * Wd + (CA + CC + 64) * P).size := size_mono (by omega)
    have a1 : TW5.argsLmax [al 0, al 1, av 6] ≤ 1 := by decide
    have a2 : TW5.argsLmax [av 0, av 1, av 6, av 5, av 7, av 2, av 3, av 10, av 13, av 11] = 0 := by decide
    simp only [max_le_iff, a2]
    omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

