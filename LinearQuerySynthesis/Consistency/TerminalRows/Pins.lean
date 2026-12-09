import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5bm.PinsEnv
set_option autoImplicit false

/-!
# Row-prefix input-pin twins (`layPins_twin_explicit` and `layPins_twin_of`)

`pinsP TL` (TL = TwinLX's `TwinLX.TW9.lprogOut_twin_of`): eleven binds compute `o = L + 2`, `L nR` (as
`7 L² + L s (L + 4) + 3 L`, every intermediate at most `o + nQ`), `oFin` and `D.o - 1`; the pairs
`PR = prs o oFin s (D.o - 1) W` go to the heap (`prsP`, `matP`); then `range W` (word `0`) and
TwinLX's output wires at the pairs. `pins_lpo` turns that into `encL S.pins`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bm

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

theorem encL_append (a b : List ℕ) : encL (a ++ b) = encL a ++ encL b := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.TW12K.encL_append, *]

/-- The work of `pinsP` against the target work. -/
theorem work_le (W L Do nE CL N M : ℕ) (hW : 1 ≤ W) (hN : N = (Do - 1) * W) (hM : M = 2 * N) :
    11 + ((2 + (Do - 1) * (11 + 6 * W)) + 7 * M + (1 + (2 + 4 * W + CL * (L + 2 + nE + N + 1) * (W + 1) ^ 2))
      + 10) ≤ (3 * CL + 100) * (L + nE + Do * W + 1) * (W + 1) ^ 2 := by
  subst hN hM
  have hW2 : 1 ≤ (W + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hXY : L + nE + Do * W + 1 ≤ (L + nE + Do * W + 1) * (W + 1) ^ 2 := Nat.le_mul_of_pos_right _ hW2
  have hWY : W + 1 ≤ (L + nE + Do * W + 1) * (W + 1) ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hDm : (Do - 1) * W ≤ Do * W := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h1 : (Do - 1) * (11 + 6 * W) ≤ 17 * (Do * W) := by
    calc (Do - 1) * (11 + 6 * W) ≤ Do * (17 * W) := Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      _ = 17 * (Do * W) := by ring
  have h2 : CL * (L + 2 + nE + (Do - 1) * W + 1) * (W + 1) ^ 2 ≤
      3 * CL * ((L + nE + Do * W + 1) * (W + 1) ^ 2) := by
    calc CL * (L + 2 + nE + (Do - 1) * W + 1) * (W + 1) ^ 2 ≤
          CL * (3 * (L + nE + Do * W + 1)) * (W + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 3 * CL * ((L + nE + Do * W + 1) * (W + 1) ^ 2) := by ring
  have h3 : (3 * CL + 100) * (L + nE + Do * W + 1) * (W + 1) ^ 2 =
      3 * CL * ((L + nE + Do * W + 1) * (W + 1) ^ 2) + 100 * ((L + nE + Do * W + 1) * (W + 1) ^ 2) := by
    ring
  rw [h3]
  omega

section Main

variable {TL : LProg} {CL : ℕ}
  (hTL : ∀ (Wd n : ℕ) (xs : List Refined.LX.LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
    IsTwin TL 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((TwinLX.encLEs xs).length : ℤ), (aO : ℤ),
        (o.length : ℤ)] ∧ HeapAt m a (TwinLX.encLEs xs) ∧ HeapAt m aO (encPr o) ∧ Refined.LX.LLetsOK xs n ∧
        1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
      (fun _ _ => encL (o.map (TwinLX.lpo Wd n xs)))
      (fun _ => CL * (n + (TwinLX.encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CL))
  (W s L Do aE : ℕ) (xs : List Refined.LX.LE) (K : ℕ) (hW : 1 ≤ W)
  (hok : Refined.LX.LLetsOK xs (L + 2)) (hlen : xs.length = oFf L s + s + 1) (hK : CL ≤ K)
include hTL hW hok hlen hK

/-- At depth 21: `range W`, then TwinLX's output wires at the pairs. -/
theorem tail_pt (a : ℕ) :
    PT (tailP TL) (E21 W s L Do aE (TwinLX.encLEs xs).length (encPr (PR W s L Do)).length a
        (PR W s L Do).length)
      (fun m => HeapAt m aE (TwinLX.encLEs xs) ∧ HeapAt m a (encPr (PR W s L Do)))
      (encL (List.range W) ++ encL ((PR W s L Do).map (TwinLX.lpo W (L + 2) xs)))
      (2 + 4 * W + CL * (L + 2 + (TwinLX.encLEs xs).length + (PR W s L Do).length + 1) * (W + 1) ^ 2)
      ((SB L s W).size + K) := by
  have hQ : HMono (fun m => HeapAt m aE (TwinLX.encLEs xs) ∧ HeapAt m a (encPr (PR W s L Do))) :=
    hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)
  have hpr : ∀ q ∈ PR W s L Do, q.1 < L + 2 + xs.length ∧ q.2 < W := by
    intro q hq
    simp only [PR, prs, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨u, -, t, ht, rfl⟩ := hq
    have := vF_le (L + 2) (oFf L s) s u
    exact ⟨by omega, ht⟩
  have h1 := pt_call (L := E21 W s L Do aE (TwinLX.encLEs xs).length (encPr (PR W s L Do)).length a
      (PR W s L Do).length)
    (Q := fun m => HeapAt m aE (TwinLX.encLEs xs) ∧ HeapAt m a (encPr (PR W s L Do)))
    (rangeP_pt W _ hQ.stableM) [av 0] rfl (by simp [Atom.WS])
    (fun m hm => ⟨by simp [argVals, Atom.ev], hm⟩) (fun _ _ => rfl)
  have h2 := pt_call (L := E21 W s L Do aE (TwinLX.encLEs xs).length (encPr (PR W s L Do)).length a
      (PR W s L Do).length)
    (Q := fun m => HeapAt m aE (TwinLX.encLEs xs) ∧ HeapAt m a (encPr (PR W s L Do)))
    (hTL W (L + 2) xs (PR W s L Do) aE a) [av 0, av 6, av 4, av 5, av 19, av 20] rfl (by simp [Atom.WS])
    (fun m hm => ⟨by simp [argVals, Atom.ev], hm.1, hm.2, hok, hW, hpr⟩) (fun _ _ => rfl)
  rw [E21_length] at h1 h2
  have h12 := pt_seq hQ.stableM
    (pt_mono h1 le_rfl (B' := (SB L s W).size + K) (by simp [argsLmax, Atom.lmax]))
    (pt_mono h2 le_rfl (B' := (SB L s W).size + K) (max_le (by omega) (by simp [argsLmax, Atom.lmax])))
  exact pt_maxB h12

/-- At depth 20: the number of pairs, then `tailP`. -/
theorem mid_pt (a : ℕ) :
    PT (bodyP TL) (E20 W s L Do aE (TwinLX.encLEs xs).length (encPr (PR W s L Do)).length a)
      (fun m => HeapAt m aE (TwinLX.encLEs xs) ∧ HeapAt m a (encPr (PR W s L Do)))
      (encL (List.range W) ++ encL ((PR W s L Do).map (TwinLX.lpo W (L + 2) xs)))
      (1 + (2 + 4 * W + CL * (L + 2 + (TwinLX.encLEs xs).length + (PR W s L Do).length + 1) * (W + 1) ^ 2))
      ((SB L s W).size + K) := by
  refine pt_bind .div (av 17) (al 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (hxN W s L Do aE (TwinLX.encLEs xs).length (encPr (PR W s L Do)).length a (PR W s L Do).length
      (encPr_length _))
    (tail_pt hTL W s L Do aE xs K hW hok hlen hK a) ?_
  intro Z m _ hE _ _ _
  have hle : (PR W s L Do).length ≤ (encPr (PR W s L Do)).length := by rw [encPr_length]; omega
  exact abs_of_le hle (envB_get hE (x := (encPr (PR W s L Do)).length) (by simp))

/-- At depth 17: the pairs to the heap, then `bodyP`. -/
theorem mat_pt :
    PT (matP 17 (shiftP prsP 17 1) (bodyP TL)) (E17 W s L Do aE (TwinLX.encLEs xs).length)
      (fun m => HeapAt m aE (TwinLX.encLEs xs))
      (encL (List.range W) ++ encL ((PR W s L Do).map (TwinLX.lpo W (L + 2) xs)))
      ((2 + (Do - 1) * (11 + 6 * W)) + 7 * (encPr (PR W s L Do)).length +
        (1 + (2 + 4 * W + CL * (L + 2 + (TwinLX.encLEs xs).length + (PR W s L Do).length + 1) * (W + 1) ^ 2))
        + 10)
      ((SB L s W).size + K) := by
  have hQ := hmono_heapAt aE (TwinLX.encLEs xs)
  have hP := prs_pt W s L Do aE (TwinLX.encLEs xs).length _ hQ.stableM K
  have hM := pt_mat hQ hP (fun a => mid_pt hTL W s L Do aE xs K hW hok hlen hK a)
  rw [E17_length] at hM
  exact pt_maxB hM

/-- **The twin of the pins** at the parameters `E6`. -/
theorem pins_pt :
    PT (pinsP TL) (E6 W s L Do aE (TwinLX.encLEs xs).length) (fun m => HeapAt m aE (TwinLX.encLEs xs))
      (encL (List.range W) ++ encL ((PR W s L Do).map (TwinLX.lpo W (L + 2) xs)))
      (11 + ((2 + (Do - 1) * (11 + 6 * W)) + 7 * (encPr (PR W s L Do)).length +
        (1 + (2 + 4 * W + CL * (L + 2 + (TwinLX.encLEs xs).length + (PR W s L Do).length + 1) * (W + 1) ^ 2))
        + 10))
      ((SB L s W).size + K) := by
  have h17 := mat_pt hTL W s L Do aE xs K hW hok hlen hK
  obtain ⟨hLn, hLs⟩ := sizes L s
  have hSB : L * nRf L s + L + 4 ≤ SB L s W := by unfold SB oFf; omega
  have b16 := pt_bind .monus (av 3) (al 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx17 W s L Do aE _) h17
    (fun Z m _ hE _ _ _ => abs_of_le (show Do - 1 ≤ Do by omega) (envB_get hE (x := Do) (by simp)))
  have b15 := pt_bind .add (av 6) (av 14) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx16 W s L Do aE _) b16
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show oFf L s ≤ SB L s W by unfold SB; omega) hB))
  have b14 := pt_bind .add (av 12) (av 13) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx15 W s L Do aE _) b15
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show L * nRf L s ≤ SB L s W by omega) hB))
  have b13 := pt_bind .mul (al 3) (av 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx14 W s L Do aE _) b14
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show 3 * L ≤ SB L s W by omega) hB))
  have b12 := pt_bind .add (av 11) (av 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx13 W s L Do aE _) b13
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl
      (lt_of_SB (show 7 * (L * L) + L * s * (L + 4) ≤ SB L s W by omega) hB))
  have b11 := pt_bind .mul (al 7) (av 10) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx12 W s L Do aE _) b12
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show 7 * (L * L) ≤ SB L s W by omega) hB))
  have b10 := pt_bind .mul (av 2) (av 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx11 W s L Do aE _) b11
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show L * L ≤ SB L s W by omega) hB))
  have b9 := pt_bind .mul (av 8) (av 7) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx10 W s L Do aE _) b10
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show L * s * (L + 4) ≤ SB L s W by omega) hB))
  have b8 := pt_bind .mul (av 2) (av 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx9 W s L Do aE _) b9
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show L * s ≤ SB L s W by omega) hB))
  have b7 := pt_bind .add (av 2) (al 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx8 W s L Do aE _) b8
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show L + 4 ≤ SB L s W by omega) hB))
  have b6 := pt_bind .add (av 2) (al 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (hx7 W s L Do aE _) b7
    (fun Z m hB _ _ _ _ => abs_of_le le_rfl (lt_of_SB (show L + 2 ≤ SB L s W by omega) hB))
  exact pt_mono b6 (by omega) le_rfl

end Main

/-- **Prefix input-pins twin with explicit program and constant**: from any twin `TL` of TwinLX's output wires
with constant `CL`, the program `pinsP TL` with constant `3 CL + 100`. -/
theorem layPins_twin_explicit {TL : LProg} {CL : ℕ}
    (hTL : ∀ (Wd n : ℕ) (xs : List Refined.LX.LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
      IsTwin TL 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((TwinLX.encLEs xs).length : ℤ), (aO : ℤ),
          (o.length : ℤ)] ∧ HeapAt m a (TwinLX.encLEs xs) ∧ HeapAt m aO (encPr o) ∧ Refined.LX.LLetsOK xs n ∧
          1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
        (fun _ _ => encL (o.map (TwinLX.lpo Wd n xs)))
        (fun _ => CL * (n + (TwinLX.encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CL))
    (S : RecordWordRowJoined.Layout) (aE : ℕ) (hW : 1 ≤ S.R.W) :
    IsTwin (pinsP TL) 6 (fun xs m => xs = [(S.R.W : ℤ), (S.R.s : ℤ), (S.R.L : ℤ), (S.D.o : ℤ), (aE : ℤ),
          ((TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)))
      (fun _ _ => encL S.pins)
      (fun _ => (3 * CL + 100) * (S.R.L + (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length +
        S.D.o * S.R.W + 1) * (S.R.W + 1) ^ 2)
      (fun _ => (S.F.o + S.F.R.nQ + S.R.W).size + (3 * CL + 100)) := by
  have hok : Refined.LX.LLetsOK ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e) (S.R.L + 2) :=
    (lletsOK_map_e _ _).2 (S.F.R.Dec_ok S.F.before)
  have hlen : ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e).length = oFf S.R.L S.R.s + S.R.s + 1 := by
    rw [List.length_map, FqC.QPar.Dec_length]; rfl
  have h := pins_pt hTL S.R.W S.R.s S.R.L S.D.o aE _ (3 * CL + 100) hW hok hlen (by omega)
  have hv : encL (List.range S.R.W) ++ encL ((PR S.R.W S.R.s S.R.L S.D.o).map
      (TwinLX.lpo S.R.W (S.R.L + 2) ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e))) = encL S.pins := by
    rw [pins_lpo S hW]; exact (encL_append _ _).symm
  exact pt_mono (pt_eq h hv)
    (work_le S.R.W S.R.L S.D.o _ CL _ _ hW (prs_length _ _ _ _ _) (encPr_length _)) le_rfl

/-- **Prefix input-pins twin from the fixed interface** `TwinLX.TW9.lprogOut_twin_of`. -/
theorem layPins_twin_of (hL : TwinLX.lprogOut_twin_statement) :
    ∃ (T : LProg) (c : ℕ), ∀ (S : RecordWordRowJoined.Layout) (aE : ℕ), 1 ≤ S.R.W →
    IsTwin T 6 (fun xs m => xs = [(S.R.W : ℤ), (S.R.s : ℤ), (S.R.L : ℤ), (S.D.o : ℤ), (aE : ℤ),
          ((TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)))
      (fun _ _ => encL S.pins)
      (fun _ => c * (S.R.L + (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length +
        S.D.o * S.R.W + 1) * (S.R.W + 1) ^ 2)
      (fun _ => (S.F.o + S.F.R.nQ + S.R.W).size + c) := by
  obtain ⟨TL, CL, hTL⟩ := hL
  exact ⟨pinsP TL, 3 * CL + 100, fun S aE hW => layPins_twin_explicit hTL S aE hW⟩

end W5bm

namespace RowTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordDispatchStage RecursiveSchedule BodyTwin
open IBC.LP.TC

attribute [-instance] Refined.instEnumPiFin

noncomputable section


end

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis

