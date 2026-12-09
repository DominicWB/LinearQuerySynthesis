import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Mid2
set_option autoImplicit false

/-! Supporting definitions and lemmas (`pinEq`, `idxPinsP`, `idxPins_twin`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5 TermTwin

/-- A twin whose precondition only fixes the parameters is one on any pinned memory condition. -/
theorem pinEq {T : LProg} {k : ℕ} {v : List ℤ} {H : Mem → Prop} {out : List ℤ} {w b : ℕ}
    (h : IsTwin T k (fun xs _ => xs = v) (fun _ _ => out) (fun _ => w) (fun _ => b)) :
    IsTwin T k (Pin v H) (fun _ _ => out) (fun _ => w) (fun _ => b) :=
  TW5.weaken h (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

/-! ## The index pins -/

def idxPinsP (TP TR : LProg) : LProg :=
  .seq (TP.call 3 8 [av 0, av 2, av 3]) (.seq (TP.call 3 8 [av 0, av 4, av 5])
    (.bind .add (av 1) (al 1) (.loop (av 8) (.bind .mul (av 9) (av 7) (.bind .add (av 6) (av 10)
      (TR.call 3 12 [av 0, av 11, av 7]))))))

theorem idxPins_twin : ∃ (T : LProg) (C : ℕ), ∀ (Wp d aT aN aF wF : ℕ) (Tw Nw : List ℕ) (F : ℕ → List ℕ),
    (∀ j < d + 1, (F j).length = wF) →
    IsTwin T 8 (fun xs m => xs = [(Wp : ℤ), (d : ℤ), (aT : ℤ), (Tw.length : ℤ), (aN : ℤ), (Nw.length : ℤ),
        (aF : ℤ), (wF : ℤ)] ∧ (HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ HeapAt m aF (encWords (d + 1) F)))
      (fun _ _ => encL ((List.range Wp).map fun t => Tw.getD t 0) ++ (encL ((List.range Wp).map fun t => Nw.getD t 0) ++
        (List.range (d + 1)).flatMap fun i => encL (WiredScreen.resize (F i) Wp)))
      (fun _ => C * (d + 3) * (Wp + 1)) (fun _ => (d + 1).size + C) := by
  obtain ⟨TP, CP, hP⟩ := padRow_twin
  obtain ⟨TR, CR, hR⟩ := resizeRow_twin
  refine ⟨idxPinsP TP TR, CP + CR + 64, fun Wp d aT aN aF wF Tw Nw F hF => ?_⟩
  let H : Mem → Prop := fun m => HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ HeapAt m aF (encWords (d + 1) F)
  have hH : HM H := fun m m' ht h => ⟨heapAt_mono ht h.1, heapAt_mono ht h.2.1, heapAt_mono ht h.2.2⟩
  have h1 := callP (k := 8) (E := [(Wp : ℤ), (d : ℤ), (aT : ℤ), (Tw.length : ℤ), (aN : ℤ), (Nw.length : ℤ), (aF : ℤ), (wF : ℤ)])
    (H := H) (pin_of (hP Wp aT Tw)) [av 0, av 2, av 3] rfl (by simp [Atom.WS]) (fun m hm => ⟨rfl, hm.1⟩)
  have h2 := callP (k := 8) (E := [(Wp : ℤ), (d : ℤ), (aT : ℤ), (Tw.length : ℤ), (aN : ℤ), (Nw.length : ℤ), (aF : ℤ), (wF : ℤ)])
    (H := H) (pin_of (hP Wp aN Nw)) [av 0, av 4, av 5] rfl (by simp [Atom.WS]) (fun m hm => ⟨rfl, hm.2.1⟩)
  have hb : ∀ i < d + 1, IsTwin (.bind .mul (av 9) (av 7) (.bind .add (av 6) (av 10)
      (TR.call 3 12 [av 0, av 11, av 7]))) 10
      (Pin [(Wp : ℤ), (d : ℤ), (aT : ℤ), (Tw.length : ℤ), (aN : ℤ), (Nw.length : ℤ), (aF : ℤ), (wF : ℤ),
        ((d + 1 : ℕ) : ℤ), (i : ℤ)] H) (fun _ _ => encL (WiredScreen.resize (F i) Wp))
      (fun _ => CR * (Wp + 1) + 2) (fun _ => CR) := by
    intro i hi
    have hend : ∀ m, H m → aF + (d + 1) * wF ≤ m.heap.length := fun m hm => heapAt_words_end hm.2.2 hF
    have hiw : i * wF ≤ (d + 1) * wF := Nat.mul_le_mul_right _ hi.le
    exact weakC (bindP (E := [(Wp : ℤ), (d : ℤ), (aT : ℤ), (Tw.length : ℤ), (aN : ℤ), (Nw.length : ℤ), (aF : ℤ),
        (wF : ℤ), ((d + 1 : ℕ) : ℤ), (i : ℤ)]) (H := H) .mul (av 9) (av 7) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by rfl) (s := ((i * wF : ℕ) : ℤ)) (by exact op_mul i wF)
      (fit_addr' (fun m hm => by have := hend m hm; omega))
      (bindP .add (av 6) (av 10) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((aF + i * wF : ℕ) : ℤ)) (by exact op_add aF _) (fit_addr' (fun m hm => by have := hend m hm; omega))
        (callP (pin_of (hR Wp (aF + i * wF) (F i))) [av 0, av 11, av 7] rfl (by simp [Atom.WS])
          (fun m hm => ⟨by simp [argVals, Atom.ev, hF i hi], heapAt_word hm.2.2 hF hi⟩))))
      (fun _ _ _ hp => hp) rfl (by simp) (by simp [TW5.argsLmax, Atom.lmax])
  have hl := loopP (hH := hH) (E := [(Wp : ℤ), (d : ℤ), (aT : ℤ), (Tw.length : ℤ), (aN : ℤ), (Nw.length : ℤ),
      (aF : ℤ), (wF : ℤ), ((d + 1 : ℕ) : ℤ)]) (d + 1) (av 8) (by simp [Atom.WS]) rfl rfl
    (by exact Int.toNat_natCast _) _ _ _ (by
      have := (hR 0 0 []).ws
      exact ⟨by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS],
        ws_call (k := 3) (d := 12) rfl (by simp [Atom.WS]) TR 0 (by simpa using this)⟩) hb
  have h3 := bindP (E := [(Wp : ℤ), (d : ℤ), (aT : ℤ), (Tw.length : ℤ), (aN : ℤ), (Nw.length : ℤ), (aF : ℤ), (wF : ℤ)])
    (H := H) .add (av 1) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 1 : ℕ) : ℤ))
    (by exact op_add d 1) (fit_sz (y := d + 1) (c := 0) le_rfl) hl
  refine weakC (seqC (hH.pin _) h1 (seqC (hH.pin _) h2 h3)) (fun _ _ _ hp => hp) rfl ?_ ?_
  · have hw : CR * (Wp + 1) + 2 + 2 ≤ (CR + 4) * (Wp + 1) := by nlinarith
    have : (d + 1) * (CR * (Wp + 1) + 2 + 2) ≤ (d + 1) * ((CR + 4) * (Wp + 1)) := Nat.mul_le_mul_left _ hw
    nlinarith
  · simp [TW5.argsLmax, Atom.lmax]; omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

