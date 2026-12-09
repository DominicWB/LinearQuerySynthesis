import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Mid4
set_option autoImplicit false

/-! Supporting definitions and lemmas (`layerP`, `layer_twin`, `clogP`, `clog_twin`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5 TermTwin

/-! ## The job layer -/

def layerP (TD TL : LProg) : LProg :=
  .bind .add (av 0) (al 1) <| .loop (av 12) <| .bind .mul (av 13) (av 5) <| .bind .add (av 4) (av 14) <|
    matP 16 (shiftP (TD.call 9 16 [av 1, av 0, av 13, av 2, av 3, av 8, av 9, av 10, av 11]) 16 1)
      (TL.call 5 19 [av 15, av 18, av 16, av 6, av 7])

theorem layer_twin : ∃ (T : LProg) (C : ℕ), ∀ (a d base z b2 cost aCd aF wF aA wA top : ℕ) (cd : List Gt)
    (F A : ℕ → List ℕ), (∀ j < d + 1, (F j).length = wF) → (∀ j < d, (A j).length = wA) →
    (∀ g ∈ cd, g.Reads top) →
    IsTwin T 12 (fun xs m => xs = [(d : ℤ), (RecordTerminalPayload.width a : ℤ), (base : ℤ), (z : ℤ), (b2 : ℤ),
        (cost : ℤ), (aCd : ℤ), (cd.length : ℤ), (aF : ℤ), (wF : ℤ), (aA : ℤ), (wA : ℤ)] ∧
        (HeapAt m aCd (encGtL cd) ∧ HeapAt m aF (encWords (d + 1) F) ∧ HeapAt m aA (encWords d A)))
      (fun _ _ => (List.range (d + 1)).flatMap fun k => encGtL (WiredProduct.link (b2 + k * cost)
        (RecordTerminalBatch.flat (RecordTerminalPayload.width a) 3 (RecordTerminalPort.data d a z base F A k)) cd))
      (fun _ => C * (d + 1) * (RecordTerminalPayload.width a + cd.length + 1))
      (fun _ => (b2 + d * cost + top + base + RecordTerminalPayload.width a + d + 1).size + C) := by
  obtain ⟨TD, CD, hD⟩ := dataPins_twin
  obtain ⟨TL, CL, hL⟩ := GateTwin.link_twin
  refine ⟨layerP TD TL, 4 * CD + 4 * CL + 128,
    fun a d base z b2 cost aCd aF wF aA wA top cd F A hF hA hcd => ?_⟩
  set V := RecordTerminalPayload.width a with hV
  set cap := b2 + d * cost + top + base + V + d + 1 with hcap
  let H : Mem → Prop := fun m => HeapAt m aCd (encGtL cd) ∧ HeapAt m aF (encWords (d + 1) F) ∧
    HeapAt m aA (encWords d A)
  have hH : HM H := fun m m' ht h => ⟨heapAt_mono ht h.1, heapAt_mono ht h.2.1, heapAt_mono ht h.2.2⟩
  let E12 : List ℤ := [(d : ℤ), (V : ℤ), (base : ℤ), (z : ℤ), (b2 : ℤ), (cost : ℤ), (aCd : ℤ), (cd.length : ℤ),
    (aF : ℤ), (wF : ℤ), (aA : ℤ), (wA : ℤ)]
  have hb : ∀ k < d + 1, IsTwin (.bind .mul (av 13) (av 5) <| .bind .add (av 4) (av 14) <|
      matP 16 (shiftP (TD.call 9 16 [av 1, av 0, av 13, av 2, av 3, av 8, av 9, av 10, av 11]) 16 1)
        (TL.call 5 19 [av 15, av 18, av 16, av 6, av 7])) 14 (Pin (E12 ++ [((d + 1 : ℕ) : ℤ)] ++ [(k : ℤ)]) H)
      (fun _ _ => encGtL (WiredProduct.link (b2 + k * cost)
        (RecordTerminalBatch.flat V 3 (RecordTerminalPort.data d a z base F A k)) cd))
      (fun _ => (CD + 3 * CL + 64) * (V + cd.length + 1)) (fun _ => cap.size + CD + CL + 64) := by
    intro k hk
    have hkc : k * cost ≤ d * cost := Nat.mul_le_mul_right _ (by omega)
    let pins := RecordTerminalBatch.flat V 3 (RecordTerminalPort.data d a z base F A k)
    have hpl : pins.length = 3 * V := by simp [pins, RecordTerminalBatch.flat]
    let E16 : List ℤ := [(d : ℤ), (V : ℤ), (base : ℤ), (z : ℤ), (b2 : ℤ), (cost : ℤ), (aCd : ℤ), (cd.length : ℤ),
      (aF : ℤ), (wF : ℤ), (aA : ℤ), (wA : ℤ), ((d + 1 : ℕ) : ℤ), (k : ℤ), ((k * cost : ℕ) : ℤ),
      ((b2 + k * cost : ℕ) : ℤ)]
    have hDp : IsTwin (TD.call 9 16 [av 1, av 0, av 13, av 2, av 3, av 8, av 9, av 10, av 11]) 16 (Pin E16 H)
        (fun _ _ => encL pins) (fun _ => CD * (V + 1))
        (fun _ => max ((base + V).size + CD) (TW5.argsLmax [av 1, av 0, av 13, av 2, av 3, av 8, av 9, av 10, av 11])) :=
      weakC (callP (pin_of (hD V d k base z aF wF aA wA F A (by omega) hF hA))
        [av 1, av 0, av 13, av 2, av 3, av 8, av 9, av 10, av 11] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, E16], hm.2.1, hm.2.2⟩)) (fun _ _ _ hp => hp)
        (by rw [show pins = _ from rfl, dataPins_eq, List.append_assoc]) le_rfl le_rfl
    have hLk : ∀ aD : ℕ, IsTwin (TL.call 5 19 [av 15, av 18, av 16, av 6, av 7]) 19
        (Pin (E16 ++ [((encL pins).length : ℤ), ((aD + (encL pins).length : ℕ) : ℤ), (aD : ℤ)])
          (fun m => H m ∧ HeapAt m aD (encL pins)))
        (fun _ _ => encGtL (WiredProduct.link (b2 + k * cost) pins cd)) (fun _ => CL * (pins.length + cd.length + 1))
        (fun _ => max ((b2 + k * cost + top).size + CL) (TW5.argsLmax [av 15, av 18, av 16, av 6, av 7])) := fun aD =>
      callP (pin_of (hL (b2 + k * cost) top pins cd aD aCd hcd)) [av 15, av 18, av 16, av 6, av 7] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, E16, encL], hm.2, hm.1.1⟩)
    have hl := letP (hH := hH) hDp hLk
    refine weakC (bindP (E := E12 ++ [((d + 1 : ℕ) : ℤ)] ++ [(k : ℤ)]) (H := H) .mul (av 13) (av 5)
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((k * cost : ℕ) : ℤ)) (by exact op_mul k cost)
      (fit_sz (y := cap) (c := 0) (by omega))
      (bindP .add (av 4) (av 14) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((b2 + k * cost : ℕ) : ℤ)) (by exact op_add b2 _) (fit_sz (y := cap) (c := 0) (by omega))
        (rePin (E' := E16) (by rfl) hl))) (fun _ _ _ hp => hp) rfl ?_ ?_
    · simp only [encL, List.length_map, hpl]
      have h1 : CD * (V + 1) ≤ CD * (V + cd.length + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : CL * (3 * V + cd.length + 1) ≤ CL * (3 * (V + cd.length + 1)) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · have s1 : (base + V).size ≤ cap.size := size_mono (by omega)
      have s2 : (b2 + k * cost + top).size ≤ cap.size := size_mono (by omega)
      simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        Atom.lmax]
      omega
  have hl := loopP (hH := hH) (E := E12 ++ [((d + 1 : ℕ) : ℤ)]) (d + 1) (av 12) (by simp [Atom.WS]) rfl (by rfl)
    (by exact Int.toNat_natCast _) _ _ _ (by
      refine ⟨by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS], ?_⟩
      exact (hb 0 (by omega)).ws.2.2.2.2) hb
  refine weakC (bindP (E := E12) (H := H) .add (av 0) (al 1) (by simp [Atom.WS]) trivial (by rfl)
    (s := ((d + 1 : ℕ) : ℤ)) (by exact op_add d 1) (fit_sz (y := cap) (c := 0) (by omega)) hl)
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · have hP : 1 ≤ V + cd.length + 1 := by omega
    have h1 : (CD + 3 * CL + 64) * (V + cd.length + 1) + 2 + 3 ≤ (4 * CD + 4 * CL + 128) * (V + cd.length + 1) := by
      nlinarith
    have h2 := Nat.mul_le_mul_left (d + 1) h1
    nlinarith
  · simp only [max_le_iff]; omega

/-! ## The ceiling logarithm -/

def clogP : LProg :=
  .bind .add (av 0) (al 1) <| .loop (av 2) <| .bind .add (av 1) (av 3) <| .hget (av 4) <|
    .bind .lt (av 5) (av 2) <| .ite (av 6) (outs [al 0]) .skip

theorem clog_twin : ∃ (T : LProg) (C : ℕ), ∀ (d aP nP : ℕ), d < nP →
    IsTwin T 2 (fun xs m => xs = [(d : ℤ), (aP : ℤ)] ∧ HeapAt m aP (encL ((List.range nP).map (2 ^ ·))))
      (fun _ _ => (List.range (d + 1)).flatMap fun k => if 2 ^ k < d + 1 then [(0 : ℤ)] else [])
      (fun _ => C * (d + 1)) (fun _ => (d + 1).size + C) := by
  refine ⟨clogP, 16, fun d aP nP hd => ?_⟩
  let H : Mem → Prop := fun m => HeapAt m aP (encL ((List.range nP).map (2 ^ ·)))
  have hH : HM H := hm_heapAt _ _
  have hb : ∀ k < d + 1, IsTwin (.bind .add (av 1) (av 3) <| .hget (av 4) <| .bind .lt (av 5) (av 2) <|
      .ite (av 6) (outs [al 0]) .skip) 4 (Pin [(d : ℤ), (aP : ℤ), ((d + 1 : ℕ) : ℤ), (k : ℤ)] H)
      (fun _ _ => if 2 ^ k < d + 1 then [(0 : ℤ)] else []) (fun _ => 9) (fun _ => 1) := by
    intro k hk
    have hkP : k < ((List.range nP).map (2 ^ ·)).length := by simp; omega
    have hws : (outs [al 0]).WS 7 := by simp [outs, LProg.WS, Atom.WS]
    have hfl : (if 2 ^ k < d + 1 then 1 else 0) ≤ 1 := by split <;> omega
    by_cases h2 : 2 ^ k < d + 1
    · have hi := iteT (k := 7) (E := [(d : ℤ), (aP : ℤ), ((d + 1 : ℕ) : ℤ), (k : ℤ), ((aP + k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ),
          ((if 2 ^ k < d + 1 then 1 else 0 : ℕ) : ℤ)]) (H := H) (c := av 6) (by simp [Atom.WS])
          (by simp [Atom.ev, h2]) (outsP [al 0] (by simp [Atom.WS])) (q := .skip) trivial
      refine weakC (bindP (E := [(d : ℤ), (aP : ℤ), ((d + 1 : ℕ) : ℤ), (k : ℤ)]) (H := H) .add (av 1) (av 3)
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((aP + k : ℕ) : ℤ)) (by exact op_add aP k)
        (fit_addr (fun m hm => TW5.heapAt_encL_lt hm hkP))
        (hgetP (av 4) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ k : ℕ) : ℤ))
          (by exact fun m hm => by have := hget_encL hm hkP; rwa [pow_getD' (by omega)] at this)
        (bindP .lt (av 5) (av 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((if 2 ^ k < d + 1 then 1 else 0 : ℕ) : ℤ)) (by exact op_lt _ _)
          (fit_sz (y := 1) (c := 0) hfl) hi))) (fun _ _ _ hp => hp) (by simp [h2, Atom.ev]) (by simp) ?_
      simp [TW5.argsLmax, Atom.lmax]
    · have hi := iteF (k := 7) (E := [(d : ℤ), (aP : ℤ), ((d + 1 : ℕ) : ℤ), (k : ℤ), ((aP + k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ),
          ((if 2 ^ k < d + 1 then 1 else 0 : ℕ) : ℤ)]) (H := H) (c := av 6) (by simp [Atom.WS])
          (by simp [Atom.ev, h2]) (TW5.skip _) (p := outs [al 0]) hws
      refine weakC (bindP (E := [(d : ℤ), (aP : ℤ), ((d + 1 : ℕ) : ℤ), (k : ℤ)]) (H := H) .add (av 1) (av 3)
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((aP + k : ℕ) : ℤ)) (by exact op_add aP k)
        (fit_addr (fun m hm => TW5.heapAt_encL_lt hm hkP))
        (hgetP (av 4) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ k : ℕ) : ℤ))
          (by exact fun m hm => by have := hget_encL hm hkP; rwa [pow_getD' (by omega)] at this)
        (bindP .lt (av 5) (av 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((if 2 ^ k < d + 1 then 1 else 0 : ℕ) : ℤ)) (by exact op_lt _ _)
          (fit_sz (y := 1) (c := 0) hfl) hi))) (fun _ _ _ hp => hp) (by simp [h2]) (by simp) ?_
      simp
  have hl := loopP (hH := hH) (E := [(d : ℤ), (aP : ℤ), ((d + 1 : ℕ) : ℤ)]) (d + 1) (av 2) (by simp [Atom.WS]) rfl
    (by rfl) (by exact Int.toNat_natCast _) _ _ _ (by simp [outs, LProg.WS, Atom.WS]) hb
  refine weakC (bindP (E := [(d : ℤ), (aP : ℤ)]) (H := H) .add (av 0) (al 1) (by simp [Atom.WS]) trivial (by rfl)
    (s := ((d + 1 : ℕ) : ℤ)) (by exact op_add d 1) (fit_sz (y := d + 1) (c := 0) le_rfl) hl)
    (fun _ _ _ hp => hp) rfl (by nlinarith) (by simp only [max_le_iff]; omega)

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

