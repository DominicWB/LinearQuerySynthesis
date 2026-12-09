import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aPort

set_option autoImplicit false

/-!
`inputPins_twin_concrete`: the twin of `encWords (cells d d) (WiredRowsInput.pins W z₀ R)` from the pin words
`R` on the heap (`encAP`, all words of width `w`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## The words, cell by cell -/

theorem pos_of_lt_sq {q d : ℕ} (h : q < d * d) : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at h)

theorem pins_at {d : ℕ} (W z₀ : ℕ) (R : ComplexFeedbackInput.ArrayPins d) (q c : ℕ) (hq : q < d * d)
    (hc : c < 4) :
    WiredRowsInput.pins W z₀ R (q * 4 + c) =
      if h : c < 2 then
        WiredScreen.resize (R ⟨q / d, Nat.div_lt_of_lt_mul hq⟩ ⟨q % d, Nat.mod_lt _ (pos_of_lt_sq hq)⟩ ⟨c, h⟩) W
      else List.replicate W z₀ := by
  have hu : q * 4 + c < WiredRows.cells d d := by
    have h1 : d * (d * 4) = d * d * 4 := by ring
    simp only [WiredRows.cells, h1]; omega
  have hp : (WiredRows.pos d d).symm ⟨q * 4 + c, hu⟩ =
      (⟨q / d, Nat.div_lt_of_lt_mul hq⟩, ⟨q % d, Nat.mod_lt _ (pos_of_lt_sq hq)⟩, ⟨c, hc⟩) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [WiredRows.pos, finProdFinEquiv_apply_val]
    nlinarith [Nat.div_add_mod q d]
  rw [WiredRowsInput.pins, WiredRowsInput.inject4]
  simp only [hu, ↓reduceDIte, hp]

theorem encL_resize (p : List ℕ) (V : ℕ) :
    encL (WiredScreen.resize p V) = (List.range V).flatMap fun t => [rz V p t] := by
  rw [flatMap_single]
  conv_lhs => rw [eq_map_getD (WiredScreen.resize p V) 0, WiredScreen.resize_length]
  simp [encL, rz]

theorem encL_replicate (W z : ℕ) : encL (List.replicate W z) = (List.range W).flatMap fun _ => [(z : ℤ)] := by
  rw [flatMap_single]; simp [encL]

/-! ## The program -/

/-- Element `t` (level 7) of word `2 q + c` (`q` at level 6), of width `w` (level 1), address `a` (level 4). -/
def iRd (c : ℤ) : LProg := rdQ 8 1 4 6 7 (.lit c) (fun v => TW5.outs [v])

/-- `W` copies of `z₀`. -/
def iZ : LProg := .loop (.var 2) (TW5.outs [.var 3])

/-- The four words of cell `q` (level 6). -/
def iBody : LProg := .seq (.loop (.var 2) (iRd 0)) (.seq (.loop (.var 2) (iRd 1)) (.seq iZ iZ))

/-- Parameters `[d, w, W, z₀, a]`. -/
def inputP : LProg := .bind .mul (.var 0) (.var 0) (.loop (.var 5) iBody)

/-- The four words of cell `q`, encoded. -/
def ipOut (d W z₀ : ℕ) (R : ComplexFeedbackInput.ArrayPins d) (q : ℕ) : List ℤ :=
  if hq : q < d * d then
    encL (WiredScreen.resize (R ⟨q / d, Nat.div_lt_of_lt_mul hq⟩ ⟨q % d, Nat.mod_lt _ (pos_of_lt_sq hq)⟩
      ⟨0, by norm_num⟩) W) ++
    (encL (WiredScreen.resize (R ⟨q / d, Nat.div_lt_of_lt_mul hq⟩ ⟨q % d, Nat.mod_lt _ (pos_of_lt_sq hq)⟩
      ⟨1, by norm_num⟩) W) ++ (encL (List.replicate W z₀) ++ encL (List.replicate W z₀)))
  else []

section Pins

variable {d w W z₀ a : ℕ} {R : ComplexFeedbackInput.ArrayPins d}

theorem iRd_pt (hR : ∀ x y c, (R x y c).length = w) (q : ℕ) (hq : q < d * d) (c : ℕ) (hc : c < 2) (t : ℕ)
    (ht : t < W) :
    PT (iRd c) ([(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [(q : ℤ)] ++ [(t : ℤ)])
      (fun m => HeapAt m a (encAP R))
      [rz W (R ⟨q / d, Nat.div_lt_of_lt_mul hq⟩ ⟨q % d, Nat.mod_lt _ (pos_of_lt_sq hq)⟩ ⟨c, hc⟩) t] 13 0 := by
  have hd := pos_of_lt_sq hq
  have hxy : q / d * d + q % d = q := Nat.div_add_mod' q d
  have hlen := encAP_length R w hR
  have hq2 : (q + 1) * (2 * w) ≤ d * d * (2 * w) := Nat.mul_le_mul_right _ hq
  have h2 : d * d * (2 * w) = d * (d * (2 * w)) := by ring
  have h1 : (q * 2 + c) * w + w ≤ (q + 1) * (2 * w) := by
    have : (q * 2 + c) * w + w = (q * 2 + c + 1) * w := by ring
    rw [this, show (q + 1) * (2 * w) = (q * 2 + 2) * w by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold iRd
  refine pt_mono (W := 11 + 2) ?_ (by norm_num) le_rfl
  refine pt_rdQ (W := w) (a := a) (q := q) (t := t) (c := c)
    (v := (((R ⟨q / d, Nat.div_lt_of_lt_mul hq⟩ ⟨q % d, Nat.mod_lt _ hd⟩ ⟨c, hc⟩).getD (min t (w - 1)) 0 : ℕ) : ℤ))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [Atom.WS]) (by rfl) (by simp [TW5.outs, LProg.WS, Atom.WS])
    (by simp [TW5.outs, LProg.WS, Atom.WS]) (fun hW m hQ => ?_) (fun hW m hQ => ?_) (fun hW => ?_) (fun hW => ?_)
  · have e := encAP_getD R w hR ⟨q / d, Nat.div_lt_of_lt_mul hq⟩ ⟨q % d, Nat.mod_lt _ hd⟩ ⟨c, hc⟩
      (min t (w - 1)) (by omega)
    simp only [hxy] at e
    rw [show a + (q * 2 + c) * w + min t (w - 1) = a + ((q * 2 + c) * w + min t (w - 1)) by ring,
      hQ.2 _ (by rw [hlen]; omega), e]
  · have := hQ.1; rw [hlen] at this; omega
  · refine pt_mono (pt_eq (pt_outs [.lit 0] (by simp [Atom.WS])) ?_) (by simp) (by simp [argsLmax, Atom.lmax])
    simp only [rz]; rw [resize_getD _ _ _ ht, hR]; simp [Atom.ev, hW]
  · refine pt_mono (pt_eq (pt_outs [.var 16] (by simp [Atom.WS])) ?_) (by simp) (by simp [argsLmax, Atom.lmax])
    simp only [rz]; rw [resize_getD _ _ _ ht, hR]; simp [Atom.ev, hW]

theorem iA_pt (hR : ∀ x y c, (R x y c).length = w) (q : ℕ) (hq : q < d * d) (c : ℕ) (hc : c < 2) :
    PT (.loop (.var 2) (iRd c)) ([(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++
      [(q : ℤ)]) (fun m => HeapAt m a (encAP R))
      (encL (WiredScreen.resize (R ⟨q / d, Nat.div_lt_of_lt_mul hq⟩ ⟨q % d, Nat.mod_lt _ (pos_of_lt_sq hq)⟩
        ⟨c, hc⟩) W)) (2 + W * 15) 0 := by
  refine pt_mono (pt_eq (pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := W) (by simp [Atom.ev])
    (stableM_heapAt a _) (by simp [iRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 13) 0
    (fun t ht => iRd_pt hR q hq c hc t ht)) ?_) (by simp) le_rfl
  rw [encL_resize]

theorem iZ_pt (q : ℕ) :
    PT iZ ([(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [(q : ℤ)])
      (fun m => HeapAt m a (encAP R)) (encL (List.replicate W z₀)) (2 + W * 4) 0 := by
  refine pt_mono (pt_eq (pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := W) (by simp [Atom.ev])
    (stableM_heapAt a _) (by simp [TW5.outs, LProg.WS, Atom.WS]) (fun _ => [(z₀ : ℤ)]) (fun _ => 2) 0
    (fun t _ => pt_mono (pt_eq (pt_outs [.var 3] (by simp [Atom.WS])) (by simp [Atom.ev])) (by simp)
      (by simp [argsLmax, Atom.lmax]))) ?_) (by simp) le_rfl
  rw [encL_replicate]

theorem iBody_pt (hR : ∀ x y c, (R x y c).length = w) (q : ℕ) (hq : q < d * d) :
    PT iBody ([(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [(q : ℤ)])
      (fun m => HeapAt m a (encAP R)) (ipOut d W z₀ R q) (8 + W * 38) 0 := by
  have hS := stableM_heapAt a (encAP R)
  refine pt_mono (pt_eq (pt_seq hS (iA_pt hR q hq 0 (by norm_num)) (pt_seq hS (iA_pt hR q hq 1 (by norm_num))
    (pt_seq hS (iZ_pt q) (iZ_pt q)))) ?_) (by omega) (by simp)
  rw [ipOut]; simp only [hq, ↓reduceDIte]

theorem input_pt (hR : ∀ x y c, (R x y c).length = w) :
    PT inputP [(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] (fun m => HeapAt m a (encAP R))
      ((List.range (d * d)).flatMap (ipOut d W z₀ R)) (1 + (2 + d * d * (10 + W * 38))) 0 := by
  have hS := stableM_heapAt a (encAP R)
  have hL : PT (.loop (.var 5) iBody) ([(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] ++ [((d * d : ℕ) : ℤ)])
      (fun m => HeapAt m a (encAP R)) ((List.range (d * d)).flatMap (ipOut d W z₀ R))
      (2 + d * d * (10 + W * 38)) 0 :=
    pt_mono (pt_loop (.var 5) (by simp [Atom.WS]) rfl (C := d * d) (by simp [Atom.ev]) hS
      (by simp [iBody, iZ, iRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 8 + W * 38) 0
      (fun q hq => iBody_pt hR q hq)) (le_of_eq (by simp only [sum_const_range]; ring)) le_rfl
  unfold inputP
  exact pt_bind .mul (.var 0) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d * d : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) hL (fun Z m _ _ _ _ h => by
      have h0 : d * d ≤ d * d * (10 + W * 38) := Nat.le_mul_of_pos_right _ (by omega)
      simp only [Int.natAbs_natCast]; omega)

/-- **The source words of a level** (`inputPins_twin_concrete` of the interface). -/
theorem inputPins_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (d w W z₀ : ℕ) (R : ComplexFeedbackInput.ArrayPins d)
    (a : ℕ), (∀ i j c, (R i j c).length = w) →
    IsTwin T 5 (fun xs m => xs = [(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] ∧ HeapAt m a (encAP R))
      (fun _ _ => encWords (WiredRows.cells d d) (WiredRowsInput.pins W z₀ R))
      (fun _ => C * (d * d + 1) * (W + 1)) (fun _ => (d + w + W + z₀ + 1).size + C) := by
  refine ⟨inputP, 40, fun d w W z₀ R a hR => of_pt (input_pt hR) ?_ ?_ (Nat.zero_le _)⟩
  · rw [encWords, show WiredRows.cells d d = d * d * 4 by simp only [WiredRows.cells]; ring,
      flatMap_range_mul _ 4 (d * d), encL_flatMap]
    refine List.flatMap_congr (fun q hq => ?_)
    have hq' := List.mem_range.mp hq
    have e : ∀ c ∈ List.range 4, encL (WiredRowsInput.pins W z₀ R (q * 4 + c)) =
        (if h : c < 2 then encL (WiredScreen.resize (R ⟨q / d, Nat.div_lt_of_lt_mul hq'⟩
          ⟨q % d, Nat.mod_lt _ (pos_of_lt_sq hq')⟩ ⟨c, h⟩) W) else encL (List.replicate W z₀)) :=
      fun c hc => by rw [pins_at W z₀ R q c hq' (List.mem_range.mp hc)]; split_ifs <;> rfl
    rw [encL_flatMap, List.flatMap_congr e, ipOut]
    simp only [hq', ↓reduceDIte]
    simp only [show List.range 4 = [0, 1, 2, 3] by rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  · have e1 : 1 + (2 + d * d * (10 + W * 38)) = 3 + 10 * (d * d) + 38 * (d * d * W) := by ring
    have e2 : 40 * (d * d + 1) * (W + 1) = 40 * (d * d * W) + 40 * (d * d) + 40 * W + 40 := by ring
    rw [e1, e2]; omega

end Pins

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
