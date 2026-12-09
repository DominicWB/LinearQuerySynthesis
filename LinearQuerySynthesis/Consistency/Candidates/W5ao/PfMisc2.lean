import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfMisc
set_option autoImplicit false

/-! Supporting definitions and lemmas (`sarW_getD`, `encL_sarW`, `envS`, `sarB_pt`, `sarB_ws`, `sarP_pt`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC

/-! ## Shifted words -/

theorem sarW_getD (as : List ℕ) (c t : ℕ) (ht : t < as.length) :
    (sarW as c).getD t 0 = as.getD (min (t + c) (as.length - 1)) 0 := by
  unfold sarW
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
  by_cases h : c + t < as.length
  · rw [List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
    congr 1; omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
    simp only [show c + t - as.length < c by omega, ↓reduceIte, Option.getD_some]
    rw [topW]; congr 1; omega

theorem encL_sarW (as : List ℕ) (c : ℕ) :
    encL (sarW as c) = (List.range as.length).flatMap fun t =>
      [((as.getD (min (t + c) (as.length - 1)) 0 : ℕ) : ℤ)] := by
  conv_lhs => rw [eq_map_getD (sarW as c) 0, sarW_length]
  rw [flatMap_single]
  simp only [encL, List.map_map]
  refine List.map_congr_left (fun t ht => ?_)
  simp only [Function.comp]
  rw [sarW_getD as c t (List.mem_range.mp ht)]

/-- The parameters of `sarP`. -/
def envS (n w c a : ℕ) : List ℤ := [(n : ℤ), (w : ℤ), (c : ℤ), (a : ℤ)]

theorem sarB_pt {n w c a j t N : ℕ} {f : ℕ → List ℕ} {Q : Mem → Prop} (hf : ∀ j < n, (f j).length = w)
    (hQa : ∀ mm, Q mm → HeapAt mm a (encWords n f)) (hj : j < n) (ht : t < w) (hN : w + c + 2 ≤ N) :
    PT sarB (envS n w c a ++ [(j : ℤ)] ++ [(t : ℤ)]) Q [(((f j).getD (min (t + c) (w - 1)) 0 : ℕ) : ℤ)] 13
      (N + 64).size := by
  have hlen : ((List.range n).flatMap f).length = n * w := flatMap_range_length f w n hf
  have hjw : j * w + w ≤ n * w := by
    have : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this; omega
  have hH : ∀ mm, Q mm → a + n * w ≤ mm.heap.length := fun mm hq => by
    have := (hQa mm hq).1; simp only [encWords, encL, List.length_map, hlen] at this; omega
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2)))))))) ?_ (by norm_num) le_rfl
  refine pt_bindB .add (.var 5) (.var 2) (by simp [Atom.WS, envS]) (by simp [Atom.WS, envS])
    (x := ((t + c : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envS]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .monus (.var 1) (.lit 1) (by simp [Atom.WS, envS]) trivial
    (x := ((w - 1 : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envS]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .monus (.var 6) (.var 7) (by simp [Atom.WS, envS]) (by simp [Atom.WS, envS])
    (x := ((t + c - (w - 1) : ℕ) : ℤ)) (N := N)
    (by simp only [Atom.ev, Op.app, envS, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero]; exact monus_nat _ _)
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .monus (.var 6) (.var 8) (by simp [Atom.WS, envS]) (by simp [Atom.WS, envS])
    (x := ((min (t + c) (w - 1) : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envS]; omega)
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindA .mul (.var 4) (.var 1) (by simp [Atom.WS, envS]) (by simp [Atom.WS, envS])
    (x := ((j * w : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, envS])
    (fun mm hq => by simp only [Int.natAbs_natCast]; have := hH mm hq; omega) ?_
  refine pt_bindA .add (.var 3) (.var 10) (by simp [Atom.WS, envS]) (by simp [Atom.WS, envS])
    (x := ((a + j * w : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, envS])
    (fun mm hq => by simp only [Int.natAbs_natCast]; have := hH mm hq; omega) ?_
  refine pt_bindA .add (.var 11) (.var 9) (by simp [Atom.WS, envS]) (by simp [Atom.WS, envS])
    (x := ((a + (j * w + min (t + c) (w - 1)) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, envS]; ring)
    (fun mm hq => by simp only [Int.natAbs_natCast]; have := hH mm hq; omega) ?_
  refine pt_hget (.var 12) (by simp [Atom.WS, envS]) (x := (((f j).getD (min (t + c) (w - 1)) 0 : ℕ) : ℤ))
    (fun mm hq => ?_) (fun mm hq => by simp [Atom.ev, envS]; have := hH mm hq; omega) ?_
  · simp only [Atom.ev, envS, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
      Int.toNat_natCast]
    rw [heapAt_encL (hQa mm hq) (by rw [hlen]; omega), flatMap_range_getD f w 0 n hf j _ hj (by omega)]
  · exact pt_mono (pt_eq (pt_out1 (.var 13) (by simp [Atom.WS, envS])) (by simp [Atom.ev, envS])) le_rfl
      (by simp [Atom.lmax])

theorem sarB_ws : sarB.WS 6 := by simp [sarB, LProg.WS, Atom.WS]

/-- **Heap words shifted** (`sarW`). -/
theorem sarP_pt {n w c a N : ℕ} {f : ℕ → List ℕ} {Q : Mem → Prop} (hQ : HMono Q) (hf : ∀ j < n, (f j).length = w)
    (hQa : ∀ mm, Q mm → HeapAt mm a (encWords n f)) (hN : w + c + 2 ≤ N) :
    PT sarP (envS n w c a) Q (encWords n fun j => sarW (f j) c) (2 + n * (4 + w * 15)) (N + 64).size := by
  refine pt_mono (pt_eq (pt_loop (.var 0) (by simp [Atom.WS, envS]) rfl (C := n) (by simp [Atom.ev, envS])
    (stableM_of_hmono hQ) (by simp [envS, LProg.WS, Atom.WS]; exact sarB_ws) _ (fun _ => 2 + w * 15) _
    (fun j hj => pt_loop (.var 1) (by simp [Atom.WS, envS]) rfl (C := w) (by simp [Atom.ev, envS])
      (stableM_of_hmono hQ) (by simpa [envS] using sarB_ws) _ (fun _ => 13) _
      (fun t ht => sarB_pt hf hQa hj ht hN) |> fun h => pt_mono h (by rw [sum_const_range]) le_rfl)) ?_)
    (by rw [sum_const_range]; apply le_of_eq; ring) le_rfl
  rw [encWords, encL_flatMap]
  refine List.flatMap_congr (fun j hj => ?_)
  rw [encL_sarW, hf j (List.mem_range.mp hj)]

/-! ## Corner variables -/

/-- The corner variables: for each corner `(i, j)`, the two variables of its words. -/
def slotList (s d nG dimL : ℕ) (rows : List ℕ) : List ℕ :=
  (List.range s).flatMap fun i => (List.range s).flatMap fun j =>
    [(nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 + ((dimL + j) + (dimL + j)),
      (nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 + ((dimL + j) + (dimL + j)) + 1]

/-- The parameters of `slotP` and its first five values. -/
def envSl (s d nG dimL aR : ℕ) : List ℤ :=
  [(s : ℤ), (d : ℤ), (nG : ℤ), (dimL : ℤ), (aR : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [((d * d * 4 : ℕ) : ℤ)] ++
    [((nG + 1 : ℕ) : ℤ)] ++ [(((nG + 1) * (d * d * 4) : ℕ) : ℤ)] ++ [((d + d : ℕ) : ℤ)]

theorem slotJ_pt {s d nG dimL aR i j N : ℕ} {rows : List ℕ} {Q : Mem → Prop}
    (hj : j < s) (hrow : rows.getD i 0 < d)
    (hN : (nG + 1) * (d * d * 4) + 2 * d * d + 2 * d + 2 * (dimL + s) + nG + 2 ≤ N) :
    PT slotJ (envSl s d nG dimL aR ++ [(i : ℤ)] ++ [((aR + i : ℕ) : ℤ)] ++ [((rows.getD i 0 : ℕ) : ℤ)] ++
        [(((d + d) * rows.getD i 0 : ℕ) : ℤ)] ++ [(((nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 : ℕ) : ℤ)] ++
        [(j : ℤ)]) Q
      (encL [(nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 + ((dimL + j) + (dimL + j)),
        (nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 + ((dimL + j) + (dimL + j)) + 1]) 8 (N + 64).size := by
  have hr : (d + d) * rows.getD i 0 + 2 ≤ 2 * d * d := by nlinarith
  refine pt_mono (W := 1 + (1 + (1 + (1 + 2 * 2)))) ?_ (by norm_num) le_rfl
  refine pt_bindB .add (.var 3) (.var 15) (by simp [Atom.WS, envSl]) (by simp [Atom.WS, envSl])
    (x := ((dimL + j : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envSl]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 16) (.var 16) (by simp [Atom.WS, envSl]) (by simp [Atom.WS, envSl])
    (x := (((dimL + j) + (dimL + j) : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envSl])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 14) (.var 17) (by simp [Atom.WS, envSl]) (by simp [Atom.WS, envSl])
    (x := (((nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 + ((dimL + j) + (dimL + j)) : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, envSl]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 18) (.lit 1) (by simp [Atom.WS, envSl]) trivial
    (x := (((nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 + ((dimL + j) + (dimL + j)) + 1 : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, envSl]) (by simp only [Int.natAbs_natCast]; omega) ?_
  exact pt_outsB [.var 18, .var 19] (by simp [Atom.WS, envSl]) (by simp [Atom.ev, envSl, encL]) N
    (by simp [argsLmax, Atom.lmax])

theorem slotJ_ws : slotJ.WS 16 := by simp [slotJ, TW5.outs, LProg.WS, Atom.WS]

theorem slotI_pt {s d nG dimL aR i N : ℕ} {rows : List ℕ} {Q : Mem → Prop} (hQ : HMono Q) (hs : rows.length = s)
    (hrd : ∀ i < s, rows.getD i 0 < d) (hQa : ∀ mm, Q mm → HeapAt mm aR (encL rows)) (hi : i < s)
    (hN : (nG + 1) * (d * d * 4) + 2 * d * d + 2 * d + 2 * (dimL + s) + nG + 2 ≤ N) :
    PT slotI (envSl s d nG dimL aR ++ [(i : ℤ)]) Q
      (encL ((List.range s).flatMap fun j =>
        [(nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 + ((dimL + j) + (dimL + j)),
          (nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 + ((dimL + j) + (dimL + j)) + 1]))
      (8 + s * 10) (N + 64).size := by
  have hrow := hrd i hi
  have hr : (d + d) * rows.getD i 0 + 2 ≤ 2 * d * d := by nlinarith
  refine pt_mono (W := 1 + (2 + (1 + (1 + (2 + ∑ _j ∈ Finset.range s, (8 + 2)))))) ?_
    (by rw [sum_const_range]; omega) le_rfl
  refine pt_bindA .add (.var 4) (.var 10) (by simp [Atom.WS, envSl]) (by simp [Atom.WS, envSl])
    (x := ((aR + i : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, envSl])
    (fun mm hq => by simp only [Int.natAbs_natCast]; have := (hQa mm hq).1; simp [encL, hs] at this; omega) ?_
  refine pt_hget (.var 11) (by simp [Atom.WS, envSl]) (x := ((rows.getD i 0 : ℕ) : ℤ)) (fun mm hq => ?_)
    (fun mm hq => by simp [Atom.ev, envSl]; have := (hQa mm hq).1; simp [encL, hs] at this; omega) ?_
  · simp only [Atom.ev, envSl, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
      Int.toNat_natCast]
    exact heapAt_encL (hQa mm hq) (by omega)
  refine pt_bindB .mul (.var 9) (.var 12) (by simp [Atom.WS, envSl]) (by simp [Atom.WS, envSl])
    (x := (((d + d) * rows.getD i 0 : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envSl])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 8) (.var 13) (by simp [Atom.WS, envSl]) (by simp [Atom.WS, envSl])
    (x := (((nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envSl])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_eq (pt_loop (.var 0) (by simp [Atom.WS, envSl]) rfl (C := s) (by simp [Atom.ev, envSl])
    (stableM_of_hmono hQ) (by simpa [envSl] using slotJ_ws) _ (fun _ => 8) _
    (fun j hj => slotJ_pt hj hrow hN)) ?_
  rw [encL_flatMap]

theorem slotI_ws : slotI.WS 11 := ⟨aw (by omega), aw (by omega), aw (by omega), aw (by omega), aw (by omega),
  aw (by omega), aw (by omega), aw (by omega), slotJ_ws⟩

/-- **The corner variables.** -/
theorem slotP_pt {s d nG dimL aR N : ℕ} {rows : List ℕ} {Q : Mem → Prop} (hQ : HMono Q) (hs : rows.length = s)
    (hrd : ∀ i < s, rows.getD i 0 < d) (hQa : ∀ mm, Q mm → HeapAt mm aR (encL rows))
    (hN : (nG + 1) * (d * d * 4) + 2 * d * d + 2 * d + 2 * (dimL + s) + nG + 2 ≤ N) :
    PT slotP [(s : ℤ), (d : ℤ), (nG : ℤ), (dimL : ℤ), (aR : ℤ)] Q (encL (slotList s d nG dimL rows))
      (7 + s * (10 + s * 10)) (N + 64).size := by
  have h1 : d * d ≤ (nG + 1) * (d * d * 4) := by nlinarith
  have h2 : d * d * 4 ≤ (nG + 1) * (d * d * 4) := Nat.le_mul_of_pos_left _ (by omega)
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (2 + ∑ _i ∈ Finset.range s, ((8 + s * 10) + 2))))))) ?_
    (by rw [sum_const_range]; ring_nf; omega) le_rfl
  refine pt_bindB .mul (.var 1) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d * d : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .mul (.var 5) (.lit 4) (by simp [Atom.WS]) trivial (x := ((d * d * 4 : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 2) (.lit 1) (by simp [Atom.WS]) trivial (x := ((nG + 1 : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .mul (.var 7) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := (((nG + 1) * (d * d * 4) : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 1) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((d + d : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_eq (pt_loop (.var 0) (by simp [Atom.WS]) rfl (C := s) (by simp [Atom.ev])
    (stableM_of_hmono hQ) (by simpa using slotI_ws) _ (fun _ => 8 + s * 10) _
    (fun i hi => slotI_pt hQ hs hrd hQa hi hN)) ?_
  rw [slotList, encL_flatMap]

/-! ## Ranges -/

theorem rangeP_pt {a0 n N : ℕ} {Q : Mem → Prop} (hQ : HMono Q) (hN : a0 + n ≤ N) :
    PT rangeP [(a0 : ℤ), (n : ℤ)] Q (encL ((List.range n).map (a0 + ·))) (2 + n * 5) (N + 64).size := by
  have hb : ∀ q < n, PT (.bind .add (.var 0) (.var 2) (.out (.var 3))) ([(a0 : ℤ), (n : ℤ)] ++ [(q : ℤ)]) Q
      [((a0 + q : ℕ) : ℤ)] 3 (N + 64).size := by
    intro q hq
    refine pt_mono (W := 1 + 2) ?_ (by norm_num) le_rfl
    refine pt_bindB .add (.var 0) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((a0 + q : ℕ) : ℤ))
      (N := N) (by simp [Atom.ev, Op.app]) (by simp only [Int.natAbs_natCast]; omega) ?_
    exact pt_mono (pt_eq (pt_out1 (.var 3) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl (by simp [Atom.lmax])
  refine pt_mono (pt_eq (pt_loop (.var 1) (by simp [Atom.WS]) rfl (C := n) (by simp [Atom.ev])
    (stableM_of_hmono hQ) (by simp [LProg.WS, Atom.WS]) (fun q => [((a0 + q : ℕ) : ℤ)]) (fun _ => 3) _ hb) ?_)
    (by rw [sum_const_range]) le_rfl
  simp [encL, flatMap_single]

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
