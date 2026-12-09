import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aPatch
set_option autoImplicit false

/-! The heap effect of one gate (one cell per constant gate), the loop over the gates and `patch_twin`. -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

section Patch

variable {W b aG aR h0 : ℕ} {gs : List Gt}

theorem pBody_he (g : ℕ) (hg : g < gs.length) : ∃ hs : List ℤ,
    HE pBody (pL W b aG aR gs h0 g) (pInv W b aG aR gs h0 g) hs ∧
      hs.length = if isCg (gs.getD g (.const 0)) then 1 else 0 := by
  have hS : StableM (fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aR (encL (rhoBits b W))) :=
    stableM_and (stableM_heapAt _ _) (stableM_heapAt _ _)
  set j := (gs.take g).countP isCg with hj
  by_cases hc : isCg (gs.getD g (.const 0)) = true
  · refine ⟨?hs, ?he, ?hl⟩
    case he =>
        unfold pBody
        refine he_bind .mul (.var 6) (.lit 3) (x := ((g * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_bind .add (.var 2) (.var 7) (x := ((aG + g * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_hget (.var 8) (x := (encGt (gs.getD g (.const 0))).getD 0 0)
          (fun m hm => rd_gate hg 0 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
        refine he_bind .add (.var 8) (.lit 1) (x := ((aG + g * 3 + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_hget (.var 10) (x := (encGt (gs.getD g (.const 0))).getD 1 0)
          (fun m hm => rd_gate hg 1 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
        refine he_bind .add (.var 8) (.lit 2) (x := ((aG + g * 3 + 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_hget (.var 12) (x := (encGt (gs.getD g (.const 0))).getD 2 0)
          (fun m hm => rd_gate hg 2 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
        refine he_iteF (.var 9) (by simpa [Atom.ev] using (tag_eq _).2 hc) ?_
        unfold cB
        refine he_hlen (x := ((h0 + j : ℕ) : ℤ)) (fun m hm => by rw [hm.2.2]) ?_
        refine he_weak (Q := fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aR (encL (rhoBits b W))) ?_
          (fun m hm => ⟨hm.1, hm.2.1⟩)
        refine he_bind .sub (.var 14) (.var 5) (x := ((j : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_bind .div (.var 15) (.var 0) (x := ((j / W : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_bind .mod (.var 16) (.lit 2) (x := ((j / W % 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_bind .mod (.var 15) (.var 0) (x := ((j % W : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        exact he_seq (P := cBit) hS (he_noPush (P := cBit) rfl) (he_push (.lit 0))
    case hl => simp only [hc, ↓reduceIte, List.nil_append, List.length_singleton]
  · refine ⟨[], ?_, by simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_nil]⟩
    unfold pBody
    refine he_bind .mul (.var 6) (.lit 3) (x := ((g * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_bind .add (.var 2) (.var 7) (x := ((aG + g * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hget (.var 8) (x := (encGt (gs.getD g (.const 0))).getD 0 0)
      (fun m hm => rd_gate hg 0 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
    refine he_bind .add (.var 8) (.lit 1) (x := ((aG + g * 3 + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hget (.var 10) (x := (encGt (gs.getD g (.const 0))).getD 1 0)
      (fun m hm => rd_gate hg 1 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
    refine he_bind .add (.var 8) (.lit 2) (x := ((aG + g * 3 + 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hget (.var 12) (x := (encGt (gs.getD g (.const 0))).getD 2 0)
      (fun m hm => rd_gate hg 2 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
    exact he_iteT (.var 9) (by simpa [Atom.ev] using mt (tag_eq _).1 hc) (he_noPush rfl)

end Patch

theorem patch_loop {W b aG aR : ℕ} {gs : List Gt} (h0 : ℕ) :
    PT (.loop (.var 3) pBody) ([(W : ℤ), (b : ℤ), (aG : ℤ), (gs.length : ℤ), (aR : ℤ)] ++ [(h0 : ℤ)])
      (pInv W b aG aR gs h0 0) ((List.range gs.length).flatMap fun g => encGt (pAt (finBit W b) 0 gs g))
      (2 + gs.length * 30) 0 := by
  refine pt_mono (pt_loopS (.var 3) (by simp [Atom.WS]) rfl (C := gs.length) (by simp [Atom.ev])
    (by simp [pBody, cB, cBit, TW5.outs, LProg.WS, Atom.WS]) (pInv W b aG aR gs h0) _ (fun _ => 28) 0
    (fun g hg => pt_mono (pBody_pt g hg) (by norm_num) le_rfl) (fun g hg m hm => ?_)) (by simp) le_rfl
  obtain ⟨hs, he, hl⟩ := pBody_he (W := W) (b := b) (aG := aG) (aR := aR) (h0 := h0) g hg
  refine ⟨stableM_heapAt _ _ m _ _ hm.1, stableM_heapAt _ _ m _ _ hm.2.1, ?_⟩
  rw [he m hm, List.length_append, hl, hm.2.2, countP_take_succ gs g hg, Nat.add_assoc]

theorem patch_pt {W b aG aR : ℕ} {gs : List Gt} :
    PT patchP [(W : ℤ), (b : ℤ), (aG : ℤ), (gs.length : ℤ), (aR : ℤ)]
      (fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aR (encL (rhoBits b W)))
      ((List.range gs.length).flatMap fun g => encGt (pAt (finBit W b) 0 gs g)) (1 + (2 + gs.length * 30)) 0 :=
  pt_exists (R := fun h0 m => m.heap.length = h0) 0
    (fun h0 => pt_hlen (x := (h0 : ℤ)) (fun m hm => by rw [hm.2])
      (pt_weak (patch_loop h0) (fun m hm => ⟨hm.1.1, hm.1.2, by simp [hm.2]⟩)))
    (fun m _ => ⟨_, rfl⟩)

/-- **The patch step** (`patch_twin` of the interface). -/
theorem patch_twin : ∃ (T : LProg) (C : ℕ), ∀ (W b : ℕ) (gs : List Gt) (aG aR : ℕ),
    IsTwin T 5 (fun xs m => xs = [(W : ℤ), (b : ℤ), (aG : ℤ), (gs.length : ℤ), (aR : ℤ)] ∧
        HeapAt m aG (encGtL gs) ∧ HeapAt m aR (encL (rhoBits b W)))
      (fun _ _ => encGtL (patch (finBit W b) 0 gs))
      (fun _ => C * (gs.length + 1)) (fun _ => (W + b + 1).size + C) := by
  refine ⟨patchP, 33, fun W b gs aG aR => of_pt patch_pt ?_ ?_ (Nat.zero_le _)⟩
  · rw [patch_eq, encGtL, List.flatMap_map]
  · omega

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
