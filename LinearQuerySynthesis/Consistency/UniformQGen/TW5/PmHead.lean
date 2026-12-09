import LinearQuerySynthesis.Consistency.UniformQGen.TW5.PmTail

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
`headP`: `i + 1`; the twins of `prmV` (four entries read), of `s (i + 1)`, of `dimR i`, of `pTgtT`
and of `gNT`, each copied to the heap; the numbers of the label exchange; then the tail.
`head_pt`: from the twins and the call, the program writes the row permutation's value.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP IBC.LP.TW5 Elem Elem.GenQ Bin

/-- An atom bound below the depth of a literal level list. -/
macro "wsy" : tactic => `(tactic| first | exact True.intro | (simp only [Atom.WS, List.length_cons, List.length_nil]; omega))

/-- Read the entry `i` of the copy at level `6` (depth `d`). -/
def rdQ (i d : ℕ) (k : LProg) : LProg := .bind .add (v 6) (c (i : ℤ)) (.hget (v d) k)

/-- **The program of the row permutation** (depth `3`). -/
def headP (T₀ Ts Td Tt Tg k : LProg) : LProg :=
  .bind .add (v 2) (c 1) <|
  matP 4 (shiftP (T₀.call 2 4 [v 0, v 1]) 4 1) <|
  rdQ 1 7 <| rdQ 2 9 <| rdQ 4 11 <| rdQ 7 13 <|
  matP 15 (shiftP (Ts.call 3 15 [v 0, v 1, v 3]) 15 1) <|
  .hget (v 17) <|
  matP 19 (shiftP (Td.call 3 19 [v 0, v 1, v 2]) 19 1) <|
  .hget (v 21) <|
  matP 23 (shiftP (Tt.call 3 23 [v 0, v 1, v 2]) 23 1) <|
  matP 26 (shiftP (Tg.call 3 26 [v 0, v 1, v 2]) 26 1) <|
  .bind .add (v 22) (v 18) <| .bind .add (v 29) (v 8) <| .bind .sub (v 14) (v 10) <| .bind .mul (v 10) (c 2) <|
  .bind .mul (v 10) (c 3) <| .bind .add (v 33) (v 31) <| .bind .add (v 34) (v 12) <| .bind .add (v 35) (c 1) <|
  .bind .sub (v 26) (v 36) <| .bind .add (v 10) (c 2) <| .bind .mul (v 38) (c 20) <| .bind .add (v 39) (c 2) <|
  .bind .mul (v 10) (c 4) <| .bind .add (v 41) (c 4) <| .bind .mul (v 3) (c 8) <| .bind .add (v 43) (c 6) <|
  .bind .add (v 43) (c 7) <| .bind .add (v 28) (v 36) k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem head_pt (n p i : ℕ) {T₀ Ts Td Tt Tg TL : LProg} {W₀ B₀ Ws Bs Wd Bd Wt Bt Wg Bg WL BL Bv : ℕ}
    {sv dR cPW nLP : ℕ} {out : List ℤ}
    (h0 : IsTwin T₀ 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p) (fun _ => W₀) (fun _ => B₀))
    (hs : IsTwin Ts 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), ((i + 1 : ℕ) : ℤ)]) (fun _ _ => [(sv : ℤ)])
      (fun _ => Ws) (fun _ => Bs))
    (hd : IsTwin Td 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)]) (fun _ _ => [(dR : ℤ)]) (fun _ => Wd)
      (fun _ => Bd))
    (ht : IsTwin Tt 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)]) (fun _ _ => pTgtT n p i) (fun _ => Wt)
      (fun _ => Bt))
    (hg : IsTwin Tg 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)]) (fun _ _ => gNT n p i) (fun _ => Wg)
      (fun _ => Bg))
    (hTL : ∀ aν aF ao : ℕ, PT TL [((Prm.K₁ n p + 2 : ℕ) : ℤ), (Prm.K₁ n p : ℤ), 2, ((20 * (Prm.K₁ n p + 2) + 2 : ℕ) : ℤ),
        ((4 * Prm.K₁ n p + 4 : ℕ) : ℤ), 0, (aν : ℤ), (aF : ℤ), 32, (aF : ℤ), 32, (ao : ℤ), (ao : ℤ)]
      (fun m => HeapAt m aν ((gNT n p i).take (2 * Prm.K₁ n p) ++ (gNT n p i).drop cPW) ∧
        HeapAt m aF (tmplV (Prm.K₁ n p) (dR + sv + Prm.L n p)) ∧ HeapAt m ao (prsV (Prm.K₁ n p))) out WL BL)
    (hBL : BL ≤ Bv) (h32 : 32 ≤ Bv)
    (hV : 32 * (dR + sv + Prm.L n p + Prm.K₁ n p + KE n p + Prm.qQ n p + (gNT n p i).length + i + 2) < 2 ^ Bv)
    (hcPW : cPW + nLP = (gNT n p i).length) (hcPWd : cPW = 3 * Prm.K₁ n p + (KE n p - Prm.K₁ n p) + Prm.qQ n p + 1)
    (h2K : 2 * Prm.K₁ n p ≤ cPW) (hKK : Prm.K₁ n p ≤ KE n p) (hTK : (pTgtT n p i).length = KE n p)
    (hnLP : 0 < nLP) :
    PT (headP T₀ Ts Td Tt Tg (tailP TL)) [(n : ℤ), (p : ℤ), (i : ℤ)] (fun _ => True)
      ([4, ((8 * (i + 1) + 6 : ℕ) : ℤ), (KE n p : ℤ)] ++ pTgtT n p i ++ out ++
        ([4, ((8 * (i + 1) + 7 : ℕ) : ℤ), (KE n p : ℤ)] ++ pTgtT n p i))
      (1 + (W₀ + 7 * (prmV n p).length + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (Ws + 7 * [(sv : ℤ)].length + (2 + (Wd + 7 * [(dR : ℤ)].length + (2 + (Wt + 7 * (pTgtT n p i).length + (Wg + 7 * (gNT n p i).length + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (wTail (Prm.K₁ n p) nLP (pTgtT n p i).length WL))))))))))))))))))) + 10) + 10)) + 10)) + 10))))))))) + 10))
      (max (max B₀ (argsLmax [v 0, v 1])) (max (max Bs (argsLmax [v 0, v 1, v 3])) (max (max Bd (argsLmax [v 0, v 1, v 2])) (max (max Bt (argsLmax [v 0, v 1, v 2])) (max (max Bg (argsLmax [v 0, v 1, v 2])) Bv))))) := by
  have hb : ∀ x, x ≤ 32 * (dR + sv + Prm.L n p + Prm.K₁ n p + KE n p + Prm.qQ n p + (gNT n p i).length + i + 2) → x < 2 ^ Bv :=
    fun x hx => lt_of_le_of_lt hx hV
  unfold headP rdQ
  refine pt_bindN .add (v 2) (c 1) (by wsy) (by wsy) (x := i + 1) (app_add' _ 1) ?_ ?_
  · exact lt_of_lt_of_le (hb _ (by omega)) (Nat.pow_le_pow_right two_pos (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))))
  flat
  refine pt_matK (by rfl) (stH_true) ?_ (fun h1 => ?_)
  · exact pt_callB rfl rfl (allWS_spec (by decide)) rfl (pt_of_twin h0 rfl)
  flat
  refine pt_bindP' .add (v 6) (c ((1 : ℕ) : ℤ)) (by wsy) (by wsy) (x := h1 + 1) (app_add' h1 1)
    (fun m hm => heapAt_lt hm.2 (by rw [length_prmV]; norm_num)) ?_
  flat
  refine pt_hget (v 7) (by wsy) (x := ((Prm.L n p : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((h1 + 1 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, heapAt_read hm.2 (by rw [length_prmV]; norm_num)]; rfl
  · show (((h1 + 1 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact heapAt_lt hm.2 (by rw [length_prmV]; norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((2 : ℕ) : ℤ)) (by wsy) (by wsy) (x := h1 + 2) (app_add' h1 2)
    (fun m hm => heapAt_lt hm.2 (by rw [length_prmV]; norm_num)) ?_
  flat
  refine pt_hget (v 9) (by wsy) (x := ((Prm.K₁ n p : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((h1 + 2 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, heapAt_read hm.2 (by rw [length_prmV]; norm_num)]; rfl
  · show (((h1 + 2 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact heapAt_lt hm.2 (by rw [length_prmV]; norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((4 : ℕ) : ℤ)) (by wsy) (by wsy) (x := h1 + 4) (app_add' h1 4)
    (fun m hm => heapAt_lt hm.2 (by rw [length_prmV]; norm_num)) ?_
  flat
  refine pt_hget (v 11) (by wsy) (x := ((Prm.qQ n p : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((h1 + 4 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, heapAt_read hm.2 (by rw [length_prmV]; norm_num)]; rfl
  · show (((h1 + 4 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact heapAt_lt hm.2 (by rw [length_prmV]; norm_num)
  flat
  refine pt_bindP' .add (v 6) (c ((7 : ℕ) : ℤ)) (by wsy) (by wsy) (x := h1 + 7) (app_add' h1 7)
    (fun m hm => heapAt_lt hm.2 (by rw [length_prmV]; norm_num)) ?_
  flat
  refine pt_hget (v 13) (by wsy) (x := ((KE n p : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((h1 + 7 : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, heapAt_read hm.2 (by rw [length_prmV]; norm_num)]; rfl
  · show (((h1 + 7 : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast]; exact heapAt_lt hm.2 (by rw [length_prmV]; norm_num)
  flat
  refine pt_matK (by rfl) (stH_and stH_true (stH_heapAt _ _)) ?_ (fun h2 => ?_)
  · exact pt_callB rfl rfl (allWS_spec (by decide)) rfl (pt_of_twin hs rfl)
  flat
  refine pt_hget (v 17) (by wsy) (x := ((sv : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD (((h2 : ℕ) : ℤ).toNat) 0 = _
    rw [Int.toNat_natCast]; exact (heapAt_read (j := 0) hm.2 (by simp))
  · show ((h2 : ℕ) : ℤ).toNat < _
    rw [Int.toNat_natCast]; exact (heapAt_lt (j := 0) hm.2 (by simp))
  flat
  refine pt_matK (by rfl) (stH_and (stH_and stH_true (stH_heapAt _ _)) (stH_heapAt _ _)) ?_ (fun h3 => ?_)
  · exact pt_callB rfl rfl (allWS_spec (by decide)) rfl (pt_of_twin hd rfl)
  flat
  refine pt_hget (v 21) (by wsy) (x := ((dR : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD (((h3 : ℕ) : ℤ).toNat) 0 = _
    rw [Int.toNat_natCast]; exact (heapAt_read (j := 0) hm.2 (by simp))
  · show ((h3 : ℕ) : ℤ).toNat < _
    rw [Int.toNat_natCast]; exact (heapAt_lt (j := 0) hm.2 (by simp))
  flat
  refine pt_matK (by rfl) (stH_and (stH_and (stH_and stH_true (stH_heapAt _ _)) (stH_heapAt _ _)) (stH_heapAt _ _)) ?_ (fun ht' => ?_)
  · exact pt_callB rfl rfl (allWS_spec (by decide)) rfl (pt_of_twin ht rfl)
  flat
  refine pt_matK (by rfl) (stH_and (stH_and (stH_and (stH_and stH_true (stH_heapAt _ _)) (stH_heapAt _ _))
      (stH_heapAt _ _)) (stH_heapAt _ _)) ?_ (fun hg => ?_)
  · exact pt_callB rfl rfl (allWS_spec (by decide)) rfl (pt_of_twin hg rfl)
  flat
  refine pt_bindN .add (v 22) (v 18) (by wsy) (by wsy) (x := dR + sv)
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 29) (v 8) (by wsy) (by wsy) (x := dR + sv + Prm.L n p)
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .sub (v 14) (v 10) (by wsy) (by wsy) (x := KE n p - Prm.K₁ n p)
    (app_sub' hKK) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 10) (c 2) (by wsy) (by wsy) (x := 2 * Prm.K₁ n p)
    ((app_mul' _ 2).trans (castEq (Nat.mul_comm _ _))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 10) (c 3) (by wsy) (by wsy) (x := 3 * Prm.K₁ n p)
    ((app_mul' _ 3).trans (castEq (Nat.mul_comm _ _))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 33) (v 31) (by wsy) (by wsy) (x := 3 * Prm.K₁ n p + (KE n p - Prm.K₁ n p))
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 34) (v 12) (by wsy) (by wsy) (x := 3 * Prm.K₁ n p + (KE n p - Prm.K₁ n p) + Prm.qQ n p)
    (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 35) (c 1) (by wsy) (by wsy) (x := cPW)
    ((app_add' _ 1).trans (castEq hcPWd.symm)) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .sub (v 26) (v 36) (by wsy) (by wsy) (x := nLP)
    ((app_sub' (by omega)).trans (castEq (by omega))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 10) (c 2) (by wsy) (by wsy) (x := Prm.K₁ n p + 2)
    (app_add' _ 2) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 38) (c 20) (by wsy) (by wsy) (x := 20 * (Prm.K₁ n p + 2))
    ((app_mul' _ 20).trans (castEq (Nat.mul_comm _ _))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 39) (c 2) (by wsy) (by wsy) (x := 20 * (Prm.K₁ n p + 2) + 2)
    (app_add' _ 2) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 10) (c 4) (by wsy) (by wsy) (x := 4 * Prm.K₁ n p)
    ((app_mul' _ 4).trans (castEq (Nat.mul_comm _ _))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 41) (c 4) (by wsy) (by wsy) (x := 4 * Prm.K₁ n p + 4)
    (app_add' _ 4) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 3) (c 8) (by wsy) (by wsy) (x := 8 * (i + 1))
    ((app_mul' _ 8).trans (castEq (Nat.mul_comm _ _))) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 43) (c 6) (by wsy) (by wsy) (x := 8 * (i + 1) + 6)
    (app_add' _ 6) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 43) (c 7) (by wsy) (by wsy) (x := 8 * (i + 1) + 7)
    (app_add' _ 7) (hb _ (by omega)) ?_
  flat
  refine pt_bindP' .add (v 28) (v 36) (by wsy) (by wsy) (x := hg + cPW)
    (app_add' _ _) (fun m hm => ?_) ?_
  · have := hm.2.1; rw [← hcPW] at this; omega
  flat
  refine pt_eq (o := [4, ((8 * (i + 1) + 6 : ℕ) : ℤ), (KE n p : ℤ)] ++ pTgtT n p i ++ out ++
    ([4, ((8 * (i + 1) + 7 : ℕ) : ℤ), (KE n p : ℤ)] ++ pTgtT n p i)) ?_ (by simp)
  refine pt_mono (tail_pt (TL := TL) (K := Prm.K₁ n p) (KE := KE n p) (D := dR + sv + Prm.L n p) (cPW := cPW)
    (nLP := nLP) (hT := ht') (hG := hg) (i1 := i + 1) (tgt := pTgtT n p i) (gN := gNT n p i) (out := out)
    (WL := WL) (BL := BL) ?_ (stH_and (stH_and (stH_and (stH_and (stH_and stH_true (stH_heapAt _ _))
    (stH_heapAt _ _)) (stH_heapAt _ _)) (stH_heapAt _ _)) (stH_heapAt _ _))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcPW.symm h2K (fun m hm => ⟨hm.1.2, hm.2⟩) hTL)
    le_rfl (max_le hBL h32)
  all_goals rfl

end GenA2

end RS

end Refined

end LinearQuerySynthesis
