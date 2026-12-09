import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top2
set_option autoImplicit false

/-! Supporting definitions and lemmas (`preCount_vars`, `es_ok`, `pay_ok`, `length_encGtL'`, `rPre`, `hPre`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

theorem preCount_vars (W d : ℕ) : ∀ k ≤ d, (RecordTerminalIndex.preCount W k).VarsLt (d + 3)
  | 0, _ => trivial
  | k + 1, h => ⟨preCount_vars W d k (by omega), WExp.varsLt_geZ ⟨by show 0 < d + 3; omega,
      by show 2 + (k + 1) < d + 3; omega⟩⟩

theorem es_ok (W d Q : ℕ) : LetsOK (RecordTerminalIndex.es W d Q) (d + 3) := by
  apply BlkOK.letsOK
  intro e he
  simp only [RecordTerminalIndex.es, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact preCount_vars W d d le_rfl
  · exact WExp.varsLt_geZ ⟨trivial, by show 2 + d < d + 3; omega⟩
  · simp [RecordTerminalIndex.secondIndex, RecordTerminalIndex.evenFlag, RecordTerminalIndex.small,
      RecordTerminalIndex.half, WExp.geZ, WExp.VarsLt]

theorem pay_ok (W a Q B : ℕ) : LetsOK [RecordTerminalPayload.payload W a Q B] 3 := by
  apply BlkOK.letsOK
  intro e he
  rw [List.mem_singleton] at he
  subst he
  simp [RecordTerminalPayload.payload, RecordTerminalPayload.remE, RecordTerminalPayload.sat, WExp.divE,
    WExp.geZ, WExp.VarsLt]

theorem length_encGtL' : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encGtL :=
  @_root_.LinearQuerySynthesis.TwinRC.length_encGtL

/-- The parameters after the shared prefix, newest first. -/
def rPre (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG : ℕ) : List ℤ :=
  let W := RecordTerminalPayload.width a
  let Wp := Idx.W d a
  let LG := (RecordTerminalIndex.gates d a Q).length
  let Ex := TwinLX.encLEs ((RecordTerminalIndex.es Wp d Q).map Refined.LX.LE.e)
  let L := (d + 3) * Wp + LG
  [((base + W + L + 1 : ℕ) : ℤ), ((base + W + L : ℕ) : ℤ), ((L : ℕ) : ℤ), (((d + 3) * Wp : ℕ) : ℤ), ((LG : ℕ) : ℤ),
    (aG : ℤ), ((aG + (encGtL (RecordTerminalIndex.gates d a Q)).length : ℕ) : ℤ),
    ((encGtL (RecordTerminalIndex.gates d a Q)).length : ℤ), (aE : ℤ), ((aE + Ex.length : ℕ) : ℤ), (Ex.length : ℤ),
    ((base + W : ℕ) : ℤ), ((W : ℕ) : ℤ), (((5 * a + 3) * 200 : ℕ) : ℤ), ((5 * a + 3 : ℕ) : ℤ), ((5 * a : ℕ) : ℤ),
    ((d + 3 : ℕ) : ℤ), ((Wp : ℕ) : ℤ), (((a + 2) * 40 : ℕ) : ℤ), ((a + 2 : ℕ) : ℤ)] ++
    cRev d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA

/-- The heap after the prefix. -/
def hPre (d a Q : ℕ) (Hc : Mem → Prop) (aE aG : ℕ) : Mem → Prop := fun m =>
  (Hc m ∧ HeapAt m aE (TwinLX.encLEs ((RecordTerminalIndex.es (Idx.W d a) d Q).map Refined.LX.LE.e))) ∧
    HeapAt m aG (encGtL (RecordTerminalIndex.gates d a Q))

def prefP (TE TW body : LProg) : LProg :=
  .bind .add (av 1) (al 2) <| .bind .mul (av 19) (al 40) <| .bind .add (av 20) (al 2) <|
  .bind .add (av 0) (al 3) <|
  .bind .mul (al 5) (av 1) <| .bind .add (av 23) (al 3) <| .bind .mul (av 24) (al 200) <| .bind .add (av 25) (al 4) <|
  .bind .add (av 6) (av 26) <|
  matP 28 (shiftP (TE.call 3 28 [av 21, av 0, av 2]) 28 1) <|
  matP 31 (shiftP (TW.call 4 31 [av 21, av 22, av 30, av 28]) 31 1) <|
  .bind .div (av 31) (al 3) <| .bind .mul (av 22) (av 21) <| .bind .add (av 35) (av 34) <|
  .bind .add (av 27) (av 36) <| .bind .add (av 37) (al 1) body

/-- The number the prefix's binds stay below: the enable wire `n`. -/
def nPre (d a Q base : ℕ) : ℕ :=
  base + RecordTerminalPayload.width a + ((d + 3) * Idx.W d a + (RecordTerminalIndex.gates d a Q).length) + 1

theorem Wp_le (d a : ℕ) : Idx.W d a ≤ RecordTerminalPayload.width a := by
  simp [Idx.W, RecordTerminalIndex.width, RecordTerminalPayload.width]; omega

theorem prefix_twin : ∃ (TE TW : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA : ℕ)
    (Hc : Mem → Prop), HM Hc → ∀ (body : LProg) (out : List ℤ) (wB bB : ℕ),
    (∀ aE aG : ℕ, IsTwin body 39 (Pin (rPre d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG).reverse
      (hPre d a Q Hc aE aG)) (fun _ _ => out) (fun _ => wB) (fun _ => bB)) →
    IsTwin (prefP TE TW body) 19 (Pin (cArgs d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA) Hc)
      (fun _ _ => out) (fun _ => wB + C * ((d + 1) * (Idx.W d a + 1) ^ 2 + (RecordTerminalIndex.gates d a Q).length))
      (fun _ => max bB ((nPre d a Q base).size + (2 * d + 3).size + C)) := by
  obtain ⟨TE, CE, hE⟩ := encIdx_twin
  obtain ⟨TW, CW, hW⟩ := GateTwin.wcircLets_twin
  refine ⟨TE, TW, 1024 * (CE + CW + 64), fun d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA Hc hH body out wB bB hb => ?_⟩
  set W := RecordTerminalPayload.width a with hWd
  set Wp := Idx.W d a with hWp
  set gates := RecordTerminalIndex.gates d a Q with hgates
  set LG := gates.length with hLG
  set Ex := TwinLX.encLEs ((RecordTerminalIndex.es Wp d Q).map Refined.LX.LE.e) with hEx
  set nP := nPre d a Q base with hnP
  have hWpW : Wp ≤ W := Wp_le d a
  have hWp1 : 1 ≤ Wp := by simp [hWp, Idx.W, RecordTerminalIndex.width]
  have hExl : Ex.length = 4 + d * 20 + 180 := by
    rw [hEx, encIdx_eq]; simp [blkV, idxTailT_len]; ring
  have hnPe : nP = base + W + ((d + 3) * Wp + LG) + 1 := rfl
  have hWa : W = (5 * a + 3) * 200 + 4 := rfl
  have hnW : W + (d + 3) * Wp + LG + 1 ≤ nP := by omega
  have hd3 : d + 3 ≤ (d + 3) * Wp := Nat.le_mul_of_pos_right _ hWp1
  let R0 := cRev d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA
  let R9 : List ℤ := ((base + W : ℕ) : ℤ) :: ((W : ℕ) : ℤ) :: (((5 * a + 3) * 200 : ℕ) : ℤ) ::
    ((5 * a + 3 : ℕ) : ℤ) :: ((5 * a : ℕ) : ℤ) :: ((d + 3 : ℕ) : ℤ) :: ((Wp : ℕ) : ℤ) :: (((a + 2) * 40 : ℕ) : ℤ) ::
    ((a + 2 : ℕ) : ℤ) :: R0
  -- the index program and its gates
  have hTE : IsTwin (TE.call 3 28 [av 21, av 0, av 2]) 28 (Pin R9.reverse Hc) (fun _ _ => Ex)
      (fun _ => CE * (d + 1)) (fun _ => max ((2 * d + 3).size + CE) (TW5.argsLmax [av 21, av 0, av 2])) :=
    callP (pinEq (H := fun _ => True) (hE Wp d Q)) [av 21, av 0, av 2] rfl (by simp [Atom.WS])
      (fun _ _ => ⟨by simp [argVals, Atom.ev, R9, R0, cRev], trivial⟩)
  have hTW : ∀ aE : ℕ, IsTwin (TW.call 4 31 [av 21, av 22, av 30, av 28]) 31
      (Pin ((aE : ℤ) :: ((aE + Ex.length : ℕ) : ℤ) :: (Ex.length : ℤ) :: R9).reverse
        (fun m => Hc m ∧ HeapAt m aE Ex)) (fun _ _ => encGtL gates)
      (fun _ => CW * (d + 3 + Ex.length + 1) * (Wp + 1) ^ 2) (fun _ => max CW (TW5.argsLmax [av 21, av 22, av 30, av 28])) :=
    fun aE => callP (pin_of (hW Wp (d + 3) (RecordTerminalIndex.es Wp d Q) aE)) [av 21, av 22, av 30, av 28] rfl
      (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, R9, R0, cRev, hEx], hm.2, es_ok Wp d Q, hWp1⟩)
  -- the tail binds, for every pair of addresses
  have hT : ∀ aE aG : ℕ, IsTwin (.bind .div (av 31) (al 3) <| .bind .mul (av 22) (av 21) <|
      .bind .add (av 35) (av 34) <| .bind .add (av 27) (av 36) <| .bind .add (av 37) (al 1) body) 34
      (Pin ((aG : ℤ) :: ((aG + (encGtL gates).length : ℕ) : ℤ) :: ((encGtL gates).length : ℤ) ::
        (aE : ℤ) :: ((aE + Ex.length : ℕ) : ℤ) :: (Ex.length : ℤ) :: R9).reverse
        (fun m => (Hc m ∧ HeapAt m aE Ex) ∧ HeapAt m aG (encGtL gates)))
      (fun _ _ => out) (fun _ => wB + 5) (fun _ => max bB nP.size) := by
    intro aE aG
    refine weakC (bindR .div (av 31) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((LG : ℕ) : ℤ))
      (by rw [length_encGtL']; exact (op_div (3 * LG) 3).trans (by rw [Nat.mul_div_cancel_left _ (by norm_num)]))
      (fit_sz (y := nP) (c := 0) (by omega))
      (bindR .mul (av 22) (av 21) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := (((d + 3) * Wp : ℕ) : ℤ))
        (by exact op_mul _ _) (fit_sz (y := nP) (c := 0) (by omega))
      (bindR .add (av 35) (av 34) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := (((d + 3) * Wp + LG : ℕ) : ℤ)) (by exact op_add _ _) (fit_sz (y := nP) (c := 0) (by omega))
      (bindR .add (av 27) (av 36) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((base + W + ((d + 3) * Wp + LG) : ℕ) : ℤ)) (by exact op_add _ _) (fit_sz (y := nP) (c := 0) (by omega))
      (bindR .add (av 37) (al 1) (by simp [Atom.WS]) trivial (by rfl)
        (s := ((base + W + ((d + 3) * Wp + LG) + 1 : ℕ) : ℤ)) (by exact op_add _ 1)
        (fit_sz (y := nP) (c := 0) (by omega))
        (rePin (by rfl) (hb aE aG)))))))
      (fun _ _ _ hp => hp) rfl (by omega) (by simp only [max_le_iff]; omega)
  have hL2 := fun aE : ℕ => letR (R := ((aE : ℤ) :: ((aE + Ex.length : ℕ) : ℤ) :: (Ex.length : ℤ) :: R9))
    (hH := hH.and aE Ex) (hTW aE) (hT aE)
  have hL1 := letR (R := R9) (hH := hH) hTE hL2
  refine weakC (rePin (E' := R0.reverse) (by rfl) <| bindR (R := R0) (H := Hc) .add (av 1) (al 2)
    (by simp [Atom.WS]) trivial (by rfl) (s := ((a + 2 : ℕ) : ℤ)) (by exact op_add a 2)
    (fit_sz (y := nP) (c := 0) (by omega))
    (bindR .mul (av 19) (al 40) (by simp [Atom.WS]) trivial (by rfl) (s := (((a + 2) * 40 : ℕ) : ℤ))
      (by exact op_mul _ 40) (fit_sz (y := nP) (c := 0) (by omega))
    (bindR .add (av 20) (al 2) (by simp [Atom.WS]) trivial (by rfl) (s := ((Wp : ℕ) : ℤ))
      (by exact op_add _ 2) (fit_sz (y := nP) (c := 0) (by omega))
    (bindR .add (av 0) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 3 : ℕ) : ℤ))
      (by exact op_add d 3) (fit_sz (y := nP) (c := 0) (by omega))
    (bindR .mul (al 5) (av 1) trivial (by simp [Atom.WS]) (by rfl) (s := ((5 * a : ℕ) : ℤ))
      (by exact op_mul 5 a) (fit_sz (y := nP) (c := 0) (by omega))
    (bindR .add (av 23) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((5 * a + 3 : ℕ) : ℤ))
      (by exact op_add _ 3) (fit_sz (y := nP) (c := 0) (by omega))
    (bindR .mul (av 24) (al 200) (by simp [Atom.WS]) trivial (by rfl) (s := (((5 * a + 3) * 200 : ℕ) : ℤ))
      (by exact op_mul _ 200) (fit_sz (y := nP) (c := 0) (by omega))
    (bindR .add (av 25) (al 4) (by simp [Atom.WS]) trivial (by rfl) (s := ((W : ℕ) : ℤ))
      (by exact op_add _ 4) (fit_sz (y := nP) (c := 0) (by omega))
    (bindR .add (av 6) (av 26) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((base + W : ℕ) : ℤ))
      (by exact op_add base W) (fit_sz (y := nP) (c := 0) (by omega)) hL1)))))))))
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · rw [length_encGtL', hExl]
    have h1 : CE * (d + 1) ≤ CE * ((d + 1) * (Wp + 1) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : CW * (d + 3 + (4 + d * 20 + 180) + 1) * (Wp + 1) ^ 2 ≤ CW * 188 * ((d + 1) * (Wp + 1) ^ 2) := by
      have : d + 3 + (4 + d * 20 + 180) + 1 ≤ 188 * (d + 1) := by omega
      calc CW * (d + 3 + (4 + d * 20 + 180) + 1) * (Wp + 1) ^ 2 ≤ CW * (188 * (d + 1)) * (Wp + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
        _ = CW * 188 * ((d + 1) * (Wp + 1) ^ 2) := by ring
    have h3 : 7 * (4 + d * 20 + 180) ≤ 1400 * ((d + 1) * (Wp + 1) ^ 2) := by nlinarith
    nlinarith
  · simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

