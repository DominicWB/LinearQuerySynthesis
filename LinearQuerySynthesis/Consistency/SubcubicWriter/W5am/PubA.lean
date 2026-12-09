import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptValues
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Lets
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Reloc
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubVal
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.Lib
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5s.Enc2

set_option autoImplicit false

/-!
# Twins of the index part of the published reader

* `gIdx_twin`: the index block `RecordTerminalRead.Idx.G d a Q base w` from the flat index pins on the
 heap (`encIdx_twin`, `wcircLets_twin` and `link_twin`).
* `idw_twin`: the first `h` ports of the index circuit's output word `j` (`(Idx.refs d a Q base j).take h`;
 `idword` at `h = Idx.h d`, the enable wire at `h = 1`), by `word_twin` and `portTake_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin RecordTerminalRead WExp

/--  A twin's output is no longer than its work (as `Kit.outLen`). -/
theorem outLen {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {v : List ℤ} {W : ℕ}
    {B : List ℤ → ℕ} (h : IsTwin T k pre (fun _ _ => v) (fun _ => W) B) {xs : List ℤ} {m : Mem}
    (hl : xs.length = k) (hp : pre xs m) : v.length ≤ W := by
  have e := h.run xs m hl hp
  have w := h.work xs m hl hp
  have l1 := run_len_work T xs m
  rw [e, List.length_append] at l1
  omega

theorem encGtL_len (gs : List Gt) : (encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have : (encGt g).length = 3 := by cases g <;> rfl
    simp only [encGtL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, this]; ring

/-! ## The two let-programs are well formed -/

theorem preCount_vars (W d : ℕ) : ∀ k ≤ d, (RecordTerminalIndex.preCount W k).VarsLt (d + 3)
  | 0, _ => trivial
  | k + 1, hk => ⟨preCount_vars W d k (by omega), varsLt_geZ ⟨show 0 < d + 3 by omega, show 2 + (k + 1) < d + 3 by omega⟩⟩

theorem idx_ok (W d Q : ℕ) : LetsOK (RecordTerminalIndex.es W d Q) (d + 3) := by
  refine BlkOK.letsOK fun e he => ?_
  simp only [RecordTerminalIndex.es, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact preCount_vars W d d le_rfl
  · exact varsLt_geZ ⟨trivial, show 2 + d < d + 3 by omega⟩
  · simp [RecordTerminalIndex.secondIndex, RecordTerminalIndex.evenFlag, RecordTerminalIndex.small,
      RecordTerminalIndex.half, geZ, WExp.VarsLt]

theorem pay_ok (W a Q B : ℕ) : LetsOK [RecordTerminalPayload.payload W a Q B] 3 := by
  have vs (u : WExp) (h : u.VarsLt 3) (m : ℕ) : (RecordTerminalPayload.remE a m u).VarsLt 3 :=
    ⟨h, trivial, varsLt_divE h ..⟩
  have vD : (WExp.sub (.var 1) (.var 0)).VarsLt 3 := ⟨show 1 < 3 by decide, show 0 < 3 by decide⟩
  have vN : (RecordTerminalPayload.sat W (.sub (.var 1) (.var 0))).VarsLt 3 := ⟨varsLt_geZ vD, vD⟩
  have vp : (RecordTerminalPayload.payload W a Q B).VarsLt 3 :=
    ⟨vs (.var 2) (show 2 < 3 by decide) _, trivial, vs _ vN _, trivial, vs (.var 0) (show 0 < 3 by decide) _⟩
  exact BlkOK.letsOK (fun e h => List.mem_singleton.mp h ▸ vp)

/-! ## Sizes of the index part -/

/-- Length of the encoded index program. -/
def lE (d a Q : ℕ) : ℕ := (TwinLX.encLEs ((RecordTerminalIndex.es (iw a) d Q).map Refined.LX.LE.e)).length

theorem gates_eq (d a Q : ℕ) : RecordTerminalIndex.gates d a Q =
    wcirc (iw a) (d + 3) (letsProg (d + 3) (RecordTerminalIndex.es (iw a) d Q)) := rfl

/-! ## The index block -/

/-- `[d, a, Q, base, aP]`: the index block. -/
def gIdxP (TE TW TL : LProg) : LProg :=
  .bind .add (av 1) (al 2) <| .bind .mul (av 5) (al 40) <| .bind .add (av 6) (al 2) <|
  .bind .add (av 0) (al 3) <| .bind .mul (av 8) (av 7) <|
  matP 10 (shiftP (TE.call 3 10 [av 7, av 0, av 2]) 10 1) <|
  matP 13 (shiftP (TW.call 4 13 [av 7, av 8, av 12, av 10]) 13 1) <|
  .bind .div (av 13) (al 3) <|
  TL.call 5 17 [av 3, av 4, av 9, av 15, av 16]

/-- The constants of the three component twins used by the index part. -/
structure IdxK where
  TE : LProg
  CE : ℕ
  hE : ∀ (W d Q : ℕ), IsTwin TE 3 (fun xs _ => xs = [(W : ℤ), (d : ℤ), (Q : ℤ)])
      (fun _ _ => TwinLX.encLEs ((RecordTerminalIndex.es W d Q).map Refined.LX.LE.e))
      (fun _ => CE * (d + 1)) (fun _ => (2 * d + 3).size + CE)
  TW : LProg
  CW : ℕ
  hW : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
    IsTwin TW 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
      (fun _ _ => encGtL (wcirc W n (letsProg n es)))
      (fun _ => CW * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
      (fun _ => CW)

theorem idxK : Nonempty IdxK := by
  obtain ⟨TE, CE, hE⟩ := encIdx_twin
  obtain ⟨TW, CW, hW⟩ := GateTwin.wcircLets_twin
  exact ⟨⟨TE, CE, hE, TW, CW, hW⟩⟩

/-- The encoded index program is at most its work. -/
theorem lE_le (K : IdxK) (d a Q : ℕ) : lE d a Q ≤ K.CE * (d + 1) :=
  outLen (K.hE (iw a) d Q) (xs := [((iw a : ℕ) : ℤ), (d : ℤ), (Q : ℤ)]) (m := ⟨[], []⟩) rfl rfl

theorem lG_le (K : IdxK) (d a Q : ℕ) : 3 * lG d a Q ≤ K.CW * (d + 3 + lE d a Q + 1) * (iw a + 1) ^ 2 := by
  have h := outLen (K.hW (iw a) (d + 3) (RecordTerminalIndex.es (iw a) d Q) 0)
    (xs := [((iw a : ℕ) : ℤ), ((d + 3 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((lE d a Q : ℕ) : ℤ)])
    (m := ⟨[], TwinLX.encLEs ((RecordTerminalIndex.es (iw a) d Q).map Refined.LX.LE.e)⟩) rfl
    ⟨rfl, ⟨by simp, fun j hj => by simp⟩, idx_ok _ _ _, by show 1 ≤ (a + 2) * 40 + 2; omega⟩
  rw [encGtL_len] at h
  exact h



/-- The work of the index block (pure arithmetic). -/
theorem work_gIdx (CE CW CL d IW lE lG : ℕ) (hlE : lE ≤ CE * (d + 1))
    (hlG : 3 * lG ≤ CW * (d + 3 + lE + 1) * (IW + 1) ^ 2) :
    CE * (d + 1) + 7 * lE + (CW * (d + 3 + lE + 1) * (IW + 1) ^ 2 + 7 * (3 * lG) +
      (CL * ((d + 3) * IW + lG + 1) + 1) + 10) + 10 + 1 + 1 + 1 + 1 + 1 ≤
      (8 * CE + 8 * CW * (4 + CE) + CL * (4 + CW * (4 + CE)) + CE + CW + 40) * (d + 1) * (IW + 1) ^ 2 := by
  set X := (d + 1) * (IW + 1) ^ 2 with hX
  have hX1 : d + 1 ≤ X := Nat.le_mul_of_pos_right _ (by positivity)
  have hX0 : 1 ≤ X := le_trans (by omega) hX1
  have hX2 : (d + 3) * IW ≤ 3 * X := by rw [hX]; nlinarith
  have hA : d + 3 + lE + 1 ≤ (4 + CE) * (d + 1) := by nlinarith
  have hB : CW * (d + 3 + lE + 1) * (IW + 1) ^ 2 ≤ CW * (4 + CE) * X := by
    have h := Nat.mul_le_mul_right ((IW + 1) ^ 2) (Nat.mul_le_mul_left CW hA)
    calc _ ≤ _ := h
      _ = CW * (4 + CE) * X := by rw [hX]; ring
  have hE : CE * (d + 1) ≤ CE * X := Nat.mul_le_mul_left _ hX1
  have hG : 3 * lG ≤ CW * (4 + CE) * X := le_trans hlG hB
  have hL1 : (d + 3) * IW + lG + 1 ≤ (4 + CW * (4 + CE)) * X := by nlinarith
  have hL : CL * ((d + 3) * IW + lG + 1) ≤ CL * (4 + CW * (4 + CE)) * X := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hL1
  have e : (8 * CE + 8 * CW * (4 + CE) + CL * (4 + CW * (4 + CE)) + CE + CW + 40) * (d + 1) * (IW + 1) ^ 2 =
      (8 * CE + 8 * CW * (4 + CE) + CL * (4 + CW * (4 + CE)) + CE + CW + 40) * X := by rw [hX]; ring
  rw [e]
  nlinarith

theorem gIdx_twin (K : IdxK) : ∃ (T : LProg) (C : ℕ), ∀ (d a Q base aP : ℕ) (w : ℕ → List ℕ),
    IsTwin T 5 (fun xs m => xs = [(d : ℤ), (a : ℤ), (Q : ℤ), (base : ℤ), (aP : ℤ)] ∧
        HeapAt m aP (encL (Idx.P d a w)))
      (fun _ _ => encGtL (Idx.G d a Q base w))
      (fun _ => C * (d + 1) * (iw a + 1) ^ 2)
      (fun _ => (base + (d + 3) * iw a + lG d a Q).size + C) := by
  obtain ⟨TL, CL, hL⟩ := GateTwin.link_twin
  refine ⟨gIdxP K.TE K.TW TL, 8 * K.CE + 8 * K.CW * (4 + K.CE) + CL * (4 + K.CW * (4 + K.CE)) + K.CE + K.CW + 40,
    fun d a Q base aP w => ?_⟩
  set IW := iw a with hIW
  set es := RecordTerminalIndex.es IW d Q with hes
  set vE := TwinLX.encLEs (es.map Refined.LX.LE.e) with hvE
  set gI := RecordTerminalIndex.gates d a Q with hgI
  set Pf := Idx.P d a w with hPf
  set cap := base + (d + 3) * IW + gI.length with hcap
  have hIW2 : 2 ≤ IW := by simp only [hIW, iw]; omega
  have hd3 : d + 3 ≤ (d + 3) * IW := Nat.le_mul_of_pos_right _ (by omega)
  have hIWc : IW ≤ (d + 3) * IW := Nat.le_mul_of_pos_left _ (by omega)
  have hPl : Pf.length = (d + 3) * IW := P_len d a w
  have hlE : vE.length ≤ K.CE * (d + 1) := lE_le K d a Q
  have hlG : 3 * gI.length ≤ K.CW * (d + 3 + vE.length + 1) * (IW + 1) ^ 2 := lG_le K d a Q
  let H0 : Mem → Prop := fun m => HeapAt m aP (encL Pf)
  have hH0 : HM H0 := hm_heapAt _ _
  let E10 : List ℤ := [(d : ℤ), (a : ℤ), (Q : ℤ), (base : ℤ), (aP : ℤ), ((a + 2 : ℕ) : ℤ), (((a + 2) * 40 : ℕ) : ℤ),
    ((IW : ℕ) : ℤ), ((d + 3 : ℕ) : ℤ), (((d + 3) * IW : ℕ) : ℤ)]
  -- the link
  have hLk : ∀ aE aG : ℕ, IsTwin (TL.call 5 17 [av 3, av 4, av 9, av 15, av 16]) 17
      (Pin (E10 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL gI).length : ℤ), ((aG + (encGtL gI).length : ℕ) : ℤ), (aG : ℤ)] ++ [((gI.length : ℕ) : ℤ)])
        (fun m => (H0 m ∧ HeapAt m aE vE) ∧ HeapAt m aG (encGtL gI)))
      (fun _ _ => encGtL (WiredProduct.link base Pf gI)) (fun _ => CL * (Pf.length + gI.length + 1))
      (fun _ => (cap).size + CL) := by
    intro aE aG
    have hr : ∀ g ∈ gI, g.Reads ((d + 3) * IW + gI.length) := by
      have := wcirc_reads (W := IW) (n := d + 3) (by omega) (letsProg_wwf (idx_ok IW d Q))
      intro g hg; exact this g hg
    refine weakC (callP (pin_of (hL base ((d + 3) * IW + gI.length) Pf gI aP aG hr))
      [av 3, av 4, av 9, av 15, av 16] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, E10, hPl], hm.1.1, hm.2⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
    have h0 : TW5.argsLmax [av 3, av 4, av 9, av 15, av 16] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    rw [h0, hcap, ← Nat.add_assoc]; simp
  have hD : ∀ aE aG : ℕ, IsTwin (.bind .div (av 13) (al 3) <| TL.call 5 17 [av 3, av 4, av 9, av 15, av 16]) 16
      (Pin (E10 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL gI).length : ℤ), ((aG + (encGtL gI).length : ℕ) : ℤ), (aG : ℤ)])
        (fun m => (H0 m ∧ HeapAt m aE vE) ∧ HeapAt m aG (encGtL gI)))
      (fun _ _ => encGtL (WiredProduct.link base Pf gI)) (fun _ => CL * (Pf.length + gI.length + 1) + 1)
      (fun _ => cap.size + CL) := fun aE aG =>
    weakC (bindP .div (av 13) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((gI.length : ℕ) : ℤ))
      (by show Op.app .div (((encGtL gI).length : ℕ) : ℤ) ((3 : ℕ) : ℤ) = _
          rw [op_div, encGtL_len, Nat.mul_div_cancel_left _ (by norm_num)])
      (fit_sz (y := cap) (c := 0) (by omega)) (hLk aE aG)) (fun _ _ _ hp => hp) rfl le_rfl
      (by simp only [max_le_iff]; omega)
  have hWl : ∀ aE : ℕ, IsTwin (matP 13 (shiftP (K.TW.call 4 13 [av 7, av 8, av 12, av 10]) 13 1) <|
        .bind .div (av 13) (al 3) <| TL.call 5 17 [av 3, av 4, av 9, av 15, av 16]) 13
      (Pin (E10 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => H0 m ∧ HeapAt m aE vE))
      (fun _ _ => encGtL (WiredProduct.link base Pf gI))
      (fun _ => K.CW * (d + 3 + vE.length + 1) * (IW + 1) ^ 2 + 7 * (encGtL gI).length +
        (CL * (Pf.length + gI.length + 1) + 1) + 10)
      (fun _ => max (max K.CW (TW5.argsLmax [av 7, av 8, av 12, av 10])) (cap.size + CL)) := fun aE =>
    letP (hH0.and aE vE)
      (callP (K.hW IW (d + 3) es aE) [av 7, av 8, av 12, av 10] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, E10, hvE, hes], hm.2, idx_ok _ _ _, by omega⟩))
      (fun aG => hD aE aG)
  have hEl := letP hH0 (E := E10)
    (callP (pinEq (H := fun _ => True) (K.hE IW d Q)) [av 7, av 0, av 2] rfl (by simp [Atom.WS])
      (fun m _ => ⟨by simp [argVals, Atom.ev, E10], trivial⟩)) hWl
  have hcap1 : (2 * d + 3).size ≤ cap.size := size_mono (by nlinarith)
  have hcap2 : IW ≤ cap := by nlinarith
  have hIWe : IW = (a + 2) * 40 + 2 := by simp only [hIW, iw]
  refine weakC (bindP (E := [(d : ℤ), (a : ℤ), (Q : ℤ), (base : ℤ), (aP : ℤ)]) (H := H0) .add (av 1) (al 2)
    (by simp [Atom.WS]) trivial (by rfl) (s := ((a + 2 : ℕ) : ℤ)) (by exact op_add a 2)
    (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .mul (av 5) (al 40) (by simp [Atom.WS]) trivial (by rfl) (s := (((a + 2) * 40 : ℕ) : ℤ))
      (by exact op_mul _ 40) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 6) (al 2) (by simp [Atom.WS]) trivial (by rfl) (s := ((IW : ℕ) : ℤ))
      (by exact op_add _ 2) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 0) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 3 : ℕ) : ℤ))
      (by exact op_add d 3) (fit_sz (y := cap) (c := 0) (by nlinarith))
    (bindP .mul (av 8) (av 7) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := (((d + 3) * IW : ℕ) : ℤ))
      (by exact op_mul _ _) (fit_sz (y := cap) (c := 0) (by omega)) (rePin rfl hEl))))))
    (fun _ _ _ hp => hp) (congrArg encGtL rfl) ?_ ?_
  · -- work
    rw [encGtL_len, hPl, ← hes, ← hvE]
    clear_value gI vE Pf es cap IW
    exact work_gIdx _ _ _ _ _ _ _ hlE hlG
  · -- width
    have h1 : TW5.argsLmax [av 7, av 0, av 2] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    have h2 : TW5.argsLmax [av 7, av 8, av 12, av 10] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    have h3 : base + (d + 3) * IW + lG d a Q = cap := by rw [hcap]; rfl
    rw [h3]
    simp only [max_le_iff, h1, h2]
    clear_value gI vE Pf es cap IW
    have hCL : CL ≤ CL * (4 + K.CW * (4 + K.CE)) := Nat.le_mul_of_pos_right _ (by omega)
    omega

end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis

