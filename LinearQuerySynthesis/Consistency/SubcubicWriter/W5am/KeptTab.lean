import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.TabEnc
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubA
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Out
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Basic

set_option autoImplicit false

/-!
# Table gates, raw output words, and reader pin arrays

* `tabGates_twin`: `WiredProduct.link b1 pins (RecordColumnKept.gatesT Q k d (wa a))` from `pins` on the heap.
* `tabRaw_twin`: all `4 * d + 6` output words `RecordColumnKept.regT Q k d (wa a) j`, concatenated, via `GateTwin.compLetsOut_twin`.
* `tabPinsP_twin`: `Idx.P d a (fun j => WiredScreen.resize ((regT... j).map (port b1 topTab)) (iw a))` from the raw output words.
* `tabPinsJ_twin`: `TermTwin.encWords (d + 1) (fun l => RecordTerminalBatch.flat (wa a) 3 (fun j => (regT... (d + 3 + (3 * l + j))).map (port b1 topTab)))`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin RecordTerminalRead RecordColumnKept WExp

/-! ## Pure facts about `RecordColumnKept.prog` and `regT` -/

theorem prog_ok (Q k d W : ℕ) : LetsOK (RecordColumnKept.prog Q k d W) 3 := by
  refine BlkOK.letsOK fun e he => ?_
  unfold RecordColumnKept.prog at he
  rcases List.mem_append.mp he with h1 | h2
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
    exact (numE_ok (Q := Q) (k := k) (W := W) (a := (Q + k + 1).size) (B := fun _ => 0)
      (fun _ _ => Nat.zero_le _) (le_of_lt (lt_of_le_of_lt (by omega) (Nat.lt_size_self _)))
      (le_of_lt (lt_of_le_of_lt (by omega) (Nat.lt_size_self _))) j).2.2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h2
    exact (fldE_ok (Q := Q) (k := k) (d := d) (W := W) (a := (Q + k + 1).size) (B := fun _ => 0)
      (Nat.zero_le _) (le_of_lt (lt_of_le_of_lt (by omega) (Nat.lt_size_self _)))
      (le_of_lt (lt_of_le_of_lt (by omega) (Nat.lt_size_self _))) u).2.2

theorem prog_length (Q k d W : ℕ) : (RecordColumnKept.prog Q k d W).length = 4 * d + 6 := by
  simp [RecordColumnKept.prog]; omega

theorem regT_len (Q k d W j : ℕ) : (RecordColumnKept.regT Q k d W j).length = W :=
  RowTwin.FRR.wout_length _ _ _ _

theorem iw_le_wa (a : ℕ) : iw a ≤ wa a := by unfold iw wa; omega

theorem resize_tabOut_eq (Q k d a b1 topTab j : ℕ) :
    WiredScreen.resize ((RecordColumnKept.regT Q k d (wa a) j).map (WiredProduct.port b1 topTab)) (iw a) =
      ((RecordColumnKept.regT Q k d (wa a) j).map (WiredProduct.port b1 topTab)).take (iw a) := by
  unfold WiredScreen.resize
  rw [List.length_map, regT_len, ite_eq_left (iw_le_wa a)]

theorem srcTab_id (W : ℕ) :
    GateTwin.srcTab 3 (fun j => (List.range W).map fun t => j * W + t) (3 * W) (3 * W + 1) =
      (List.range (3 * W + 2)).map fun i => 0 + 1 * i := by
  have h3 : (List.range 3).flatMap (fun j => (List.range W).map fun t => j * W + t) =
      (List.range W).map (fun t => t) ++ ((List.range W).map (fun t => W + t) ++
        (List.range W).map (fun t => 2 * W + t)) := by
    simp [List.range_succ]
  have hlen : (List.range (3 * W + 2)).map (fun i => 0 + 1 * i) = List.range (3 * W + 2) := by
    apply List.ext_getElem <;> simp
  rw [GateTwin.srcTab, h3, hlen, List.append_assoc, List.append_assoc]
  apply List.ext_getElem
  · simp; omega
  · intro x h1 h2
    simp only [List.length_range] at h2
    simp only [List.getElem_range]
    by_cases c0 : x < W
    · rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      by_cases c1 : x < 2 * W
      · rw [List.getElem_append_left (by simp; omega)]; simp; omega
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases c2 : x < 3 * W
        · rw [List.getElem_append_left (by simp; omega)]; simp; omega
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range]
          have : x - W - W - W = 0 ∨ x - W - W - W = 1 := by omega
          rcases this with h | h <;> simp [h] <;> omega

theorem relocT_range_id (m x : ℕ) :
    GateTwin.relocT ((List.range m).map fun i => 0 + 1 * i) m x = x := by
  unfold GateTwin.relocT relocS
  simp only [List.length_map, List.length_range]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; exact h)]; simp
  · omega

theorem comp_regT_eq (Q k d W : ℕ) :
    let R0 : ℕ → List ℕ := fun j => (List.range W).map fun t => j * W + t
    let us : List ℕ := (List.range (4 * d + 6)).map fun j => 3 + 1 * j
    us.flatMap (fun u => (SLC.comp W (3 * W) (3 * W + 1) (3 * W + 2) R0 3
        (letsProg 3 (RecordColumnKept.prog Q k d W))).2 (letsReg 3 (RecordColumnKept.prog Q k d W) u)) =
      (List.range (4 * d + 6)).flatMap fun j => RecordColumnKept.regT Q k d W j := by
  intro R0 us
  have hR : ∀ i < 3, (R0 i).length = W := fun i _ => by simp [R0]
  have hwf : WWF 3 (letsProg 3 (RecordColumnKept.prog Q k d W)) := letsProg_wwf (prog_ok Q k d W)
  have hcr := (GateTwin.comp_eq_reloc (k := 3 * W + 2) (z0 := 3 * W) (z1 := 3 * W + 1) hR hwf).2
  dsimp [us]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro j hj
  have hjl : j < 4 * d + 6 := List.mem_range.mp hj
  have hu : 3 + j < 3 + (RecordColumnKept.prog Q k d W).length := by rw [prog_length]; omega
  have hlt : letsReg 3 (RecordColumnKept.prog Q k d W) (3 + j) <
      3 + (letsProg 3 (RecordColumnKept.prog Q k d W)).length :=
    ((letsComp_spec (RecordColumnKept.prog Q k d W) id 3 3 (fun _ => 0) (fun _ => 0) (prog_ok Q k d W)
      (fun u hu => ⟨hu, rfl⟩)).2.2.1 (3 + j) hu).1
  have heq := hcr _ hlt
  simp only [one_mul]
  rw [heq, srcTab_id W]
  have hid : ((wout W 3 (letsProg 3 (RecordColumnKept.prog Q k d W)) (letsReg 3 (RecordColumnKept.prog Q k d W) (3 + j))).map
      (GateTwin.relocT ((List.range (3 * W + 2)).map fun i => 0 + 1 * i) (3 * W + 2))) =
      wout W 3 (letsProg 3 (RecordColumnKept.prog Q k d W)) (letsReg 3 (RecordColumnKept.prog Q k d W) (3 + j)) := by
    rw [List.map_congr_left (fun x _ => relocT_range_id (3 * W + 2) x), List.map_id']
  exact hid

theorem flatMap_split_tab (Q k d W : ℕ) :
    (List.range (4 * d + 6)).flatMap (fun j => RecordColumnKept.regT Q k d W j) =
      (List.range (d + 3)).flatMap (fun j => RecordColumnKept.regT Q k d W j) ++
        (List.range (3 * (d + 1))).flatMap (fun u => RecordColumnKept.regT Q k d W (d + 3 + u)) := by
  rw [show 4 * d + 6 = (d + 3) + 3 * (d + 1) by omega, List.range_add, List.flatMap_append, List.flatMap_map]

theorem flatMap_range_3 {α : Type} (m : ℕ) (f : ℕ → List α) :
    (List.range m).flatMap (fun l => (List.range 3).flatMap fun j => f (3 * l + j)) =
      (List.range (3 * m)).flatMap f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_singleton, ih,
      show 3 * (m + 1) = 3 * m + 3 by omega, List.range_add, List.flatMap_append, List.flatMap_map]

theorem fld_flat_eq (Q k d a b1 topTab : ℕ) :
    (List.range (d + 1)).flatMap (fun l => RecordTerminalBatch.flat (wa a) 3
        (fun j => (RecordColumnKept.regT Q k d (wa a) (d + 3 + (3 * l + j))).map (WiredProduct.port b1 topTab))) =
      ((List.range (3 * (d + 1))).flatMap (fun u => RecordColumnKept.regT Q k d (wa a) (d + 3 + u))).map
        (WiredProduct.port b1 topTab) := by
  rw [List.map_flatMap]
  have h1 : ∀ l ∈ List.range (d + 1),
      RecordTerminalBatch.flat (wa a) 3
        (fun j => (RecordColumnKept.regT Q k d (wa a) (d + 3 + (3 * l + j))).map (WiredProduct.port b1 topTab)) =
      (List.range 3).flatMap (fun j =>
        (RecordColumnKept.regT Q k d (wa a) (d + 3 + (3 * l + j))).map (WiredProduct.port b1 topTab)) := by
    intro l _
    exact flat_of_len (wa a) 3 _ (fun j _ => by rw [List.length_map, regT_len])
  rw [List.flatMap_congr h1]
  exact flatMap_range_3 (d + 1) (fun u => (RecordColumnKept.regT Q k d (wa a) (d + 3 + u)).map (WiredProduct.port b1 topTab))

/-! ## 1. `tabGates_twin` -/

/-- `[Q, k, d, a, b1, aIn]`: the linked table gates. -/
def tabGatesP (TE TW TL : LProg) : LProg :=
  .bind .mul (al 5) (av 3) <| .bind .add (av 6) (al 3) <| .bind .mul (av 7) (al 200) <|
  .bind .add (av 8) (al 4) <| .bind .mul (al 3) (av 9) <|
  matP 11 (shiftP (TE.call 4 11 [av 0, av 1, av 2, av 9]) 11 1) <|
  matP 14 (shiftP (TW.call 4 14 [av 9, al 3, av 13, av 11]) 14 1) <|
  .bind .div (av 14) (al 3) <|
  TL.call 5 18 [av 4, av 5, av 10, av 16, av 17]

theorem tabGates_twin : ∃ (T : LProg) (C : ℕ), ∀ (Q k d a b1 aIn : ℕ) (pins : List ℕ),
    pins.length = 3 * wa a →
    IsTwin T 6 (fun xs m => xs = [(Q : ℤ), (k : ℤ), (d : ℤ), (a : ℤ), (b1 : ℤ), (aIn : ℤ)] ∧
        HeapAt m aIn (encL pins))
      (fun _ _ => encGtL (WiredProduct.link b1 pins (RecordColumnKept.gatesT Q k d (wa a))))
      (fun _ => C * ((d + 1) * (wa a + 1) ^ 2))
      (fun _ => (b1 + Q + k + C * ((d + 1) * (wa a + 1) ^ 2)).size + C) := by
  obtain ⟨TE, CE, hE⟩ := tabEnc_twin
  obtain ⟨TW, CW, hW⟩ := GateTwin.wcircLets_twin
  obtain ⟨TL, CL, hL⟩ := GateTwin.link_twin
  let CC := 20 * (CE + CW * (CE + 5) + CL * (CW * (CE + 5) + 4) + 30)
  refine ⟨tabGatesP TE TW TL, CC, fun Q k d a b1 aIn pins hpins => ?_⟩
  set WL := wa a with hWL
  set X := (d + 1) * (WL + 1) ^ 2 with hX
  set cap := b1 + Q + k + CC * X with hcap
  set fit := cap.size + CC with hfit
  have hWL_parts : 4 ≤ WL ∧ 5 * a ≤ WL ∧ 5 * a + 3 ≤ WL ∧ (5 * a + 3) * 200 ≤ WL := by
    rw [hWL]; unfold wa; omega
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by rw [hX]; positivity)
  have hXd : d + 1 ≤ X := Nat.le_mul_of_pos_right _ (by positivity)
  have hXW : WL + 1 ≤ X := by
    have : WL + 1 ≤ (WL + 1) ^ 2 := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
  set es := RecordColumnKept.prog Q k d WL with hes
  set vE := TwinLX.encLEs (es.map Refined.LX.LE.e) with hvE
  set tab := RecordColumnKept.gatesT Q k d WL with htab
  have hlE : vE.length ≤ CE * (d + 1) :=
    outLen (hE Q k d WL) (xs := [(Q : ℤ), (k : ℤ), (d : ℤ), (WL : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  have hlT : 3 * tab.length ≤ CW * (3 + vE.length + 1) * (WL + 1) ^ 2 := by
    have h := outLen (hW WL 3 es 0) (xs := [(WL : ℤ), (3 : ℤ), (0 : ℤ), (vE.length : ℤ)])
      (m := ⟨[], vE⟩) rfl ⟨by simp [hvE], ⟨by simp [hvE], fun j _ => by simp [hvE]⟩, prog_ok Q k d WL, by omega⟩
    rwa [encGtL_len] at h
  have h3vE : 3 + vE.length + 1 ≤ (CE + 5) * (d + 1) := by nlinarith
  have hCWX : CW * (3 + vE.length + 1) * (WL + 1) ^ 2 ≤ CW * (CE + 5) * X := by
    calc CW * (3 + vE.length + 1) * (WL + 1) ^ 2
        ≤ CW * ((CE + 5) * (d + 1)) * (WL + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left CW h3vE)
      _ = CW * (CE + 5) * X := by rw [hX]; ring
  have htabX : 3 * tab.length ≤ CW * (CE + 5) * X := hlT.trans hCWX
  have hreads : ∀ g ∈ tab, g.Reads (3 * WL + tab.length) :=
    wcirc_reads (W := WL) (n := 3) (by omega) (letsProg_wwf (prog_ok Q k d WL))
  have hCCX : CC * X = 20 * (CE * X + CW * (CE + 5) * X + CL * (CW * (CE + 5) + 4) * X + 30 * X) := by
    dsimp [CC]; ring
  have hCWle : CW ≤ CC := by
    have : CW ≤ CW * (CE + 5) := Nat.le_mul_of_pos_right CW (by omega)
    dsimp [CC]; omega
  have hCLle : CL ≤ CC := by
    have : CL ≤ CL * (CW * (CE + 5) + 4) := Nat.le_mul_of_pos_right CL (by omega)
    dsimp [CC]; omega
  have hCEX : CE * (d + 1) ≤ CE * X := Nat.mul_le_mul_left CE hXd
  have hCLX : CL * (3 * WL + tab.length + 1) ≤ CL * (CW * (CE + 5) + 4) * X := by
    have h1 : 3 * WL + tab.length + 1 ≤ (CW * (CE + 5) + 4) * X := by
      have : (CW * (CE + 5) + 4) * X = CW * (CE + 5) * X + 4 * X := by ring
      omega
    calc CL * (3 * WL + tab.length + 1) ≤ CL * ((CW * (CE + 5) + 4) * X) := Nat.mul_le_mul_left CL h1
      _ = CL * (CW * (CE + 5) + 4) * X := by ring
  let E6 : List ℤ := [(Q : ℤ), (k : ℤ), (d : ℤ), (a : ℤ), (b1 : ℤ), (aIn : ℤ)]
  let E11 : List ℤ := E6 ++ [((5 * a : ℕ) : ℤ), ((5 * a + 3 : ℕ) : ℤ), (((5 * a + 3) * 200 : ℕ) : ℤ),
    (WL : ℤ), ((3 * WL : ℕ) : ℤ)]
  let H0 : Mem → Prop := fun m => HeapAt m aIn (encL pins)
  have hH0 : HM H0 := hm_heapAt _ _
  have hLk : ∀ aE aG : ℕ, IsTwin (TL.call 5 18 [av 4, av 5, av 10, av 16, av 17]) 18
      (Pin (E11 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL tab).length : ℤ), ((aG + (encGtL tab).length : ℕ) : ℤ), (aG : ℤ)] ++ [(tab.length : ℤ)])
        (fun m => (H0 m ∧ HeapAt m aE vE) ∧ HeapAt m aG (encGtL tab)))
      (fun _ _ => encGtL (WiredProduct.link b1 pins tab))
      (fun _ => CL * (3 * WL + tab.length + 1)) (fun _ => fit) := by
    intro aE aG
    refine weakC (callP (pin_of (hL b1 (3 * WL + tab.length) pins tab aIn aG hreads))
      [av 4, av 5, av 10, av 16, av 17] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, E11, E6, hpins], hm.1.1, hm.2⟩))
      (fun _ _ _ hp => hp) rfl (by rw [hpins]) ?_
    have s1 : (b1 + (3 * WL + tab.length)).size ≤ cap.size :=
      Nat.size_le_size (by rw [hcap, hCCX]; omega)
    simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax, max_le_iff]
    rw [hfit]; omega
  have hG : ∀ aE : ℕ, IsTwin (matP 14 (shiftP (TW.call 4 14 [av 9, al 3, av 13, av 11]) 14 1) <|
        .bind .div (av 14) (al 3) <| TL.call 5 18 [av 4, av 5, av 10, av 16, av 17]) 14
      (Pin (E11 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => H0 m ∧ HeapAt m aE vE))
      (fun _ _ => encGtL (WiredProduct.link b1 pins tab))
      (fun _ => CW * (3 + vE.length + 1) * (WL + 1) ^ 2 + 7 * (3 * tab.length) +
        (CL * (3 * WL + tab.length + 1) + 1) + 10) (fun _ => fit) := by
    intro aE
    have hTw : IsTwin (TW.call 4 14 [av 9, al 3, av 13, av 11]) 14
        (Pin (E11 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => H0 m ∧ HeapAt m aE vE))
        (fun _ _ => encGtL tab) (fun _ => CW * (3 + vE.length + 1) * (WL + 1) ^ 2) (fun _ => fit) := by
      refine weakC (callP (pin_of (hW WL 3 es aE)) [av 9, al 3, av 13, av 11] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, E11, E6, hvE], hm.2, prog_ok Q k d WL, by omega⟩))
        (fun _ _ _ hp => hp) rfl le_rfl ?_
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax, max_le_iff]
      rw [hfit]; omega
    have hlet := letP (hH0.and aE vE) hTw (fun aG =>
      bindP (k := 17) .div (av 14) (al 3) (by simp [Atom.WS]) trivial (by simp [E11, E6]) (s := (tab.length : ℤ))
        (by simp [Atom.ev, E11, E6, encGtL_len, Op.app])
        (fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)) (rePin rfl (hLk aE aG)))
    exact weakC hlet (fun _ _ _ hp => hp) rfl (by rw [encGtL_len]) (by simp only [max_le_iff]; rw [hfit]; omega)
  have hTe : IsTwin (TE.call 4 11 [av 0, av 1, av 2, av 9]) 11 (Pin E11 H0) (fun _ _ => vE)
      (fun _ => CE * (d + 1)) (fun _ => fit) := by
    refine weakC (callP (pinEq (H := fun _ => True) (hE Q k d WL)) [av 0, av 1, av 2, av 9] rfl (by simp [Atom.WS])
      (fun _ _ => ⟨by simp [argVals, Atom.ev, E11, E6], trivial⟩))
      (fun _ _ _ hp => hp) rfl le_rfl ?_
    have s1 : (Q + k + WL + 3 * d + 4).size ≤ cap.size := Nat.size_le_size (by rw [hcap, hCCX]; omega)
    simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax, max_le_iff]
    rw [hfit]; dsimp [CC]; omega
  have hM := letP hH0 hTe hG
  apply weakC (pre := Pin E6 H0) (v := encGtL (WiredProduct.link b1 pins tab))
  · unfold tabGatesP
    apply bindP (s := ((5 * a : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · rfl
    · exact op_mul 5 a
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := ((5 * a + 3 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 3
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := (((5 * a + 3) * 200 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_mul _ 200
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := (WL : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 4
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := ((3 * WL : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · rfl
    · exact op_mul 3 WL
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    exact rePin (by simp [E11, E6]) hM
  · exact fun _ _ _ hp => hp
  · rfl
  · rw [hCCX]; omega
  · simp only [max_le_iff]; rw [hfit]; omega

/-! ## 2. `tabRaw_twin` -/

/-- `[Q, k, d, a]`: all `4 * d + 6` output words `regT Q k d (wa a) j`, concatenated. -/
def tabRawP (TE Ta TO : LProg) : LProg :=
  .bind .mul (al 5) (av 3) <| .bind .add (av 4) (al 3) <| .bind .mul (av 5) (al 200) <|
  .bind .add (av 6) (al 4) <| .bind .mul (al 3) (av 7) <| .bind .add (av 8) (al 1) <|
  .bind .add (av 8) (al 2) <| .bind .mul (al 4) (av 2) <| .bind .add (av 11) (al 6) <|
  matP 13 (shiftP (TE.call 4 13 [av 0, av 1, av 2, av 7]) 13 1) <|
  matP 16 (shiftP (Ta.call 3 16 [al 0, al 1, av 10]) 16 1) <|
  matP 19 (shiftP (Ta.call 3 19 [al 3, al 1, av 12]) 19 1) <|
  TO.call 10 22 [av 7, al 3, av 10, av 8, av 9, av 15, av 13, av 18, av 21, av 12]

set_option maxHeartbeats 1500000 in
theorem tabRaw_twin : ∃ (T : LProg) (C : ℕ), ∀ (Q k d a : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(Q : ℤ), (k : ℤ), (d : ℤ), (a : ℤ)])
      (fun _ _ => TermTwin.encWords (4 * d + 6) (fun j => RecordColumnKept.regT Q k d (wa a) j))
      (fun _ => C * ((d + 1) * (wa a + 1) ^ 3))
      (fun _ => (Q + k + C * ((d + 1) * (wa a + 1) ^ 3)).size + C) := by
  obtain ⟨TE, CE, hE⟩ := tabEnc_twin
  obtain ⟨Ta, Ca, ha⟩ := GateTwin.affine_twin
  obtain ⟨TO, CO, hO⟩ := GateTwin.compLetsOut_twin
  let CC := 40 * (CE + Ca + CO * (CE + 12) + 30)
  refine ⟨tabRawP TE Ta TO, CC, fun Q k d a => ?_⟩
  set WL := wa a with hWL
  set X := (d + 1) * (WL + 1) ^ 3 with hX
  set cap := Q + k + CC * X with hcap
  set fit := cap.size + CC with hfit
  have hWL_parts : 4 ≤ WL ∧ 5 * a ≤ WL ∧ 5 * a + 3 ≤ WL ∧ (5 * a + 3) * 200 ≤ WL := by
    rw [hWL]; unfold wa; omega
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by rw [hX]; positivity)
  have hXd : d + 1 ≤ X := Nat.le_mul_of_pos_right _ (by positivity)
  have hXW : WL + 1 ≤ X := by
    have : WL + 1 ≤ (WL + 1) ^ 3 := le_trans (le_rfl) (Nat.le_self_pow (by norm_num) _)
    exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
  set es := RecordColumnKept.prog Q k d WL with hes
  set vE := TwinLX.encLEs (es.map Refined.LX.LE.e) with hvE
  have hlE : vE.length ≤ CE * (d + 1) :=
    outLen (hE Q k d WL) (xs := [(Q : ℤ), (k : ℤ), (d : ℤ), (WL : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  let R0 : ℕ → List ℕ := fun j => (List.range WL).map fun t => j * WL + t
  let vR : List ℕ := (List.range (3 * WL + 2)).map fun i => 0 + 1 * i
  let vU : List ℕ := (List.range (4 * d + 6)).map fun j => 3 + 1 * j
  have hvRl : vR.length = 3 * WL + 2 := by simp [vR]
  have hvUl : vU.length = 4 * d + 6 := by simp [vU]
  have hCO_arg : 3 + vE.length + vU.length + 1 ≤ (CE + 12) * (d + 1) := by rw [hvUl]; nlinarith
  have hCOX : CO * (3 + vE.length + vU.length + 1) * (WL + 1) ^ 3 ≤ CO * (CE + 12) * X := by
    calc CO * (3 + vE.length + vU.length + 1) * (WL + 1) ^ 3
        ≤ CO * ((CE + 12) * (d + 1)) * (WL + 1) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left CO hCO_arg)
      _ = CO * (CE + 12) * X := by rw [hX]; ring
  have hCCX : CC * X = 40 * (CE * X + Ca * X + CO * (CE + 12) * X + 30 * X) := by dsimp [CC]; ring
  have hCOle : CO ≤ CC := by
    have : CO ≤ CO * (CE + 12) := Nat.le_mul_of_pos_right CO (by omega)
    dsimp [CC]; omega
  have hCale : Ca + 3 ≤ CC := by dsimp [CC]; omega
  have hCEX : CE * (d + 1) ≤ CE * X := Nat.mul_le_mul_left CE hXd
  have hCaR : Ca * (3 * WL + 2 + 1) ≤ 4 * (Ca * X) := by
    have : 3 * WL + 2 + 1 ≤ 4 * X := by omega
    calc Ca * (3 * WL + 2 + 1) ≤ Ca * (4 * X) := Nat.mul_le_mul_left Ca this
      _ = 4 * (Ca * X) := by ring
  have hCaU : Ca * (4 * d + 6 + 1) ≤ 8 * (Ca * X) := by
    have : 4 * d + 6 + 1 ≤ 8 * X := by omega
    calc Ca * (4 * d + 6 + 1) ≤ Ca * (8 * X) := Nat.mul_le_mul_left Ca this
      _ = 8 * (Ca * X) := by ring
  let E4 : List ℤ := [(Q : ℤ), (k : ℤ), (d : ℤ), (a : ℤ)]
  let E13 : List ℤ := E4 ++ [((5 * a : ℕ) : ℤ), ((5 * a + 3 : ℕ) : ℤ), (((5 * a + 3) * 200 : ℕ) : ℤ),
    (WL : ℤ), ((3 * WL : ℕ) : ℤ), ((3 * WL + 1 : ℕ) : ℤ), ((3 * WL + 2 : ℕ) : ℤ),
    ((4 * d : ℕ) : ℤ), ((4 * d + 6 : ℕ) : ℤ)]
  let H0 : Mem → Prop := fun _ => True
  have hH0 : HM H0 := hm_true
  have hCall : ∀ aE aR aU : ℕ, IsTwin (TO.call 10 22 [av 7, al 3, av 10, av 8, av 9, av 15, av 13, av 18, av 21, av 12]) 22
      (Pin (E13 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encL vR).length : ℤ), ((aR + (encL vR).length : ℕ) : ℤ), (aR : ℤ)] ++
        [((encL vU).length : ℤ), ((aU + (encL vU).length : ℕ) : ℤ), (aU : ℤ)])
        (fun m => ((H0 m ∧ HeapAt m aE vE) ∧ HeapAt m aR (encL vR)) ∧ HeapAt m aU (encL vU)))
      (fun _ _ => TermTwin.encWords (4 * d + 6) (fun j => RecordColumnKept.regT Q k d WL j))
      (fun _ => CO * (3 + vE.length + vU.length + 1) * (WL + 1) ^ 3) (fun _ => fit) := by
    intro aE aR aU
    have hOinst := hO WL 3 (3 * WL + 2) (3 * WL) (3 * WL + 1) R0 es vU aE aR aU
    refine weakC (callP (pin_of hOinst) [av 7, al 3, av 10, av 8, av 9, av 15, av 13, av 18, av 21, av 12] rfl
      (by simp [Atom.WS]) (fun m hm => ?_)) (fun _ _ _ hp => hp) ?_ le_rfl ?_
    · refine ⟨by simp [argVals, Atom.ev, E13, E4, hvUl, hvE], hm.1.1.2, ?_, hm.2, prog_ok Q k d WL, by omega,
        fun i _ => by simp [R0], ?_⟩
      · rw [srcTab_id WL]; exact hm.1.2
      · intro u hu
        simp only [vU, List.mem_map, List.mem_range] at hu
        obtain ⟨j, hj, rfl⟩ := hu
        rw [prog_length]; omega
    · simp only [TermTwin.encWords]
      congr 1
      exact comp_regT_eq Q k d WL
    · have s1 : (3 * WL + 2 + CO * (3 + vE.length + vU.length + 1) * (WL + 1) ^ 3).size ≤ cap.size :=
        Nat.size_le_size (by rw [hcap, hCCX]; omega)
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax, max_le_iff]
      rw [hfit, ← hvE]; omega
  have hU : ∀ aE aR : ℕ, IsTwin (matP 19 (shiftP (Ta.call 3 19 [al 3, al 1, av 12]) 19 1) <|
        TO.call 10 22 [av 7, al 3, av 10, av 8, av 9, av 15, av 13, av 18, av 21, av 12]) 19
      (Pin (E13 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encL vR).length : ℤ), ((aR + (encL vR).length : ℕ) : ℤ), (aR : ℤ)])
        (fun m => (H0 m ∧ HeapAt m aE vE) ∧ HeapAt m aR (encL vR)))
      (fun _ _ => TermTwin.encWords (4 * d + 6) (fun j => RecordColumnKept.regT Q k d WL j))
      (fun _ => Ca * (4 * d + 6 + 1) + 7 * (4 * d + 6) +
        CO * (3 + vE.length + vU.length + 1) * (WL + 1) ^ 3 + 10) (fun _ => fit) := by
    intro aE aR
    have hTu : IsTwin (Ta.call 3 19 [al 3, al 1, av 12]) 19
        (Pin (E13 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++
          [((encL vR).length : ℤ), ((aR + (encL vR).length : ℕ) : ℤ), (aR : ℤ)])
          (fun m => (H0 m ∧ HeapAt m aE vE) ∧ HeapAt m aR (encL vR)))
        (fun _ _ => encL vU) (fun _ => Ca * (4 * d + 6 + 1)) (fun _ => fit) := by
      refine weakC (callP (pinEq (H := fun _ => True) (ha 3 1 (4 * d + 6))) [al 3, al 1, av 12] rfl (by simp [Atom.WS])
        (fun _ _ => ⟨by simp [argVals, Atom.ev, E13, E4], trivial⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
      have s1 : (3 + 1 * (4 * d + 6)).size ≤ cap.size := Nat.size_le_size (by rw [hcap, hCCX]; omega)
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax, max_le_iff]
      rw [hfit]; omega
    have hlet := letP ((hH0.and aE vE).and aR (encL vR)) hTu (hCall aE aR)
    exact weakC hlet (fun _ _ _ hp => hp) rfl (by simp [encL, hvUl]) (by simp)
  have hR : ∀ aE : ℕ, IsTwin (matP 16 (shiftP (Ta.call 3 16 [al 0, al 1, av 10]) 16 1) <|
        matP 19 (shiftP (Ta.call 3 19 [al 3, al 1, av 12]) 19 1) <|
        TO.call 10 22 [av 7, al 3, av 10, av 8, av 9, av 15, av 13, av 18, av 21, av 12]) 16
      (Pin (E13 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => H0 m ∧ HeapAt m aE vE))
      (fun _ _ => TermTwin.encWords (4 * d + 6) (fun j => RecordColumnKept.regT Q k d WL j))
      (fun _ => Ca * (3 * WL + 2 + 1) + 7 * (3 * WL + 2) +
        (Ca * (4 * d + 6 + 1) + 7 * (4 * d + 6) +
          CO * (3 + vE.length + vU.length + 1) * (WL + 1) ^ 3 + 10) + 10) (fun _ => fit) := by
    intro aE
    have hTr : IsTwin (Ta.call 3 16 [al 0, al 1, av 10]) 16
        (Pin (E13 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => H0 m ∧ HeapAt m aE vE))
        (fun _ _ => encL vR) (fun _ => Ca * (3 * WL + 2 + 1)) (fun _ => fit) := by
      refine weakC (callP (pinEq (H := fun _ => True) (ha 0 1 (3 * WL + 2))) [al 0, al 1, av 10] rfl (by simp [Atom.WS])
        (fun _ _ => ⟨by simp [argVals, Atom.ev, E13, E4], trivial⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
      have s1 : (0 + 1 * (3 * WL + 2)).size ≤ cap.size := Nat.size_le_size (by rw [hcap, hCCX]; omega)
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax, max_le_iff]
      rw [hfit]; omega
    have hlet := letP (hH0.and aE vE) hTr (hU aE)
    exact weakC hlet (fun _ _ _ hp => hp) rfl (by simp [encL, hvRl]) (by simp)
  have hTe : IsTwin (TE.call 4 13 [av 0, av 1, av 2, av 7]) 13 (Pin E13 H0) (fun _ _ => vE)
      (fun _ => CE * (d + 1)) (fun _ => fit) := by
    refine weakC (callP (pinEq (H := fun _ => True) (hE Q k d WL)) [av 0, av 1, av 2, av 7] rfl (by simp [Atom.WS])
      (fun _ _ => ⟨by simp [argVals, Atom.ev, E13, E4], trivial⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
    have s1 : (Q + k + WL + 3 * d + 4).size ≤ cap.size := Nat.size_le_size (by rw [hcap, hCCX]; omega)
    simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax, max_le_iff]
    rw [hfit]; dsimp [CC]; omega
  have hM := letP hH0 hTe hR
  apply weakC (pre := Pin E4 H0) (v := TermTwin.encWords (4 * d + 6) (fun j => RecordColumnKept.regT Q k d WL j))
  · unfold tabRawP
    apply bindP (s := ((5 * a : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · rfl
    · exact op_mul 5 a
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := ((5 * a + 3 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 3
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := (((5 * a + 3) * 200 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_mul _ 200
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := (WL : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 4
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := ((3 * WL : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · rfl
    · exact op_mul 3 WL
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := ((3 * WL + 1 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 1
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := ((3 * WL + 2 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 2
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := ((4 * d : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · rfl
    · exact op_mul 4 d
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    apply bindP (s := ((4 * d + 6 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 6
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap, hCCX]; omega)
    exact rePin (by simp [E13, E4]) hM
  · exact fun _ _ _ hp => ⟨hp, trivial⟩
  · rfl
  · rw [hCCX]; omega
  · simp only [max_le_iff]; rw [hfit]; omega

/-! ## 3. `tabPinsP_twin` and `tabPinsJ_twin` -/

/-- `[d, a, b1, topTab, aRaw]`: flat index pins `Idx.P d a (fun j => resize (tabOut j) (iw a))`. -/
def tabPinsPP (TT : LProg) : LProg :=
  .bind .mul (al 5) (av 1) <| .bind .add (av 5) (al 3) <| .bind .mul (av 6) (al 200) <|
  .bind .add (av 7) (al 4) <| .bind .add (av 1) (al 2) <| .bind .mul (av 9) (al 40) <|
  .bind .add (av 10) (al 2) <| .bind .add (av 0) (al 3) <|
  .loop (av 12) <|
    .bind .mul (av 13) (av 8) <| .bind .add (av 4) (av 14) <|
    TT.call 5 16 [av 2, av 3, av 15, av 8, av 11]

theorem tabPinsP_twin : ∃ (T : LProg) (C : ℕ), ∀ (Q k d a b1 topTab aRaw : ℕ),
    IsTwin T 5 (fun xs m => xs = [(d : ℤ), (a : ℤ), (b1 : ℤ), (topTab : ℤ), (aRaw : ℤ)] ∧
        HeapAt m aRaw (TermTwin.encWords (4 * d + 6) (fun j => RecordColumnKept.regT Q k d (wa a) j)))
      (fun _ _ => encL (Idx.P d a fun j =>
        WiredScreen.resize ((RecordColumnKept.regT Q k d (wa a) j).map (WiredProduct.port b1 topTab)) (iw a)))
      (fun _ => C * ((d + 1) * (wa a + 1)))
      (fun _ => (b1 + topTab + (4 * d + 6) * wa a).size + C) := by
  obtain ⟨TT, CT, hT⟩ := portTake_twin
  let CC := 20 * (CT + 20)
  refine ⟨tabPinsPP TT, CC, fun Q k d a b1 topTab aRaw => ?_⟩
  set WL := wa a with hWL
  set IW := iw a with hIW
  set cap := b1 + topTab + (4 * d + 6) * WL with hcap
  set fit := cap.size + CC with hfit
  have hWL_parts : 4 ≤ WL ∧ 5 * a ≤ WL ∧ 5 * a + 3 ≤ WL ∧ (5 * a + 3) * 200 ≤ WL ∧
      a + 2 ≤ WL ∧ (a + 2) * 40 ≤ WL ∧ IW ≤ WL := by
    rw [hWL, hIW]; unfold wa iw; omega
  have hWLcap : WL ≤ (4 * d + 6) * WL := Nat.le_mul_of_pos_left WL (by omega)
  have hdcap : d + 3 ≤ (4 * d + 6) * WL := by
    have : d + 3 ≤ 4 * d + 6 := by omega
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  let H0 : Mem → Prop := fun m =>
    HeapAt m aRaw (TermTwin.encWords (4 * d + 6) (fun j => RecordColumnKept.regT Q k d WL j))
  have hH0 : HM H0 := hm_heapAt _ _
  have hlenR : ∀ j < 4 * d + 6, (RecordColumnKept.regT Q k d WL j).length = WL :=
    fun j _ => regT_len Q k d WL j
  have hend : ∀ m, H0 m → aRaw + (4 * d + 6) * WL ≤ m.heap.length := fun m hm => heapAt_words_end hm hlenR
  let E5 : List ℤ := [(d : ℤ), (a : ℤ), (b1 : ℤ), (topTab : ℤ), (aRaw : ℤ)]
  let E13 : List ℤ := E5 ++ [((5 * a : ℕ) : ℤ), ((5 * a + 3 : ℕ) : ℤ), (((5 * a + 3) * 200 : ℕ) : ℤ),
    (WL : ℤ), ((a + 2 : ℕ) : ℤ), (((a + 2) * 40 : ℕ) : ℤ), (IW : ℤ), ((d + 3 : ℕ) : ℤ)]
  have hb : ∀ j < d + 3, IsTwin (.bind .mul (av 13) (av 8) <| .bind .add (av 4) (av 14) <|
      TT.call 5 16 [av 2, av 3, av 15, av 8, av 11]) 14 (Pin (E13 ++ [(j : ℤ)]) H0)
      (fun _ _ => encL (WiredScreen.resize
        ((RecordColumnKept.regT Q k d WL j).map (WiredProduct.port b1 topTab)) IW))
      (fun _ => CT * (IW + 1) + 2) (fun _ => fit) := by
    intro j hj
    have hjW : j * WL ≤ (4 * d + 6) * WL := Nat.mul_le_mul_right WL (by omega)
    have hcall : IsTwin (TT.call 5 16 [av 2, av 3, av 15, av 8, av 11]) 16
        (Pin (E13 ++ [(j : ℤ), ((j * WL : ℕ) : ℤ), ((aRaw + j * WL : ℕ) : ℤ)]) H0)
        (fun _ _ => encL (WiredScreen.resize
          ((RecordColumnKept.regT Q k d WL j).map (WiredProduct.port b1 topTab)) IW))
        (fun _ => CT * (IW + 1)) (fun _ => fit) := by
      refine weakC (callP (pin_of (hT b1 topTab IW (aRaw + j * WL) (RecordColumnKept.regT Q k d WL j)))
        [av 2, av 3, av 15, av 8, av 11] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, E13, E5, regT_len], heapAt_word hm hlenR (by omega)⟩))
        (fun _ _ _ hp => hp) (by rw [resize_tabOut_eq]) le_rfl ?_
      have s1 : (b1 + topTab).size ≤ cap.size := Nat.size_le_size (by rw [hcap]; omega)
      have hCTle : CT ≤ CC := by dsimp [CC]; omega
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax, max_le_iff]
      rw [hfit]; omega
    apply weakC (pre := Pin (E13 ++ [(j : ℤ)]) H0) (v := encL (WiredScreen.resize ((RecordColumnKept.regT Q k d WL j).map (WiredProduct.port b1 topTab)) IW))
    · apply bindP (s := ((j * WL : ℕ) : ℤ)) (bV := cap.size)
      · simp [Atom.WS]
      · simp [Atom.WS]
      · simp [E13, E5]
      · exact op_mul j WL
      · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
      apply bindP (s := ((aRaw + j * WL : ℕ) : ℤ)) (bV := 0)
      · simp [Atom.WS]
      · simp [Atom.WS]
      · simp [E13, E5]
      · exact op_add aRaw (j * WL)
      · exact fit_addr' (fun m hm => le_trans (Nat.add_le_add_left hjW aRaw) (hend m hm))
      exact rePin (by simp [E13, E5]) hcall
    · exact fun _ _ _ hp => hp
    · rfl
    · omega
    · simp only [max_le_iff]; rw [hfit]; omega
  have hloop := loopP hH0 (d + 3) (av 12) (by simp [Atom.WS]) rfl (by simp [E13, E5])
    (by simp [Atom.ev, E13, E5]; omega) _ _ _ (hb 0 (by omega)).ws hb
  apply weakC (pre := Pin E5 H0)
  · unfold tabPinsPP
    apply bindP (s := ((5 * a : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · rfl
    · exact op_mul 5 a
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := ((5 * a + 3 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 3
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := (((5 * a + 3) * 200 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_mul _ 200
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := (WL : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 4
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := ((a + 2 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add a 2
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := (((a + 2) * 40 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_mul _ 40
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := (IW : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 2
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := ((d + 3 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add d 3
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    exact rePin (by simp [E13, E5]) hloop
  · exact fun _ _ _ hp => hp
  · unfold Idx.P RecordTerminalIndex.source
    change _ = encL (RecordTerminalBatch.flat IW (d + 3) _)
    rw [flat_of_len IW (d + 3) _ (fun j _ => by rw [WiredScreen.resize_length])]
    simp [encL, List.map_flatMap]
  · have h1 : (d + 3) * (CT * (IW + 1) + 2 + 2) ≤ (3 * (d + 1)) * (CT * (WL + 1) + 4) :=
      Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul_left CT (show IW + 1 ≤ WL + 1 by omega); omega)
    have h2 : (3 * (d + 1)) * (CT * (WL + 1) + 4) = 3 * CT * ((d + 1) * (WL + 1)) + 12 * (d + 1) := by ring
    have h3 : CC * ((d + 1) * (WL + 1)) = 20 * CT * ((d + 1) * (WL + 1)) + 400 * ((d + 1) * (WL + 1)) := by
      dsimp [CC]; ring
    have hct : 3 * CT * ((d + 1) * (WL + 1)) ≤ 20 * CT * ((d + 1) * (WL + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hd1 : d + 1 ≤ (d + 1) * (WL + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h1x : 1 ≤ (d + 1) * (WL + 1) := by nlinarith
    omega
  · simp only [max_le_iff]; rw [hfit]; omega

/-- `[d, a, b1, topTab, aRaw]`: flat payload job words `encWords (d + 1) (fun l => flat (wa a) 3 (fldPins l))`. -/
def tabPinsJP (TT : LProg) : LProg :=
  .bind .mul (al 5) (av 1) <| .bind .add (av 5) (al 3) <| .bind .mul (av 6) (al 200) <|
  .bind .add (av 7) (al 4) <| .bind .add (av 0) (al 3) <| .bind .mul (av 9) (av 8) <|
  .bind .add (av 4) (av 10) <| .bind .add (av 0) (al 1) <| .bind .mul (al 3) (av 12) <|
  .bind .mul (av 13) (av 8) <|
  TT.call 5 15 [av 2, av 3, av 11, av 14, av 14]

theorem tabPinsJ_twin : ∃ (T : LProg) (C : ℕ), ∀ (Q k d a b1 topTab aRaw : ℕ),
    IsTwin T 5 (fun xs m => xs = [(d : ℤ), (a : ℤ), (b1 : ℤ), (topTab : ℤ), (aRaw : ℤ)] ∧
        HeapAt m aRaw (TermTwin.encWords (4 * d + 6) (fun j => RecordColumnKept.regT Q k d (wa a) j)))
      (fun _ _ => TermTwin.encWords (d + 1) (fun l => RecordTerminalBatch.flat (wa a) 3
        (fun j => (RecordColumnKept.regT Q k d (wa a) (d + 3 + (3 * l + j))).map (WiredProduct.port b1 topTab))))
      (fun _ => C * ((d + 1) * (wa a + 1)))
      (fun _ => (b1 + topTab + (4 * d + 6) * wa a).size + C) := by
  obtain ⟨TT, CT, hT⟩ := portTake_twin
  let CC := 20 * (CT + 20)
  refine ⟨tabPinsJP TT, CC, fun Q k d a b1 topTab aRaw => ?_⟩
  set WL := wa a with hWL
  set cap := b1 + topTab + (4 * d + 6) * WL with hcap
  set fit := cap.size + CC with hfit
  have hWL_parts : 4 ≤ WL ∧ 5 * a ≤ WL ∧ 5 * a + 3 ≤ WL ∧ (5 * a + 3) * 200 ≤ WL := by
    rw [hWL]; unfold wa; omega
  have hWLcap : WL ≤ (4 * d + 6) * WL := Nat.le_mul_of_pos_left WL (by omega)
  have hdcap : 3 * (d + 1) ≤ (4 * d + 6) * WL ∧ d + 3 ≤ (4 * d + 6) * WL := by
    have h1 : 3 * (d + 1) ≤ 4 * d + 6 := by omega
    have h2 : d + 3 ≤ 4 * d + 6 := by omega
    exact ⟨h1.trans (Nat.le_mul_of_pos_right _ (by omega)), h2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  let H0 : Mem → Prop := fun m =>
    HeapAt m aRaw (TermTwin.encWords (4 * d + 6) (fun j => RecordColumnKept.regT Q k d WL j))
  have hH0 : HM H0 := hm_heapAt _ _
  have hlenR : ∀ j < 4 * d + 6, (RecordColumnKept.regT Q k d WL j).length = WL :=
    fun j _ => regT_len Q k d WL j
  have hend : ∀ m, H0 m → aRaw + (4 * d + 6) * WL ≤ m.heap.length := fun m hm => heapAt_words_end hm hlenR
  let suf : List ℕ := (List.range (3 * (d + 1))).flatMap fun u => RecordColumnKept.regT Q k d WL (d + 3 + u)
  have hsuf_len : suf.length = 3 * (d + 1) * WL := by
    dsimp [suf]
    exact length_flatMap_range (3 * (d + 1)) (fun u _ => regT_len Q k d WL (d + 3 + u))
  have hsuf_heap : ∀ m, H0 m → HeapAt m (aRaw + (d + 3) * WL) (encL suf) := by
    intro m hm
    unfold H0 TermTwin.encWords at hm
    rw [flatMap_split_tab Q k d WL, encL_append] at hm
    have hd := TW5.heapAt_drop hm
    have hpre : (encL ((List.range (d + 3)).flatMap fun j => RecordColumnKept.regT Q k d WL j)).length = (d + 3) * WL := by
      simp only [encL, List.length_map]
      exact length_flatMap_range (d + 3) (fun j _ => regT_len Q k d WL j)
    rw [hpre] at hd
    exact hd
  let E5 : List ℤ := [(d : ℤ), (a : ℤ), (b1 : ℤ), (topTab : ℤ), (aRaw : ℤ)]
  let E15 : List ℤ := E5 ++ [((5 * a : ℕ) : ℤ), ((5 * a + 3 : ℕ) : ℤ), (((5 * a + 3) * 200 : ℕ) : ℤ),
    (WL : ℤ), ((d + 3 : ℕ) : ℤ), (((d + 3) * WL : ℕ) : ℤ), ((aRaw + (d + 3) * WL : ℕ) : ℤ),
    ((d + 1 : ℕ) : ℤ), ((3 * (d + 1) : ℕ) : ℤ), ((3 * (d + 1) * WL : ℕ) : ℤ)]
  have hcall : IsTwin (TT.call 5 15 [av 2, av 3, av 11, av 14, av 14]) 15 (Pin E15 H0)
      (fun _ _ => TermTwin.encWords (d + 1) (fun l => RecordTerminalBatch.flat WL 3
        (fun j => (RecordColumnKept.regT Q k d WL (d + 3 + (3 * l + j))).map (WiredProduct.port b1 topTab))))
      (fun _ => CT * (3 * (d + 1) * WL + 1)) (fun _ => fit) := by
    refine weakC (callP (pin_of (hT b1 topTab (3 * (d + 1) * WL) (aRaw + (d + 3) * WL) suf))
      [av 2, av 3, av 11, av 14, av 14] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, E15, E5, hsuf_len], hsuf_heap m hm⟩))
      (fun _ _ _ hp => hp) ?_ le_rfl ?_
    · unfold TermTwin.encWords
      rw [fld_flat_eq, List.take_of_length_le (by rw [List.length_map, hsuf_len])]
    · have s1 : (b1 + topTab).size ≤ cap.size := Nat.size_le_size (by rw [hcap]; omega)
      have hCTle : CT ≤ CC := by dsimp [CC]; omega
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax, max_le_iff]
      rw [hfit]; omega
  apply weakC (pre := Pin E5 H0) (v := TermTwin.encWords (d + 1) (fun l => RecordTerminalBatch.flat WL 3
        (fun j => (RecordColumnKept.regT Q k d WL (d + 3 + (3 * l + j))).map (WiredProduct.port b1 topTab))))
  · unfold tabPinsJP
    apply bindP (s := ((5 * a : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · rfl
    · exact op_mul 5 a
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := ((5 * a + 3 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 3
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := (((5 * a + 3) * 200 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_mul _ 200
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := (WL : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add _ 4
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := ((d + 3 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add d 3
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := (((d + 3) * WL : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · rfl
    · exact op_mul (d + 3) WL
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; have := Nat.mul_le_mul_right WL (show d + 3 ≤ 4 * d + 6 by omega); omega)
    apply bindP (s := ((aRaw + (d + 3) * WL : ℕ) : ℤ)) (bV := 0)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · rfl
    · exact op_add aRaw _
    · exact fit_addr' (fun m hm => le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right WL (by omega)) aRaw) (hend m hm))
    apply bindP (s := ((d + 1 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · rfl
    · exact op_add d 1
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := ((3 * (d + 1) : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · rfl
    · exact op_mul 3 (d + 1)
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; omega)
    apply bindP (s := ((3 * (d + 1) * WL : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · rfl
    · exact op_mul (3 * (d + 1)) WL
    · exact fit_sz (y := cap) (c := 0) (by rw [hcap]; have := Nat.mul_le_mul_right WL (show 3 * (d + 1) ≤ 4 * d + 6 by omega); omega)
    exact rePin (by simp [E15, E5]) hcall
  · exact fun _ _ _ hp => hp
  · rfl
  · have h1 : 3 * (d + 1) * WL + 1 ≤ 4 * ((d + 1) * (WL + 1)) := by nlinarith
    have h2 : CT * (3 * (d + 1) * WL + 1) ≤ 4 * CT * ((d + 1) * (WL + 1)) := by
      calc CT * (3 * (d + 1) * WL + 1) ≤ CT * (4 * ((d + 1) * (WL + 1))) := Nat.mul_le_mul_left CT h1
        _ = 4 * CT * ((d + 1) * (WL + 1)) := by ring
    have h3 : CC * ((d + 1) * (WL + 1)) = 20 * CT * ((d + 1) * (WL + 1)) + 400 * ((d + 1) * (WL + 1)) := by
      dsimp [CC]; ring
    have hct : 4 * CT * ((d + 1) * (WL + 1)) ≤ 20 * CT * ((d + 1) * (WL + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : 1 ≤ (d + 1) * (WL + 1) := by nlinarith
    omega
  · simp only [max_le_iff]; rw [hfit]; omega


end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis
