import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Kit
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Facts

set_option autoImplicit false

/-! # The clamp of the column part -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5akC

open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnSelect W5akF

/-! ## Section definitions (`WcT`, `LkT`, `CoT`, `AfT`, `wcT_ex`, ...) -/

/-- The body of `GateTwin.wcircLets_twin`. -/
def WcT (T : LProg) (C : ℕ) : Prop := ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
    IsTwin T 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
      (fun _ _ => encGtL (wcirc W n (letsProg n es)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
      (fun _ => C)

/-- The body of `GateTwin.link_twin`. -/
def LkT (T : LProg) (C : ℕ) : Prop := ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ),
    (∀ g ∈ gs, g.Reads top) →
    IsTwin T 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
      (fun _ _ => encGtL (WiredProduct.link b pins gs))
      (fun _ => C * (pins.length + gs.length + 1)) (fun _ => (b + top).size + C)

/-- The body of `GateTwin.compLetsOut_twin`. -/
def CoT (T : LProg) (C : ℕ) : Prop := ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ)
    (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
    IsTwin T 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (srcTab n R z0 z1)) ∧
        HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
        ∀ u ∈ us, u < n + es.length)
      (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
      (fun _ => (k + C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
        (W + 1) ^ 3).size + C)

/-- The body of `GateTwin.affine_twin`. -/
def AfT (T : LProg) (C : ℕ) : Prop := ∀ (a s m : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => C * (m + 1)) (fun _ => (a + s * m).size + C)

theorem wcT_ex : ∃ T C, WcT T C := wcircLets_twin
theorem lkT_ex : ∃ T C, LkT T C := link_twin
theorem coT_ex : ∃ T C, CoT T C := compLetsOut_twin
theorem afT_ex : ∃ T C, AfT T C := affine_twin

/-! ## The encoded clamp program -/

/-- The TwinLX encoding of the clamp program, as atoms over `k = v1`, `s = v2`, `M = v3`. -/
def encAt : List Atom :=
  [al 1, al 1, al 0, al 0, al 1, av 1, al 0, al 0, al 3, al 0, al (-1), al 0, al 5, al (-1), av 3, al 0,
    al 2, al (-4), al (-1), al 0, al 1, al 0, al 0, al 0, al 1, av 1, al 0, al 0, al 3, al 0, al (-1), al 0,
    al 1, av 2, al 0, al 0, al 3, al (-2), al (-1), al 0, al 5, al (-1), av 3, al 0, al 3, al (-6), al (-1), al 0,
    al 4, al (-8), al (-1), al 0, al 6, al (-1), al 0, al 0, al 1, av 1, al 0, al 0, al 3, al 0, al (-1), al 0,
    al 1, al 1, al 0, al 0, al 1, av 1, al 0, al 0, al 3, al 0, al (-1), al 0, al 5, al (-1), av 3, al 0,
    al 2, al (-4), al (-1), al 0, al 1, al 0, al 0, al 0, al 1, av 1, al 0, al 0, al 3, al 0, al (-1), al 0,
    al 1, av 2, al 0, al 0, al 3, al (-2), al (-1), al 0, al 5, al (-1), av 3, al 0, al 3, al (-6), al (-1), al 0,
    al 4, al (-8), al (-1), al 0, al 4, al (-14), al (-1), al 0, al 6, al (-1), al 0, al 0]

/-- The encoded clamp program (`ColumnSelect.prog k s M`). -/
def encCl (k s M : ℕ) : List ℤ := TwinLX.encLEs ((ColumnSelect.prog k s M).map Refined.LX.LE.e)

theorem encAt_ev (L : List ℤ) (k s M : ℕ) (h1 : L.getD 1 0 = k) (h2 : L.getD 2 0 = s) (h3 : L.getD 3 0 = M) :
    encAt.map (Atom.ev L) = encCl k s M := by
  rw [List.getD_eq_getElem?_getD] at h1 h2 h3
  simp [encAt, encCl, Atom.ev, h1, h2, h3, TwinLX.encLEs, TwinLX.encLE, TwinLX.encWE, TwinLX.opd,
    ColumnSelect.prog, ColumnSelect.fE, ColumnSelect.rE, ColumnSelect.aE, WExp.size]

theorem encCl_length (k s M : ℕ) : (encCl k s M).length = 124 := by
  unfold encCl; rfl

theorem encAt_ws (d : ℕ) (hd : 4 ≤ d) : ∀ a ∈ encAt, a.WS d := by
  simp [encAt, Atom.WS]; omega

theorem encAt_lmax : argsLmax encAt = 14 := by
  simp [encAt, argsLmax, Atom.lmax]

theorem encAt_length : encAt.length = 124 := rfl

theorem argsLmax_le {n : ℕ} : ∀ {args : List Atom}, (∀ a ∈ args, a.lmax ≤ n) → argsLmax args ≤ n
  | [], _ => Nat.zero_le _
  | a :: as, h => by
    have h1 := h a (List.mem_cons_self ..)
    have h2 := argsLmax_le (args := as) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    show max a.lmax (argsLmax as) ≤ n
    exact max_le h1 h2

/-- One variable, well scoped below the length of an argument list. -/
theorem ws_av {L : List ℤ} {n j : ℕ} (h : L.length = n) (hj : j < n) : (av j).WS L.length := h ▸ hj

/-- Argument lists: well scoped below their length. -/
theorem ws_of_len {L : List ℤ} {n : ℕ} (h : L.length = n) {args : List Atom} (ha : ∀ a ∈ args, a.WS n) :
    ∀ a ∈ args, a.WS L.length := h ▸ ha

/-! ## The clamp's gates -/

/-- **The clamp's gates** (5 parameters `pos, k, s, M, aT`). -/
def clP (Tw Tl : LProg) : LProg :=
  .bind .add (av 3) (al 2)
  (matP 6 (shiftP (outs encAt) 6 1)
  (matP 9 (shiftP (Tw.call 4 9 [av 5, al 1, av 8, av 6]) 9 1)
  (.bind .div (av 9) (al 3)
  (Tl.call 5 13 [av 0, av 4, av 5, av 11, av 12]))))

/-- The constant of the clamp twins. -/
def KC (Cw Cl : ℕ) : ℕ := 126 * Cw + 177 * Cl + 5000

/-- The canonical clamp circuit. -/
abbrev wcC (k s M : ℕ) : List Gt := wcirc (M + 2) 1 (letsProg 1 (ColumnSelect.prog k s M))

theorem wcC_le (k s M : ℕ) (hks : k + s ≤ 2 ^ M) : (wcC k s M).length ≤ 176 * (M + 3) ^ 2 := by
  have h := (clamp_wf k s M hks).2
  have : (M + 2) ^ 2 ≤ (M + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : 1 ≤ (M + 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold wcC; omega

theorem sq_ge (M : ℕ) : M + 3 ≤ (M + 3) ^ 2 := by
  calc M + 3 = (M + 3) ^ 1 := (pow_one _).symm
    _ ≤ (M + 3) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)

/-- **The clamp's gates**, at an argument list. -/
theorem cl_pt {Tw Tl : LProg} {Cw Cl : ℕ} (hw : WcT Tw Cw) (hl : LkT Tl Cl)
    (pos k s M aT : ℕ) (pins : List ℕ) (hp : pins.length = M + 2) (hks : k + s ≤ 2 ^ M) :
    PT (clP Tw Tl) [(pos : ℤ), (k : ℤ), (s : ℤ), (M : ℤ), (aT : ℤ)] (fun m => HeapAt m aT (encL pins))
      (encGtL (WiredProduct.link pos pins (wcC k s M))) (KC Cw Cl * (M + 3) ^ 2)
      ((pos + KC Cw Cl * (M + 3) ^ 2).size + KC Cw Cl) := by
  set L0 : List ℤ := [(pos : ℤ), (k : ℤ), (s : ℤ), (M : ℤ), (aT : ℤ)] with hL0
  set Q : Mem → Prop := fun m => HeapAt m aT (encL pins) with hQdef
  have hQ : W5ak.HMono Q := W5ak.hmono_heapAt _ _
  set B := (pos + KC Cw Cl * (M + 3) ^ 2).size + KC Cw Cl with hB
  set wc := wcC k s M with hwc
  set enc := encCl k s M with henc
  have hel : enc.length = 124 := encCl_length k s M
  have hwcl : wc.length ≤ 176 * (M + 3) ^ 2 := wcC_le k s M hks
  have hsq := sq_ge M
  have hK : KC Cw Cl * (M + 3) ^ 2 = 126 * (Cw * (M + 3) ^ 2) + 177 * (Cl * (M + 3) ^ 2) + 5000 * (M + 3) ^ 2 := by
    unfold KC; ring
  have hBlt : ∀ Z x, B ≤ Z → x ≤ pos + KC Cw Cl * (M + 3) ^ 2 → (x : ℤ).natAbs < 2 ^ Z := by
    intro Z x hZ hx
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt hx (W5ak.lt_pow_of_size_le (by rw [hB] at hZ; omega))
  set L1 := L0 ++ [((M + 2 : ℕ) : ℤ)] with hL1
  -- the reads of the canonical circuit
  have hreads : ∀ g ∈ wc, g.Reads (1 * (M + 2) + wc.length) := reads_of_wf (clamp_wf k s M hks).1
  -- the link, after the copies of the program and of the circuit
  have linkPT : ∀ aE aG : ℕ, PT (Tl.call 5 13 [av 0, av 4, av 5, av 11, av 12])
      (L1 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL wc).length : ℤ), ((aG + (encGtL wc).length : ℕ) : ℤ), (aG : ℤ)] ++ [(wc.length : ℤ)])
      (fun m => (Q m ∧ HeapAt m aE enc) ∧ HeapAt m aG (encGtL wc))
      (encGtL (WiredProduct.link pos pins wc)) (Cl * (M + 2 + wc.length + 1)) B := by
    intro aE aG
    have hv : argVals (L1 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL wc).length : ℤ), ((aG + (encGtL wc).length : ℕ) : ℤ), (aG : ℤ)] ++ [(wc.length : ℤ)])
        [av 0, av 4, av 5, av 11, av 12] = [(pos : ℤ), (aT : ℤ), (pins.length : ℤ), (aG : ℤ), (wc.length : ℤ)] := by
      rw [hp]; rfl
    have h := W5ak.pt_call (Q := fun m => (Q m ∧ HeapAt m aE enc) ∧ HeapAt m aG (encGtL wc))
      (hl pos (1 * (M + 2) + wc.length) pins wc aT aG hreads) [av 0, av 4, av 5, av 11, av 12] rfl
      (ws_of_len (n := 13) rfl (by simp [Atom.WS]))
      (fun m hm => ⟨hv, hm.1.1, hm.2⟩) (fun _ _ => rfl)
    refine pt_mono h (by rw [hp]) (max_le ?_ (by simp [argsLmax, Atom.lmax]))
    have e1 := W5ak.size_mono (show pos + (1 * (M + 2) + wc.length) ≤ pos + KC Cw Cl * (M + 3) ^ 2 by rw [hK]; omega)
    have e2 : Cl ≤ KC Cw Cl := by unfold KC; omega
    rw [hB]; omega
  -- the division of the counted circuit length
  have divPT : ∀ aE aG : ℕ, PT (.bind .div (av 9) (al 3) (Tl.call 5 13 [av 0, av 4, av 5, av 11, av 12]))
      (L1 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL wc).length : ℤ), ((aG + (encGtL wc).length : ℕ) : ℤ), (aG : ℤ)])
      (fun m => (Q m ∧ HeapAt m aE enc) ∧ HeapAt m aG (encGtL wc))
      (encGtL (WiredProduct.link pos pins wc)) (1 + Cl * (M + 2 + wc.length + 1)) B := by
    intro aE aG
    refine pt_bind .div (av 9) (al 3) (ws_av (n := 12) rfl (by norm_num)) trivial (x := (wc.length : ℤ)) ?_
      (linkPT aE aG) (fun Z m hZ _ _ _ _ => hBlt Z _ hZ (by rw [hK]; omega))
    show ((encGtL wc).length : ℤ) / 3 = _
    rw [W5ak.encGtL_length]; exact W5ak.div3 _
  -- the canonical circuit, from the copied program
  have wcPT : ∀ aE : ℕ, PT (Tw.call 4 9 [av 5, al 1, av 8, av 6])
      (L1 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => Q m ∧ HeapAt m aE enc)
      (encGtL wc) (Cw * 126 * (M + 3) ^ 2) B := by
    intro aE
    have hv : argVals (L1 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)]) [av 5, al 1, av 8, av 6] =
        [((M + 2 : ℕ) : ℤ), ((1 : ℕ) : ℤ), (aE : ℤ), (enc.length : ℤ)] := rfl
    have h := W5ak.pt_call (Q := fun m => Q m ∧ HeapAt m aE enc) (hw (M + 2) 1 (ColumnSelect.prog k s M) aE)
      [av 5, al 1, av 8, av 6] rfl (ws_of_len (n := 9) rfl (by simp [Atom.WS]))
      (fun m hm => ⟨hv, hm.2, prog_ok k s M, by omega⟩) (fun _ _ => rfl)
    have hCw : Cw ≤ B := le_trans (show Cw ≤ KC Cw Cl by unfold KC; omega) (by rw [hB]; omega)
    have h1B : 1 ≤ B := by rw [hB]; unfold KC; omega
    refine pt_mono h (le_of_eq ?_) (max_le hCw (le_trans (by simp [argsLmax, Atom.lmax]) h1B))
    show Cw * (1 + enc.length + 1) * (M + 2 + 1) ^ 2 = _
    rw [hel]
  have hlw : (encGtL wc).length ≤ 3 * (176 * (M + 3) ^ 2) := by rw [W5ak.encGtL_length]; omega
  have matW : ∀ aE : ℕ, PT (matP 9 (shiftP (Tw.call 4 9 [av 5, al 1, av 8, av 6]) 9 1)
      (.bind .div (av 9) (al 3) (Tl.call 5 13 [av 0, av 4, av 5, av 11, av 12])))
      (L1 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => Q m ∧ HeapAt m aE enc)
      (encGtL (WiredProduct.link pos pins wc))
      (Cw * 126 * (M + 3) ^ 2 + 7 * (encGtL wc).length + (1 + Cl * (M + 2 + wc.length + 1)) + 10) (max B B) :=
    fun aE => W5ak.pt_mat (W5ak.hmono_and hQ (W5ak.hmono_heapAt _ _)) (wcPT aE) (divPT aE)
  have outsPT : PT (outs encAt) L1 Q enc (2 * 124) 14 := by
    have h := pt_outs (L := L1) (Q := Q) encAt (encAt_ws _ (by simp [hL1, hL0]))
    rw [encAt_length, encAt_lmax] at h
    exact pt_eq h (encAt_ev L1 k s M rfl rfl rfl)
  have matE := W5ak.pt_mat (L := L1) hQ outsPT matW
  have b0 := pt_bind (L := L0) (Q := Q) .add (av 3) (al 2) (ws_av (n := 5) rfl (by norm_num)) trivial
    (x := ((M + 2 : ℕ) : ℤ)) (by show (M : ℤ) + 2 = _; push_cast; rfl) matE
    (fun Z m hZ _ _ _ _ => hBlt Z _ (le_trans (le_trans (le_max_left B B) (le_max_right 14 (max B B))) hZ)
      (by rw [hK]; omega))
  refine pt_mono b0 ?_ ?_
  · have h1 : Cl * (M + 2 + wc.length + 1) ≤ 177 * (Cl * (M + 3) ^ 2) := by
      calc Cl * (M + 2 + wc.length + 1) ≤ Cl * (177 * (M + 3) ^ 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 177 * (Cl * (M + 3) ^ 2) := by ring
    have h2 : Cw * 126 * (M + 3) ^ 2 = 126 * (Cw * (M + 3) ^ 2) := by ring
    rw [hK, h2]; omega
  · have : 14 ≤ B := by rw [hB]; unfold KC; omega
    simp only [max_le_iff, le_refl, and_true, this]

/-! ## The clamp's output words -/

theorem wout_eq (W : ℕ) (pr : List WIns) (m : ℕ) :
    wout W 1 pr m = (SLC.comp W W (W + 1) (W + 2) (inWords W) 1 pr).2 m := by
  simp [wout]

theorem srcTab_eq (W : ℕ) : srcTab 1 (inWords W) W (W + 1) = List.range (W + 2) := by
  rw [show W + 2 = W + 1 + 1 by omega, List.range_succ, List.range_succ]
  simp [srcTab, inWords, List.range_eq_range']

/-- **An output word of the clamp, through `port pos N`** (5 parameters `pos, k, s, M, u`; the atom `c`
gives the number of entries written). -/
def coP (Tw Tc Ta : LProg) (c : Atom) : LProg :=
  .bind .add (av 3) (al 2)
  (.bind .add (av 5) (al 1)
  (.bind .add (av 5) (al 2)
  (matP 8 (shiftP (outs encAt) 8 1)
  (matP 11 (shiftP (Ta.call 3 11 [al 0, al 1, av 7]) 11 1)
  (matP 14 (shiftP (outs [av 4]) 14 1)
  (.count (shiftP (Tw.call 4 17 [av 5, al 1, av 10, av 8]) 17 1)
  (.bind .div (av 17) (al 3)
  (.bind .add (av 5) (av 18)
  (matP 20 (shiftP (Tc.call 10 20 [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14]) 20 1)
  (W5ak.portP.call 4 23 [av 22, c, av 0, av 19]))))))))))

/-- The constant of the output twins. -/
def KO (Cw Cc Ca : ℕ) : ℕ := 2600 * Cc + 126 * Cw + 5 * Ca + 5000

/-- The canonical output word of variable `u` of the clamp program. -/
abbrev woC (k s M u : ℕ) : List ℕ :=
  wout (M + 2) 1 (letsProg 1 (ColumnSelect.prog k s M)) (letsReg 1 (ColumnSelect.prog k s M) u)

/-- The canonical output words of the clamp program have `M + 2` wires. -/
theorem woC_length (k s M u : ℕ) (hu : u < 3) (hks : k + s ≤ 2 ^ M) : (woC k s M u).length = M + 2 := by
  have hW : (2:ℤ) ^ (M + 2 - 1) = 2 * 2 ^ M := by rw [show M + 2 - 1 = M + 1 by omega, pow_succ]; ring
  have hP : (0:ℤ) < 2 ^ M := by positivity
  obtain ⟨_, hh, _⟩ := letCirc_spec (W := M + 2) (by omega) (prog_ok k s M) (fun _ => ((0 : ℕ) : ℤ))
    (fun j _ => by unfold InRange; rw [hW]; constructor <;> push_cast <;> linarith)
    (prog_in k s M 0 (by positivity) hks)
  exact (hh u (by simp [ColumnSelect.prog]; omega)).1

/-- **An output word of the clamp** (its first `r` entries), at an argument list. -/
theorem co_pt {Tw Tc Ta : LProg} {Cw Cc Ca : ℕ} (hw : WcT Tw Cw) (hc : CoT Tc Cc) (ha : AfT Ta Ca)
    (pos k s M u r : ℕ) (hu : u < 3) (hks : k + s ≤ 2 ^ M) (c : Atom) (hcl : c.lmax ≤ 1) (hcw : c.WS 23)
    (hcr : ∀ L : List ℤ, L.length = 23 → L.getD 20 0 = ((woC k s M u).length : ℤ) →
      c.ev L = (((woC k s M u).take r).length : ℤ)) :
    PT (coP Tw Tc Ta c) [(pos : ℤ), (k : ℤ), (s : ℤ), (M : ℤ), (u : ℤ)] (fun _ => True)
      (encL (((woC k s M u).take r).map fun j => pos + min j (M + 2 + (wcC k s M).length)))
      (KO Cw Cc Ca * (M + 3) ^ 3) ((pos + KO Cw Cc Ca * (M + 3) ^ 3).size + KO Cw Cc Ca) := by
  set L0 : List ℤ := [(pos : ℤ), (k : ℤ), (s : ℤ), (M : ℤ), (u : ℤ)] with hL0
  set B := (pos + KO Cw Cc Ca * (M + 3) ^ 3).size + KO Cw Cc Ca with hB
  set wc := wcC k s M with hwc
  set enc := encCl k s M with henc
  set l := woC k s M u with hl
  set N := M + 2 + wc.length with hN
  set sr := List.range (M + 2 + 2) with hsr
  have hel : enc.length = 124 := encCl_length k s M
  have hll : l.length = M + 2 := woC_length k s M u hu hks
  have hwcl : wc.length ≤ 176 * (M + 3) ^ 2 := wcC_le k s M hks
  have hsq := sq_ge M
  have hcube : (M + 3) ^ 2 ≤ (M + 3) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hK : KO Cw Cc Ca * (M + 3) ^ 3 =
      2600 * (Cc * (M + 3) ^ 3) + 126 * (Cw * (M + 3) ^ 3) + 5 * (Ca * (M + 3) ^ 3) + 5000 * (M + 3) ^ 3 := by
    unfold KO; ring
  have hBlt : ∀ Z x, B ≤ Z → x ≤ pos + KO Cw Cc Ca * (M + 3) ^ 3 → (x : ℤ).natAbs < 2 ^ Z := by
    intro Z x hZ hx
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt hx (W5ak.lt_pow_of_size_le (by rw [hB] at hZ; omega))
  have hKB : KO Cw Cc Ca ≤ B := by rw [hB]; omega
  have h5000 : 5000 ≤ KO Cw Cc Ca := by unfold KO; omega
  have hsizeB : ∀ x C', x ≤ pos + KO Cw Cc Ca * (M + 3) ^ 3 → C' ≤ KO Cw Cc Ca → x.size + C' ≤ B := by
    intro x C' hx hC
    have := W5ak.size_mono hx
    rw [hB]; omega
  have hWX : Cw * (M + 3) ^ 2 ≤ Cw * (M + 3) ^ 3 := Nat.mul_le_mul_left _ hcube
  have hNle' : N ≤ KO Cw Cc Ca * (M + 3) ^ 3 := by rw [hK, hN]; omega
  have hNle : N ≤ pos + KO Cw Cc Ca * (M + 3) ^ 3 := le_trans hNle' (Nat.le_add_left _ _)
  set L5 := L0 ++ [((M + 2 : ℕ) : ℤ)] with hL5
  set L6 := L5 ++ [((M + 2 + 1 : ℕ) : ℤ)] with hL6
  set L7 := L6 ++ [((M + 2 + 2 : ℕ) : ℤ)] with hL7
  -- `Q` after the three copies
  let QR : ℕ → ℕ → Mem → Prop := fun aE aR m => (True ∧ HeapAt m aE enc) ∧ HeapAt m aR (encL sr)
  let QU : ℕ → ℕ → ℕ → Mem → Prop := fun aE aR aU m => QR aE aR m ∧ HeapAt m aU (encL [u])
  have hQU : ∀ aE aR aU, W5ak.HMono (QU aE aR aU) := fun aE aR aU =>
    W5ak.hmono_and (W5ak.hmono_and (W5ak.hmono_and W5ak.hmono_true (W5ak.hmono_heapAt _ _)) (W5ak.hmono_heapAt _ _)) (W5ak.hmono_heapAt _ _)
  let LR : ℕ → ℕ → List ℤ := fun aE aR =>
    L7 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)] ++
      [((encL sr).length : ℤ), ((aR + (encL sr).length : ℕ) : ℤ), (aR : ℤ)]
  let LU : ℕ → ℕ → ℕ → List ℤ := fun aE aR aU =>
    LR aE aR ++ [((encL [u]).length : ℤ), ((aU + (encL [u]).length : ℕ) : ℤ), (aU : ℤ)]
  let LN : ℕ → ℕ → ℕ → List ℤ := fun aE aR aU =>
    LU aE aR aU ++ [((encGtL wc).length : ℤ)] ++ [(wc.length : ℤ)] ++ [((N : ℕ) : ℤ)]
  -- the entries of the output word through `port`
  have portPT : ∀ aE aR aU aO : ℕ, PT (W5ak.portP.call 4 23 [av 22, c, av 0, av 19])
      (LN aE aR aU ++ [((encL l).length : ℤ), ((aO + (encL l).length : ℕ) : ℤ), (aO : ℤ)])
      (fun m => QU aE aR aU m ∧ HeapAt m aO (encL l))
      (encL ((l.take r).map fun j => pos + min j N)) (2 + 12 * (l.take r).length) B := by
    intro aE aR aU aO
    set LO := LN aE aR aU ++ [((encL l).length : ℤ), ((aO + (encL l).length : ℕ) : ℤ), (aO : ℤ)] with hLO
    have hlO : LO.length = 23 := rfl
    have hv : argVals LO [av 22, c, av 0, av 19] = [(aO : ℤ), ((l.take r).length : ℤ), (pos : ℤ), (N : ℤ)] := by
      have e1 : LO.getD 20 0 = ((woC k s M u).length : ℤ) :=
        (show LO.getD 20 0 = ((encL l).length : ℤ) from rfl).trans (by rw [hl]; simp [encL])
      show [LO.getD 22 0, c.ev LO, LO.getD 0 0, LO.getD 19 0] = _
      rw [hcr LO hlO e1]; rfl
    have h := W5ak.pt_call (L := LO) (Q := fun m => QU aE aR aU m ∧ HeapAt m aO (encL l))
      (W5ak.portP_pt aO pos N (l.take r)) [av 22, c, av 0, av 19] rfl
      (by
        rw [hlO]
        intro a ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · show 22 < 23; omega
        · exact hcw
        · show 0 < 23; omega
        · show 19 < 23; omega)
      (fun m hm => ⟨hv, W5ak.heapAt_encL_take hm.2 r⟩) (fun _ _ => rfl)
    refine pt_mono h le_rfl (max_le ?_ ?_)
    · exact le_trans (W5ak.size_mono (show pos + N ≤ pos + KO Cw Cc Ca * (M + 3) ^ 3 by omega))
        (by rw [hB]; omega)
    · have : argsLmax [av 22, c, av 0, av 19] ≤ 1 := by
        apply argsLmax_le
        intro a ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact Nat.zero_le _
        · exact hcl
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      omega
  -- the output word of `u`, from `compLetsOut_twin`
  have coutPT : ∀ aE aR aU : ℕ, PT (Tc.call 10 20 [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14])
      (LN aE aR aU) (QU aE aR aU) (encL l) (Cc * 127 * (M + 3) ^ 3) B := by
    intro aE aR aU
    have hv : argVals (LN aE aR aU) [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14] =
        [((M + 2 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((M + 2 + 2 : ℕ) : ℤ), ((M + 2 : ℕ) : ℤ), ((M + 2 + 1 : ℕ) : ℤ),
          (aE : ℤ), (enc.length : ℤ), (aR : ℤ), (aU : ℤ), (([u] : List ℕ).length : ℤ)] := rfl
    have h := W5ak.pt_call (L := LN aE aR aU) (Q := QU aE aR aU)
      (hc (M + 2) 1 (M + 2 + 2) (M + 2) (M + 2 + 1) (inWords (M + 2)) (ColumnSelect.prog k s M) [u] aE aR aU)
      [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14] rfl
      (ws_of_len (n := 20) rfl (by simp [Atom.WS]))
      (fun m hm => ⟨hv, hm.1.1.2, by rw [srcTab_eq]; exact hm.1.2, hm.2, prog_ok k s M, by omega,
        fun i hi => by obtain rfl : i = 0 := by omega
                       simp [inWords],
        fun u' hu' => by simp at hu'; subst hu'; simp [ColumnSelect.prog]; omega⟩)
      (fun _ _ => rfl)
    refine pt_eq (pt_mono h (le_of_eq ?_) (max_le ?_ ?_)) ?_
    · show Cc * (1 + enc.length + 1 + 1) * (M + 2 + 1) ^ 3 = _
      rw [hel]
    · refine hsizeB _ _ ?_ (by unfold KO; omega)
      have : Cc * (1 + enc.length + ([u] : List ℕ).length + 1) * (M + 2 + 1) ^ 3 = 127 * (Cc * (M + 3) ^ 3) := by
        rw [hel]; simp; ring
      show M + 2 + 2 + Cc * (1 + enc.length + ([u] : List ℕ).length + 1) * (M + 2 + 1) ^ 3 ≤ _
      rw [this, hK]; omega
    · have : argsLmax [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14] = 1 := by
        simp [argsLmax, Atom.lmax]
      omega
    · rw [hl, woC, wout_eq]; simp
  have hlL : (encL l).length = M + 2 := by rw [← hll]; simp [encL]
  have hrl : (l.take r).length ≤ M + 2 := by rw [List.length_take]; omega
  have matO : ∀ aE aR aU, PT (matP 20 (shiftP (Tc.call 10 20 [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14]) 20 1)
      (W5ak.portP.call 4 23 [av 22, c, av 0, av 19])) (LN aE aR aU) (QU aE aR aU)
      (encL ((l.take r).map fun j => pos + min j N))
      (Cc * 127 * (M + 3) ^ 3 + 7 * (encL l).length + (2 + 12 * (l.take r).length) + 10) (max B B) :=
    fun aE aR aU => W5ak.pt_mat (hQU aE aR aU) (coutPT aE aR aU) (portPT aE aR aU)
  -- `N = W + |circuit|`, `|circuit| = 3|circuit| / 3`
  have bN : ∀ aE aR aU, PT (.bind .add (av 5) (av 18)
      (matP 20 (shiftP (Tc.call 10 20 [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14]) 20 1)
        (W5ak.portP.call 4 23 [av 22, c, av 0, av 19])))
      (LU aE aR aU ++ [((encGtL wc).length : ℤ)] ++ [(wc.length : ℤ)]) (QU aE aR aU)
      (encL ((l.take r).map fun j => pos + min j N))
      (1 + (Cc * 127 * (M + 3) ^ 3 + 7 * (encL l).length + (2 + 12 * (l.take r).length) + 10)) (max B B) := by
    intro aE aR aU
    refine pt_bind .add (av 5) (av 18) (ws_av (n := 19) rfl (by norm_num)) (ws_av (n := 19) rfl (by norm_num))
      (x := ((N : ℕ) : ℤ)) ?_ (matO aE aR aU)
      (fun Z m hZ _ _ _ _ => hBlt Z _ (le_trans (le_max_left B B) hZ) hNle)
    show ((M + 2 : ℕ) : ℤ) + (wc.length : ℤ) = _
    rw [hN]; push_cast; rfl
  have bD : ∀ aE aR aU, PT (.bind .div (av 17) (al 3) (.bind .add (av 5) (av 18)
      (matP 20 (shiftP (Tc.call 10 20 [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14]) 20 1)
        (W5ak.portP.call 4 23 [av 22, c, av 0, av 19]))))
      (LU aE aR aU ++ [((encGtL wc).length : ℤ)]) (QU aE aR aU)
      (encL ((l.take r).map fun j => pos + min j N))
      (1 + (1 + (Cc * 127 * (M + 3) ^ 3 + 7 * (encL l).length + (2 + 12 * (l.take r).length) + 10))) (max B B) := by
    intro aE aR aU
    refine pt_bind .div (av 17) (al 3) (ws_av (n := 18) rfl (by norm_num)) trivial
      (x := (wc.length : ℤ)) ?_ (bN aE aR aU)
      (fun Z m hZ _ _ _ _ => hBlt Z _ (le_trans (le_max_left B B) hZ) (by rw [hK]; omega))
    show ((encGtL wc).length : ℤ) / 3 = _
    rw [W5ak.encGtL_length]; exact W5ak.div3 _
  -- the canonical circuit, counted
  have wcPT : ∀ aE aR aU, PT (Tw.call 4 17 [av 5, al 1, av 10, av 8]) (LU aE aR aU) (QU aE aR aU)
      (encGtL wc) (Cw * 126 * (M + 3) ^ 2) B := by
    intro aE aR aU
    have hv : argVals (LU aE aR aU) [av 5, al 1, av 10, av 8] =
        [((M + 2 : ℕ) : ℤ), ((1 : ℕ) : ℤ), (aE : ℤ), (enc.length : ℤ)] := rfl
    have h := W5ak.pt_call (L := LU aE aR aU) (Q := QU aE aR aU) (hw (M + 2) 1 (ColumnSelect.prog k s M) aE)
      [av 5, al 1, av 10, av 8] rfl (ws_of_len (n := 17) rfl (by simp [Atom.WS]))
      (fun m hm => ⟨hv, hm.1.1.2, prog_ok k s M, by omega⟩) (fun _ _ => rfl)
    have hCw : Cw ≤ B := le_trans (show Cw ≤ KO Cw Cc Ca by unfold KO; omega) hKB
    have h1B : 1 ≤ B := le_trans (by omega) hKB
    refine pt_mono h (le_of_eq ?_) (max_le hCw (le_trans (by simp [argsLmax, Atom.lmax]) h1B))
    show Cw * (1 + enc.length + 1) * (M + 2 + 1) ^ 2 = _
    rw [hel]
  have cntW : ∀ aE aR aU, PT (.count (shiftP (Tw.call 4 17 [av 5, al 1, av 10, av 8]) 17 1)
      (.bind .div (av 17) (al 3) (.bind .add (av 5) (av 18)
      (matP 20 (shiftP (Tc.call 10 20 [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14]) 20 1)
        (W5ak.portP.call 4 23 [av 22, c, av 0, av 19])))))
      (LU aE aR aU) (QU aE aR aU) (encL ((l.take r).map fun j => pos + min j N))
      (4 + Cw * 126 * (M + 3) ^ 2 + (1 + (1 + (Cc * 127 * (M + 3) ^ 3 + 7 * (encL l).length +
        (2 + 12 * (l.take r).length) + 10)))) (max B (max B B)) :=
    fun aE aR aU => W5ak.pt_count (hQU aE aR aU) (wcPT aE aR aU) (bD aE aR aU)
  -- the three copies: the variable, the source table, the encoded program
  have matU : ∀ aE aR, PT (matP 14 (shiftP (outs [av 4]) 14 1)
      (.count (shiftP (Tw.call 4 17 [av 5, al 1, av 10, av 8]) 17 1)
      (.bind .div (av 17) (al 3) (.bind .add (av 5) (av 18)
      (matP 20 (shiftP (Tc.call 10 20 [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14]) 20 1)
        (W5ak.portP.call 4 23 [av 22, c, av 0, av 19]))))))
      (LR aE aR) (QR aE aR) (encL ((l.take r).map fun j => pos + min j N))
      (2 + 7 * (encL [u]).length + (4 + Cw * 126 * (M + 3) ^ 2 + (1 + (1 + (Cc * 127 * (M + 3) ^ 3 +
        7 * (encL l).length + (2 + 12 * (l.take r).length) + 10)))) + 10) (max 0 (max B (max B B))) := by
    intro aE aR
    have hO : PT (outs [av 4]) (LR aE aR) (QR aE aR) (encL [u]) 2 0 := by
      have := pt_outs (L := LR aE aR) (Q := QR aE aR) [av 4] (ws_of_len (n := 14) rfl (by simp [Atom.WS]))
      exact pt_eq (pt_mono this (by simp) (by simp [argsLmax, Atom.lmax])) rfl
    exact W5ak.pt_mat (W5ak.hmono_and (W5ak.hmono_and W5ak.hmono_true (W5ak.hmono_heapAt _ _)) (W5ak.hmono_heapAt _ _)) hO (cntW aE aR)
  have matR : ∀ aE, PT (matP 11 (shiftP (Ta.call 3 11 [al 0, al 1, av 7]) 11 1)
      (matP 14 (shiftP (outs [av 4]) 14 1)
      (.count (shiftP (Tw.call 4 17 [av 5, al 1, av 10, av 8]) 17 1)
      (.bind .div (av 17) (al 3) (.bind .add (av 5) (av 18)
      (matP 20 (shiftP (Tc.call 10 20 [av 5, al 1, av 7, av 5, av 6, av 10, av 8, av 13, av 16, av 14]) 20 1)
        (W5ak.portP.call 4 23 [av 22, c, av 0, av 19])))))))
      (L7 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => True ∧ HeapAt m aE enc)
      (encL ((l.take r).map fun j => pos + min j N))
      (Ca * (M + 2 + 2 + 1) + 7 * (encL sr).length + (2 + 7 * (encL [u]).length + (4 + Cw * 126 * (M + 3) ^ 2 +
        (1 + (1 + (Cc * 127 * (M + 3) ^ 3 + 7 * (encL l).length + (2 + 12 * (l.take r).length) + 10)))) + 10) + 10)
      (max B (max 0 (max B (max B B)))) := by
    intro aE
    have hA : PT (Ta.call 3 11 [al 0, al 1, av 7]) (L7 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)])
        (fun m => True ∧ HeapAt m aE enc) (encL sr) (Ca * (M + 2 + 2 + 1)) B := by
      have hv : argVals (L7 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)]) [al 0, al 1, av 7] =
          [((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((M + 2 + 2 : ℕ) : ℤ)] := rfl
      have h := W5ak.pt_call (L := L7 ++ [(enc.length : ℤ), ((aE + enc.length : ℕ) : ℤ), (aE : ℤ)])
        (Q := fun m => True ∧ HeapAt m aE enc) (ha 0 1 (M + 2 + 2)) [al 0, al 1, av 7] rfl
        (ws_of_len (n := 11) rfl (by simp [Atom.WS])) (fun _ _ => hv) (fun _ _ => rfl)
      refine pt_eq (pt_mono h le_rfl (max_le ?_ ?_)) ?_
      · exact hsizeB _ _ (by rw [hK]; omega) (by unfold KO; omega)
      · have : argsLmax [al 0, al 1, av 7] = 1 := by simp [argsLmax, Atom.lmax]
        omega
      · rw [hsr]; simp
    exact W5ak.pt_mat (W5ak.hmono_and W5ak.hmono_true (W5ak.hmono_heapAt _ _)) hA (matU aE)
  have outsPT : PT (outs encAt) L7 (fun _ => True) enc (2 * 124) 14 := by
    have h := pt_outs (L := L7) (Q := fun _ => True) encAt (encAt_ws _ (by simp [hL7, hL6, hL5, hL0]))
    rw [encAt_length, encAt_lmax] at h
    exact pt_eq h (encAt_ev L7 k s M rfl rfl rfl)
  have matE := W5ak.pt_mat (L := L7) W5ak.hmono_true outsPT matR
  have b7 := pt_bind (L := L6) (Q := fun _ => True) .add (av 5) (al 2) (ws_av (n := 7) rfl (by norm_num)) trivial
    (x := ((M + 2 + 2 : ℕ) : ℤ)) (by show ((M + 2 : ℕ) : ℤ) + 2 = _; push_cast; rfl) matE
    (fun Z m hZ _ _ _ _ => hBlt Z _ (le_trans (le_trans (le_max_left B _) (le_trans (le_max_right 14 _)
      le_rfl)) hZ) (by rw [hK]; omega))
  have b6 := pt_bind (L := L5) (Q := fun _ => True) .add (av 5) (al 1) (ws_av (n := 6) rfl (by norm_num)) trivial
    (x := ((M + 2 + 1 : ℕ) : ℤ)) (by show ((M + 2 : ℕ) : ℤ) + 1 = _; push_cast; rfl) b7
    (fun Z m hZ _ _ _ _ => hBlt Z _ (le_trans (le_trans (le_max_left B _) (le_trans (le_max_right 14 _)
      le_rfl)) hZ) (by rw [hK]; omega))
  have b5 := pt_bind (L := L0) (Q := fun _ => True) .add (av 3) (al 2) (ws_av (n := 5) rfl (by norm_num)) trivial
    (x := ((M + 2 : ℕ) : ℤ)) (by show (M : ℤ) + 2 = _; push_cast; rfl) b6
    (fun Z m hZ _ _ _ _ => hBlt Z _ (le_trans (le_trans (le_max_left B _) (le_trans (le_max_right 14 _)
      le_rfl)) hZ) (by rw [hK]; omega))
  refine pt_mono b5 ?_ ?_
  · have e1 : (encL sr).length = M + 2 + 2 := by simp [encL, hsr]
    have e2 : (encL [u]).length = 1 := rfl
    have e3 : Ca * (M + 2 + 2 + 1) ≤ 5 * (Ca * (M + 3) ^ 3) := by
      calc Ca * (M + 2 + 2 + 1) ≤ Ca * (5 * (M + 3) ^ 3) := Nat.mul_le_mul_left _ (by omega)
        _ = 5 * (Ca * (M + 3) ^ 3) := by ring
    have e4 : Cw * 126 * (M + 3) ^ 2 = 126 * (Cw * (M + 3) ^ 2) := by ring
    have e5 : Cc * 127 * (M + 3) ^ 3 = 127 * (Cc * (M + 3) ^ 3) := by ring
    rw [hK, e1, e2, e4, e5, hel, hlL]; omega
  · have : 14 ≤ B := le_trans (by omega) hKB
    simp only [max_le_iff, le_refl, and_true, this, Nat.zero_le]

end W5akC

end RandomSubcubic

end LinearQuerySynthesis
