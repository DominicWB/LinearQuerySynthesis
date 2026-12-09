import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivBits3

set_option autoImplicit false

/-!
`prim_gen`: for a family of let-programs `es d m` (one input, width `width d`) whose zeroed TwinLX
encoding and patch bits have twins at `[d, m]`, the circuit `wcirc (width d) 1 (letsProg 1 (es d m))`
has a twin with work `C (d + 1)^2` and fit width `(4m + d + 2).size + C`: the zeroed program is compiled
(`wcircLets_twin`) and its constant gates are patched (`patchL_twin_pf` / `patchL_twin_stmt`, `wcirc_patch_pf` / `wcirc_patch_stmt`).

`out_gen`: the register word `u` of the same circuit, with work `C (d + 1)^3`: TwinLX's
`TwinLX.TW9.lprogOut_twin_of` on the zeroed program, the bridges, and `wout_zeroCst_pf` / `wout_zeroCst_stmt`.

The interface statements used are hypotheses here (their exact types, `type_of%`), so these theorems
depend on the standard axioms only.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace DivZ

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK SLC

theorem encGt_length (y : Gt) : (TwinRC.encGt y).length = 3 := by cases y <;> rfl

theorem encGtL_length : ∀ gs : List Gt, (TwinRC.encGtL gs).length = gs.length * 3
  | [] => rfl
  | x :: gs => by
    rw [TwinRC.encGtL, List.flatMap_cons, List.length_append, ← TwinRC.encGtL, encGtL_length gs,
      encGt_length, List.length_cons]
    ring

theorem out_le_work {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {xs : List ℤ} {m : Mem} (hk : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  have h1 := run_len_work T xs m
  rw [h.run xs m hk hp, List.length_append] at h1
  have := h.work xs m hk hp
  omega

theorem heapAt_self (l : List ℤ) : HeapAt ⟨[], l⟩ 0 l := ⟨by simp, fun j _ => by simp⟩

theorem zeroCst_varsLt (t : ℕ) : ∀ e : WExp, e.VarsLt t → (RowsTwin.zeroCst e).VarsLt t
  | .var _, h => h
  | .cst _, _ => trivial
  | .add a b, h => ⟨zeroCst_varsLt t a h.1, zeroCst_varsLt t b h.2⟩
  | .sub a b, h => ⟨zeroCst_varsLt t a h.1, zeroCst_varsLt t b h.2⟩
  | .mul a b, h => ⟨zeroCst_varsLt t a h.1, zeroCst_varsLt t b h.2⟩
  | .sar a _, h => zeroCst_varsLt t a h

theorem letsOK_zeroCst {es : List WExp} {n : ℕ} (h : LetsOK es n) : LetsOK (es.map RowsTwin.zeroCst) n :=
  fun j hj => by
    rw [List.getElem_map]
    exact zeroCst_varsLt _ _ (h j (by simpa using hj))

theorem map_range_getD : ∀ l : List ℕ, (List.range l.length).map (fun j => l.getD j 0) = l
  | [] => rfl
  | x :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
    rw [map_range_getD l]

theorem comp_len {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → ∀ j, ((SLC.comp W z0 z1 k R n prog).2 j).length = W
  | [], k, R, n, hR, j => by simpa [SLC.comp] using hR j
  | ins :: is, k, R, n, hR, j => by
    simp only [SLC.comp]
    refine comp_len is _ _ (n + 1) (fun i => ?_) j
    by_cases h : i = n
    · subst h; simpa using (compIns_len (z0 := z0) (z1 := z1) (k := k) hR ins).2
    · rw [Function.update_of_ne h]; exact hR i

theorem wout_len (W n : ℕ) (prog : List WIns) (j : ℕ) : (wout W n prog j).length = W :=
  comp_len prog _ _ n (fun i => by simp [inWords]) j

theorem width_sq (d : ℕ) : (SignedDivision.width d + 1) ^ 2 ≤ 144 * (d + 1) ^ 2 := by
  have : SignedDivision.width d + 1 ≤ 12 * (d + 1) := by unfold SignedDivision.width; omega
  calc (SignedDivision.width d + 1) ^ 2 ≤ (12 * (d + 1)) ^ 2 := Nat.pow_le_pow_left this 2
    _ = 144 * (d + 1) ^ 2 := by ring

/-- The environment after the two binds of `primP` / `outP`. -/
abbrev e3 (d m W : ℕ) : List ℤ := [(d : ℤ), (m : ℤ)] ++ [((11 * d : ℕ) : ℤ)] ++ [(W : ℤ)]

/-- The environment after a copy to the heap (`matP`): length, end and address of the copy. -/
abbrev eMat (L : List ℤ) (n a : ℕ) : List ℤ := L ++ [(n : ℤ), ((a + n : ℕ) : ℤ), (a : ℤ)]

/-! ## The circuit -/

theorem prim_gen (hwp : wcirc_patch_stmt) (hwc : type_of% @GateTwin.wcircLets_twin)
    (hpl : patchL_twin_stmt) (es : ℕ → ℕ → List WExp) (TE TB : LProg) (wE nE cB : ℕ)
    (hE : ∀ d m : ℕ, PT TE [(d : ℤ), (m : ℤ)] (fun _ => True)
      (TwinLX.encLEs (((es d m).map RowsTwin.zeroCst).map Refined.LX.LE.e)) wE (Bu d m))
    (hEl : ∀ d m : ℕ, (TwinLX.encLEs (((es d m).map RowsTwin.zeroCst).map Refined.LX.LE.e)).length = nE)
    (hB : ∀ d m : ℕ, PT TB [(d : ℤ), (m : ℤ)] (fun _ => True)
      (encL (wbits (SignedDivision.width d) (es d m))) (cB * (d + 1)) (Bu d m))
    (hok : ∀ d m : ℕ, LetsOK (es d m) 1) :
    ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
      IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
        (fun _ _ => TwinRC.encGtL (wcirc (SignedDivision.width d) 1 (letsProg 1 (es d m))))
        (fun _ => C * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + C) := by
  obtain ⟨TWC, C1, hWC⟩ := hwc
  obtain ⟨TP, C2, hP⟩ := hpl
  set A := C1 * (nE + 2) * 144 with hA
  refine ⟨primP TE TB TWC TP, 33 + wE + 7 * nE + 8 * A + 8 * cB + C2 * A + C2 + 8 + C1 + C2,
    fun d m => ?_⟩
  -- the objects
  set W := SignedDivision.width d with hWd
  set es0 := (es d m).map RowsTwin.zeroCst with hes0
  set E := TwinLX.encLEs (es0.map Refined.LX.LE.e) with hE0
  set gs := wcirc W 1 (letsProg 1 es0) with hgs
  set G := TwinRC.encGtL gs with hG
  set bs := wbits W (es d m) with hbs
  set Bt := Bu d m + C1 + C2 with hBt
  have hok0 : LetsOK es0 1 := letsOK_zeroCst (hok d m)
  have hW1 : 1 ≤ W := by rw [hWd]; unfold SignedDivision.width; omega
  have hBu8 : 8 ≤ Bu d m := by unfold Bu; omega
  have hGl : G.length = gs.length * 3 := encGtL_length gs
  -- step 5: the patch
  have h5 : ∀ aE aG aB : ℕ, PT (TP.call 4 14 [.var 9, .var 13, .var 12, .var 10])
      (eMat (eMat (eMat (e3 d m W) E.length aE) G.length aG) (encL bs).length aB ++ [(gs.length : ℤ)])
      (fun mm => ((True ∧ HeapAt mm aE E) ∧ HeapAt mm aG G) ∧ HeapAt mm aB (encL bs))
      (TwinRC.encGtL (wcirc W 1 (letsProg 1 (es d m)))) (C2 * (gs.length + 1)) Bt := fun aE aG aB => by
    refine pt_mono (pt_call (L := eMat (eMat (eMat (e3 d m W) E.length aE) G.length aG) (encL bs).length aB ++
        [(gs.length : ℤ)]) (Q := fun mm => ((True ∧ HeapAt mm aE E) ∧ HeapAt mm aG G) ∧ HeapAt mm aB (encL bs))
      (hP gs bs aG aB) [.var 9, .var 13, .var 12, .var 10] rfl (by simp [Atom.WS])
      (fun mm hq => ⟨by simp [argVals, Atom.ev, encL], hq.1.2, hq.2⟩) (fun mm _ => by rw [hwp W 1 (es d m)]))
      le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]
  -- step 4: `|G| / 3`
  have h4 : ∀ aE aG aB : ℕ, PT (.bind .div (.var 7) (.lit 3) (TP.call 4 14 [.var 9, .var 13, .var 12, .var 10]))
      (eMat (eMat (eMat (e3 d m W) E.length aE) G.length aG) (encL bs).length aB)
      (fun mm => ((True ∧ HeapAt mm aE E) ∧ HeapAt mm aG G) ∧ HeapAt mm aB (encL bs))
      (TwinRC.encGtL (wcirc W 1 (letsProg 1 (es d m)))) (1 + C2 * (gs.length + 1)) Bt := fun aE aG aB =>
    pt_bind .div (.var 7) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := (gs.length : ℤ))
      (by simp [Atom.ev, Op.app, hGl]) (h5 aE aG aB)
      (fun Z mm _ _ hM hq _ => by
        have h1 := hq.1.2.1
        have h2 := hM.2.2.2
        simp only [Int.natAbs_natCast]; omega)
  -- step 3: the patch bits to the heap
  have h3 : ∀ aE aG : ℕ, PT (matP 10 (shiftP (TB.call 2 10 [.var 0, .var 1]) 10 1)
      (.bind .div (.var 7) (.lit 3) (TP.call 4 14 [.var 9, .var 13, .var 12, .var 10])))
      (eMat (eMat (e3 d m W) E.length aE) G.length aG)
      (fun mm => (True ∧ HeapAt mm aE E) ∧ HeapAt mm aG G)
      (TwinRC.encGtL (wcirc W 1 (letsProg 1 (es d m))))
      (cB * (d + 1) + 7 * (encL bs).length + (1 + C2 * (gs.length + 1)) + 10) Bt := fun aE aG => by
    refine pt_mono (pt_mat (L := eMat (eMat (e3 d m W) E.length aE) G.length aG)
      (hmono_and (hmono_and hmono_true (hmono_heapAt _ _)) (hmono_heapAt _ _))
      (pt_callP (L := eMat (eMat (e3 d m W) E.length aE) G.length aG) (hB d m) [.var 0, .var 1] rfl
        (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial)) (fun aB => h4 aE aG aB)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]; omega
  -- step 2: the zeroed circuit to the heap
  have h2 : ∀ aE : ℕ, PT (matP 7 (shiftP (TWC.call 4 7 [.var 3, .lit 1, .var 6, .var 4]) 7 1)
      (matP 10 (shiftP (TB.call 2 10 [.var 0, .var 1]) 10 1)
      (.bind .div (.var 7) (.lit 3) (TP.call 4 14 [.var 9, .var 13, .var 12, .var 10]))))
      (eMat (e3 d m W) E.length aE)
      (fun mm => True ∧ HeapAt mm aE E) (TwinRC.encGtL (wcirc W 1 (letsProg 1 (es d m))))
      (C1 * (1 + E.length + 1) * (W + 1) ^ 2 + 7 * G.length +
        (cB * (d + 1) + 7 * (encL bs).length + (1 + C2 * (gs.length + 1)) + 10) + 10) Bt := fun aE => by
    refine pt_mono (pt_mat (L := eMat (e3 d m W) E.length aE)
      (hmono_and hmono_true (hmono_heapAt _ _))
      (pt_call (L := eMat (e3 d m W) E.length aE) (Q := fun mm => True ∧ HeapAt mm aE E) (hWC W 1 es0 aE)
        [.var 3, .lit 1, .var 6, .var 4] rfl (by simp [Atom.WS])
        (fun mm hq => ⟨by simp [argVals, Atom.ev, hE0], hq.2, hok0, hW1⟩) (fun _ _ => rfl))
      (fun aG => h3 aE aG)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]; omega
  -- step 1: the encoding to the heap
  have h1 : PT (matP 4 (shiftP (TE.call 2 4 [.var 0, .var 1]) 4 1)
      (matP 7 (shiftP (TWC.call 4 7 [.var 3, .lit 1, .var 6, .var 4]) 7 1)
      (matP 10 (shiftP (TB.call 2 10 [.var 0, .var 1]) 10 1)
      (.bind .div (.var 7) (.lit 3) (TP.call 4 14 [.var 9, .var 13, .var 12, .var 10])))))
      (e3 d m W)
      (fun _ => True) (TwinRC.encGtL (wcirc W 1 (letsProg 1 (es d m))))
      (wE + 7 * E.length + (C1 * (1 + E.length + 1) * (W + 1) ^ 2 + 7 * G.length +
        (cB * (d + 1) + 7 * (encL bs).length + (1 + C2 * (gs.length + 1)) + 10) + 10) + 10) Bt := by
    refine pt_mono (pt_mat (L := e3 d m W) hmono_true
      (pt_callP (L := e3 d m W) (hE d m) [.var 0, .var 1] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev])
        (fun _ _ => trivial)) h2) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]; omega
  -- step 0: the widths
  have h0 : PT (primP TE TB TWC TP) [(d : ℤ), (m : ℤ)] (fun _ => True)
      (TwinRC.encGtL (wcirc W 1 (letsProg 1 (es d m))))
      (1 + (1 + (wE + 7 * E.length + (C1 * (1 + E.length + 1) * (W + 1) ^ 2 + 7 * G.length +
        (cB * (d + 1) + 7 * (encL bs).length + (1 + C2 * (gs.length + 1)) + 10) + 10) + 10))) Bt :=
    pt_bind .mul (.var 0) (.lit 11) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((11 * d : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; ring)
      (pt_bind .add (.var 2) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := (W : ℤ))
        (by simp [Atom.ev, Op.app, hWd, SignedDivision.width]) h1
        (fun Z mm hBZ _ _ _ _ => bu_natAbs (d := d) (m := m) (by omega)
          (by rw [hWd]; unfold SignedDivision.width; omega)))
      (fun Z mm hBZ _ _ _ _ => bu_natAbs (d := d) (m := m) (by omega) (by omega))
  -- the bounds
  have hEn : E.length = nE := hEl d m
  have hGw : G.length ≤ C1 * (1 + E.length + 1) * (W + 1) ^ 2 :=
    out_le_work (hWC W 1 es0 0) (xs := [(W : ℤ), ((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ), (E.length : ℤ)])
      (m := ⟨[], E⟩) rfl ⟨rfl, heapAt_self E, hok0, hW1⟩
  have hBw : (encL bs).length ≤ cB * (d + 1) :=
    out_le_work (hB d m) (m := ⟨[], []⟩) rfl ⟨rfl, trivial⟩
  have hX := width_sq d
  have hD : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
  have hX1 : 1 ≤ (d + 1) ^ 2 := by nlinarith
  rw [hEn] at hGw h0
  have hCW : C1 * (1 + nE + 1) * (W + 1) ^ 2 ≤ A * (d + 1) ^ 2 := by
    rw [hA, show 1 + nE + 1 = nE + 2 by omega, Nat.mul_assoc (C1 * (nE + 2)) 144]
    exact Nat.mul_le_mul_left _ hX
  have hgs : gs.length ≤ A * (d + 1) ^ 2 := by omega
  have hP2 : C2 * (gs.length + 1) ≤ C2 * A * (d + 1) ^ 2 + C2 * (d + 1) ^ 2 := by
    calc C2 * (gs.length + 1) ≤ C2 * (A * (d + 1) ^ 2 + (d + 1) ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = C2 * A * (d + 1) ^ 2 + C2 * (d + 1) ^ 2 := by ring
  have hcB : cB * (d + 1) ≤ cB * (d + 1) ^ 2 := Nat.mul_le_mul_left _ hD
  refine pt_true (pt_mono h0 ?_ ?_)
  · have e1 : wE ≤ wE * (d + 1) ^ 2 := Nat.le_mul_of_pos_right _ hX1
    have e2 : nE ≤ nE * (d + 1) ^ 2 := Nat.le_mul_of_pos_right _ hX1
    nlinarith
  · rw [hBt, Bu]; omega

/-! ## An output word -/

theorem out_gen (hwz : wout_zeroCst_stmt) (hlo : TwinLX.lprogOut_twin_statement)
    (hpm : type_of% @GateTwin.lletsProg_map_e) (hrm : type_of% @GateTwin.lletsReg_map_e)
    (hom : type_of% @GateTwin.lletsOK_map_e) (hwm : type_of% @GateTwin.lwout_map_w)
    (es : ℕ → ℕ → List WExp) (u : ℕ) (TE : LProg) (wE nE : ℕ)
    (hE : ∀ d m : ℕ, PT TE [(d : ℤ), (m : ℤ)] (fun _ => True)
      (TwinLX.encLEs (((es d m).map RowsTwin.zeroCst).map Refined.LX.LE.e)) wE (Bu d m))
    (hEl : ∀ d m : ℕ, (TwinLX.encLEs (((es d m).map RowsTwin.zeroCst).map Refined.LX.LE.e)).length = nE)
    (hok : ∀ d m : ℕ, LetsOK (es d m) 1) (hu : ∀ d m : ℕ, u < 1 + (es d m).length) :
    ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
      IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
        (fun _ _ => encL (wout (SignedDivision.width d) 1 (letsProg 1 (es d m)) (letsReg 1 (es d m) u)))
        (fun _ => C * (d + 1) ^ 3) (fun _ => (4 * m + d + 2).size + C) := by
  obtain ⟨TLO, C3, hLO⟩ := hlo
  set A := C3 * (nE + 14) * 144 with hA
  refine ⟨outP TE TLO u, 25 + wE + 7 * nE + 260 + A + 8 + C3 + u, fun d m => ?_⟩
  set W := SignedDivision.width d with hWd
  set es0 := (es d m).map RowsTwin.zeroCst with hes0
  set xs0 := es0.map Refined.LX.LE.e with hxs0
  set E := TwinLX.encLEs xs0 with hE0
  set o := (List.range W).map fun t => (u, t) with ho
  set O := TwinRC.encPr o with hO
  set Bt := Bu d m + C3 + u with hBt
  have hok0 : LetsOK es0 1 := letsOK_zeroCst (hok d m)
  have hW1 : 1 ≤ W := by rw [hWd]; unfold SignedDivision.width; omega
  have hBu8 : 8 ≤ Bu d m := by unfold Bu; omega
  have hol : o.length = W := by simp [ho]
  have hOl : O.length = 2 * W := by
    rw [hO, ← hol]
    induction o with
    | nil => rfl
    | cons q o ih => simp only [TwinRC.encPr, List.flatMap_cons, List.length_append] at ih ⊢; simp at ih ⊢; omega
  have hval : encL (o.map (TwinLX.lpo W 1 xs0)) =
      encL (wout W 1 (letsProg 1 (es d m)) (letsReg 1 (es d m) u)) := by
    congr 1
    rw [ho, List.map_map]
    conv_rhs => rw [← map_range_getD (wout W 1 (letsProg 1 (es d m)) (letsReg 1 (es d m) u)), wout_len]
    refine List.map_congr_left (fun t _ => ?_)
    simp only [Function.comp, TwinLX.lpo, hxs0, hes0]
    rw [hpm, hrm, hwm, hwz]
  -- step 2: the output wires
  have h2 : ∀ aE aO : ℕ, PT (TLO.call 6 10 [.var 3, .lit 1, .var 6, .var 4, .var 9, .var 3])
      (eMat (eMat (e3 d m W) E.length aE) O.length aO)
      (fun mm => (True ∧ HeapAt mm aE E) ∧ HeapAt mm aO O)
      (encL (wout W 1 (letsProg 1 (es d m)) (letsReg 1 (es d m) u)))
      (C3 * (1 + E.length + o.length + 1) * (W + 1) ^ 2) Bt := fun aE aO => by
    refine pt_mono (pt_call (L := eMat (eMat (e3 d m W) E.length aE) O.length aO)
      (Q := fun mm => (True ∧ HeapAt mm aE E) ∧ HeapAt mm aO O)
      (hLO W 1 xs0 o aE aO) [.var 3, .lit 1, .var 6, .var 4, .var 9, .var 3] rfl
      (by simp [Atom.WS])
      (fun mm hq => ⟨by simp [argVals, Atom.ev, hol, hE0], hq.1.2, hq.2, (hom es0 1).2 hok0, hW1,
        fun q hq' => by
          rw [ho, List.mem_map] at hq'
          obtain ⟨t, ht, rfl⟩ := hq'
          exact ⟨by simpa [hxs0, hes0] using hu d m, by simpa using ht⟩⟩)
      (fun _ _ => hval)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]; omega
  -- step 1: the pairs to the heap
  have h1 : ∀ aE : ℕ, PT (matP 7 (shiftP (toP.call 2 7 [.var 3, .lit (u : ℤ)]) 7 1)
      (TLO.call 6 10 [.var 3, .lit 1, .var 6, .var 4, .var 9, .var 3]))
      (eMat (e3 d m W) E.length aE)
      (fun mm => True ∧ HeapAt mm aE E)
      (encL (wout W 1 (letsProg 1 (es d m)) (letsReg 1 (es d m) u)))
      (6 * W + 2 + 7 * O.length + C3 * (1 + E.length + o.length + 1) * (W + 1) ^ 2 + 10) Bt := fun aE => by
    refine pt_mono (pt_mat (L := eMat (e3 d m W) E.length aE)
      (hmono_and hmono_true (hmono_heapAt _ _))
      (pt_callP (L := eMat (e3 d m W) E.length aE)
        (to_pt (hmono_and hmono_true (hmono_heapAt aE E)).stableM W u) [.var 3, .lit (u : ℤ)] rfl
        (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ h => h)) (fun aO => h2 aE aO)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]
  -- step 0
  have h0 : PT (outP TE TLO u) [(d : ℤ), (m : ℤ)] (fun _ => True)
      (encL (wout W 1 (letsProg 1 (es d m)) (letsReg 1 (es d m) u)))
      (1 + (1 + (wE + 7 * E.length +
        (6 * W + 2 + 7 * O.length + C3 * (1 + E.length + o.length + 1) * (W + 1) ^ 2 + 10) + 10))) Bt := by
    have hm : PT (matP 4 (shiftP (TE.call 2 4 [.var 0, .var 1]) 4 1)
        (matP 7 (shiftP (toP.call 2 7 [.var 3, .lit (u : ℤ)]) 7 1)
        (TLO.call 6 10 [.var 3, .lit 1, .var 6, .var 4, .var 9, .var 3])))
        (e3 d m W) (fun _ => True)
        (encL (wout W 1 (letsProg 1 (es d m)) (letsReg 1 (es d m) u)))
        (wE + 7 * E.length + (6 * W + 2 + 7 * O.length + C3 * (1 + E.length + o.length + 1) * (W + 1) ^ 2 + 10)
          + 10) Bt := by
      refine pt_mono (pt_mat (L := e3 d m W) hmono_true
        (pt_callP (L := e3 d m W) (hE d m) [.var 0, .var 1] rfl (by simp [Atom.WS])
          (by simp [argVals, Atom.ev]) (fun _ _ => trivial)) h1) le_rfl ?_
      simp [argsLmax, Atom.lmax, hBt]; omega
    exact pt_bind .mul (.var 0) (.lit 11) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((11 * d : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; ring)
      (pt_bind .add (.var 2) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := (W : ℤ))
        (by simp [Atom.ev, Op.app, hWd, SignedDivision.width]) hm
        (fun Z mm hBZ _ _ _ _ => bu_natAbs (d := d) (m := m) (by omega)
          (by rw [hWd]; unfold SignedDivision.width; omega)))
      (fun Z mm hBZ _ _ _ _ => bu_natAbs (d := d) (m := m) (by omega) (by omega))
  -- the bounds
  have hEn : E.length = nE := hEl d m
  rw [hEn, hOl, hol] at h0
  have hX := width_sq d
  have hD1 : 1 ≤ d + 1 := by omega
  have hY : (d + 1) ^ 2 ≤ (d + 1) ^ 3 := Nat.pow_le_pow_right hD1 (by norm_num)
  have hY1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ hD1
  have hDY : d + 1 ≤ (d + 1) ^ 3 := by nlinarith
  have hWD : W ≤ 12 * (d + 1) := by rw [hWd]; unfold SignedDivision.width; omega
  have hLO : C3 * (1 + nE + W + 1) * (W + 1) ^ 2 ≤ A * (d + 1) ^ 3 := by
    have k1 : 1 + nE + W + 1 ≤ (nE + 14) * (d + 1) := by nlinarith
    calc C3 * (1 + nE + W + 1) * (W + 1) ^ 2 ≤ C3 * ((nE + 14) * (d + 1)) * (144 * (d + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ k1) hX
      _ = A * (d + 1) ^ 3 := by rw [hA]; ring
  refine pt_true (pt_mono h0 ?_ ?_)
  · have e1 : wE ≤ wE * (d + 1) ^ 3 := Nat.le_mul_of_pos_right _ hY1
    have e2 : nE ≤ nE * (d + 1) ^ 3 := Nat.le_mul_of_pos_right _ hY1
    nlinarith
  · rw [hBt, Bu]; omega

end DivZ

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
