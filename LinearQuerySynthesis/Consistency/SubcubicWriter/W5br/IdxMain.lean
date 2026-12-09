import LinearQuerySynthesis.Consistency.SubcubicWriter.W5br.IdxProg
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivMain

set_option autoImplicit false

/-!
# B3I: proofs of `idxGates_twin` and `idxRegs_twin`

* `ok_idx`: `LetsOK (RecordTerminalIndex.es (width d a) d Q) (source d)`.
* `idxEnc_pt`: `idxEncP` writes `TwinLX.encLEs ((es (width d a) d Q).map LE.e)` (length `20 * d + 184`)
 in work `43 * d + 374` and fit `(Q + d + a + 2).size + 24`.
* `idxGates_twin_of`: compiles `RecordTerminalIndex.gates d a Q` via `wcircLets_twin`.
* `idxRegs_twin_of`: extracts `RecordTerminalIndex.regs d a Q i` (`i < 3`) via `TwinLX.TW9.lprogOut_twin_of`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5br

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK SLC FrontTwin.DivZ RecordTerminalIndex

/-- Fit width of the B3I sub-programs. -/
def Bi (d a Q : ℕ) : ℕ := (Q + d + a + 2).size + 24

theorem bi_lt {d a Q Z y : ℕ} (hZ : Bi d a Q ≤ Z) (hy : y ≤ 1024 * (Q + d + a + 2)) : y < 2 ^ Z := by
  have h1 := Nat.lt_size_self (Q + d + a + 2)
  have h2 : 2 ^ ((Q + d + a + 2).size + 10) ≤ 2 ^ Z :=
    Nat.pow_le_pow_right (by norm_num) (by unfold Bi at hZ; omega)
  rw [pow_add] at h2
  have h3 : 1024 * (Q + d + a + 2) < 2 ^ (Q + d + a + 2).size * 2 ^ 10 := by
    rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right h1 (by norm_num)
  omega

theorem bi_natAbs {d a Q Z y : ℕ} (hZ : Bi d a Q ≤ Z) (hy : y ≤ 1024 * (Q + d + a + 2)) :
    ((y : ℕ) : ℤ).natAbs < 2 ^ Z := by
  simp only [Int.natAbs_natCast]; exact bi_lt hZ hy

theorem idx_width_eq (d a : ℕ) : RecordTerminalIndex.width d a = 40 * a + 82 := by
  unfold RecordTerminalIndex.width; omega

theorem idx_width_pos (d a : ℕ) : 1 ≤ RecordTerminalIndex.width d a := by
  rw [idx_width_eq]; omega

theorem idx_width_sq (d a : ℕ) : (RecordTerminalIndex.width d a + 1) ^ 2 ≤ 6889 * (a + 1) ^ 2 := by
  have h : RecordTerminalIndex.width d a + 1 ≤ 83 * (a + 1) := by rw [idx_width_eq]; omega
  calc (RecordTerminalIndex.width d a + 1) ^ 2 ≤ (83 * (a + 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 6889 * (a + 1) ^ 2 := by ring

/-! ## `LetsOK` -/

theorem pre_varsLt (W d : ℕ) : ∀ {k : ℕ}, k ≤ d → (preCount W k).VarsLt (source d)
  | 0, _ => trivial
  | k + 1, hk => ⟨pre_varsLt W d (by omega),
      WExp.varsLt_geZ ⟨show 0 < source d by unfold source; omega,
        show 2 + (k + 1) < source d by unfold source; omega⟩⟩

theorem ok_idx (d a Q : ℕ) : LetsOK (es (RecordTerminalIndex.width d a) d Q) (source d) := by
  intro j hj
  have hj3 : j < 3 := hj
  interval_cases j
  · exact pre_varsLt _ _ le_rfl
  · exact WExp.varsLt_geZ ⟨trivial, show 2 + d < source d + 1 by unfold source; omega⟩
  · simp [es, secondIndex, evenFlag, small, half, WExp.geZ, WExp.VarsLt, source]

/-! ## TwinLX encoding of `es` -/

/-- Decidable check for `Atom.WS k`. -/
def atomWSB (k : ℕ) : Atom → Bool
  | .lit _ => true
  | .var i => decide (i < k)

theorem allWS_of_bool {k : ℕ} {as : List Atom} (h : as.all (atomWSB k) = true) : ∀ a ∈ as, a.WS k := by
  intro a ha
  have := List.all_eq_true.1 h a ha
  cases a with
  | lit _ => trivial
  | var i => simpa [atomWSB, Atom.WS] using this

/-- Decidable check for `Atom.lmax ≤ n`. -/
def atomLmaxB (n : ℕ) : Atom → Bool
  | .lit k => decide (k.natAbs ≤ n)
  | .var _ => true

theorem argsLmax_of_bool {n : ℕ} {as : List Atom} (h : as.all (atomLmaxB n) = true) : argsLmax as ≤ n := by
  refine argsLmax_le n as fun a ha => ?_
  have := List.all_eq_true.1 h a ha
  cases a with
  | lit k => simpa [atomLmaxB, Atom.lmax] using this
  | var _ => simp [Atom.lmax]

theorem opd_preCount (W k m : ℕ) : TwinLX.opd m (preCount W k) = -(m : ℤ) := by
  cases k <;> rfl

/-- The 20 numbers emitted for step `j` of `preCount`. -/
def preStepVal (W j : ℕ) : List ℤ :=
  [1, 1, 0, 0, 3, 0, ((j + 3 : ℕ) : ℤ), 0, 5, -1, ((W - 1 : ℕ) : ℤ), 0,
    2, -3, -1, 0, 2, -5, -1, 0]

theorem preCount_enc (W : ℕ) :
    ∀ k : ℕ, TwinLX.encWE (preCount W k) =
      [1, 0, 0, 0] ++ (List.range k).flatMap (preStepVal W)
  | 0 => rfl
  | k + 1 => by
    have hbsize : (boundary W (k + 1)).size = 4 := rfl
    have hop1 : TwinLX.opd (1 + (boundary W (k + 1)).size) (preCount W k) = -5 := by
      rw [hbsize]; exact opd_preCount W k 5
    have hop2 : TwinLX.opd 1 (boundary W (k + 1)) = -1 := rfl
    have hbe : TwinLX.encWE (boundary W (k + 1)) =
        [1, 1, 0, 0, 3, 0, ((k + 3 : ℕ) : ℤ), 0, 5, -1, ((W - 1 : ℕ) : ℤ), 0, 2, -3, -1, 0] := by
      simp [boundary, WExp.geZ, TwinLX.encWE, TwinLX.opd, WExp.size, show 2 + (k + 1) = k + 3 by omega]
    rw [preCount, TwinLX.encWE, preCount_enc W k, hop1, hop2, hbe, List.range_succ, List.flatMap_append]
    simp [preStepVal, List.append_assoc]

/-- Environment of `idxEncP` after its 4 binds. -/
abbrev iEnv (d a Q : ℕ) : List ℤ :=
  [(d : ℤ), (a : ℤ), (Q : ℤ)] ++ [((40 * a : ℕ) : ℤ)] ++ [((40 * a + 81 : ℕ) : ℤ)] ++
    [((d + 2 : ℕ) : ℤ)] ++ [((2 * d : ℕ) : ℤ)]

theorem preStep_out (d a Q k : ℕ) :
    preStepAtoms.map (Atom.ev (iEnv d a Q ++ [(k : ℤ)] ++ [((k + 3 : ℕ) : ℤ)])) =
      preStepVal (RecordTerminalIndex.width d a) k := by
  have hW1 : RecordTerminalIndex.width d a - 1 = 40 * a + 81 := by rw [idx_width_eq]; omega
  simp [preStepAtoms, preStepVal, iEnv, Atom.ev, hW1]

theorem enAtoms_out (d a Q : ℕ) :
    enAtoms.map (Atom.ev (iEnv d a Q)) =
      [6, -1, 0, 0] ++ TwinLX.encLE (.e (enable (RecordTerminalIndex.width d a) d Q)) := by
  have hW1 : RecordTerminalIndex.width d a - 1 = 40 * a + 81 := by rw [idx_width_eq]; omega
  simp [enAtoms, iEnv, Atom.ev, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, enable, WExp.geZ,
    WExp.size, hW1, show 2 + d = d + 2 by omega]

theorem sec1Atoms_out (d a Q : ℕ) :
    sec1Atoms.map (Atom.ev (iEnv d a Q)) =
      TwinLX.encWE (.mul (WExp.mul (evenFlag (RecordTerminalIndex.width d a))
        (small (RecordTerminalIndex.width d a) d)) half) := by
  have hW1 : RecordTerminalIndex.width d a - 1 = 40 * a + 81 := by rw [idx_width_eq]; omega
  simp [sec1Atoms, iEnv, Atom.ev, TwinLX.encWE, TwinLX.opd, evenFlag, small, half, WExp.geZ,
    WExp.size, hW1]

theorem sec2Atoms_out (d a Q : ℕ) :
    sec2Atoms.map (Atom.ev (iEnv d a Q)) =
      TwinLX.encWE (.mul (.sub (.cst 1) (WExp.mul (evenFlag (RecordTerminalIndex.width d a))
        (small (RecordTerminalIndex.width d a) d))) (.cst (d : ℤ))) ++
        [2, -20, -1, 0, 6, -1, 0, 0] := by
  have hW1 : RecordTerminalIndex.width d a - 1 = 40 * a + 81 := by rw [idx_width_eq]; omega
  simp [sec2Atoms, iEnv, Atom.ev, TwinLX.encWE, TwinLX.opd, evenFlag, small, half, WExp.geZ,
    WExp.size, hW1]

theorem idxEnc_out (d a Q : ℕ) :
    ([1, 0, 0, 0] : List ℤ) ++
      ((List.range d).flatMap (preStepVal (RecordTerminalIndex.width d a)) ++
        (enAtoms.map (Atom.ev (iEnv d a Q)) ++
          (sec1Atoms.map (Atom.ev (iEnv d a Q)) ++ sec2Atoms.map (Atom.ev (iEnv d a Q))))) =
      TwinLX.encLEs ((es (RecordTerminalIndex.width d a) d Q).map Refined.LX.LE.e) := by
  rw [enAtoms_out, sec1Atoms_out, sec2Atoms_out]
  have hs2 : (WExp.mul (.sub (.cst 1) (WExp.mul (evenFlag (RecordTerminalIndex.width d a))
      (small (RecordTerminalIndex.width d a) d))) (.cst (d : ℤ))).size = 19 := by
    simp [evenFlag, small, half, WExp.geZ, WExp.size]
  have hop0 := opd_preCount (RecordTerminalIndex.width d a) d 1
  simp only [es, List.map_cons, List.map_nil, TwinLX.encLEs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, TwinLX.encLE, hop0, preCount_enc]
  simp only [secondIndex, TwinLX.encWE, TwinLX.opd, hs2]
  simp [List.append_assoc]

theorem length_flatMap_preStep (W : ℕ) :
    ∀ k : ℕ, ((List.range k).flatMap (preStepVal W)).length = 20 * k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_preStep W k]
    simp [preStepVal]; omega

theorem lenE_idx (d a Q : ℕ) :
    (TwinLX.encLEs ((es (RecordTerminalIndex.width d a) d Q).map Refined.LX.LE.e)).length =
      20 * d + 184 := by
  rw [← idxEnc_out d a Q, List.length_append, List.length_append, List.length_append,
    List.length_append, length_flatMap_preStep, List.length_map, List.length_map, List.length_map]
  have : enAtoms.length = 28 := rfl
  have : sec1Atoms.length = 68 := rfl
  have : sec2Atoms.length = 84 := rfl
  simp only [List.length_cons, List.length_nil]; omega

theorem preStep_pt (d a Q k : ℕ) (hk : k < d) :
    PT preStepP (iEnv d a Q ++ [(k : ℤ)]) (fun _ => True)
      (preStepVal (RecordTerminalIndex.width d a) k) 41 (Bi d a Q) := by
  have h1 : PT (outs preStepAtoms) (iEnv d a Q ++ [(k : ℤ)] ++ [((k + 3 : ℕ) : ℤ)]) (fun _ => True)
      (preStepVal (RecordTerminalIndex.width d a) k) 40 (Bi d a Q) := by
    refine pt_mono (pt_eq (pt_outs preStepAtoms (allWS_of_bool (k := 9) (by decide)))
      (preStep_out d a Q k)) (by decide) ?_
    have : argsLmax preStepAtoms ≤ 24 := argsLmax_of_bool (by decide)
    unfold Bi; omega
  unfold preStepP
  exact pt_bind .add (.var 7) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((k + 3 : ℕ) : ℤ)) (by simp [iEnv, Atom.ev, Op.app]) h1
    (fun Z _ hB _ _ _ _ => bi_natAbs hB (by omega))

theorem idxEnc_pt (d a Q : ℕ) :
    PT idxEncP [(d : ℤ), (a : ℤ), (Q : ℤ)] (fun _ => True)
      (TwinLX.encLEs ((es (RecordTerminalIndex.width d a) d Q).map Refined.LX.LE.e))
      (43 * d + 374) (Bi d a Q) := by
  have hS := stableM_true
  have h0 := pt_outs (L := iEnv d a Q) (Q := fun _ => True) [.lit 1, .lit 0, .lit 0, .lit 0]
    (by simp [Atom.WS])
  have hloop := pt_loop (L := iEnv d a Q) (Q := fun _ => True) (.var 0) (by simp [Atom.WS]) rfl
    (C := d) (by simp [iEnv, Atom.ev]) hS (body := preStepP)
    (by
      refine ⟨by simp [Atom.WS], by simp [Atom.WS], outs_ws preStepAtoms (allWS_of_bool (k := 9) (by decide))⟩)
    (preStepVal (RecordTerminalIndex.width d a)) (fun _ => 41) (Bi d a Q)
    (fun k hk => preStep_pt d a Q k hk)
  have he := pt_outs (L := iEnv d a Q) (Q := fun _ => True) enAtoms (allWS_of_bool (k := 7) (by decide))
  have hs1 := pt_outs (L := iEnv d a Q) (Q := fun _ => True) sec1Atoms (allWS_of_bool (k := 7) (by decide))
  have hs2 := pt_outs (L := iEnv d a Q) (Q := fun _ => True) sec2Atoms (allWS_of_bool (k := 7) (by decide))
  have hbody : PT idxEncBody (iEnv d a Q) (fun _ => True)
      (TwinLX.encLEs ((es (RecordTerminalIndex.width d a) d Q).map Refined.LX.LE.e))
      (43 * d + 370) (Bi d a Q) := by
    refine pt_mono (pt_eq (pt_seq hS h0 (pt_seq hS hloop (pt_seq hS he (pt_seq hS hs1 hs2)))) ?_) ?_ ?_
    · simpa [Atom.ev] using idxEnc_out d a Q
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have : enAtoms.length = 28 := rfl
      have : sec1Atoms.length = 68 := rfl
      have : sec2Atoms.length = 84 := rfl
      simp only [List.length_cons, List.length_nil] at *
      omega
    · have : argsLmax [.lit 1, .lit 0, .lit 0, .lit 0] ≤ 24 := argsLmax_of_bool (by decide)
      have : argsLmax enAtoms ≤ 24 := argsLmax_of_bool (by decide)
      have : argsLmax sec1Atoms ≤ 24 := argsLmax_of_bool (by decide)
      have : argsLmax sec2Atoms ≤ 24 := argsLmax_of_bool (by decide)
      unfold Bi; omega
  unfold idxEncP
  have htop :=
    pt_bind .mul (.var 1) (.lit 40) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((40 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
      (pt_bind .add (.var 3) (.lit 81) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((40 * a + 81 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
        (pt_bind .add (.var 0) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
          (x := ((d + 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
          (pt_bind .mul (.var 0) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
            (x := ((2 * d : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) hbody
            (fun Z _ hB _ _ _ _ => bi_natAbs hB (by omega)))
          (fun Z _ hB _ _ _ _ => bi_natAbs hB (by omega)))
        (fun Z _ hB _ _ _ _ => bi_natAbs hB (by omega)))
      (fun Z _ hB _ _ _ _ => bi_natAbs hB (by omega))
  exact pt_mono htop (by omega) le_rfl

/-! ## `idxGates_twin` -/

/-- Environment after the three binds of `idxGatesP`. -/
abbrev gEnv (d a Q W n : ℕ) : List ℤ :=
  [(d : ℤ), (a : ℤ), (Q : ℤ)] ++ [((40 * a : ℕ) : ℤ)] ++ [(W : ℤ)] ++ [(n : ℤ)]

theorem idxGates_twin_of (hwc : type_of% @GateTwin.wcircLets_twin) :
    ∃ (T : LProg) (c : ℕ), ∀ (d a Q : ℕ),
      IsTwin T 3 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ)])
        (fun _ _ => TwinRC.encGtL (RecordTerminalIndex.gates d a Q))
        (fun _ => c * (d + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + c) := by
  obtain ⟨TWC, C1, hWC⟩ := hwc
  set A := C1 * 188 * 6889 with hA
  refine ⟨idxGatesP TWC, 2000 + A + 24 + C1, fun d a Q => ?_⟩
  set W := RecordTerminalIndex.width d a with hWd
  set n := source d with hn
  set esI := es W d Q with hesI
  set E := TwinLX.encLEs (esI.map Refined.LX.LE.e) with hE0
  set Bt := Bi d a Q + C1 with hBt
  have hok : LetsOK esI n := ok_idx d a Q
  have hW1 : 1 ≤ W := idx_width_pos d a
  have hEn : E.length = 20 * d + 184 := lenE_idx d a Q
  have h2 : ∀ aE : ℕ, PT (TWC.call 4 9 [.var 4, .var 5, .var 8, .var 6])
      (eMat (gEnv d a Q W n) E.length aE)
      (fun mm => True ∧ HeapAt mm aE E)
      (TwinRC.encGtL (RecordTerminalIndex.gates d a Q))
      (C1 * (n + E.length + 1) * (W + 1) ^ 2) Bt := fun aE => by
    refine pt_mono (pt_call (L := eMat (gEnv d a Q W n) E.length aE)
      (Q := fun mm => True ∧ HeapAt mm aE E) (hWC W n esI aE)
      [.var 4, .var 5, .var 8, .var 6] rfl (by simp [Atom.WS])
      (fun mm hq => ⟨by simp [argVals, Atom.ev, hE0], hq.2, hok, hW1⟩)
      (fun _ _ => rfl)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]
  have h1 : PT (matP 6 (shiftP (idxEncP.call 3 6 [.var 0, .var 1, .var 2]) 6 1)
      (TWC.call 4 9 [.var 4, .var 5, .var 8, .var 6]))
      (gEnv d a Q W n) (fun _ => True)
      (TwinRC.encGtL (RecordTerminalIndex.gates d a Q))
      (43 * d + 374 + 7 * E.length + C1 * (n + E.length + 1) * (W + 1) ^ 2 + 10) Bt := by
    refine pt_mono (pt_mat (L := gEnv d a Q W n) hmono_true
      (pt_callP (L := gEnv d a Q W n) (idxEnc_pt d a Q) [.var 0, .var 1, .var 2] rfl
        (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial)) h2) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]
  have h0 : PT (idxGatesP TWC) [(d : ℤ), (a : ℤ), (Q : ℤ)] (fun _ => True)
      (TwinRC.encGtL (RecordTerminalIndex.gates d a Q))
      (1 + (1 + (1 + (43 * d + 374 + 7 * E.length + C1 * (n + E.length + 1) * (W + 1) ^ 2 + 10)))) Bt := by
    unfold idxGatesP
    exact pt_bind .mul (.var 1) (.lit 40) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((40 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
      (pt_bind .add (.var 3) (.lit 82) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (W : ℤ)) (by simp [Atom.ev, Op.app, hWd, idx_width_eq])
        (pt_bind .add (.var 0) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
          (x := (n : ℤ)) (by simp [Atom.ev, Op.app, hn, source]) h1
          (fun Z _ hBZ _ _ _ _ => bi_natAbs (d := d) (a := a) (Q := Q) (by omega)
            (by rw [hn]; unfold source; omega)))
        (fun Z _ hBZ _ _ _ _ => bi_natAbs (d := d) (a := a) (Q := Q) (by omega)
          (by rw [hWd, idx_width_eq]; omega)))
      (fun Z _ hBZ _ _ _ _ => bi_natAbs (d := d) (a := a) (Q := Q) (by omega) (by omega))
  rw [hEn] at h0
  have hX := idx_width_sq d a
  have hCW : C1 * (n + (20 * d + 184) + 1) * (W + 1) ^ 2 ≤ A * (d + 1) * (a + 1) ^ 2 := by
    have k1 : n + (20 * d + 184) + 1 ≤ 188 * (d + 1) := by rw [hn]; unfold source; omega
    calc C1 * (n + (20 * d + 184) + 1) * (W + 1) ^ 2
        ≤ C1 * (188 * (d + 1)) * (6889 * (a + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ k1) hX
      _ = A * (d + 1) * (a + 1) ^ 2 := by rw [hA]; ring
  have h1sq : 1 ≤ (a + 1) ^ 2 := by nlinarith
  have hd1 : d + 1 ≤ (d + 1) * (a + 1) ^ 2 := Nat.le_mul_of_pos_right _ h1sq
  refine pt_true (pt_mono h0 ?_ ?_)
  · have hsum : (2000 + A + 24 + C1) * (d + 1) * (a + 1) ^ 2 =
        2000 * ((d + 1) * (a + 1) ^ 2) + A * (d + 1) * (a + 1) ^ 2 + (24 + C1) * ((d + 1) * (a + 1) ^ 2) := by
      ring
    rw [hsum]
    omega
  · rw [hBt, Bi]; omega

/-! ## `idxRegs_twin` -/

theorem idxRegs_lpo_eq (hpm : type_of% @GateTwin.lletsProg_map_e)
    (hrm : type_of% @GateTwin.lletsReg_map_e) (hwm : type_of% @GateTwin.lwout_map_w)
    (W n : ℕ) (esL : List WExp) (u : ℕ) :
    ((List.range W).map fun t => (u, t)).map (TwinLX.lpo W n (esL.map Refined.LX.LE.e)) =
      wout W n (letsProg n esL) (letsReg n esL u) := by
  rw [List.map_map]
  conv_rhs => rw [← map_range_getD (wout W n (letsProg n esL) (letsReg n esL u)), wout_len]
  refine List.map_congr_left (fun t _ => ?_)
  simp only [Function.comp, TwinLX.lpo]
  rw [hpm, hrm, hwm]

/-- Environment after the four binds of `idxRegsP`. -/
abbrev rEnv (d a Q i W n u : ℕ) : List ℤ :=
  [(d : ℤ), (a : ℤ), (Q : ℤ), (i : ℤ)] ++ [((40 * a : ℕ) : ℤ)] ++ [(W : ℤ)] ++ [(n : ℤ)] ++ [(u : ℤ)]

theorem idxRegs_twin_of (hlo : TwinLX.lprogOut_twin_statement)
    (hpm : type_of% @GateTwin.lletsProg_map_e) (hrm : type_of% @GateTwin.lletsReg_map_e)
    (hom : type_of% @GateTwin.lletsOK_map_e) (hwm : type_of% @GateTwin.lwout_map_w) :
    ∃ (T : LProg) (c : ℕ), ∀ (d a Q i : ℕ), i < 3 →
      IsTwin T 4 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ), (i : ℤ)])
        (fun _ _ => encL (RecordTerminalIndex.regs d a Q i))
        (fun _ => c * (d + a + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + c) := by
  obtain ⟨TLO, C3, hLO⟩ := hlo
  set A := C3 * 270 * 6889 with hA
  refine ⟨idxRegsP TLO, 4000 + A + 24 + C3, fun d a Q i hi => ?_⟩
  set W := RecordTerminalIndex.width d a with hWd
  set n := source d with hn
  set u := n + i with hu
  set esI := es W d Q with hesI
  set xsI := esI.map Refined.LX.LE.e with hxsI
  set E := TwinLX.encLEs xsI with hE0
  set o := (List.range W).map fun t => (u, t) with ho
  set O := TwinRC.encPr o with hO
  set Bt := Bi d a Q + C3 with hBt
  have hok : LetsOK esI n := ok_idx d a Q
  have hW1 : 1 ≤ W := idx_width_pos d a
  have hEn : E.length = 20 * d + 184 := lenE_idx d a Q
  have hol : o.length = W := by simp [ho]
  have hOl : O.length = 2 * W := by
    rw [hO, ← hol]
    induction o with
    | nil => rfl
    | cons q o ih => simp only [TwinRC.encPr, List.flatMap_cons, List.length_append] at ih ⊢; simp at ih ⊢; omega
  have hval : encL (o.map (TwinLX.lpo W n xsI)) = encL (RecordTerminalIndex.regs d a Q i) :=
    congrArg encL (idxRegs_lpo_eq hpm hrm hwm W n esI u)
  -- step 2: output wires
  have h2 : ∀ aE aO : ℕ, PT (TLO.call 6 14 [.var 5, .var 6, .var 10, .var 8, .var 13, .var 5])
      (eMat (eMat (rEnv d a Q i W n u) E.length aE) O.length aO)
      (fun mm => (True ∧ HeapAt mm aE E) ∧ HeapAt mm aO O)
      (encL (RecordTerminalIndex.regs d a Q i))
      (C3 * (n + E.length + o.length + 1) * (W + 1) ^ 2) Bt := fun aE aO => by
    refine pt_mono (pt_call (L := eMat (eMat (rEnv d a Q i W n u) E.length aE) O.length aO)
      (Q := fun mm => (True ∧ HeapAt mm aE E) ∧ HeapAt mm aO O)
      (hLO W n xsI o aE aO) [.var 5, .var 6, .var 10, .var 8, .var 13, .var 5] rfl
      (by simp [Atom.WS])
      (fun mm hq => ⟨by simp [argVals, Atom.ev, hol, hE0], hq.1.2, hq.2, (hom esI n).2 hok, hW1,
        fun q hq' => by
          rw [ho, List.mem_map] at hq'
          obtain ⟨t, ht, rfl⟩ := hq'
          exact ⟨by simp [hxsI, hesI, es, hu]; omega, by simpa using ht⟩⟩)
      (fun _ _ => hval)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]
  -- step 1: pairs to heap
  have h1 : ∀ aE : ℕ, PT (matP 11 (shiftP (toP.call 2 11 [.var 5, .var 7]) 11 1)
      (TLO.call 6 14 [.var 5, .var 6, .var 10, .var 8, .var 13, .var 5]))
      (eMat (rEnv d a Q i W n u) E.length aE)
      (fun mm => True ∧ HeapAt mm aE E)
      (encL (RecordTerminalIndex.regs d a Q i))
      (6 * W + 2 + 7 * O.length + C3 * (n + E.length + o.length + 1) * (W + 1) ^ 2 + 10) Bt := fun aE => by
    refine pt_mono (pt_mat (L := eMat (rEnv d a Q i W n u) E.length aE)
      (hmono_and hmono_true (hmono_heapAt _ _))
      (pt_callP (L := eMat (rEnv d a Q i W n u) E.length aE)
        (to_pt (hmono_and hmono_true (hmono_heapAt aE E)).stableM W u) [.var 5, .var 7] rfl
        (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ h => h))
      (fun aO => h2 aE aO)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]
  -- step 0
  have h0 : PT (idxRegsP TLO) [(d : ℤ), (a : ℤ), (Q : ℤ), (i : ℤ)] (fun _ => True)
      (encL (RecordTerminalIndex.regs d a Q i))
      (1 + (1 + (1 + (1 + (43 * d + 374 + 7 * E.length +
        (6 * W + 2 + 7 * O.length + C3 * (n + E.length + o.length + 1) * (W + 1) ^ 2 + 10) + 10))))) Bt := by
    have hm : PT (matP 8 (shiftP (idxEncP.call 3 8 [.var 0, .var 1, .var 2]) 8 1)
        (matP 11 (shiftP (toP.call 2 11 [.var 5, .var 7]) 11 1)
          (TLO.call 6 14 [.var 5, .var 6, .var 10, .var 8, .var 13, .var 5])))
        (rEnv d a Q i W n u) (fun _ => True)
        (encL (RecordTerminalIndex.regs d a Q i))
        (43 * d + 374 + 7 * E.length +
          (6 * W + 2 + 7 * O.length + C3 * (n + E.length + o.length + 1) * (W + 1) ^ 2 + 10) + 10) Bt := by
      refine pt_mono (pt_mat (L := rEnv d a Q i W n u) hmono_true
        (pt_callP (L := rEnv d a Q i W n u) (idxEnc_pt d a Q) [.var 0, .var 1, .var 2] rfl
          (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial)) h1) le_rfl ?_
      simp [argsLmax, Atom.lmax, hBt]
    unfold idxRegsP
    exact pt_bind .mul (.var 1) (.lit 40) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((40 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
      (pt_bind .add (.var 4) (.lit 82) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (W : ℤ)) (by simp [Atom.ev, Op.app, hWd, idx_width_eq])
        (pt_bind .add (.var 0) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
          (x := (n : ℤ)) (by simp [Atom.ev, Op.app, hn, source])
          (pt_bind .add (.var 6) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS])
            (x := (u : ℤ)) (by simp [Atom.ev, Op.app, hu]) hm
            (fun Z _ hBZ _ _ _ _ => bi_natAbs (d := d) (a := a) (Q := Q) (by omega)
              (by rw [hu, hn]; unfold source; omega)))
          (fun Z _ hBZ _ _ _ _ => bi_natAbs (d := d) (a := a) (Q := Q) (by omega)
            (by rw [hn]; unfold source; omega)))
        (fun Z _ hBZ _ _ _ _ => bi_natAbs (d := d) (a := a) (Q := Q) (by omega)
          (by rw [hWd, idx_width_eq]; omega)))
      (fun Z _ hBZ _ _ _ _ => bi_natAbs (d := d) (a := a) (Q := Q) (by omega) (by omega))
  rw [hEn, hOl, hol] at h0
  have hX := idx_width_sq d a
  have hWle : W ≤ 82 * (a + 1) := by rw [hWd, idx_width_eq]; omega
  have hLO' : C3 * (n + (20 * d + 184) + W + 1) * (W + 1) ^ 2 ≤ A * (d + a + 1) * (a + 1) ^ 2 := by
    have k1 : n + (20 * d + 184) + W + 1 ≤ 270 * (d + a + 1) := by
      rw [hn, hWd, idx_width_eq]; unfold source; omega
    calc C3 * (n + (20 * d + 184) + W + 1) * (W + 1) ^ 2
        ≤ C3 * (270 * (d + a + 1)) * (6889 * (a + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ k1) hX
      _ = A * (d + a + 1) * (a + 1) ^ 2 := by rw [hA]; ring
  have h1sq : 1 ≤ (a + 1) ^ 2 := by nlinarith
  have hda1 : d + a + 1 ≤ (d + a + 1) * (a + 1) ^ 2 := Nat.le_mul_of_pos_right _ h1sq
  refine pt_true (pt_mono h0 ?_ ?_)
  · have hsum : (4000 + A + 24 + C3) * (d + a + 1) * (a + 1) ^ 2 =
        4000 * ((d + a + 1) * (a + 1) ^ 2) + A * (d + a + 1) * (a + 1) ^ 2 +
          (24 + C3) * ((d + a + 1) * (a + 1) ^ 2) := by ring
    rw [hsum]
    omega
  · rw [hBt, Bi]; omega

end W5br

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
