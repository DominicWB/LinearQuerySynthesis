import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircR
set_option autoImplicit false

/-!
`cP_twin`: `cP` writes the gates of every instruction (`gateF` at `kk j`, on the final words `rdf`),
reading the first free wires and the words from the heap and calling the gate sub-programs; the
bound `kEnd = 2 kk len + 8` of every wire is passed to them.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

attribute [local simp] LProg.run LProg.work LProg.Fits Atom.ev Op.app List.cons_append
  List.nil_append List.getD_cons_succ List.getD_cons_zero Int.natAbs_natCast outs toNat_add_cast toNat_add_mul4

section CPass

variable (W nIn : ℕ) (prog : List LIns) (a aK aR : ℕ)

theorem kk_mono {j j' : ℕ} (h : j ≤ j') (h' : j' ≤ prog.length) : kk W nIn prog j ≤ kk W nIn prog j' := by
  induction j' with
  | zero => rw [Nat.le_zero.1 h]
  | succ j' ih =>
    rcases Nat.lt_or_ge j (j' + 1) with h1 | h1
    · rw [kk_succ' W nIn prog (by omega)]; have := ih (by omega) (by omega); omega
    · rw [show j = j' + 1 by omega]

/-- **A row of the table of words**: the word of register `i`. -/
theorem heapAt_row (hW : 1 ≤ W) {m : Mem}
    (hR : HeapAt m aR (encL ((List.range ((nIn + prog.length) * W)).map (RT W nIn prog))))
    {i : ℕ} (hi : i < nIn + prog.length) :
    HeapAt m (aR + i * W) (encL ((List.range W).map (rdf W nIn prog i))) := by
  have hiW : i * W + W ≤ (nIn + prog.length) * W := by
    have := Nat.mul_le_mul_right W (show i + 1 ≤ nIn + prog.length by omega); rwa [Nat.add_mul, one_mul] at this
  refine ⟨?_, fun x hx => ?_⟩
  · have := hR.1; simp [encL] at this ⊢; omega
  · simp only [encL, List.length_map, List.length_range] at hx
    have := hR.2 (i * W + x) (by simp [encL]; omega)
    rw [← Nat.add_assoc] at this
    rw [this]
    simp [encL, List.getD_eq_getElem?_getD, hx, show i * W + x < (nIn + prog.length) * W by omega,
      RT_eq W nIn prog hW i hx]

/-- The words as lists. -/
def Rrow (r : ℕ) : List ℕ := (List.range W).map (rdf W nIn prog r)

theorem length_Rrow (r : ℕ) : (Rrow W nIn prog r).length = W := by simp [Rrow]

theorem getD_Rrow (r : ℕ) {b : ℕ} (hb : b < W) : (Rrow W nIn prog r).getD b 0 = rdf W nIn prog r b := by
  simp [Rrow, List.getD_eq_getElem?_getD, hb]

/-- `gateF` reads only the bits below `W`. -/
theorem gateF_congr {W z0 z1 k : ℕ} {rd rd' : ℕ → ℕ → ℕ} (hW : 1 ≤ W) (h : ∀ i b, b < W → rd i b = rd' i b)
    (ins : LIns) : gateF W z0 z1 k rd ins = gateF W z0 z1 k rd' ins := by
  rcases ins with (c | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, c⟩) | ⟨c, i, j⟩ | ⟨i, s⟩
  · rfl
  · simp only [gateF]
    refine List.flatMap_congr fun b hb => ?_
    rw [List.mem_range] at hb; rw [h i b hb, h j b hb]
  · simp only [gateF]
    congr 1
    · refine List.map_congr_left fun b hb => ?_
      rw [List.mem_range] at hb; rw [h j b hb]
    · refine List.flatMap_congr fun b hb => ?_
      rw [List.mem_range] at hb; rw [h i b hb]
  · simp only [gateF]
    refine List.flatMap_congr fun t ht => ?_
    rw [List.mem_range] at ht
    simp only [mstepF]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [List.mem_range] at hx; rw [h i x (by omega), h j t ht]
  · rfl
  · simp only [gateF]
    refine List.flatMap_congr fun b hb => ?_
    rw [List.mem_range] at hb; rw [h i b hb, h j b hb, h c 0 (by omega)]
  · rfl

/-- **The gates of instruction `j`** on the rows of the table of words. -/
theorem gate_rows (hW : 1 ≤ W) (k : ℕ) (ins : LIns) :
    gateF W (nIn * W) (nIn * W + 1) k (rdf W nIn prog) ins =
      (lcompIns W (nIn * W) (nIn * W + 1) k (Rrow W nIn prog) ins).1 := by
  rw [gate_eq (length_Rrow W nIn prog) hW]
  exact gateF_congr hW (fun i b hb => (getD_Rrow W nIn prog i hb).symm) ins

/-- The bound of every wire. -/
def kE : ℕ := kk W nIn prog prog.length + kk W nIn prog prog.length + 8

/-- The parameters of the loop of `cP`. -/
def cEnv : List ℤ :=
  [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ), (aR : ℤ), ((aK + prog.length : ℕ) : ℤ),
    ((kk W nIn prog prog.length : ℕ) : ℤ), ((kk W nIn prog prog.length + kk W nIn prog prog.length : ℕ) : ℤ),
    ((kE W nIn prog : ℕ) : ℤ), ((nIn * W : ℕ) : ℤ), ((nIn * W + 1 : ℕ) : ℤ)]

/-- The tables `cP` reads. -/
def CHeap (m : Mem) : Prop :=
  RHeap W nIn prog a aK m ∧ HeapAt m aR (encL ((List.range ((nIn + prog.length) * W)).map (RT W nIn prog)))

/-- The parameters of the dispatch of instruction `j`. -/
def cEnv2 (j : ℕ) (ins : LIns) : List ℤ :=
  cEnv W nIn prog a aK aR ++ [(j : ℤ), 4 * (j : ℤ), (a : ℤ) + 4 * (j : ℤ), (encLI ins).getD 0 0,
    (a : ℤ) + 4 * (j : ℤ) + 1, (encLI ins).getD 1 0, (a : ℤ) + 4 * (j : ℤ) + 2, (encLI ins).getD 2 0,
    (a : ℤ) + 4 * (j : ℤ) + 3, (encLI ins).getD 3 0, (aK : ℤ) + (j : ℤ), ((kk W nIn prog j : ℕ) : ℤ)]

theorem cBody_eq {m : Mem} (hm : CHeap W nIn prog a aK aR m) {j : ℕ} (hj : j < prog.length) :
    cBody.run (cEnv W nIn prog a aK aR ++ [(j : ℤ)]) m = cIns.run (cEnv2 W nIn prog a aK aR j (prog.getD j dI)) m ∧
      cBody.work (cEnv W nIn prog a aK aR ++ [(j : ℤ)]) m =
        16 + cIns.work (cEnv2 W nIn prog a aK aR j (prog.getD j dI)) m ∧
      ∀ Z, m.heap.length < 2 ^ Z → cIns.Fits Z (cEnv2 W nIn prog a aK aR j (prog.getD j dI)) m →
        cBody.Fits Z (cEnv W nIn prog a aK aR ++ [(j : ℤ)]) m := by
  obtain ⟨⟨hH, hK⟩, hR⟩ := hm
  obtain ⟨hf0, hr0⟩ := encLIs_read hH hj (f := 0) (by omega)
  obtain ⟨hf1, hr1⟩ := encLIs_read hH hj (f := 1) (by omega)
  obtain ⟨hf2, hr2⟩ := encLIs_read hH hj (f := 2) (by omega)
  obtain ⟨hf3, hr3⟩ := encLIs_read hH hj (f := 3) (by omega)
  simp only [Nat.add_zero] at hf0 hr0
  have hKl : ((List.range (prog.length + 1)).map (kk W nIn prog)).length = prog.length + 1 := by simp
  obtain ⟨hk0, hk0'⟩ := heap_read hK (j := j) (by rw [hKl]; omega)
  have hgk : ((List.range (prog.length + 1)).map (kk W nIn prog)).getD j 0 = kk W nIn prog j := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_range (show j < prog.length + 1 by omega)]
  rw [hgk] at hk0'
  have ea1 : ((a : ℤ) + 4 * (j : ℤ) + 1).toNat = a + 4 * j + 1 := by omega
  have ea2 : ((a : ℤ) + 4 * (j : ℤ) + 2).toNat = a + 4 * j + 2 := by omega
  have ea3 : ((a : ℤ) + 4 * (j : ℤ) + 3).toNat = a + 4 * j + 3 := by omega
  refine ⟨?_, ?_, fun Z hH' hF => ?_⟩
  · simp only [cBody, LProg.run, Atom.ev, Op.app, cEnv, cEnv2, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_add_mul4, toNat_add_cast, ea1, ea2, ea3, hr0, hr1, hr2, hr3,
      hk0']
  · simp only [cBody, LProg.work, Atom.ev, Op.app, cEnv, cEnv2, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_add_mul4, toNat_add_cast, ea1, ea2, ea3, hr0, hr1, hr2, hr3,
      hk0']
    omega
  · have hZ0 : Z ≠ 0 := by rintro rfl; omega
    simp only [cEnv2, cEnv] at hF
    simp only [cBody]
    generalize cIns = C at hF ⊢
    simp only [LProg.Fits, Atom.ev, Op.app, cEnv, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_add_mul4, toNat_add_cast, ea1, ea2, ea3, hr0, hr1, hr2, hr3,
      hk0']
    (repeat' apply And.intro) <;> first | exact hF | omega

theorem envB6 {Z : ℕ} {x0 x1 x2 x3 x4 x5 : ℕ} (h0 : x0 < 2 ^ Z) (h1 : x1 < 2 ^ Z) (h2 : x2 < 2 ^ Z)
    (h3 : x3 < 2 ^ Z) (h4 : x4 < 2 ^ Z) (h5 : x5 < 2 ^ Z) : EnvB Z (addPs x0 x1 x2 x3 x4 x5) := by
  intro x hx
  simp only [addPs, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa

/-- The work bound of one instruction. -/
def cWb : ℕ := 140 * ((W + 1) * (W + 1))

set_option maxHeartbeats 2000000 in
theorem cIns_spec (hW : 1 ≤ W) (hwf : LWWF nIn prog) {m : Mem} (hm : CHeap W nIn prog a aK aR m) {j : ℕ}
    (hj : j < prog.length) :
    (cIns.run (cEnv2 W nIn prog a aK aR j (prog.getD j dI)) m).buf = m.buf ++
        encGtL (gateF W (nIn * W) (nIn * W + 1) (kk W nIn prog j) (rdf W nIn prog) (prog.getD j dI)) ∧
      cIns.work (cEnv2 W nIn prog a aK aR j (prog.getD j dI)) m ≤ cWb W ∧
      ∀ Z, 8 ≤ Z → kE W nIn prog < 2 ^ Z → W < 2 ^ Z → MemB Z m → m.buf.length + cWb W < 2 ^ Z →
        m.heap.length + cWb W < 2 ^ Z → cIns.Fits Z (cEnv2 W nIn prog a aK aR j (prog.getD j dI)) m := by
  obtain ⟨⟨hH, hK⟩, hR⟩ := hm
  have hreads : (prog.getD j dI).Reads (nIn + j) := by
    have := hwf j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hks := kk_succ' W nIn prog hj
  have hkl := kk_mono W nIn prog (show j + 1 ≤ prog.length by omega) le_rfl
  have hk0 := kk_mono W nIn prog (Nat.zero_le j) hj.le
  rw [kk_zero] at hk0
  have hkE : kE W nIn prog = kk W nIn prog prog.length + kk W nIn prog prog.length + 8 := rfl
  have hWb : cWb W = 140 * ((W + 1) * (W + 1)) := rfl
  have hWW : W ≤ W * W := Nat.le_mul_self W
  have hcw : 40 + W * 100 + W * (19 + W * 96) ≤ cWb W := by rw [hWb]; nlinarith
  have hrow : ∀ r, r < nIn + j → HeapAt m (aR + r * W) (encL (Rrow W nIn prog r)) :=
    fun r hr => heapAt_row W nIn prog aR hW hR (by omega)
  have hrowl : ∀ r, r < nIn + j → aR + r * W + W ≤ m.heap.length := fun r hr => by
    have := (hrow r hr).1; simp [encL, Rrow] at this; omega
  have hcast : ∀ r : ℕ, ((aR : ℤ) + (r : ℤ) * (W : ℤ)) = ((aR + r * W : ℕ) : ℤ) := fun r => by push_cast; ring
  obtain ⟨hf1, hr1⟩ := encLIs_read hH hj (f := 1) (by omega)
  generalize prog.getD j dI = ins at hreads hks hr1
  rcases ins with (c | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, c⟩) | ⟨c, i, i'⟩ | ⟨i, s⟩ <;>
    simp only [lenF, LIns.Reads, WIns.Reads] at hks hreads
  · -- cst
    refine ⟨?_, ?_, fun Z hZ hkZ hWZ hM h1 h2 => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]
      rw [run_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        rw [(cstT_twin c W).run _ m rfl rfl]; rfl
      all_goals simp [Atom.WS]
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]
      rw [work_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        have := (cstT_twin c W).work [c, (W : ℤ)] m rfl rfl
        nlinarith
      all_goals simp [Atom.WS]
    · have hZ0 : Z ≠ 0 := by omega
      have hc : c.natAbs < 2 ^ Z := by
        have := getD_lt_of hM.2.1 (a + 4 * j + 1); rw [hr1] at this; simpa [encLI, encWI] using this
      simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI, hZ0]
      rw [fits_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        refine ((cstT_twin c W).fits Z _ m rfl rfl hZ ?_ hM (by nlinarith) (by nlinarith)).1
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact hc
        · simpa using hWZ
      all_goals simp [Atom.WS]
  · -- add
    have hi : i < nIn + j := hreads.1
    have hi' : i' < nIn + j := hreads.2
    have hpre : AddPre (kk W nIn prog j) (aR + i * W) (aR + i' * W) (nIn * W) W (kE W nIn prog)
        (Rrow W nIn prog i) (Rrow W nIn prog i') m :=
      ⟨hrow i hi, hrow i' hi', length_Rrow W nIn prog i, length_Rrow W nIn prog i', by omega, by omega⟩
    have hT := addT_twin (kk W nIn prog j) (aR + i * W) (aR + i' * W) (nIn * W) W (kE W nIn prog)
      (Rrow W nIn prog i) (Rrow W nIn prog i')
    have hr := hT.run _ m rfl ⟨rfl, hpre⟩
    have hw := hT.work _ m rfl ⟨rfl, hpre⟩
    simp only [addPs] at hr hw
    push_cast at hr hw
    refine ⟨?_, ?_, fun Z hZ hkZ hWZ hM h1 h2 => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]
      rw [run_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        rw [hr, gate_rows W nIn prog hW]
        rfl
      all_goals simp [Atom.WS]
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]
      rw [work_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        omega
      all_goals simp [Atom.WS]
    · have hZ0 : Z ≠ 0 := by omega
      have hl1 := hrowl i hi
      have hl2 := hrowl i' hi'
      have hf := (hT.fits Z _ m rfl ⟨rfl, hpre⟩ hZ (envB6 (by omega) (by omega) (by omega) (by omega) hWZ hkZ) hM
        (by omega) (by omega)).1
      simp only [addPs] at hf
      push_cast at hf
      have c1 := hcast i
      have c2 := hcast i'
      simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI, hZ0]
      rw [fits_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        (repeat' apply And.intro) <;> first | exact hf | fits_close
      all_goals simp [Atom.WS]
  · -- sub
    have hi : i < nIn + j := hreads.1
    have hi' : i' < nIn + j := hreads.2
    have hpre : SubPre (kk W nIn prog j) (aR + i * W) (aR + i' * W) (nIn * W + 1) W (kE W nIn prog)
        (Rrow W nIn prog i) (Rrow W nIn prog i') m :=
      ⟨hrow i hi, hrow i' hi', length_Rrow W nIn prog i, length_Rrow W nIn prog i', by omega, by omega⟩
    have hT := subT_twin (kk W nIn prog j) (aR + i * W) (aR + i' * W) (nIn * W + 1) W (kE W nIn prog)
      (Rrow W nIn prog i) (Rrow W nIn prog i')
    have hr := hT.run _ m rfl ⟨rfl, hpre⟩
    have hw := hT.work _ m rfl ⟨rfl, hpre⟩
    simp only [addPs] at hr hw
    push_cast at hr hw
    refine ⟨?_, ?_, fun Z hZ hkZ hWZ hM h1 h2 => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]
      rw [run_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        rw [hr, gate_rows W nIn prog hW]
        rfl
      all_goals simp [Atom.WS]
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]
      rw [work_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        omega
      all_goals simp [Atom.WS]
    · have hZ0 : Z ≠ 0 := by omega
      have hl1 := hrowl i hi
      have hl2 := hrowl i' hi'
      have hf := (hT.fits Z _ m rfl ⟨rfl, hpre⟩ hZ (envB6 (by omega) (by omega) (by omega) (by omega) hWZ hkZ) hM
        (by omega) (by omega)).1
      simp only [addPs] at hf
      push_cast at hf
      have c1 := hcast i
      have c2 := hcast i'
      simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI, hZ0]
      rw [fits_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        (repeat' apply And.intro) <;> first | exact hf.1 | exact hf.2 | fits_close
      all_goals simp [Atom.WS]
  · -- mul
    have hi : i < nIn + j := hreads.1
    have hi' : i' < nIn + j := hreads.2
    have hpre : MulPre (kk W nIn prog j) (aR + i * W) (aR + i' * W) (nIn * W) W (kE W nIn prog)
        (Rrow W nIn prog i) (Rrow W nIn prog i') m :=
      ⟨hrow i hi, hrow i' hi', length_Rrow W nIn prog i, length_Rrow W nIn prog i', by omega, by omega⟩
    have hT := mulT_twin (kk W nIn prog j) (aR + i * W) (aR + i' * W) (nIn * W) W (kE W nIn prog)
      (Rrow W nIn prog i) (Rrow W nIn prog i')
    have hr := hT.run _ m rfl ⟨rfl, hpre⟩
    have hw := hT.work _ m rfl ⟨rfl, hpre⟩
    simp only [addPs] at hr hw
    push_cast at hr hw
    refine ⟨?_, ?_, fun Z hZ hkZ hWZ hM h1 h2 => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]
      rw [run_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        rw [hr, gate_rows W nIn prog hW]
        rfl
      all_goals simp [Atom.WS]
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]
      rw [work_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        omega
      all_goals simp [Atom.WS]
    · have hZ0 : Z ≠ 0 := by omega
      have hl1 := hrowl i hi
      have hl2 := hrowl i' hi'
      have hf := (hT.fits Z _ m rfl ⟨rfl, hpre⟩ hZ (envB6 (by omega) (by omega) (by omega) (by omega) hWZ hkZ) hM
        (by omega) (by omega)).1
      simp only [addPs] at hf
      push_cast at hf
      have c1 := hcast i
      have c2 := hcast i'
      simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI, hZ0]
      rw [fits_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        (repeat' apply And.intro) <;> first | exact hf | fits_close
      all_goals simp [Atom.WS]
  · -- skip
    refine ⟨?_, ?_, fun Z hZ hkZ hWZ hM h1 h2 => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI, gateF, encGtL]
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]; omega
    · have hZ0 : Z ≠ 0 := by omega
      have := hZ0
      simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, encWI]
  · -- sel
    have hc : c < nIn + j := hreads.1
    have hi : i < nIn + j := hreads.2.1
    have hi' : i' < nIn + j := hreads.2.2
    have hpre : SelPre (kk W nIn prog j) (aR + c * W) (aR + i * W) (aR + i' * W) W (kE W nIn prog)
        (Rrow W nIn prog c) (Rrow W nIn prog i) (Rrow W nIn prog i') m :=
      ⟨hrow c hc, hrow i hi, hrow i' hi', length_Rrow W nIn prog c, length_Rrow W nIn prog i,
        length_Rrow W nIn prog i', by omega⟩
    have hT := selT_twin (kk W nIn prog j) (aR + c * W) (aR + i * W) (aR + i' * W) W (kE W nIn prog)
      (Rrow W nIn prog c) (Rrow W nIn prog i) (Rrow W nIn prog i')
    have hr := hT.run _ m rfl ⟨rfl, hpre⟩
    have hw := hT.work _ m rfl ⟨rfl, hpre⟩
    simp only [addPs] at hr hw
    push_cast at hr hw
    refine ⟨?_, ?_, fun Z hZ hkZ hWZ hM h1 h2 => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI]
      rw [run_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        rw [hr, gate_rows W nIn prog hW]
        simp only [lcompIns]
        rw [selG_eq _ _ _ _ (by rw [length_Rrow, length_Rrow]), length_Rrow]
        have e0 : (Rrow W nIn prog c).getD 0 (nIn * W) = (Rrow W nIn prog c).getD 0 0 := by
          simp [Rrow, List.getD_eq_getElem?_getD, show 0 < W by omega]
        rw [e0]
        rfl
      all_goals simp [Atom.WS]
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI]
      rw [work_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        omega
      all_goals simp [Atom.WS]
    · have hZ0 : Z ≠ 0 := by omega
      have hl0 := hrowl c hc
      have hl1 := hrowl i hi
      have hl2 := hrowl i' hi'
      have hf := (hT.fits Z _ m rfl ⟨rfl, hpre⟩ hZ (envB6 (by omega) (by omega) (by omega) (by omega) hWZ hkZ) hM
        (by omega) (by omega)).1
      simp only [addPs] at hf
      push_cast at hf
      have c0 := hcast c
      have c1 := hcast i
      have c2 := hcast i'
      simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, hZ0]
      rw [fits_call]
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
        (repeat' apply And.intro) <;> first | exact hf | fits_close
      all_goals simp [Atom.WS]
  · -- skip (shl)
    refine ⟨?_, ?_, fun Z hZ hkZ hWZ hM h1 h2 => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI, gateF, encGtL]
    · simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI]; omega
    · have hZ0 : Z ≠ 0 := by omega
      have := hZ0
      simp [-List.getD_eq_getElem?_getD, cIns, cEnv2, cEnv, encLI]

theorem CHeap.run {m : Mem} (h : CHeap W nIn prog a aK aR m) (P : LProg) (env : List ℤ) :
    CHeap W nIn prog a aK aR (P.run env m) := ⟨h.1.run W nIn prog a aK P env, HeapAt.run' h.2 _ _⟩

theorem atom_lmax_subst {σ : ℕ → Atom} {B : ℕ} (hσ : ∀ i, (σ i).lmax ≤ B) {a : Atom} (ha : a.lmax ≤ B) :
    (a.subst σ).lmax ≤ B := by
  cases a with
  | lit k => exact ha
  | var i => exact hσ i

theorem lmax_subst {σ : ℕ → Atom} {B : ℕ} (hσ : ∀ i, (σ i).lmax ≤ B) :
    ∀ P : LProg, P.lmax ≤ B → (P.subst σ).lmax ≤ B
  | .skip, _ => by simp [LProg.subst, LProg.lmax]
  | .seq p q, h => by
    simp only [LProg.subst, LProg.lmax, max_le_iff] at h ⊢
    exact ⟨lmax_subst hσ p h.1, lmax_subst hσ q h.2⟩
  | .out a, h => atom_lmax_subst hσ h
  | .push a, h => atom_lmax_subst hσ h
  | .bind o a b body, h => by
    simp only [LProg.subst, LProg.lmax, max_le_iff] at h ⊢
    exact ⟨⟨atom_lmax_subst hσ h.1.1, atom_lmax_subst hσ h.1.2⟩, lmax_subst hσ body h.2⟩
  | .loop c body, h => by
    simp only [LProg.subst, LProg.lmax, max_le_iff] at h ⊢
    exact ⟨atom_lmax_subst hσ h.1, lmax_subst hσ body h.2⟩
  | .ite c p q, h => by
    simp only [LProg.subst, LProg.lmax, max_le_iff] at h ⊢
    exact ⟨atom_lmax_subst hσ h.1, lmax_subst hσ p h.2.1, lmax_subst hσ q h.2.2⟩
  | .hget a body, h => by
    simp only [LProg.subst, LProg.lmax, max_le_iff] at h ⊢
    exact ⟨atom_lmax_subst hσ h.1, lmax_subst hσ body h.2⟩
  | .count p body, h => by
    simp only [LProg.subst, LProg.lmax, max_le_iff] at h ⊢
    exact ⟨lmax_subst hσ p h.1, lmax_subst hσ body h.2⟩
  | .hlen body, h => by simpa [LProg.subst, LProg.lmax] using lmax_subst hσ body h
  | .blen body, h => by simpa [LProg.subst, LProg.lmax] using lmax_subst hσ body h
  | .bget a body, h => by
    simp only [LProg.subst, LProg.lmax, max_le_iff] at h ⊢
    exact ⟨atom_lmax_subst hσ h.1, lmax_subst hσ body h.2⟩

/-- **The literals of a call**: those of the program and of the arguments. -/
theorem lmax_call {T : LProg} {k d B : ℕ} {args : List Atom} (hT : T.lmax ≤ B) (ha : ∀ a ∈ args, a.lmax ≤ B) :
    (T.call k d args).lmax ≤ B := by
  refine lmax_subst (fun i => ?_) T hT
  simp only [callσ]
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD]
    rcases hi : args[i]? with _ | x
    · simp [Atom.lmax]
    · exact ha x (List.mem_of_getElem? hi)
  · simp [Atom.lmax]


theorem cBody_lmax : cBody.lmax ≤ 8 := by
  simp only [cBody, cIns, LProg.lmax, Atom.lmax, max_le_iff]
  (repeat' apply And.intro) <;> first
    | simp
    | (apply lmax_call
       · simp [cstT, cstBody, addT, addBody, subT, notBody, sfaBody, mulT, mulBody, andBody, maBody, selT,
           selBody, faOut, outs, LProg.lmax, Atom.lmax]
       · simp [Atom.lmax])

theorem cBody_ws : cBody.WS 13 := by
  simp [cBody, cIns, LProg.WS, Atom.WS, LProg.call, LProg.subst, Atom.subst, callσ, cstT, cstBody, addT, addBody,
    subT, notBody, sfaBody, mulT, mulBody, andBody, maBody, selT, selBody, faOut, outs]

theorem cLoop_twin (hW : 1 ≤ W) (hwf : LWWF nIn prog) :
    IsTwin (.loop (V 3) cBody) 12 (fun ys m => ys = cEnv W nIn prog a aK aR ∧ CHeap W nIn prog a aK aR m)
      (fun _ _ => (List.range prog.length).flatMap fun j =>
        encGtL (gateF W (nIn * W) (nIn * W + 1) (kk W nIn prog j) (rdf W nIn prog) (prog.getD j dI)))
      (fun _ => 2 + prog.length * (16 + cWb W + 2)) (fun _ => 8) := by
  refine loopTwin (k := 12) (cEnv W nIn prog a aK aR) rfl (CHeap W nIn prog a aK aR) prog.length
    (fun j => encGtL (gateF W (nIn * W) (nIn * W + 1) (kk W nIn prog j) (rdf W nIn prog) (prog.getD j dI)))
    (16 + cWb W) 8 ?_ cBody_lmax (fun m j _ hm => hm.run W nIn prog a aK aR _ _) ?_ ?_ ?_ (V 3)
    (by simp [Atom.WS]) (by simp [cEnv])
  · exact cBody_ws
  · intro m j hj hm
    rw [(cBody_eq W nIn prog a aK aR hm hj).1]
    exact (cIns_spec W nIn prog a aK aR hW hwf hm hj).1
  · intro m j hj hm
    rw [(cBody_eq W nIn prog a aK aR hm hj).2.1]
    have := (cIns_spec W nIn prog a aK aR hW hwf hm hj).2.1
    omega
  · intro Z m j hj hm hZ hE hM h1 h2
    have hkE : kE W nIn prog < 2 ^ Z := by
      have := hE ((kE W nIn prog : ℕ) : ℤ) (by simp [cEnv])
      simp only [Int.natAbs_natCast] at this; exact this
    have hWZ : W < 2 ^ Z := by
      have := hE (W : ℤ) (by simp [cEnv])
      simp only [Int.natAbs_natCast] at this; exact this
    exact (cBody_eq W nIn prog a aK aR hm hj).2.2 Z (by omega)
      ((cIns_spec W nIn prog a aK aR hW hwf hm hj).2.2 Z hZ hkE hWZ hM (by omega) (by omega))

theorem cP_eq {m : Mem} (hm : CHeap W nIn prog a aK aR m) :
    cP.run [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ), (aR : ℤ)] m =
        (LProg.loop (V 3) cBody).run (cEnv W nIn prog a aK aR) m ∧
      cP.work [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ), (aR : ℤ)] m =
        7 + (LProg.loop (V 3) cBody).work (cEnv W nIn prog a aK aR) m ∧
      ∀ Z, kE W nIn prog < 2 ^ Z → m.heap.length < 2 ^ Z →
        (LProg.loop (V 3) cBody).Fits Z (cEnv W nIn prog a aK aR) m →
        cP.Fits Z [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ), (aR : ℤ)] m := by
  obtain ⟨⟨hH, hK⟩, hR⟩ := hm
  have hKl : ((List.range (prog.length + 1)).map (kk W nIn prog)).length = prog.length + 1 := by simp
  obtain ⟨hk0, hk0'⟩ := heap_read hK (j := prog.length) (by rw [hKl]; omega)
  have hgk : ((List.range (prog.length + 1)).map (kk W nIn prog)).getD prog.length 0 =
      kk W nIn prog prog.length := by
    simp [List.getD_eq_getElem?_getD]
  rw [hgk] at hk0'
  have hk0 := kk_mono W nIn prog (Nat.zero_le prog.length) le_rfl
  rw [kk_zero] at hk0
  have hkE : kE W nIn prog = kk W nIn prog prog.length + kk W nIn prog prog.length + 8 := rfl
  refine ⟨?_, ?_, fun Z hZ hH' hF => ?_⟩
  · simp only [cP, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, toNat_add_cast, hk0']
    simp [cEnv, kE]
  · simp only [cP, LProg.work, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_add_cast, hk0']
    simp [cEnv, kE]
    omega
  · have hZ0 : Z ≠ 0 := by rintro rfl; omega
    have c1 : ((nIn : ℤ) * W) = ((nIn * W : ℕ) : ℤ) := by push_cast; ring
    simp only [cP, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_add_cast, hk0']
    simp [cEnv, kE] at hF ⊢
    (repeat' apply And.intro) <;> first | exact hF | fits_close

/-- The work bound of `cP`. -/
def cWk : ℕ := kE W nIn prog + 20 + prog.length * (cWb W + 20)

/-- **The gates of all instructions** of `lwcirc`. -/
theorem cP_twin (hW : 1 ≤ W) (hwf : LWWF nIn prog) :
    IsTwin cP 6 (fun ys m => ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ), (aR : ℤ)] ∧
        CHeap W nIn prog a aK aR m)
      (fun _ _ => encGtL (lcG W nIn prog).1) (fun _ => cWk W nIn prog) (fun _ => 8) := by
  have hc : cWk W nIn prog = kE W nIn prog + 20 + prog.length * (cWb W + 20) := rfl
  have hkE : kE W nIn prog = kk W nIn prog prog.length + kk W nIn prog prog.length + 8 := rfl
  have hk0 := kk_mono W nIn prog (Nat.zero_le prog.length) le_rfl
  rw [kk_zero] at hk0
  have hl := cLoop_twin W nIn prog a aK aR hW hwf
  refine isTwin_of (by simp [cP, LProg.WS, Atom.WS, cBody_ws]) ?_ ?_ ?_
    (fun _ => by simp only [cP, LProg.lmax, Atom.lmax, max_le_iff]; refine ⟨?_, ?_⟩ <;> simp [cBody_lmax])
  · rintro ys m - ⟨rfl, hm⟩
    rw [(cP_eq W nIn prog a aK aR hm).1, hl.run _ m (by simp [cEnv]) ⟨rfl, hm⟩, lcG_eq, encGtL_flatMap]
    congr 1
    refine List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    rw [gates_j W nIn prog hW hwf hj]
  · rintro ys m - ⟨rfl, hm⟩
    rw [(cP_eq W nIn prog a aK aR hm).2.1]
    have := hl.work _ m (by simp [cEnv]) ⟨rfl, hm⟩
    have : prog.length * (16 + cWb W + 2) ≤ prog.length * (cWb W + 20) := Nat.mul_le_mul_left _ (by omega)
    omega
  · rintro Z ys m - ⟨rfl, hm⟩ hZ hE hM h1 h2
    have hkZ : kE W nIn prog < 2 ^ Z := by omega
    have hKl : ((List.range (prog.length + 1)).map (kk W nIn prog)).length = prog.length + 1 := by simp
    have hHk := hm.1.2.1
    simp only [encL, List.length_map, hKl] at hHk
    have hEc : EnvB Z (cEnv W nIn prog a aK aR) := by
      intro x hx
      simp only [cEnv, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hE _ (by simp)
      · exact hE _ (by simp)
      · exact hE _ (by simp)
      · exact hE _ (by simp)
      · exact hE _ (by simp)
      · exact hE _ (by simp)
      all_goals simp only [Int.natAbs_natCast]; omega
    have hw := hl.work
    refine (cP_eq W nIn prog a aK aR hm).2.2 Z hkZ (by omega) ?_
    have : prog.length * (16 + cWb W + 2) ≤ prog.length * (cWb W + 20) := Nat.mul_le_mul_left _ (by omega)
    exact (hl.fits Z _ m (by simp [cEnv]) ⟨rfl, hm⟩ hZ hEc hM (by omega) (by omega)).1

end CPass

end TW9

end TwinLX

end LinearQuerySynthesis
