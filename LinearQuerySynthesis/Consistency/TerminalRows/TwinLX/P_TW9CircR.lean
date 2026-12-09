import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircK
set_option autoImplicit false

/-!
`rP_twin`: `rP` writes bit `t % W` of register `t / W` for every `t < (nIn + len) W` (`RT`): an input
bit is `t`, an instruction bit is `cellF` from the first free wires on the heap, a shifted bit is
read back from the output (`LWWF`: only earlier registers are read).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

attribute [local simp] LProg.run LProg.work LProg.Fits Atom.ev Op.app List.cons_append
  List.nil_append List.getD_cons_succ List.getD_cons_zero Int.natAbs_natCast outs toNat_add_cast toNat_add_mul4

section RPass

variable (W nIn : ℕ) (prog : List LIns) (a aK : ℕ)

/-- **Bit `t % W` of register `t / W`.** -/
def RT (t : ℕ) : ℕ := rdf W nIn prog (t / W) (t % W)

theorem RT_eq (hW : 1 ≤ W) (i : ℕ) {c : ℕ} (hc : c < W) : RT W nIn prog (i * W + c) = rdf W nIn prog i c := by
  have h1 : (i * W + c) / W = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
  have h2 : (i * W + c) % W = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  rw [RT, h1, h2]

/-- The parameters of the loop of `rP` (`b` the output length before it). -/
def rEnv (b : ℕ) : List ℤ :=
  [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ), ((nIn + prog.length : ℕ) : ℤ),
    (((nIn + prog.length) * W : ℕ) : ℤ), ((nIn * W : ℕ) : ℤ), (b : ℤ)]

/-- The tables `rP` reads. -/
def RHeap (m : Mem) : Prop :=
  HeapAt m a (encLIs prog) ∧ HeapAt m aK (encL ((List.range (prog.length + 1)).map (kk W nIn prog)))

/-- The memory before step `t` of the loop of `rP`. -/
def RInv (b : ℕ) (m0 : Mem) (t : ℕ) (m : Mem) : Prop :=
  m.buf = m0.buf ++ (List.range t).map (fun t' => ((RT W nIn prog t' : ℕ) : ℤ)) ∧ RHeap W nIn prog a aK m ∧
    m0.buf.length = b

theorem RHeap.run {m : Mem} (h : RHeap W nIn prog a aK m) (P : LProg) (env : List ℤ) :
    RHeap W nIn prog a aK (P.run env m) := ⟨HeapAt.run' h.1 _ _, HeapAt.run' h.2 _ _⟩

set_option maxHeartbeats 1000000 in
theorem rBody_spec (hW : 1 ≤ W) (hwf : LWWF nIn prog) {b t : ℕ} (ht : t < (nIn + prog.length) * W)
    {m0 m : Mem} (hI : RInv W nIn prog a aK b m0 t m) :
    (rBody.run (rEnv W nIn prog a aK b ++ [(t : ℤ)]) m).buf = m.buf ++ [((RT W nIn prog t : ℕ) : ℤ)] ∧
      rBody.work (rEnv W nIn prog a aK b ++ [(t : ℤ)]) m ≤ 70 ∧
      ∀ Z, (nIn + prog.length) * W < 2 ^ Z → m.buf.length + 1 < 2 ^ Z → m.heap.length < 2 ^ Z → MemB Z m →
        rBody.Fits Z (rEnv W nIn prog a aK b ++ [(t : ℤ)]) m := by
  obtain ⟨hbuf, ⟨hH, hK⟩, hb0⟩ := hI
  have hlen : m.buf.length = b + t := by rw [hbuf]; simp [hb0]
  have hread : ∀ t' < t, m.buf.getD (b + t') 0 = ((RT W nIn prog t' : ℕ) : ℤ) := by
    intro t' ht'
    rw [hbuf, List.getD_append_right _ _ _ _ (by omega), hb0, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht']
    rfl
  by_cases hlt : t < nIn * W
  · have hRT : RT W nIn prog t = t := by
      have h1 : t / W < nIn := (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
      rw [RT, cell_in W nIn prog h1 (Nat.mod_lt _ (by omega)), Nat.div_add_mod']
    have hlt' : (t : ℤ) < (nIn : ℤ) * (W : ℤ) := by exact_mod_cast hlt
    refine ⟨?_, ?_, fun Z hZ hB hH' _ => ?_⟩
    · simp [rBody, rEnv, hlt', hRT]
    · simp [rBody, rEnv, hlt']
    · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB
      simp [rBody, rEnv, hlt']
      fits_close
  · obtain ⟨u, rfl⟩ : ∃ u, t = nIn * W + u := ⟨t - nIn * W, by omega⟩
    have hu : u < prog.length * W := by rw [Nat.add_mul] at ht; omega
    have hj : u / W < prog.length := (Nat.div_lt_iff_lt_mul (by omega)).2 hu
    have hbit : u % W < W := Nat.mod_lt _ (by omega)
    obtain ⟨j, hjd⟩ : ∃ j, u / W = j := ⟨_, rfl⟩
    obtain ⟨bt, hbd⟩ : ∃ bt, u % W = bt := ⟨_, rfl⟩
    have hut : u = j * W + bt := by rw [← hjd, ← hbd, Nat.div_add_mod']
    rw [hjd] at hj
    rw [hbd] at hbit
    have hRT : RT W nIn prog (nIn * W + u) =
        cellF W (nIn * W) (kk W nIn prog j) (kk W nIn prog (j + 1)) (rdf W nIn prog) (prog.getD j dI) bt := by
      rw [show nIn * W + u = (nIn + j) * W + bt by rw [hut, Nat.add_mul]; ring, RT_eq W nIn prog hW _ hbit,
        cell_j W nIn prog hwf hj hbit]
    have hlt' : ¬ ((nIn : ℤ) * (W : ℤ) + (u : ℤ) < (nIn : ℤ) * (W : ℤ)) := by omega
    have e1 : (nIn : ℤ) * (W : ℤ) + (u : ℤ) - (nIn : ℤ) * (W : ℤ) = (u : ℤ) := by ring
    have e2 : (u : ℤ) / (W : ℤ) = (j : ℤ) := by rw [← Int.natCast_div, hjd]
    have e3 : (u : ℤ) % (W : ℤ) = (bt : ℤ) := by rw [← Int.natCast_mod, hbd]
    obtain ⟨hf0, hr0⟩ := encLIs_read hH hj (f := 0) (by omega)
    obtain ⟨hf1, hr1⟩ := encLIs_read hH hj (f := 1) (by omega)
    obtain ⟨hf2, hr2⟩ := encLIs_read hH hj (f := 2) (by omega)
    simp only [Nat.add_zero] at hf0 hr0
    have hKl : ((List.range (prog.length + 1)).map (kk W nIn prog)).length = prog.length + 1 := by simp
    obtain ⟨hk0, hk0'⟩ := heap_read hK (j := j) (by rw [hKl]; omega)
    obtain ⟨hk1, hk1'⟩ := heap_read hK (j := j + 1) (by rw [hKl]; omega)
    have hgk : ∀ i, i ≤ prog.length → ((List.range (prog.length + 1)).map (kk W nIn prog)).getD i 0 =
        kk W nIn prog i := fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range (show i < prog.length + 1 by omega)]
    rw [hgk j hj.le] at hk0'
    rw [hgk (j + 1) hj, ← Nat.add_assoc] at hk1'
    rw [← Nat.add_assoc] at hk1
    have ea1 : ((a : ℤ) + 4 * (j : ℤ) + 1).toNat = a + 4 * j + 1 := by omega
    have ea2 : ((a : ℤ) + 4 * (j : ℤ) + 2).toNat = a + 4 * j + 2 := by omega
    have ek1 : ((aK : ℤ) + (j : ℤ) + 1).toNat = aK + j + 1 := by omega
    have hks := kk_succ' W nIn prog hj
    have hml : 6 * W ≤ mst W 0 W := mst_W_ge W hW
    have hreads : (prog.getD j dI).Reads (nIn + j) := by
      have := hwf j hj
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have htW : (nIn + j) * W + bt = nIn * W + u := by rw [hut, Nat.add_mul]; ring
    generalize prog.getD j dI = ins at hr0 hr1 hr2 hRT hks hreads
    have hZ0 : ∀ Z, m.buf.length + 1 < 2 ^ Z → Z ≠ 0 := fun Z hB => by rintro rfl; simp at hB
    have hK1Z : ∀ Z, MemB Z m → kk W nIn prog (j + 1) < 2 ^ Z := fun Z hM => by
      have := getD_lt_of hM.2.1 (aK + j + 1); rw [hk1'] at this; simpa using this
    rcases ins with (c | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, c⟩) | ⟨c, i, i'⟩ | ⟨i, s⟩ <;>
      simp only [lenF] at hks
    · -- cst
      refine ⟨?_, ?_, fun Z hZ hB hH' hM => ?_⟩
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, hRT, cellF,
          encLI, encWI]
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, encLI, encWI]
      · have := hZ0 Z hB
        have := hK1Z Z hM
        simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1,
          encLI, encWI]
        fits_close
    · -- add
      refine ⟨?_, ?_, fun Z hZ hB hH' hM => ?_⟩
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, hRT, cellF,
          encLI, encWI]
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, encLI, encWI]
      · have := hZ0 Z hB
        have := hK1Z Z hM
        simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1,
          encLI, encWI]
        fits_close
    · -- sub
      refine ⟨?_, ?_, fun Z hZ hB hH' hM => ?_⟩
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, hRT, cellF,
          encLI, encWI]
        ring
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, encLI, encWI]
      · have := hZ0 Z hB
        have := hK1Z Z hM
        simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1,
          encLI, encWI]
        fits_close
    · -- mul
      have h5 : 5 * W ≤ kk W nIn prog (j + 1) := by omega
      refine ⟨?_, ?_, fun Z hZ hB hH' hM => ?_⟩
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, hRT, cellF,
          encLI, encWI]
        omega
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, encLI, encWI]
      · have := hZ0 Z hB
        have := hK1Z Z hM
        simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1,
          encLI, encWI]
        fits_close
    · -- sar
      have hi : i + 1 ≤ nIn + j := hreads
      have hiW1 : i * W + W ≤ (nIn + j) * W := by
        have := Nat.mul_le_mul_right W hi; rwa [Nat.add_mul, one_mul] at this
      have hiW : (i : ℤ) * (W : ℤ) = ((i * W : ℕ) : ℤ) := by push_cast; ring
      by_cases hc : c < W - bt
      · have hc' : (c : ℤ) < (W : ℤ) - (bt : ℤ) := by omega
        have eb : ((b : ℤ) + (i : ℤ) * (W : ℤ) + (bt : ℤ) + (c : ℤ)).toNat = b + (i * W + (bt + c)) := by omega
        have hrd := hread (i * W + (bt + c)) (by omega)
        rw [RT_eq W nIn prog hW i (by omega)] at hrd
        refine ⟨?_, ?_, fun Z hZ hB hH' hM => ?_⟩
        · simp [-List.getD_eq_getElem?_getD, rBody, rIns, sarB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hc', eb,
            hk0', hk1', ea1, ea2, ek1, hrd, hRT, cellF, hc, encLI, encWI]
        · simp [-List.getD_eq_getElem?_getD, rBody, rIns, sarB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hc', hk0', hk1', ea1, ea2, ek1,
            encLI, encWI]
        · have := hZ0 Z hB
          simp [-List.getD_eq_getElem?_getD, rBody, rIns, sarB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hc', eb,
            hk0', hk1', ea1, ea2, ek1, encLI, encWI]
          fits_close
      · have hc' : ¬ (c : ℤ) < (W : ℤ) - (bt : ℤ) := by omega
        have eb : ((b : ℤ) + (i : ℤ) * (W : ℤ) + (W : ℤ) - 1).toNat = b + (i * W + (W - 1)) := by omega
        have hrd := hread (i * W + (W - 1)) (by omega)
        rw [RT_eq W nIn prog hW i (by omega)] at hrd
        refine ⟨?_, ?_, fun Z hZ hB hH' hM => ?_⟩
        · simp [-List.getD_eq_getElem?_getD, rBody, rIns, sarB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hc', eb,
            hk0', hk1', ea1, ea2, ek1, hrd, hRT, cellF, hc, encLI, encWI]
        · simp [-List.getD_eq_getElem?_getD, rBody, rIns, sarB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hc', hk0', hk1', ea1, ea2, ek1,
            encLI, encWI]
        · have := hZ0 Z hB
          simp [-List.getD_eq_getElem?_getD, rBody, rIns, sarB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hc', eb,
            hk0', hk1', ea1, ea2, ek1, encLI, encWI]
          fits_close
    · -- sel
      refine ⟨?_, ?_, fun Z hZ hB hH' hM => ?_⟩
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, hRT, cellF,
          encLI]
      · simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1, encLI]
      · have := hZ0 Z hB
        have := hK1Z Z hM
        simp [-List.getD_eq_getElem?_getD, rBody, rIns, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hk0', hk1', ea1, ea2, ek1,
          encLI]
        fits_close
    · -- shl
      have hi : i + 1 ≤ nIn + j := hreads
      have hiW1 : i * W + W ≤ (nIn + j) * W := by
        have := Nat.mul_le_mul_right W hi; rwa [Nat.add_mul, one_mul] at this
      have hiW : (i : ℤ) * (W : ℤ) = ((i * W : ℕ) : ℤ) := by push_cast; ring
      by_cases hs : bt < s
      · have hs' : (bt : ℤ) < (s : ℤ) := by omega
        refine ⟨?_, ?_, fun Z hZ hB hH' hM => ?_⟩
        · simp [-List.getD_eq_getElem?_getD, rBody, rIns, shlB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hs', hk0', hk1', ea1, ea2, ek1,
            hRT, cellF, hs, encLI]
        · simp [-List.getD_eq_getElem?_getD, rBody, rIns, shlB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hs', hk0', hk1', ea1, ea2, ek1,
            encLI]
        · have := hZ0 Z hB
          simp [-List.getD_eq_getElem?_getD, rBody, rIns, shlB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hs',
            hk0', hk1', ea1, ea2, ek1, encLI]
          fits_close
      · have hs' : ¬ (bt : ℤ) < (s : ℤ) := by omega
        have eb : ((b : ℤ) + (i : ℤ) * (W : ℤ) + (bt : ℤ) - (s : ℤ)).toNat = b + (i * W + (bt - s)) := by omega
        have hrd := hread (i * W + (bt - s)) (by omega)
        rw [RT_eq W nIn prog hW i (by omega)] at hrd
        refine ⟨?_, ?_, fun Z hZ hB hH' hM => ?_⟩
        · simp [-List.getD_eq_getElem?_getD, rBody, rIns, shlB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hs', eb,
            hk0', hk1', ea1, ea2, ek1, hrd, hRT, cellF, hs, encLI]
        · simp [-List.getD_eq_getElem?_getD, rBody, rIns, shlB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hs', hk0', hk1', ea1, ea2, ek1,
            encLI]
        · have := hZ0 Z hB
          simp [-List.getD_eq_getElem?_getD, rBody, rIns, shlB, rEnv, hlt', e1, e2, e3, hr0, hr1, hr2, hs', eb,
            hk0', hk1', ea1, ea2, ek1, encLI]
          fits_close

/-- The memory before the loop of `rP`. -/
def RPre (b : ℕ) (m : Mem) : Prop := RHeap W nIn prog a aK m ∧ m.buf.length = b

theorem rLoop_twin (hW : 1 ≤ W) (hwf : LWWF nIn prog) (b : ℕ) :
    IsTwin (.loop (V 6) rBody) 9 (fun ys m => ys = rEnv W nIn prog a aK b ∧ RPre W nIn prog a aK b m)
      (fun _ _ => (List.range ((nIn + prog.length) * W)).flatMap fun t => [((RT W nIn prog t : ℕ) : ℤ)])
      (fun _ => 2 + (nIn + prog.length) * W * 72) (fun _ => 8) := by
  refine sloopTwin (k := 9) (rEnv W nIn prog a aK b) rfl (RPre W nIn prog a aK b) ((nIn + prog.length) * W)
    (fun t => [((RT W nIn prog t : ℕ) : ℤ)]) (RInv W nIn prog a aK b) 70 8
    (by simp [rBody, rIns, sarB, shlB, LProg.WS, Atom.WS]) (by simp [rBody, rIns, sarB, shlB, LProg.lmax, Atom.lmax])
    (fun m hm => ⟨by simp, hm.1, hm.2⟩) ?_ ?_ ?_ (V 6) (by simp [Atom.WS])
    (by simp only [Atom.ev, rEnv, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast])
    (by simp [Atom.lmax])
  · intro m0 m t ht hI
    refine ⟨(rBody_spec W nIn prog a aK hW hwf ht hI).1, ?_, hI.2.1.run W nIn prog a aK _ _, hI.2.2⟩
    rw [(rBody_spec W nIn prog a aK hW hwf ht hI).1, hI.1, List.range_succ, List.map_append, List.append_assoc]
    rfl
  · intro m0 m t ht hI
    exact (rBody_spec W nIn prog a aK hW hwf ht hI).2.1
  · intro Z m0 m t ht hI _ hE hM h1 h2
    refine (rBody_spec W nIn prog a aK hW hwf ht hI).2.2 Z ?_ (by omega) (by omega) hM
    have := hE (((nIn + prog.length) * W : ℕ) : ℤ) (by simp [rEnv])
    simp only [Int.natAbs_natCast] at this
    exact this

theorem rP_eq (m : Mem) :
    rP.run [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ)] m =
        (LProg.loop (V 6) rBody).run (rEnv W nIn prog a aK m.buf.length) m ∧
      rP.work [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ)] m =
        4 + (LProg.loop (V 6) rBody).work (rEnv W nIn prog a aK m.buf.length) m ∧
      ∀ Z, (nIn + prog.length) * W < 2 ^ Z → nIn + prog.length < 2 ^ Z → nIn * W < 2 ^ Z →
        (LProg.loop (V 6) rBody).Fits Z (rEnv W nIn prog a aK m.buf.length) m →
        rP.Fits Z [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ)] m := by
  refine ⟨?_, ?_, fun Z h1 h2 h3 hF => ?_⟩
  · simp only [rP, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    simp [rEnv]
  · simp only [rP, LProg.work, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    simp [rEnv]
    omega
  · simp only [rP, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    have c1 : ((nIn : ℤ) + prog.length) * W = (((nIn + prog.length) * W : ℕ) : ℤ) := by push_cast; ring
    have c2 : (nIn : ℤ) * W = ((nIn * W : ℕ) : ℤ) := by push_cast; ring
    simp [rEnv] at hF ⊢
    (repeat' apply And.intro) <;> first | exact hF | fits_close

/-- The work bound of `rP`. -/
def rWk : ℕ := 80 * ((nIn + prog.length) * W + 1)

/-- **The words of all registers**, bit by bit. -/
theorem rP_twin (hW : 1 ≤ W) (hwf : LWWF nIn prog) :
    IsTwin rP 5 (fun ys m => ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), (aK : ℤ)] ∧
        RHeap W nIn prog a aK m)
      (fun _ _ => encL ((List.range ((nIn + prog.length) * W)).map (RT W nIn prog)))
      (fun _ => rWk W nIn prog) (fun _ => 8) := by
  have hk : rWk W nIn prog = 80 * ((nIn + prog.length) * W + 1) := rfl
  have hle : nIn + prog.length ≤ (nIn + prog.length) * W := Nat.le_mul_of_pos_right _ (by omega)
  have hle2 : nIn * W ≤ (nIn + prog.length) * W := Nat.mul_le_mul_right _ (by omega)
  refine isTwin_of (by simp [rP, rBody, rIns, sarB, shlB, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp [rP, rBody, rIns, sarB, shlB, LProg.lmax, Atom.lmax])
  · rintro ys m - ⟨rfl, hH⟩
    rw [(rP_eq W nIn prog a aK m).1, (rLoop_twin W nIn prog a aK hW hwf m.buf.length).run _ _ (by simp [rEnv])
      ⟨rfl, hH, rfl⟩]
    simp [encL, flatMap_single]
  · rintro ys m - ⟨rfl, hH⟩
    have := (rLoop_twin W nIn prog a aK hW hwf m.buf.length).work _ _ (by simp [rEnv]) ⟨rfl, hH, rfl⟩
    rw [(rP_eq W nIn prog a aK m).2.1]
    omega
  · rintro Z ys m - ⟨rfl, hH⟩ hZ hE hM h1 h2
    have hT : (nIn + prog.length) * W < 2 ^ Z := by omega
    have hEr : EnvB Z (rEnv W nIn prog a aK m.buf.length) := by
      intro x hx
      simp only [rEnv, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hE _ (by simp)
      · exact hE _ (by simp)
      · exact hE _ (by simp)
      · exact hE _ (by simp)
      · exact hE _ (by simp)
      all_goals simp only [Int.natAbs_natCast]; omega
    have hw := (rLoop_twin W nIn prog a aK hW hwf m.buf.length).work
    refine (rP_eq W nIn prog a aK m).2.2 Z hT (by omega) (by omega) ?_
    exact ((rLoop_twin W nIn prog a aK hW hwf m.buf.length).fits Z _ _ (by simp [rEnv]) ⟨rfl, hH, rfl⟩ hZ hEr hM
      (by omega) (by omega)).1

end RPass

end TW9

end TwinLX

end LinearQuerySynthesis
