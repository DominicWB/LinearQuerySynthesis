import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Math
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9OutP
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Reg
set_option autoImplicit false

/-!
`TW9.lprogOut_twin_of`: from twins of the let-program compiler (`lletsProg_twin`) and of its register
table (`TW19.LLetsRegTwin`), `lpP` writes `lpo Wd n xs q` for every pair `q` of `o`: the bit `q.2` of the
final word of the register of variable `q.1` (`RT`), the register being `q.1` below `n` and the table entry
`q.1 - n` above. `TW9.lprogOut_twin_of` proves `lprogOut_twin_statement` from `lletsProg_twin_statement` and `TW19.LLetsRegTwin`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

attribute [local simp] LProg.run LProg.work LProg.Fits Atom.ev Op.app List.cons_append
  List.nil_append List.getD_cons_succ List.getD_cons_zero Int.natAbs_natCast toNat_add_cast

/-! ### The registers of the variables -/

theorem lletsComp_env_lt : ∀ (xs : List LE) (env : ℕ → ℕ) (t n : ℕ) {u : ℕ}, u < t →
    (lletsComp xs env t n).2 u = env u := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW19.lletsComp_lt, *]

theorem lletsReg_lt {n u : ℕ} (xs : List LE) (h : u < n) : lletsReg n xs u = u :=
  lletsComp_env_lt xs id n n h

theorem lletsReg_bound {n : ℕ} {xs : List LE} (hok : LLetsOK xs n) {u : ℕ} (hu : u < n + xs.length) :
    lletsReg n xs u < n + (lletsProg n xs).length := by
  have henv : WExp.EnvOK id n n (fun _ => 0) (fun _ => 0) := fun u hu => ⟨hu, rfl⟩
  obtain ⟨-, -, -, h3, -⟩ := lletsComp_spec xs id n n (fun _ => 0) (fun _ => 0) hok henv
  exact (h3 u hu).1

theorem lpo_RT (Wd n : ℕ) (xs : List LE) (hW : 1 ≤ Wd) (q : ℕ × ℕ) (hq : q.2 < Wd) :
    lpo Wd n xs q = RT Wd n (lletsProg n xs) (lletsReg n xs q.1 * Wd + q.2) := by
  rw [RT_eq Wd n _ hW _ hq, lpo, lwout_eq]
  rfl

/-- The register table. -/
def Elist (n : ℕ) (xs : List LE) : List ℤ := encL ((List.range xs.length).map fun u => lletsReg n xs (n + u))

theorem length_Elist (n : ℕ) (xs : List LE) : (Elist n xs).length = xs.length := by simp [Elist, encL]

theorem getD_Elist (n : ℕ) (xs : List LE) {u : ℕ} (h : u < xs.length) :
    (Elist n xs).getD u 0 = ((lletsReg n xs (n + u) : ℕ) : ℤ) := by
  simp [Elist, encL, List.getD_eq_getElem?_getD, h]

theorem length_encPr (o : List (ℕ × ℕ)) : (encPr o).length = 2 * o.length := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.length_encPr, *]

theorem getD_encPr (o : List (ℕ × ℕ)) {i r : ℕ} (hi : i < o.length) (hr : r < 2) :
    (encPr o).getD (2 * i + r) 0 = [((o.getD i (0, 0)).1 : ℤ), ((o.getD i (0, 0)).2 : ℤ)].getD r 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.getD_encPr, *]

/-! ### One pair -/

section Body

variable (Wd n : ℕ) (xs : List LE) (o : List (ℕ × ℕ)) (a aO : ℕ)

/-- The parameters of the loop of `lpP` (the four table addresses). -/
def env19 (aP aK aR aE : ℕ) : List ℤ :=
  [(Wd : ℤ), (n : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), (aO : ℤ), (o.length : ℤ),
    ((encLIs (lletsProg n xs)).length : ℤ), ((aP + (encLIs (lletsProg n xs)).length : ℕ) : ℤ), (aP : ℤ),
    ((lletsProg n xs).length : ℤ), (((lletsProg n xs).length + 1 : ℕ) : ℤ),
    ((aK + ((lletsProg n xs).length + 1) : ℕ) : ℤ), (aK : ℤ), (((n + (lletsProg n xs).length) * Wd : ℕ) : ℤ),
    ((aR + (n + (lletsProg n xs).length) * Wd : ℕ) : ℤ), (aR : ℤ), (xs.length : ℤ), ((aE + xs.length : ℕ) : ℤ),
    (aE : ℤ)]

/-- The tables the loop reads. -/
def OHeap (aR aE : ℕ) (m : Mem) : Prop :=
  HeapAt m aO (encPr o) ∧ HeapAt m aR (Rlist Wd n (lletsProg n xs)) ∧ HeapAt m aE (Elist n xs)

theorem lpBody_spec (hW : 1 ≤ Wd) (hok : LLetsOK xs n) (ho : ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
    {aP aK aR aE : ℕ} {m : Mem} (hm : OHeap Wd n xs o aO aR aE m) {i : ℕ} (hi : i < o.length) :
    (lpBody.run (env19 Wd n xs o a aO aP aK aR aE ++ [(i : ℤ)]) m).buf =
        m.buf ++ [((lpo Wd n xs (o.getD i (0, 0)) : ℕ) : ℤ)] ∧
      lpBody.work (env19 Wd n xs o a aO aP aK aR aE ++ [(i : ℤ)]) m ≤ 30 ∧
      ∀ Z, m.buf.length + 1 < 2 ^ Z → m.heap.length < 2 ^ Z → MemB Z m →
        lpBody.Fits Z (env19 Wd n xs o a aO aP aK aR aE ++ [(i : ℤ)]) m := by
  obtain ⟨hO, hR, hE⟩ := hm
  have hqm : o.getD i (0, 0) ∈ o := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  generalize hq : o.getD i (0, 0) = q at hqm
  obtain ⟨hu, hb⟩ := ho q hqm
  have r0 := HeapAt.read hO (j := 2 * i + 0) (by rw [length_encPr]; omega)
  have r1 := HeapAt.read hO (j := 2 * i + 1) (by rw [length_encPr]; omega)
  rw [getD_encPr o hi (by omega), hq] at r0 r1
  simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at r0 r1
  rw [← Nat.add_assoc] at r1
  have e21 : ((aO : ℤ) + 2 * (i : ℤ)).toNat = aO + 2 * i := by omega
  have e23 : ((aO : ℤ) + 2 * (i : ℤ) + 1).toNat = aO + 2 * i + 1 := by omega
  have hRl := hR.1
  rw [length_Rlist] at hRl
  have hEl := hE.1
  rw [length_Elist] at hEl
  have hreg := lletsReg_bound hok hu
  set prog := lletsProg n xs with hprog
  -- the bit of the word of register `r`
  have cell : ∀ r : ℕ, r < n + prog.length →
      aR + (r * Wd + q.2) < m.heap.length ∧
        m.heap.getD (aR + (r * Wd + q.2)) 0 = ((RT Wd n prog (r * Wd + q.2) : ℕ) : ℤ) := fun r hr => by
    have h1 : r * Wd + Wd ≤ (n + prog.length) * Wd := by
      have := Nat.mul_le_mul_right Wd (show r + 1 ≤ n + prog.length by omega); rwa [Nat.add_mul, one_mul] at this
    have := HeapAt.read hR (j := r * Wd + q.2) (by rw [length_Rlist]; omega)
    rw [this.2, Rlist, getD_encL _ (by simp; omega)]
    refine ⟨this.1, ?_⟩
    simp [List.getD_eq_getElem?_getD, show r * Wd + q.2 < (n + prog.length) * Wd by omega]
  have hlpo := lpo_RT Wd n xs hW q hb
  rw [← hprog] at hlpo
  by_cases hlt : q.1 < n
  · have hr := lletsReg_lt xs hlt
    rw [hr] at hlpo
    obtain ⟨c1, c2⟩ := cell q.1 (by omega)
    have e28 : ((aR : ℤ) + (q.1 : ℤ) * (Wd : ℤ) + (q.2 : ℤ)).toNat = aR + (q.1 * Wd + q.2) := by
      have : ((q.1 : ℤ) * (Wd : ℤ)) = ((q.1 * Wd : ℕ) : ℤ) := by push_cast; ring
      omega
    have hlt' : (q.1 : ℤ) < (n : ℤ) := by exact_mod_cast hlt
    refine ⟨?_, ?_, fun Z hB hH hM => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, lpBody, lpCell, env19, e21, e23, r0.2, r1.2, hlt', e28, c2, hlpo]
    · simp [-List.getD_eq_getElem?_getD, lpBody, lpCell, env19, e21, e23, r0.2, r1.2, hlt']
    · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB
      have : ((q.1 : ℤ) * (Wd : ℤ)) = ((q.1 * Wd : ℕ) : ℤ) := by push_cast; ring
      have hr0 := r0.1
      have hr1 := r1.1
      simp [-List.getD_eq_getElem?_getD, lpBody, lpCell, env19, e21, e23, r0.2, r1.2, hlt', e28]
      fits_close
  · have hlt' : ¬ (q.1 : ℤ) < (n : ℤ) := by exact_mod_cast hlt
    have hE1 := HeapAt.read hE (j := q.1 - n) (by rw [length_Elist]; omega)
    rw [getD_Elist n xs (by omega), show n + (q.1 - n) = q.1 by omega] at hE1
    obtain ⟨c1, c2⟩ := cell (lletsReg n xs q.1) hreg
    have e27 : ((aE : ℤ) + ((q.1 : ℤ) - (n : ℤ))).toNat = aE + (q.1 - n) := by omega
    have e28 : ((aR : ℤ) + ((lletsReg n xs q.1 : ℕ) : ℤ) * (Wd : ℤ) + (q.2 : ℤ)).toNat =
        aR + (lletsReg n xs q.1 * Wd + q.2) := by
      have : (((lletsReg n xs q.1 : ℕ) : ℤ) * (Wd : ℤ)) = ((lletsReg n xs q.1 * Wd : ℕ) : ℤ) := by push_cast; ring
      omega
    refine ⟨?_, ?_, fun Z hB hH hM => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, lpBody, lpCell, env19, e21, e23, r0.2, r1.2, hlt', e27, hE1.2, e28, c2,
        hlpo]
    · simp [-List.getD_eq_getElem?_getD, lpBody, lpCell, env19, e21, e23, r0.2, r1.2, hlt']
    · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB
      have : (((lletsReg n xs q.1 : ℕ) : ℤ) * (Wd : ℤ)) = ((lletsReg n xs q.1 * Wd : ℕ) : ℤ) := by push_cast; ring
      have hr0 := r0.1
      have hr1 := r1.1
      have he1 := hE1.1
      simp [-List.getD_eq_getElem?_getD, lpBody, lpCell, env19, e21, e23, r0.2, r1.2, hlt', e27, hE1.2, e28]
      fits_close

theorem lpLoop_twin (hW : 1 ≤ Wd) (hok : LLetsOK xs n) (ho : ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
    (aP aK aR aE : ℕ) :
    IsTwin lpLoop 19 (fun ys m => ys = env19 Wd n xs o a aO aP aK aR aE ∧ OHeap Wd n xs o aO aR aE m)
      (fun _ _ => encL (o.map (lpo Wd n xs))) (fun _ => 2 + o.length * 32) (fun _ => 8) := by
  refine (loopTwin (k := 19) (env19 Wd n xs o a aO aP aK aR aE) rfl (OHeap Wd n xs o aO aR aE) o.length
    (fun i => [((lpo Wd n xs (o.getD i (0, 0)) : ℕ) : ℤ)]) 30 8
    (by simp [lpBody, lpCell, LProg.WS, Atom.WS]) (by simp [lpBody, lpCell, LProg.lmax, Atom.lmax])
    (fun m i _ hm => ⟨HeapAt.run' hm.1 _ _, HeapAt.run' hm.2.1 _ _, HeapAt.run' hm.2.2 _ _⟩)
    (fun m i hi hm => (lpBody_spec Wd n xs o a aO hW hok ho hm hi).1)
    (fun m i hi hm => (lpBody_spec Wd n xs o a aO hW hok ho hm hi).2.1)
    (fun Z m i hi hm _ _ hM h1 h2 => (lpBody_spec Wd n xs o a aO hW hok ho hm hi).2.2 Z (by omega) (by omega) hM)
    (V 5) (by simp [Atom.WS]) (by simp [env19])).mono (fun _ _ _ hp => hp) ?_ (fun _ => le_refl _)
    (fun _ => le_refl _)
  rintro ys m - -
  rw [flatMap_single]
  refine List.ext_getElem (by simp [encL]) fun t h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [encL, List.getD_eq_getElem?_getD, h1]

/-- The parameters after the compiled program is copied. -/
def list9 (aP : ℕ) : List ℤ :=
  [(Wd : ℤ), (n : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), (aO : ℤ), (o.length : ℤ),
    ((encLIs (lletsProg n xs)).length : ℤ), ((aP + (encLIs (lletsProg n xs)).length : ℕ) : ℤ), (aP : ℤ)]

/-- The parameters after the instruction count. -/
def list10 (aP : ℕ) : List ℤ := list9 Wd n xs o a aO aP ++ [((lletsProg n xs).length : ℤ)]

/-- The parameters after the first free wires are copied. -/
def list13 (aP aK : ℕ) : List ℤ :=
  list10 Wd n xs o a aO aP ++ [(((lletsProg n xs).length + 1 : ℕ) : ℤ),
    ((aK + ((lletsProg n xs).length + 1) : ℕ) : ℤ), (aK : ℤ)]

/-- The parameters after the words are copied. -/
def list16 (aP aK aR : ℕ) : List ℤ :=
  list13 Wd n xs o a aO aP aK ++ [(((n + (lletsProg n xs).length) * Wd : ℕ) : ℤ),
    ((aR + (n + (lletsProg n xs).length) * Wd : ℕ) : ℤ), (aR : ℤ)]

theorem env19_eq (aP aK aR aE : ℕ) :
    env19 Wd n xs o a aO aP aK aR aE = list16 Wd n xs o a aO aP aK aR ++
      [(xs.length : ℤ), ((aE + xs.length : ℕ) : ℤ), (aE : ℤ)] := by
  simp [env19, list16, list13, list10, list9]

theorem length_xs_le (xs : List LE) : 4 * xs.length ≤ (encLEs xs).length := by
  induction xs with
  | nil => simp [encLEs]
  | cons x xs ih =>
    have : 4 ≤ (encLE x).length := by
      rcases x with x | ⟨c, i, j⟩ | ⟨i, s⟩ <;> simp [encLE]
    simp only [encLEs, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

end Body

/-! ### The composition -/

set_option maxHeartbeats 1000000 in
theorem lpP_twin {T1 TE : LProg} {C1 CE : ℕ}
    (h1 : ∀ (nIn : ℕ) (xs : List LE) (a : ℕ),
      IsTwin T1 3 (fun ys m => ys = [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧
          HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn)
        (fun _ _ => encLIs (lletsProg nIn xs)) (fun _ => C1 * (nIn + (encLEs xs).length + 1)) (fun _ => C1))
    (hE : ∀ (nIn : ℕ) (xs : List LE) (a : ℕ),
      IsTwin TE 3 (fun ys m => ys = [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧
          HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn)
        (fun _ _ => encL ((List.range xs.length).map fun u => lletsReg nIn xs (nIn + u)))
        (fun _ => CE * (nIn + (encLEs xs).length + 1)) (fun _ => CE))
    (Wd n : ℕ) (xs : List LE) (o : List (ℕ × ℕ)) (a aO : ℕ) (hW : 1 ≤ Wd) (hok : LLetsOK xs n)
    (ho : ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd) :
    IsTwin (lpP T1 TE) 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), (aO : ℤ),
        (o.length : ℤ)] ∧ HeapAt m a (encLEs xs) ∧ HeapAt m aO (encPr o))
      (fun _ _ => encL (o.map (lpo Wd n xs)))
      (fun _ => C1 * (n + (encLEs xs).length + 1) + 7 * (encLIs (lletsProg n xs)).length +
        (1 + (kWk Wd n (lletsProg n xs) + 7 * ((lletsProg n xs).length + 1) +
          (rWk Wd n (lletsProg n xs) + 7 * ((n + (lletsProg n xs).length) * Wd) +
            (CE * (n + (encLEs xs).length + 1) + 7 * xs.length + (2 + o.length * 32) + 10) + 10) + 10)) + 10)
      (fun _ => C1 + CE + 8) := by
  have hwf := (lletsProg_facts hok).1
  -- stage 19: the loop over the pairs
  have h19 := isTwin_exists (fun t : ℕ × ℕ × ℕ × ℕ =>
    lpLoop_twin Wd n xs o a aO hW hok ho t.1 t.2.1 t.2.2.1 t.2.2.2)
  -- stage 16: the register table copied
  have hT16 : IsTwin (TE.call 3 16 [V 1, V 2, V 3]) 16
      (fun ys m => ∃ t : ℕ × ℕ × ℕ, ys = list16 Wd n xs o a aO t.1 t.2.1 t.2.2 ∧ HeapAt m a (encLEs xs) ∧
        HeapAt m aO (encPr o) ∧ HeapAt m t.2.2 (Rlist Wd n (lletsProg n xs)))
      (fun _ _ => Elist n xs) (fun _ => CE * (n + (encLEs xs).length + 1)) (fun _ => C1 + CE + 8) :=
    isTwin_exists fun t => (hE n xs a).callT rfl (by simp [Atom.WS]) _
      (by rintro ys m - ⟨rfl, hA, -, -⟩
          exact ⟨by simp [argVals, Atom.ev, list16, list13, list10, list9], hA, hok⟩) _ _
      (fun _ _ _ _ => le_refl _) (fun Z ys m _ _ hZ => ⟨by omega, by simp [Atom.Lit]⟩)
  have s16 := IsTwin.mat hT16 h19 (by
      rintro ys m - ⟨t, rfl, hA, hO, hR⟩
      refine ⟨(t.1, t.2.1, t.2.2, ((TE.call 3 16 [V 1, V 2, V 3]).run
        (list16 Wd n xs o a aO t.1 t.2.1 t.2.2) m).heap.length), ?_, ?_⟩
      · rw [env19_eq]; simp only [matEnv, length_Elist]
      · exact ⟨heapAt_matMem hO _ _ rfl _, heapAt_matMem hR _ _ rfl _, heapAt_append_self _ _ _⟩)
    (fun _ => CE * (n + (encLEs xs).length + 1) + 7 * xs.length + (2 + o.length * 32) + 10)
    (fun _ => C1 + CE + 8) (by intro _ _ _ _; simp [length_Elist]) (by intro _ _ _ _; omega)
  -- stage 13: the words copied
  have hT13 : IsTwin (rP.call 5 13 [V 0, V 1, V 8, V 9, V 12]) 13
      (fun ys m => ∃ t : ℕ × ℕ, ys = list13 Wd n xs o a aO t.1 t.2 ∧ HeapAt m a (encLEs xs) ∧
        HeapAt m aO (encPr o) ∧ HeapAt m t.1 (encLIs (lletsProg n xs)) ∧ HeapAt m t.2 (Klist Wd n (lletsProg n xs)))
      (fun _ _ => Rlist Wd n (lletsProg n xs)) (fun _ => rWk Wd n (lletsProg n xs)) (fun _ => C1 + CE + 8) :=
    isTwin_exists fun t => (rP_twin Wd n (lletsProg n xs) t.1 t.2 hW hwf).callT rfl (by simp [Atom.WS]) _
      (by rintro ys m - ⟨rfl, -, -, hP, hK⟩
          exact ⟨by simp [argVals, Atom.ev, list13, list10, list9], hP, hK⟩) _ _
      (fun _ _ _ _ => le_refl _) (fun Z ys m _ _ hZ => ⟨by omega, by simp [Atom.Lit]⟩)
  have s13 := IsTwin.mat hT13 s16 (by
      rintro ys m - ⟨t, rfl, hA, hO, -, -⟩
      refine ⟨(t.1, t.2, ((rP.call 5 13 [V 0, V 1, V 8, V 9, V 12]).run
        (list13 Wd n xs o a aO t.1 t.2) m).heap.length), ?_, ?_⟩
      · simp only [list16, matEnv, length_Rlist]
      · exact ⟨heapAt_matMem hA _ _ rfl _, heapAt_matMem hO _ _ rfl _, heapAt_append_self _ _ _⟩)
    (fun _ => rWk Wd n (lletsProg n xs) + 7 * ((n + (lletsProg n xs).length) * Wd) +
      (CE * (n + (encLEs xs).length + 1) + 7 * xs.length + (2 + o.length * 32) + 10) + 10)
    (fun _ => C1 + CE + 8) (by intro _ _ _ _; simp [length_Rlist]) (by intro _ _ _ _; omega)
  -- stage 10: the first free wires copied
  have hT10 : IsTwin (kP.call 4 10 [V 0, V 1, V 8, V 9]) 10
      (fun ys m => ∃ aP : ℕ, ys = list10 Wd n xs o a aO aP ∧ HeapAt m a (encLEs xs) ∧
        HeapAt m aO (encPr o) ∧ HeapAt m aP (encLIs (lletsProg n xs)))
      (fun _ _ => Klist Wd n (lletsProg n xs)) (fun _ => kWk Wd n (lletsProg n xs)) (fun _ => C1 + CE + 8) :=
    isTwin_exists fun aP => (kP_twin Wd n (lletsProg n xs) aP hW).callT rfl (by simp [Atom.WS]) _
      (by rintro ys m - ⟨rfl, -, -, hP⟩
          exact ⟨by simp [argVals, Atom.ev, list10, list9], hP⟩) _ _
      (fun _ _ _ _ => le_refl _) (fun Z ys m _ _ hZ => ⟨by omega, by simp [Atom.Lit]⟩)
  have s10 := IsTwin.mat hT10 s13 (by
      rintro ys m - ⟨aP, rfl, hA, hO, hP⟩
      refine ⟨(aP, ((kP.call 4 10 [V 0, V 1, V 8, V 9]).run (list10 Wd n xs o a aO aP) m).heap.length), ?_, ?_⟩
      · simp only [list13, matEnv, length_Klist]
      · exact ⟨heapAt_matMem hA _ _ rfl _, heapAt_matMem hO _ _ rfl _, heapAt_matMem hP _ _ rfl _,
          heapAt_append_self _ _ _⟩)
    (fun _ => kWk Wd n (lletsProg n xs) + 7 * ((lletsProg n xs).length + 1) +
      (rWk Wd n (lletsProg n xs) + 7 * ((n + (lletsProg n xs).length) * Wd) +
        (CE * (n + (encLEs xs).length + 1) + 7 * xs.length + (2 + o.length * 32) + 10) + 10) + 10)
    (fun _ => C1 + CE + 8) (by intro _ _ _ _; simp [length_Klist]) (by intro _ _ _ _; omega)
  -- stage 9: the instruction count
  have s9 := s10.bind .div (a := V 6) (b := L 4) (by simp [Atom.WS]) trivial
    (pre := fun ys m => ∃ aP : ℕ, ys = list9 Wd n xs o a aO aP ∧ HeapAt m a (encLEs xs) ∧
      HeapAt m aO (encPr o) ∧ HeapAt m aP (encLIs (lletsProg n xs)))
    (by
      rintro ys m - ⟨aP, rfl, hA, hO, hP⟩
      refine ⟨aP, ?_, hA, hO, hP⟩
      simp [list10, list9, Atom.ev, Op.app, length_encLIs])
    (fun _ => 1 + (kWk Wd n (lletsProg n xs) + 7 * ((lletsProg n xs).length + 1) +
      (rWk Wd n (lletsProg n xs) + 7 * ((n + (lletsProg n xs).length) * Wd) +
        (CE * (n + (encLEs xs).length + 1) + 7 * xs.length + (2 + o.length * 32) + 10) + 10) + 10))
    (fun _ => C1 + CE + 8) (by intro _ _ _ _; exact le_refl _)
    (by
      rintro Z ys m - ⟨aP, rfl, -, -, -⟩ hZ hE' - - -
      refine ⟨?_, hZ⟩
      have := hE' (((encLIs (lletsProg n xs)).length : ℕ) : ℤ) (by simp [list9])
      simp only [Int.natAbs_natCast] at this
      simp [list9, Atom.ev, Op.app, length_encLIs] at this ⊢
      omega)
  -- stage 6: the compiled program copied
  have hT6 : IsTwin (T1.call 3 6 [V 1, V 2, V 3]) 6
      (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), (aO : ℤ), (o.length : ℤ)] ∧
        HeapAt m a (encLEs xs) ∧ HeapAt m aO (encPr o))
      (fun _ _ => encLIs (lletsProg n xs)) (fun _ => C1 * (n + (encLEs xs).length + 1)) (fun _ => C1 + CE + 8) :=
    (h1 n xs a).callT rfl (by simp [Atom.WS]) _
      (by rintro ys m - ⟨rfl, hA, -⟩; exact ⟨by simp [argVals, Atom.ev], hA, hok⟩) _ _
      (fun _ _ _ _ => le_refl _) (fun Z ys m _ _ hZ => ⟨by omega, by simp [Atom.Lit]⟩)
  refine (IsTwin.mat hT6 s9 ?_ _ _ ?_ ?_).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)
  · rintro ys m - ⟨rfl, hA, hO⟩
    refine ⟨((T1.call 3 6 [V 1, V 2, V 3]).run [(Wd : ℤ), (n : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), (aO : ℤ),
      (o.length : ℤ)] m).heap.length, ?_, heapAt_matMem hA _ _ rfl _, heapAt_matMem hO _ _ rfl _,
      heapAt_append_self _ _ _⟩
    simp only [list9, matEnv, List.cons_append, List.nil_append]
  · intro _ _ _ _; exact le_refl _
  · intro _ _ _ _; omega


/-- **The output wires of a let-program** from twins of the compiler and of the register table. -/
theorem lprogOut_twin_of (hLP : lletsProg_twin_statement) (hEt : TW19.LLetsRegTwin) :
    ∃ (T : LProg) (C : ℕ), ∀ (Wd n : ℕ) (xs : List LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
    IsTwin T 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), (aO : ℤ),
        (o.length : ℤ)] ∧ HeapAt m a (encLEs xs) ∧ HeapAt m aO (encPr o) ∧ LLetsOK xs n ∧ 1 ≤ Wd ∧
        ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
      (fun _ _ => encL (o.map (lpo Wd n xs)))
      (fun _ => C * (n + (encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => C) := by
  obtain ⟨T1, C1, h1⟩ := hLP
  obtain ⟨TE, CE, hE⟩ := hEt
  refine ⟨lpP T1 TE, C1 + CE + 2100, fun Wd n xs o a aO => ?_⟩
  have hws : (lpP T1 TE).WS 6 :=
    (lpP_twin h1 hE 1 0 [] [] 0 0 le_rfl (lletsOK_nil 0) (by simp)).ws
  refine (isTwin_guard (Q := LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd) hws
    fun ⟨hok, hW, ho⟩ => (lpP_twin h1 hE Wd n xs o a aO hW hok ho).mono (fun _ _ _ hp => hp)
      (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => by omega)).mono ?_ (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · -- the bound
    have hl := (lletsProg_facts hok).2
    have h4 := lletsSize_le xs
    have h5 := length_xs_le xs
    have hb := lwP_bound Wd n (lletsProg n xs) hW
    have hv := length_encLIs (lletsProg n xs)
    obtain ⟨P, hP⟩ : ∃ P, (Wd + 1) ^ 2 = P := ⟨_, rfl⟩
    have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.one_le_pow _ _ (by omega)
    obtain ⟨Y, hY⟩ : ∃ Y, n + (encLEs xs).length + o.length + 1 = Y := ⟨_, rfl⟩
    have e1 : C1 * (n + (encLEs xs).length + 1) ≤ C1 * Y * P := by
      calc C1 * (n + (encLEs xs).length + 1) ≤ C1 * Y := Nat.mul_le_mul_left _ (by omega)
        _ ≤ C1 * Y * P := Nat.le_mul_of_pos_right _ hP1
    have e2 : CE * (n + (encLEs xs).length + 1) ≤ CE * Y * P := by
      calc CE * (n + (encLEs xs).length + 1) ≤ CE * Y := Nat.mul_le_mul_left _ (by omega)
        _ ≤ CE * Y * P := Nat.le_mul_of_pos_right _ hP1
    have e3 : 2000 * (n + (lletsProg n xs).length + 1) * (Wd + 1) ^ 2 ≤ 2000 * (Y * P) := by
      rw [hP, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have e4 : Y ≤ Y * P := Nat.le_mul_of_pos_right _ hP1
    have e5 : (C1 + CE + 2100) * (n + (encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2 =
        C1 * Y * P + CE * Y * P + 2100 * (Y * P) := by rw [hY, hP]; ring
    rw [e5]
    omega
  · rintro ys m - ⟨h1', h2', h3', h4', h5', h6'⟩
    exact ⟨⟨h4', h5', h6'⟩, h1', h2', h3'⟩


end TW9

end TwinLX

end LinearQuerySynthesis

