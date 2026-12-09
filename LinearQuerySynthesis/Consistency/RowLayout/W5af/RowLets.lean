import LinearQuerySynthesis.Consistency.TerminalRows.W5af.RowLets
import LinearQuerySynthesis.Gen.FqCost
import LinearQuerySynthesis.Gen.RowCost
import LinearQuerySynthesis.Consistency.RowLayout.W5af.TCI
set_option autoImplicit false

/-!
# Twins of the two let-programs of the row circuit

The row block of a level body (`RecordRowKinds.block`) compiles two let-programs with the
package's word compiler: the frequency decoder `FqC.QPar.Dec pz o` (`RecordWordFreq.Layout.gateList`)
and the row prefix `List.ofFn (RwC.RPar.preE pq pm pu pok o)` (`RecordWordRow.Layout.es`). Their
templates are the package's `Gen.FqT.decT` and `Gen.RowT.preP` (`decT_eval`, `preP_eval`).

* `dec_twin`: the compiled `decT` writes `encLEs ((R.Dec pz o).map LE.e)` from the 19 numbers
  `FqT.prms R pz o` and the three tables `fqTab R` (points, coordinates, inverses) in the heap, with
  work `23098 (fqOps R + 1)` (`FqT.decT_ob`) and fit width `(13 M³).size + 19`.
* `pre_twin`: the compiled `preP` writes `encLEs` of the row prefix from the used numbers of
  `RowT.prms` and the table `RowT.mgL R`, with work `11582 (rowOps R + 1)` and fit width
  `(17 M).size + 47`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen SLC TwinLX FqC RwC

/-- The layout of the template twins: parameters `[aP, aZ, aN, 0]`. -/
def Y0 : Lay := ⟨0, 1, 2, 3⟩

/-- Table `t` of a list of tables, `0` outside. -/
def tabFn (ts : List (List ℤ)) (t i : ℕ) : ℤ := (ts.getD t []).getD i 0

/-- **The tables `ts` through the directory at `aD`**: base and length of table `t` at `aD + 2 t`. -/
def TabDir (m : Mem) (aD : ℕ) (ts : List (List ℤ)) : Prop :=
  ∀ t < ts.length, ∃ b : ℕ, HeapAt m (aD + 2 * t) [(b : ℤ), ((ts.getD t []).length : ℤ)] ∧
    HeapAt m b (ts.getD t [])

theorem TabDir.tabAt {m : Mem} {aD : ℕ} {ts : List (List ℤ)} (h : TabDir m aD ts) {t : ℕ}
    (ht : t < ts.length) : TabAt (aD : ℤ) t m (tabFn ts t) := by
  obtain ⟨b, ⟨h1, h2⟩, h3, h4⟩ := h t ht
  simp only [List.length_cons, List.length_nil] at h1 h2
  have e0 := h2 0 (by omega)
  have e1 := h2 1 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at e0 e1
  refine ⟨aD, b, (ts.getD t []).length, rfl, by omega, e0, e1, h3,
    fun j hj => h4 j hj, fun j hj => ?_⟩
  simp only [tabFn]; exact List.getD_eq_default _ _ hj

/-- The heap holds the numbers `l` at the used indices of `ps`. -/
def PrmAt (m : Mem) (aP : ℕ) (ps : List ℕ) (l : List ℕ) : Prop :=
  ∀ i ∈ ps, aP + i < m.heap.length ∧ m.heap.getD (aP + i) 0 = ((l.getD i 0 : ℕ) : ℤ)

theorem PrmAt.of_heapAt {m : Mem} {aP : ℕ} {l : List ℕ} (ps : List ℕ) (hl : ∀ i ∈ ps, i < l.length)
    (h : HeapAt m aP (encL l)) : PrmAt m aP ps l := by
  intro i hi
  have hi' := hl i hi
  have hlen : (encL l).length = l.length := by simp [encL]
  refine ⟨by have := h.1; omega, ?_⟩
  rw [h.2 i (by omega)]
  simp [encL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']

/-! ### The frequency decoder -/

/-- The tables of the decoder: the points of the labels, the coordinates of their frequencies, the
inverses modulo `P` (`FqT.Tabs`). -/
def fqTab (R : QPar) : List (List ℤ) :=
  [(List.range R.s).map (fun a => (R.xa a : ℤ)),
    (List.range (R.s * R.L)).map (fun i => (R.ca (i / R.L) (i % R.L) : ℤ)),
    (List.range (R.L + 1)).map (fun j => (R.invP j : ℤ))]

theorem fqTab_tabs (R : QPar) : FqT.Tabs R (tabFn (fqTab R)) where
  xa a ha := by simp [tabFn, fqTab, ha]
  ca a ha l hl := by
    have h1 : a * R.L + l < R.s * R.L := by nlinarith
    have h2 : (a * R.L + l) / R.L = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl, Nat.zero_add]
    have h3 : (a * R.L + l) % R.L = l := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    simp [tabFn, fqTab, h1, h2, h3]
  inv j hj := by simp [tabFn, fqTab, show j < R.L + 1 by omega]

set_option maxRecDepth 100000 in
theorem usP_decT : ∀ x ∈ usP FqT.decT, (x % 3 = 0 ∧ x / 3 < 19) ∨ (x % 3 = 1 ∧ x / 3 < 3) := by decide

set_option maxRecDepth 100000 in
theorem wsB_decT : wsB 4 (cP Y0 [] FqT.decT 4) = true := by decide

set_option maxRecDepth 100000 in
theorem lmax_decT : (cP Y0 [] FqT.decT 4).lmax ≤ 18 := by decide

/-- A bound of the decoder's numbers. -/
def fqM (R : QPar) (pz o : ℕ) : ℕ := (FqT.prms R pz o).sum + 1

theorem le_sum_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := List.le_sum_of_mem h

theorem fq_envB (R : QPar) (pz o : ℕ) (hP : 1 ≤ R.P) :
    Gen.EnvB (FqT.env R pz o (tabFn (fqTab R))) (fqM R pz o) := by
  have hP3 : R.P ≤ (FqT.prms R pz o).sum := le_sum_of_mem (by simp [FqT.prms])
  refine ⟨⟨fun i => ?_, fun t i => by simp [FqT.env, fqM]⟩, fun i => by simp [FqT.env, fqM], fun t i => ?_⟩
  · simp only [FqT.env, fqM]
    by_cases hi : i < (FqT.prms R pz o).length
    · rw [List.getD_eq_getElem _ _ hi]; have := le_sum_of_mem (List.getElem_mem hi); omega
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  · simp only [FqT.env, fqM, tabFn]
    have hlt : ∀ x ∈ (fqTab R).getD t [], x.natAbs < R.P := by
      intro x hx
      rcases t with _ | _ | _ | t
      · simp only [fqTab, List.getD_cons_zero, List.mem_map, List.mem_range] at hx
        obtain ⟨a, -, rfl⟩ := hx; rw [Int.natAbs_natCast]; exact Nat.mod_lt _ (by omega)
      · simp only [fqTab, List.getD_cons_succ, List.getD_cons_zero, List.mem_map, List.mem_range] at hx
        obtain ⟨a, -, rfl⟩ := hx; rw [Int.natAbs_natCast]; exact Nat.mod_lt _ (by omega)
      · simp [fqTab] at hx; obtain ⟨a, -, rfl⟩ := hx
        have : NeZero R.P := ⟨by omega⟩
        simp only [QPar.invP, Int.natAbs_natCast]; exact ZMod.val_lt _
      · simp [fqTab] at hx
    by_cases hi : i < ((fqTab R).getD t []).length
    · rw [List.getD_eq_getElem _ _ hi]; have := hlt _ (List.getElem_mem hi); omega
    · rw [List.getD_eq_default _ _ (by omega)]; simp

/-- **The frequency decoder**: the compiled template `decT` writes the TwinLX encoding of
`FqC.QPar.Dec pz o` from its numbers and tables in the heap. -/
theorem dec_twin (R : QPar) (pz o aP aZ aN : ℕ) (hP : 1 ≤ R.P) :
    IsTwin (cP Y0 [] FqT.decT 4) 4
      (fun xs m => xs = [(aP : ℤ), (aZ : ℤ), (aN : ℤ), 0] ∧ HeapAt m aP (encL (FqT.prms R pz o)) ∧
        TabDir m aZ (fqTab R))
      (fun _ _ => encLEs ((R.Dec pz o).map Refined.LX.LE.e))
      (fun _ => 23098 * (FqT.fqOps R + 1)) (fun _ => (13 * fqM R pz o ^ 3).size + 19) := by
  set E := FqT.env R pz o (tabFn (fqTab R)) with hE
  have hTab : E.TabOK := FqT.tabOK R pz o _
  have hLt : ∀ Z, (13 * fqM R pz o ^ 3).size ≤ Z → PE.Lt E Z [] FqT.decT := by
    intro Z hZ
    refine PE.lt_of_cdA (M := fqM R pz o) (by simp [fqM]) (fq_envB R pz o hP) FqT.decT [] [] (BndCD.nil _) ?_
    rw [FqT.decT_cdA]
    simp only [bd]
    exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) hZ)
  have h := cP_twin FqT.decT Y0 4 wsB_decT E hTab _ hLt
    (fun xs m => xs = [(aP : ℤ), (aZ : ℤ), (aN : ℤ), 0] ∧ HeapAt m aP (encL (FqT.prms R pz o)) ∧
        TabDir m aZ (fqTab R)) (fun xs m ⟨hx, hp, ht⟩ => by
      subst hx
      refine ⟨⟨rfl, fun i hi => by simp at hi, by simp [Y0], rfl, fun i hi => by simp at hi⟩, ?_⟩
      have hpa := PrmAt.of_heapAt (l := FqT.prms R pz o) (List.range 19) (fun i hi => by
        simp at hi; simp [FqT.prms]; omega) hp
      refine ⟨by simp [Y0], by simp [Y0], by simp [Y0], fun _ => rfl, fun i hi => ?_, fun t hti => ?_,
        fun t hti => ?_⟩
      · have := usP_decT _ hi
        have hi' : i < 19 := by omega
        obtain ⟨h1, h2⟩ := hpa i (by simp [hi'])
        exact ⟨aP, by simp [Y0], h1, by rw [h2]; rfl⟩
      · have := usP_decT _ hti
        have ht' : t < 3 := by omega
        have hz : [(aP : ℤ), (aZ : ℤ), (aN : ℤ), 0].getD Y0.lZ 0 = (aZ : ℤ) := by simp [Y0]
        rw [hz]
        exact ht.tabAt (by simp [fqTab]; omega)
      · have := usP_decT _ hti; omega)
  have hAP : AP FqT.decT = 23098 := by decide
  refine h.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => by rw [hE, FqT.decT_eval R pz o _ (fqTab_tabs R)])
    (fun _ => ?_) (fun _ => ?_)
  · have := wbP_le E FqT.decT []
    rw [hAP, hE, FqT.decT_ob] at this
    exact this
  · have := lmax_decT; omega

/-! ### The row prefix -/


set_option maxRecDepth 100000 in
theorem usP_preP : ∀ x ∈ usP RowT.preP, (x % 3 = 0 ∧ x / 3 < 47) ∨ x = 2 := by decide

set_option maxRecDepth 100000 in
theorem wsB_preP : wsB 4 (cP Y0 [] RowT.preP 4) = true := by decide

set_option maxRecDepth 100000 in
theorem lmax_preP : (cP Y0 [] RowT.preP 4).lmax ≤ 46 := by decide

/-- The table of the prefix: the constants of the divisions by `j + 1`. -/
def rwTab (R : RPar) : List (List ℤ) := [(RowT.mgL R).map (fun x : ℕ => (x : ℤ))]

/-- A bound of the prefix's numbers. -/
def rwM (R : RPar) (pq pm pu pok o : ℕ) : ℕ := (RowT.prms R pq pm pu pok o).sum + 2 ^ R.tD + 1

theorem rw_envB (R : RPar) (pq pm pu pok o : ℕ) :
    Gen.EnvB (RowT.env R pq pm pu pok o (fun _ _ => 0)) (rwM R pq pm pu pok o) := by
  have hT := RowT.tabOK R pq pm pu pok o (fun _ _ => 0)
  refine ⟨⟨fun i => ?_, fun t i => ?_⟩, fun i => by simp [RowT.env], fun t i => by simp [RowT.env]⟩
  · simp only [RowT.env, rwM]
    generalize 2 ^ R.tD = T
    by_cases hi : i < (RowT.prms R pq pm pu pok o).length
    · rw [List.getD_eq_getElem _ _ hi]; have := le_sum_of_mem (List.getElem_mem hi); omega
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  · have := hT t i
    simp only [RowT.env, rwM] at this ⊢; omega

/-- **The row prefix**: the compiled template `preP` writes the TwinLX encoding of
`List.ofFn (RwC.RPar.preE pq pm pu pok o)` from the numbers it reads and the table `RowT.mgL R` in the
heap. -/
theorem pre_twin (R : RPar) (pq pm pu pok o aP aZ aN : ℕ) :
    IsTwin (cP Y0 [] RowT.preP 4) 4
      (fun xs m => xs = [(aP : ℤ), (aZ : ℤ), (aN : ℤ), 0] ∧ PrmAt m aP preIdx (RowT.prms R pq pm pu pok o) ∧
        TabDir m aN (rwTab R))
      (fun _ _ => encLEs ((List.ofFn (fun u : Fin R.nPre => R.preE pq pm pu pok o u)).map Refined.LX.LE.e))
      (fun _ => 11582 * (RowT.rowOps R + 1)) (fun _ => (17 * rwM R pq pm pu pok o).size + 47) := by
  set E := RowT.env R pq pm pu pok o (fun _ _ => 0) with hE
  have hTab : E.TabOK := RowT.tabOK R pq pm pu pok o _
  have hLt : ∀ Z, (17 * rwM R pq pm pu pok o).size ≤ Z → PE.Lt E Z [] RowT.preP := by
    intro Z hZ
    refine PE.lt_of_cdA (M := rwM R pq pm pu pok o) (by simp [rwM]) (rw_envB R pq pm pu pok o) RowT.preP [] []
      (BndCD.nil _) ?_
    rw [show RowT.preP.cdA [] = (17, 1) by decide]
    simp only [bd, pow_one]
    exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) hZ)
  have h := cP_twin RowT.preP Y0 4 wsB_preP E hTab _ hLt
    (fun xs m => xs = [(aP : ℤ), (aZ : ℤ), (aN : ℤ), 0] ∧ PrmAt m aP preIdx (RowT.prms R pq pm pu pok o) ∧
        TabDir m aN (rwTab R)) (fun xs m ⟨hx, hp, ht⟩ => by
      subst hx
      refine ⟨⟨rfl, fun i hi => by simp at hi, by simp [Y0], rfl, fun i hi => by simp at hi⟩, ?_⟩
      refine ⟨by simp [Y0], by simp [Y0], by simp [Y0], fun _ => rfl, fun i hi => ?_, fun t hti => ?_,
        fun t hti => ?_⟩
      · have hi' : i ∈ preIdx := by
          simp only [preIdx, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨3 * i, ⟨hi, by omega⟩, by omega⟩
        obtain ⟨h1, h2⟩ := hp i hi'
        exact ⟨aP, by simp [Y0], h1, by rw [h2]; rfl⟩
      · have := usP_preP _ hti; omega
      · have := usP_preP _ hti
        have ht0 : t = 0 := by omega
        subst ht0
        have hz : [(aP : ℤ), (aZ : ℤ), (aN : ℤ), 0].getD Y0.lN 0 = (aN : ℤ) := by simp [Y0]
        rw [hz]
        have h0 := ht.tabAt (t := 0) (by simp [rwTab])
        have hf : tabFn (rwTab R) 0 = fun i => ((E.tn 0 i : ℕ) : ℤ) := by
          funext i
          simp only [tabFn, rwTab, List.getD_cons_zero, hE, RowT.env]
          by_cases hi : i < (RowT.mgL R).length
          · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]; simp
          · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]; simp
        rw [hf] at h0; exact h0)
  have hAP : AP RowT.preP = 11582 := by decide
  have hob : RowT.preP.ob E [] ≤ RowT.rowOps R := by
    have := RowT.rowT_ob R pq pm pu pok o (fun _ _ => 0)
    rw [← hE] at this
    simp only [RowT.rowT, PE.ob] at this
    omega
  refine h.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => by rw [hE, RowT.preP_eval]) (fun _ => ?_) (fun _ => ?_)
  · have := wbP_le E RowT.preP []
    rw [hAP] at this
    exact this.trans (Nat.mul_le_mul_left _ (by omega))
  · have := lmax_preP; omega

end TC

end LP

end IBC

end LinearQuerySynthesis

