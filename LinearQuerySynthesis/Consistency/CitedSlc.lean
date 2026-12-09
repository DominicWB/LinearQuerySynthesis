import LinearQuerySynthesis.Consistency.CitedBennettGate
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_phase

/-! # Theorem F.1: a straight-line Boolean circuit as a clean Appendix F circuit (Bennett) -/

/-!
* copies the input qubits into the work wires `t < k` (CNOT, fan-out by `src`),
* runs Bennett's construction of the package (`Elem.bennett`: compute, CNOT the chosen wires
  `out o` into the output qubits, uncompute) on the work wires,
* undoes the copies, realizing `|x, y, 0⟩ ↦ |x, y ⊕ f(x), 0⟩`,

translated to Appendix F gates by `Gates.ofRG` (`Consistency/CitedBennettGate.lean`). The proof is
`Elem.bennett_spec` and `Elem.copyRC_spec` on `ZMod 2` states, read on kets through
`Gates.clRun_map_ofRG` and `Sec6.Col.BPhase.eval_mul_ket_of_cl`. Non-Clifford gates: one Toffoli
per `and` gate of `gs` in each of the two passes.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Gates

open SLC

/-- **The input assignment of a straight-line circuit read from qubits.** Input wire `t < k` of
the straight-line circuit holds the bit of the qubit `src t`, or `0` when `src t = none`. One qubit
may feed several wires (fan-out: this is how an `n`-bit two's complement word is sign-extended to
the word size of the let-program). -/
def slcIn {I : Type*} {k : ℕ} (src : Fin k → Option I) (x : I → Bool) : ℕ → ZMod 2 := fun t =>
  if h : t < k then
    (match src ⟨t, h⟩ with
      | some i => if x i then 1 else 0
      | none => 0)
  else 0

/-! ### Toffoli counts and well-formedness of the package's Bennett circuit -/

section Aux

open Elem

variable {W : Type*}

theorem ccxCount_append (a b : RCirc W) : ccxCount (a ++ b) = ccxCount a + ccxCount b := by
  induction a with
  | nil => simp [ccxCount]
  | cons g a ih =>
    cases g with
    | X i => simpa [ccxCount] using ih
    | CNOT c t => simpa [ccxCount] using ih
    | CCX p q t => simp only [List.cons_append, ccxCount, ih]; omega

theorem ccxCount_reverse (c : RCirc W) : ccxCount c.reverse = ccxCount c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    rw [List.reverse_cons, ccxCount_append, ih]
    cases g <;> simp [ccxCount]

theorem ccxCount_copyRC (l : List (W × W)) : ccxCount (copyRC l) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => simpa [copyRC, ccxCount] using ih

theorem ccxCount_gateRC_le (pos : ℕ → W) (k : ℕ) (g : Gt) : ccxCount (gateRC pos k g) ≤ 1 := by
  cases g with
  | const b => simp only [gateRC]; split_ifs <;> simp [ccxCount]
  | not i => simp [gateRC, ccxCount]
  | and i j => simp only [gateRC]; split_ifs <;> simp [ccxCount]
  | xor i j => simp only [gateRC]; split_ifs <;> simp [ccxCount]

theorem rgwf_copyRC {l : List (W × W)} (hl : ∀ p ∈ l, p.1 ≠ p.2) : ∀ r ∈ copyRC l, RGWF r := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  exact hl p hp

theorem ccxCount_fwdRC_le (pos : ℕ → W) : ∀ (k : ℕ) (gs : List Gt),
    ccxCount (fwdRC pos k gs) ≤ gs.length
  | _, [] => by simp [fwdRC, ccxCount]
  | k, g :: gs => by
    rw [fwdRC, ccxCount_append, List.length_cons]
    have := ccxCount_gateRC_le pos k g
    have := ccxCount_fwdRC_le pos (k + 1) gs
    omega

variable [DecidableEq W] [Fintype W]

theorem rgwf_gateRC {pos : ℕ → W} {k : ℕ} (hinj : InjBelow pos (k + 1)) {g : Gt}
    (hg : g.Reads k) : ∀ r ∈ gateRC pos k g, RGWF r := by
  have hne : ∀ i, i < k → pos i ≠ pos k := fun i hi => hinj.ne (by omega) (by omega) (by omega)
  intro r hr
  cases g with
  | const b =>
    simp only [gateRC] at hr
    split_ifs at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; trivial
    · simp at hr
  | not i =>
    simp only [gateRC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hne i hg
    · trivial
  | and i j =>
    simp only [gateRC] at hr
    split_ifs at hr with hij
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact hne i hg.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ⟨hinj.ne (by have := hg.1; omega) (by have := hg.2; omega) hij, hne i hg.1, hne j hg.2⟩
  | xor i j =>
    simp only [gateRC] at hr
    split_ifs at hr with hij
    · simp at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hne i hg.1
      · exact hne j hg.2

theorem rgwf_fwdRC {pos : ℕ → W} : ∀ {k : ℕ} {gs : List Gt}, InjBelow pos (k + gs.length) →
    SLC.WF k gs → ∀ r ∈ fwdRC pos k gs, RGWF r
  | _, [], _, _ => by simp [fwdRC]
  | k, g :: gs, hinj, hwf => by
    have hg : g.Reads k := hwf 0 (by simp)
    have hwf' : SLC.WF (k + 1) gs := fun j hj => by
      have := hwf (j + 1) (by simpa using hj)
      rw [show k + (j + 1) = k + 1 + j by omega] at this
      exact this
    intro r hr
    rw [fwdRC, List.mem_append] at hr
    rcases hr with hr | hr
    · exact rgwf_gateRC (hinj.mono (by simp)) hg r hr
    · exact rgwf_fwdRC (hinj.mono (by rw [List.length_cons]; omega)) hwf' r hr

end Aux

/-- **Bennett's construction in the gate model of Appendix F** (shared by items 1 and 2, and usable
for any classical reversible step, for example a witness of `PhaseCircuits`).

For a well-formed straight-line circuit `gs` on `k` input wires (`SLCircuit.lean`), input qubits
`I`, output qubits `O` and `k + |gs|` work qubits: copy the inputs into the work wires (CNOT), run
the gates into clean wires (`X`, CNOT, Toffoli: `Elem.gateRC`), add the chosen wires `out o` into
the output qubits (CNOT), and undo. The circuit is well formed, has at most `2 |gs|` non-Clifford
gates (one Toffoli per `and` gate, twice), and on clean work maps
`|x, y, 0⟩ ↦ |x, y ⊕ f(x), 0⟩` with `f(x)_o = run (slcIn src x) k gs (out o)`.

Manuscript clause: `oracle_synthesis_10-12-26.tex:2055`, "The same registers can hold the loaded
arrays and the fixed-point arithmetic throughout the procedure. With reversible uncomputation,
this uses near-linear workspace". No hypothesis beyond well-formedness. -/
theorem exists_circ_of_slc {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {k : ℕ} {gs : List Gt} (hwf : WF k gs) (src : Fin k → Option I)
    (out : O → ℕ) (hout : ∀ o, out o < k + gs.length) :
    ∃ C : Circ (I ⊕ O ⊕ Fin (k + gs.length)),
      C.WF ∧ C.nonClifford ≤ 2 * gs.length ∧
      ∀ (x : I → Bool) (y : O → Bool),
        C.eval * ket (Sum.elim x (Sum.elim y (zeros (Fin (k + gs.length))))) =
          ket (Sum.elim x (Sum.elim
            (fun o => xor (y o) (decide (run (slcIn src x) k gs (out o) = 1)))
            (zeros (Fin (k + gs.length))))) := by
  rcases Nat.eq_zero_or_pos (k + gs.length) with h0 | hpos
  · -- no wires: `O` is empty and the empty circuit serves
    have hO : IsEmpty O := ⟨fun o => by have := hout o; omega⟩
    refine ⟨[], fun g hg => by simp at hg, by simp [Circ.nonClifford], fun x y => ?_⟩
    have hy : (fun o => xor (y o) (decide (run (slcIn src x) k gs (out o) = 1))) = y :=
      funext fun o => isEmptyElim o
    rw [hy, Circ.eval, Matrix.one_mul]
  · -- the work wire of number `n` (the default for `n ≥ k + |gs|` is never used)
    let pos : ℕ → I ⊕ O ⊕ Fin (k + gs.length) := fun n =>
      Sum.inr (Sum.inr (if h : n < k + gs.length then ⟨n, h⟩ else ⟨0, hpos⟩))
    have hpos_lt : ∀ n (h : n < k + gs.length), pos n = Sum.inr (Sum.inr ⟨n, h⟩) :=
      fun n h => by simp [pos, h]
    have hinj : Elem.InjBelow pos (k + gs.length) := fun i j hi hj e => by
      rw [hpos_lt i hi, hpos_lt j hj] at e
      simpa using e
    have hpos_inl : ∀ n i, pos n ≠ Sum.inl i := fun n i => by simp [pos]
    have hpos_inrl : ∀ n o, pos n ≠ Sum.inr (Sum.inl o) := fun n o => by simp [pos]
    -- the copies of the inputs into the work wires `t < k`
    let cps : List ((I ⊕ O ⊕ Fin (k + gs.length)) × (I ⊕ O ⊕ Fin (k + gs.length))) :=
      (List.finRange k).filterMap fun t => (src t).map fun i => (Sum.inl i, pos t)
    have hmem : ∀ p ∈ cps, ∃ (t : Fin k) (i : I), src t = some i ∧ (Sum.inl i, pos t) = p := by
      intro p hp
      obtain ⟨t, -, ht⟩ := List.mem_filterMap.1 hp
      obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.1 ht
      exact ⟨t, i, hi, e⟩
    have hmem' : ∀ (t : Fin k) (i : I), src t = some i → (Sum.inl i, pos t) ∈ cps :=
      fun t i h => List.mem_filterMap.2 ⟨t, List.mem_finRange t, by simp [h]⟩
    have hcnd : (cps.map Prod.snd).Nodup := by
      rw [List.map_filterMap]
      refine List.Nodup.filterMap (fun t t' b hb hb' => ?_) (List.nodup_finRange k)
      simp only [Option.map_map, Function.comp_def, Option.mem_def, Option.map_eq_some_iff] at hb hb'
      obtain ⟨_, -, rfl⟩ := hb
      obtain ⟨_, -, e⟩ := hb'
      exact Fin.ext (hinj t' t (by have := t'.2; omega) (by have := t.2; omega) e).symm
    have hcst : ∀ p ∈ cps, ∀ q ∈ cps, p.1 ≠ q.2 := by
      intro p hp q hq
      obtain ⟨t, i, -, rfl⟩ := hmem p hp
      obtain ⟨t', i', -, rfl⟩ := hmem q hq
      exact fun e => hpos_inl t' i e.symm
    -- the outputs
    let l : List (ℕ × (I ⊕ O ⊕ Fin (k + gs.length))) :=
      (Finset.univ : Finset O).toList.map fun o => (out o, Sum.inr (Sum.inl o))
    have hlmem : ∀ o : O, (out o, (Sum.inr (Sum.inl o) : I ⊕ O ⊕ Fin (k + gs.length))) ∈ l :=
      fun o => List.mem_map.2 ⟨o, Finset.mem_toList.2 (Finset.mem_univ o), rfl⟩
    have hlnd : (l.map Prod.snd).Nodup := by
      rw [List.map_map]
      refine List.Nodup.map (fun o o' e => ?_) (Finset.nodup_toList _)
      simpa using e
    have hlout : ∀ o ∈ l, o.1 < k + gs.length := by
      intro p hp
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 hp
      exact hout o
    have hltgt : ∀ o ∈ l, ∀ n, n < k + gs.length → pos n ≠ o.2 := by
      intro p hp n _
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 hp
      exact hpos_inrl n o
    -- the whole reversible circuit
    let R : Elem.RCirc (I ⊕ O ⊕ Fin (k + gs.length)) :=
      Elem.copyRC cps ++ Elem.bennett pos k gs l ++ Elem.copyRC cps
    have hR : ∀ g ∈ R, RGWF g := by
      have hc : ∀ g ∈ Elem.copyRC cps, RGWF g := rgwf_copyRC fun p hp => hcst p hp p hp
      have hf : ∀ g ∈ Elem.fwdRC pos k gs, RGWF g := rgwf_fwdRC hinj hwf
      intro g hg
      simp only [R, Elem.bennett, List.mem_append, Elem.RCirc.rev, List.mem_reverse,
        or_assoc] at hg
      rcases hg with hg | hg | hg | hg | hg
      · exact hc g hg
      · exact hf g hg
      · refine rgwf_copyRC (fun p hp => ?_) g hg
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
        exact hltgt o ho o.1 (hlout o ho)
      · exact hf g hg
      · exact hc g hg
    refine ⟨R.map ofRG, wf_map_ofRG hR, ?_, fun x y => ?_⟩
    · -- the non-Clifford count
      rw [nonClifford_map_ofRG]
      simp only [R, Elem.bennett, Elem.RCirc.rev, ccxCount_append, ccxCount_copyRC,
        ccxCount_reverse]
      have := ccxCount_fwdRC_le pos k gs
      omega
    · -- the semantics, on `ZMod 2` states
      have hcl : ∀ g ∈ R.map ofRG, Sec6.Col.IsCl g := by
        intro g hg
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hg
        exact isCl_ofRG r
      suffices hfin : Elem.RCirc.perm R (zOfB (Sum.elim x (Sum.elim y (zeros _)))) =
          zOfB (Sum.elim x (Sum.elim
            (fun o => xor (y o) (decide (run (slcIn src x) k gs (out o) = 1)))
            (zeros (Fin (k + gs.length))))) by
        rw [Sec6.Col.BPhase.eval_mul_ket_of_cl hcl, clRun_map_ofRG hR, hfin, bOfZ_zOfB]
      set z0 : Elem.St (I ⊕ O ⊕ Fin (k + gs.length)) :=
        zOfB (Sum.elim x (Sum.elim y (zeros (Fin (k + gs.length))))) with hz0
      set z1 := Elem.RCirc.perm (Elem.copyRC cps) z0 with hz1
      set z2 := Elem.RCirc.perm (Elem.bennett pos k gs l) z1 with hz2
      have hperm : Elem.RCirc.perm R z0 = Elem.RCirc.perm (Elem.copyRC cps) z2 := by
        simp only [R, Elem.RCirc.perm_append, Equiv.Perm.mul_apply, hz2, hz1]
      obtain ⟨hc1, hc2⟩ := Elem.copyRC_spec cps hcnd hcst z0
      -- a wire that is not a copy target
      have hnot : ∀ w, (∀ (t : Fin k) (i : I), src t = some i → pos t ≠ w) →
          ∀ p ∈ cps, p.2 ≠ w := by
        intro w hw p hp
        obtain ⟨t, i, hti, rfl⟩ := hmem p hp
        exact hw t i hti
      have hz0r : ∀ n, z0 (pos n) = 0 := fun n => by simp [hz0, pos, zOfB, zb, zeros]
      -- after the copies: the work wires below `k` hold the inputs, the others are clean
      have hz1k : ∀ n, n < k → z1 (pos n) = slcIn src x n := by
        intro n hn
        simp only [slcIn, hn, ↓reduceDIte]
        cases hs : src ⟨n, hn⟩ with
        | none =>
          have hnt : ∀ p ∈ cps, p.2 ≠ pos n := hnot _ fun t i hti e => by
            have ht : t = ⟨n, hn⟩ := Fin.ext (hinj _ _ (by have := t.2; omega) (by omega) e)
            rw [ht, hs] at hti
            exact absurd hti (by simp)
          rw [hz1, hc2 _ hnt, hz0r]
        | some i =>
          have := hc1 _ (hmem' ⟨n, hn⟩ i hs)
          simp only at this
          rw [hz1, this, hz0r, zero_add, hz0]
          rfl
      have hclean : Elem.Clean pos k gs.length z1 := by
        intro n hn1 hn2
        have hnt : ∀ p ∈ cps, p.2 ≠ pos n := hnot _ fun t i _ e => by
          have := hinj _ _ (by have := t.2; omega) hn2 e
          have := t.2
          omega
        rw [hz1, hc2 _ hnt, hz0r]
      obtain ⟨hb1, hb2⟩ := Elem.bennett_spec hinj hwf hlnd hlout hltgt hclean
      rw [← hz2] at hb1 hb2
      have hb2' : ∀ w, (∀ o : O, (Sum.inr (Sum.inl o) : I ⊕ O ⊕ Fin (k + gs.length)) ≠ w) →
          z2 w = z1 w := by
        intro w hw
        refine hb2 w fun p hp => ?_
        obtain ⟨o, -, rfl⟩ := List.mem_map.1 hp
        exact hw o
      have hrun : ∀ o : O, z2 (Sum.inr (Sum.inl o)) =
          z1 (Sum.inr (Sum.inl o)) + run (slcIn src x) k gs (out o) := by
        intro o
        have := hb1 _ (hlmem o)
        simp only at this
        rw [this, Elem.run_congr hwf (fun i hi => hz1k i hi) (out o) (hout o)]
      obtain ⟨hd1, hd2⟩ := Elem.copyRC_spec cps hcnd hcst z2
      rw [hperm]
      funext w
      rcases w with i | o | j
      · -- an input qubit
        have hnt : ∀ p ∈ cps, p.2 ≠ Sum.inl i := hnot _ fun t _ _ e => hpos_inl t i e
        rw [hd2 _ hnt, hb2' _ (fun o e => by simp at e), hz1, hc2 _ hnt]
        simp [hz0, zOfB]
      · -- an output qubit
        have hnt : ∀ p ∈ cps, p.2 ≠ Sum.inr (Sum.inl o) :=
          hnot _ fun t _ _ e => hpos_inrl t o e
        rw [hd2 _ hnt, hrun o, hz1, hc2 _ hnt]
        simp only [hz0, zOfB, Sum.elim_inr, Sum.elim_inl]
        generalize run (slcIn src x) k gs (out o) = r
        generalize y o = b
        revert r b
        decide
      · -- a work qubit: `pos j`
        have hj : (Sum.inr (Sum.inr j) : I ⊕ O ⊕ Fin (k + gs.length)) = pos j.1 :=
          (hpos_lt j.1 j.2).symm
        have hz2j : ∀ n, z2 (pos n) = z1 (pos n) := fun n =>
          hb2' _ fun o e => hpos_inrl n o e.symm
        rw [hj]
        have ht : (zOfB (Sum.elim x (Sum.elim (fun o => xor (y o)
            (decide (run (slcIn src x) k gs (out o) = 1))) (zeros (Fin (k + gs.length))))))
            (pos j.1) = 0 := by
          simp [pos, zOfB, zb, zeros]
        rw [ht]
        by_cases hjt : ∃ (t : Fin k) (i : I), src t = some i ∧ pos t = pos j.1
        · obtain ⟨t, i, hti, e⟩ := hjt
          rw [← e]
          have h1 := hd1 _ (hmem' t i hti)
          have h2 := hc1 _ (hmem' t i hti)
          simp only at h1 h2
          have hnt : ∀ p ∈ cps, p.2 ≠ Sum.inl i := hnot _ fun t' _ _ e' => hpos_inl t' i e'
          have hz2i : z2 (Sum.inl i) = z1 (Sum.inl i) := hb2' _ fun o e' => by simp at e'
          have hz1i : z1 (Sum.inl i) = z0 (Sum.inl i) := by rw [hz1]; exact hc2 _ hnt
          have hz1t : z1 (pos t) = z0 (pos t) + z0 (Sum.inl i) := by rw [hz1]; exact h2
          rw [h1, hz2j, hz2i, hz1i, hz1t, hz0r, zero_add]
          generalize z0 (Sum.inl i) = a
          revert a
          decide
        · push Not at hjt
          have hnt : ∀ p ∈ cps, p.2 ≠ pos j.1 := hnot _ fun t i hti => hjt t i hti
          rw [hd2 _ hnt, hz2j, hz1, hc2 _ hnt, hz0r]

end Gates

end LinearQuerySynthesis
