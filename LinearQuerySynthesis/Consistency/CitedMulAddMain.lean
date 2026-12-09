import LinearQuerySynthesis.Consistency.CitedMulAdd

/-! # Theorem F.1: the two passes and the multiply-accumulate circuit (`Sec6.mulAddCircuits`) -/


open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates

namespace MulAddProof

theorem vIn_vals (n : ℕ) (x y acc : CWord n → Bool) :
    vIn n (Sum.elim x (Sum.elim y acc)) 0 = (cwInt x).1 ∧
      vIn n (Sum.elim x (Sum.elim y acc)) 1 = (cwInt x).2 ∧
      vIn n (Sum.elim x (Sum.elim y acc)) 2 = (cwInt y).1 ∧
      vIn n (Sum.elim x (Sum.elim y acc)) 3 = (cwInt y).2 ∧
      vIn n (Sum.elim x (Sum.elim y acc)) 4 = (cwInt acc).1 ∧
      vIn n (Sum.elim x (Sum.elim y acc)) 5 = (cwInt acc).2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **First pass**: `|x, y, acc; t; 0⟩ ↦ |x, y, acc; t ⊕ (acc ⊞ g(x,y)); 0⟩`. `Gates.exists_circ_of_slc`
for the compiled `fwdProg P` at word size `2n + 2` (`fwd_circ`), the six input words sign-extended
by fan-out, the outputs the low `n` wires of variables `6` and `7`. -/
theorem exists_fwd (n P : ℕ) :
    ∃ (w : ℕ) (C : Circ ((CWord n ⊕ CWord n ⊕ CWord n) ⊕ CWord n ⊕ Fin w)),
      C.WF ∧ C.nonClifford ≤ 2 * (2 + 240 * (n + 1) ^ 2) ∧
      w ≤ 12 * (n + 1) + (2 + 240 * (n + 1) ^ 2) ∧
      ∀ x y acc t : CWord n → Bool,
        C.eval * ket (Sum.elim (Sum.elim x (Sum.elim y acc)) (Sum.elim t (zeros (Fin w)))) =
          ket (Sum.elim (Sum.elim x (Sum.elim y acc))
            (Sum.elim (fun p => xor (t p) (cwAdd n acc (g n P x y) p)) (zeros (Fin w)))) := by
  obtain ⟨w, C, h1, h2, h3, h4⟩ := exists_pass n (fwdProg P) (fwd_ok P) rfl
    (fun v hn hv => fwd_in n P hn v hv) (fwd_gates n P)
  refine ⟨w, C, h1, h2, h3, fun x y acc t => ?_⟩
  rw [h4]
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := vIn_vals n x y acc
  obtain ⟨f6, f7⟩ := fwd_eval P (vIn n (Sum.elim x (Sum.elim y acc)))
  have hw : ∀ p, outW n (SLC.letsEval (fwdProg P) (vIn n (Sum.elim x (Sum.elim y acc))) 6) p =
      cwAdd n acc (g n P x y) p := by
    rintro ⟨b, i⟩
    cases b
    · simp only [outW, Bool.false_eq_true, ite_false, f6, e0, e1, e2, e3, e4, cwAdd, g]
    · simp only [outW, ite_true, f7, e0, e1, e2, e3, e5, cwAdd, g]
  simp only [hw]

/-- **Second pass**: the same with `bwdProg P`, which adds `acc ⊞ (-g(x,y))`. -/
theorem exists_bwd (n P : ℕ) :
    ∃ (w : ℕ) (C : Circ ((CWord n ⊕ CWord n ⊕ CWord n) ⊕ CWord n ⊕ Fin w)),
      C.WF ∧ C.nonClifford ≤ 2 * (2 + 240 * (n + 1) ^ 2) ∧
      w ≤ 12 * (n + 1) + (2 + 240 * (n + 1) ^ 2) ∧
      ∀ x y acc t : CWord n → Bool,
        C.eval * ket (Sum.elim (Sum.elim x (Sum.elim y acc)) (Sum.elim t (zeros (Fin w)))) =
          ket (Sum.elim (Sum.elim x (Sum.elim y acc))
            (Sum.elim (fun p => xor (t p)
              (cwAdd n acc (-(g n P x y).1, -(g n P x y).2) p)) (zeros (Fin w)))) := by
  obtain ⟨w, C, h1, h2, h3, h4⟩ := exists_pass n (bwdProg P) (bwd_ok P) rfl
    (fun v hn hv => bwd_in n P hn v hv) (bwd_gates n P)
  refine ⟨w, C, h1, h2, h3, fun x y acc t => ?_⟩
  rw [h4]
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := vIn_vals n x y acc
  obtain ⟨f6, f7⟩ := bwd_eval P (vIn n (Sum.elim x (Sum.elim y acc)))
  have hw : ∀ p, outW n (SLC.letsEval (bwdProg P) (vIn n (Sum.elim x (Sum.elim y acc))) 6) p =
      cwAdd n acc (-(g n P x y).1, -(g n P x y).2) p := by
    rintro ⟨b, i⟩
    cases b
    · simp only [outW, Bool.false_eq_true, ite_false, f6, e0, e1, e2, e3, e4, cwAdd, g,
        sub_eq_add_neg]
    · simp only [outW, ite_true, f7, e0, e1, e2, e3, e5, cwAdd, g, sub_eq_add_neg]
  simp only [hw]

/-! ### The multiply–accumulate: two passes and a move -/

/-- The work register: the fresh word `t`, the work of pass one, the work of pass two. -/
abbrev MW (n w1 w2 : ℕ) : Type := CWord n ⊕ Fin w1 ⊕ Fin w2

/-- Its numbering. -/
noncomputable def mwE (n w1 w2 : ℕ) : MW n w1 w2 ≃ Fin (Fintype.card (MW n w1 w2)) :=
  Fintype.equivFin _

/-- The wires of the multiply–accumulate circuit. -/
abbrev MF (n w1 w2 : ℕ) : Type :=
  CWord n ⊕ CWord n ⊕ CWord n ⊕ Fin (Fintype.card (MW n w1 w2))

/-- A wire of the work register. -/
noncomputable def wk {n w1 w2 : ℕ} (a : MW n w1 w2) : MF n w1 w2 :=
  Sum.inr (Sum.inr (Sum.inr (mwE n w1 w2 a)))

/-- The accumulator wires. -/
def wA {n w1 w2 : ℕ} (c : CWord n) : MF n w1 w2 := Sum.inr (Sum.inr (Sum.inl c))

/-- The wires of the fresh word `t`. -/
noncomputable def wT {n w1 w2 : ℕ} (c : CWord n) : MF n w1 w2 := wk (Sum.inl c)

/-- The work register holding the word `s` in `t` and zeros elsewhere. -/
noncomputable def tw {n w1 w2 : ℕ} (s : CWord n → Bool) (j : Fin (Fintype.card (MW n w1 w2))) :
    Bool :=
  Sum.elim s (fun _ => false) ((mwE n w1 w2).symm j)

theorem tw_inl {n w1 w2 : ℕ} (s : CWord n → Bool) (c : CWord n) :
    tw (w1 := w1) (w2 := w2) s (mwE n w1 w2 (Sum.inl c)) = s c := by simp [tw]

theorem tw_inr {n w1 w2 : ℕ} (s : CWord n → Bool) (b : Fin w1 ⊕ Fin w2) :
    tw (w1 := w1) (w2 := w2) s (mwE n w1 w2 (Sum.inr b)) = false := by simp [tw]

/-- Pass one: `x, y, acc` as inputs, `t` as output. -/
noncomputable def f1 {n w1 w2 : ℕ} :
    (CWord n ⊕ CWord n ⊕ CWord n) ⊕ CWord n ⊕ Fin w1 → MF n w1 w2
  | .inl (.inl c) => .inl c
  | .inl (.inr (.inl c)) => .inr (.inl c)
  | .inl (.inr (.inr c)) => .inr (.inr (.inl c))
  | .inr (.inl c) => wk (.inl c)
  | .inr (.inr j) => wk (.inr (.inl j))

/-- Pass two: `x, y, t` as inputs, `acc` as output. -/
noncomputable def f2 {n w1 w2 : ℕ} :
    (CWord n ⊕ CWord n ⊕ CWord n) ⊕ CWord n ⊕ Fin w2 → MF n w1 w2
  | .inl (.inl c) => .inl c
  | .inl (.inr (.inl c)) => .inr (.inl c)
  | .inl (.inr (.inr c)) => wk (.inl c)
  | .inr (.inl c) => .inr (.inr (.inl c))
  | .inr (.inr j) => wk (.inr (.inr j))

theorem f1_injective {n w1 w2 : ℕ} : Function.Injective (f1 (n := n) (w1 := w1) (w2 := w2)) := by
  intro a b h
  rcases a with (c | c | c) | c | j <;> rcases b with (c' | c' | c') | c' | j' <;>
    simp_all [f1, wk]

theorem f2_injective {n w1 w2 : ℕ} : Function.Injective (f2 (n := n) (w1 := w1) (w2 := w2)) := by
  intro a b h
  rcases a with (c | c | c) | c | j <;> rcases b with (c' | c' | c') | c' | j' <;>
    simp_all [f2, wk]

/-- **The multiply–accumulate circuit, explicit.** For every word length `n` and every `P`: a
well-formed circuit on `x, y, acc` and `w ≤ 600 (n+1)²` work qubits with at most `1000 (n+1)²`
non-Clifford gates and `|x, y, acc, 0⟩ ↦ |x, y, acc ⊞ g(x,y), 0⟩`, `g = MulAddProof.g n P` the
exact complex product with each component divided by `2^P` and rounded down.

Construction: first pass into a fresh word `t`; second pass with the roles of `acc` and `t`
exchanged, which clears `acc` (`cwAdd_cwAdd_neg`); exchange `t` and `acc` by CNOTs.

Manuscript clause (`oracle_synthesis_10-12-26.tex:2055`): "For the products we use an exact
full-product reversible multiplier: schoolbook shift-and-add, with `b_mult` controlled additions into a
`2b_mult`-bit register for `b_mult`-bit operands, hence `O(b_mult²)` Toffolis; a complex product takes four real
products and two sums, is rounded once into the accumulator and is then uncomputed." -/
theorem exists_mulAdd (n P : ℕ) :
    ∃ (w : ℕ) (C : Circ (CWord n ⊕ CWord n ⊕ CWord n ⊕ Fin w)),
      C.WF ∧ C.nonClifford ≤ 1000 * (n + 1) ^ 2 ∧ w ≤ 600 * (n + 1) ^ 2 ∧
      ∀ x y acc : CWord n → Bool,
        C.eval * ket (Sum.elim x (Sum.elim y (Sum.elim acc (zeros (Fin w))))) =
          ket (Sum.elim x (Sum.elim y (Sum.elim (cwAdd n acc (g n P x y)) (zeros (Fin w))))) := by
  obtain ⟨w1, C1, hwf1, hnc1, hw1, hs1⟩ := exists_fwd n P
  obtain ⟨w2, C2, hwf2, hnc2, hw2, hs2⟩ := exists_bwd n P
  have hTA : ∀ c c' : CWord n, (wT c : MF n w1 w2) ≠ wA c' := fun c c' => by simp [wT, wA, wk]
  have hAinj : Function.Injective (wA : CWord n → MF n w1 w2) := fun c c' h => by
    simpa [wA] using h
  have hTinj : Function.Injective (wT : CWord n → MF n w1 w2) := fun c c' h => by
    simpa [wT, wk] using h
  have hmemL : ∀ c, c ∈ (Finset.univ : Finset (CWord n)).toList := fun c =>
    Finset.mem_toList.2 (Finset.mem_univ c)
  refine ⟨Fintype.card (MW n w1 w2),
    (Circ.relabel (f1 (w2 := w2)) C1 ++ Circ.relabel (f2 (w1 := w1)) C2) ++
      (((Finset.univ : Finset (CWord n)).toList.map fun c => Gate.CNOT (wT c) (wA c)) ++
        ((Finset.univ : Finset (CWord n)).toList.map fun c => Gate.CNOT (wA c) (wT c))),
    ?_, ?_, ?_, fun x y acc => ?_⟩
  · -- well formed
    intro gt hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg | hg
    · exact Col.WF_relabel f1_injective hwf1 gt hg
    · exact Col.WF_relabel f2_injective hwf2 gt hg
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg
      exact hTA c c
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg
      exact fun h => hTA c c h.symm
  · -- the non-Clifford count: two passes, CNOTs are Clifford
    have hL : ∀ (f g : CWord n → MF n w1 w2),
        Circ.nonClifford (((Finset.univ : Finset (CWord n)).toList.map
          fun c => Gate.CNOT (f c) (g c))) = 0 := by
      intro f g
      simp [Circ.nonClifford, Gate.nonClifford, Function.comp_def]
    rw [Circ.nonClifford_append, Circ.nonClifford_append, Circ.nonClifford_append, hL, hL,
      Circ.nonClifford_relabel, Circ.nonClifford_relabel]
    have hq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · -- the work register: `t` and the work of the two passes
    simp only [MW, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith
  · -- the semantics
    have e1 : (Circ.relabel (f1 (w2 := w2)) C1).eval *
          ket (Sum.elim x (Sum.elim y (Sum.elim acc (zeros (Fin (Fintype.card (MW n w1 w2))))))) =
        ket (Sum.elim x (Sum.elim y (Sum.elim acc (tw (cwAdd n acc (g n P x y)))))) := by
      refine Col.BPhase.relabel_mul_ket f1_injective (hs1 x y acc fun _ => false) ?_ ?_ ?_
      · funext a
        rcases a with (c | c | c) | c | j <;> simp [f1, wk, zeros]
      · funext a
        rcases a with (c | c | c) | c | j <;> simp [f1, wk, tw_inl, tw_inr, zeros]
      · intro w' hw'
        rcases w' with c | c | c | j
        · exact absurd rfl (hw' (.inl (.inl c)))
        · exact absurd rfl (hw' (.inl (.inr (.inl c))))
        · exact absurd rfl (hw' (.inl (.inr (.inr c))))
        · simp only [Sum.elim_inr, zeros, tw]
          cases ha : (mwE n w1 w2).symm j with
          | inl c =>
            refine absurd ?_ (hw' (.inr (.inl c)))
            show wk (Sum.inl c) = _
            simp only [wk]
            rw [← ha, Equiv.apply_symm_apply]
          | inr _ => rfl
    have e2 : (Circ.relabel (f2 (w1 := w1)) C2).eval *
          ket (Sum.elim x (Sum.elim y (Sum.elim acc (tw (cwAdd n acc (g n P x y)))))) =
        ket (Sum.elim x (Sum.elim y (Sum.elim (fun _ => false)
          (tw (w1 := w1) (w2 := w2) (cwAdd n acc (g n P x y)))))) := by
      have h := hs2 x y (cwAdd n acc (g n P x y)) acc
      rw [cwAdd_cwAdd_neg] at h
      refine Col.BPhase.relabel_mul_ket f2_injective h ?_ ?_ ?_
      · funext a
        rcases a with (c | c | c) | c | j <;> simp [f2, wk, tw_inl, tw_inr, zeros]
      · funext a
        rcases a with (c | c | c) | c | j <;> simp [f2, wk, tw_inl, tw_inr, zeros]
      · intro w' hw'
        rcases w' with c | c | c | j
        · rfl
        · rfl
        · exact absurd rfl (hw' (.inr (.inl c)))
        · rfl
    have e3 : Circ.eval (((Finset.univ : Finset (CWord n)).toList.map
            fun c => Gate.CNOT (wT c) (wA c)) ++
          ((Finset.univ : Finset (CWord n)).toList.map fun c => Gate.CNOT (wA c) (wT c))) *
          ket (Sum.elim x (Sum.elim y (Sum.elim (fun _ => false)
            (tw (w1 := w1) (w2 := w2) (cwAdd n acc (g n P x y)))))) =
        ket (Sum.elim x (Sum.elim y (Sum.elim (cwAdd n acc (g n P x y))
          (zeros (Fin (Fintype.card (MW n w1 w2))))))) := by
      have hcl : ∀ gt ∈ (((Finset.univ : Finset (CWord n)).toList.map
            fun c => Gate.CNOT (wT c) (wA c)) ++
          ((Finset.univ : Finset (CWord n)).toList.map fun c => Gate.CNOT (wA c) (wT c)) :
            Circ (MF n w1 w2)),
          Col.IsCl gt := by
        intro gt hg
        rcases List.mem_append.1 hg with hg | hg <;> obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg <;>
          trivial
      rw [Col.BPhase.eval_mul_ket_of_cl hcl, Col.clRun_append,
        Col.BPhase.clRun_cnots _ wT wA ((Finset.nodup_toList _).map hAinj)
          (fun a _ a' _ => hTA a a') _
          (Sum.elim x (Sum.elim y (Sum.elim (cwAdd n acc (g n P x y))
            (tw (w1 := w1) (w2 := w2) (cwAdd n acc (g n P x y)))))) ?_ ?_]
      · congr 1
        refine Col.BPhase.clRun_cnots _ wA wT ((Finset.nodup_toList _).map hTinj)
          (fun a _ a' _ h => hTA a' a h.symm) _ _ ?_ ?_
        · intro c _
          simp [wT, wA, wk, tw_inl, zeros]
        · intro w' hw'
          rcases w' with c | c | c | j
          · rfl
          · rfl
          · rfl
          · simp only [Sum.elim_inr, zeros, tw]
            cases ha : (mwE n w1 w2).symm j with
            | inl c =>
              refine absurd ?_ (hw' c (hmemL c))
              show wk (Sum.inl c) = _
              simp only [wk]
              rw [← ha, Equiv.apply_symm_apply]
            | inr _ => rfl
      · intro c _
        simp [wT, wA, wk, tw_inl]
      · intro w' hw'
        rcases w' with c | c | c | j
        · rfl
        · rfl
        · exact absurd rfl (hw' c (hmemL c))
        · rfl
    rw [Circ.eval_append, Circ.eval_append (Circ.relabel (f1 (w2 := w2)) C1), Matrix.mul_assoc,
      Matrix.mul_assoc, e1, e2, e3]

end MulAddProof

/-- **`MulAddCircuits` holds** (item 1): the hypothesis of Theorem F.1 is a theorem, with
`c = 1000`, `e = 2`. -/
theorem mulAddCircuits : MulAddCircuits := by
  refine ⟨1000, 2, fun n P => ?_⟩
  obtain ⟨w, C, hwf, hnc, hw, hsem⟩ := MulAddProof.exists_mulAdd n P
  have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  refine ⟨w, C, MulAddProof.g n P, hwf, ?_, ?_, MulAddProof.g_err n P, hsem⟩
  · calc (C.nonClifford : ℝ) ≤ ((1000 * (n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnc
      _ = 1000 * ((n : ℝ) + 1) ^ 2 := by push_cast; ring
  · calc (w : ℝ) ≤ ((600 * (n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hw
      _ = 600 * ((n : ℝ) + 1) ^ 2 := by push_cast; ring
      _ ≤ 1000 * ((n : ℝ) + 1) ^ 2 := by nlinarith

end Sec6

end LinearQuerySynthesis
