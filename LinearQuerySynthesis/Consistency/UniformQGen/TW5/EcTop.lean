import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcBuild2

set_option autoImplicit false

/-!
`ecP`: `KE = cWK - cW`, then `ecCore` called over `[a, Lin, KE, cW, cWK, resp, aI]`.
`ecB_pt`: over `bA`, from a memory holding the input entries `encNLU (encT tg) nos` at `a`,
`buildP ecP` writes `nos.flatMap (entOut tg KE cW resp (rowZ …))` (the entries compiled with the full
rows of the builder), with work `wBuild + 1 + ` the work of `ecCore`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen Refined.RS.GenA2 Elem NumL

/-- `ecCore` after the builder (depth `26`). -/
def ecP : LProg := .bind .sub (v 13) (v 12) (ecCore.call 7 27 [v 10, v 11, v 26, v 12, v 13, v 14, v 25])

theorem pt_call {T : LProg} {k d : ℕ} {args : List Atom} {L L' : List ℤ} {Q : Mem → Prop} {o : List ℤ}
    {W B : ℕ} (hd : L.length = d) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d)
    (hv : argVals L args = L') (hB : argsLmax args = 0) (h : PT T L' Q o W B) :
    PT (T.call k d args) L Q o W B := by
  subst hd
  have hk' : L'.length = k := by rw [← hv]; simp [argVals, hk]
  unfold PT at h
  rw [hk'] at h
  have := call h args hk hargs (fun xs m => xs = L ∧ Q m) (fun xs m _ hp => ⟨by rw [hp.1, hv], hp.2⟩)
  exact weaken this (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => by rw [hB]; simp)

theorem length_flatMap_range {w : ℕ} {f : ℕ → List ℤ} (hw : ∀ c, (f c).length = w) :
    ∀ n, ((List.range n).flatMap f).length = n * w
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range hw n]
    simp [hw]; ring

theorem heapAt_flat {m : Mem} {a w : ℕ} {f : ℕ → List ℤ} (hw : ∀ c, (f c).length = w) :
    ∀ n, HeapAt m a ((List.range n).flatMap f) → ∀ c < n, HeapAt m (a + c * w) (f c)
  | 0, _, c, hc => absurd hc (Nat.not_lt_zero c)
  | n + 1, h, c, hc => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
    · exact heapAt_flat hw n (heapAt_take h) c hc
    · subst hc
      have := heapAt_drop h
      rwa [length_flatMap_range hw c] at this

theorem length_rowZ (J jW cE K q KW G S A c : ℕ) : (rowZ J jW cE K q KW G S A c).length = A := by
  simp [rowZ]

theorem encIdx_rowZ (J jW cE K q KW G S A nT aR : ℕ) :
    encIdx nT (fun c => aR + c * (A * 2)) (rowZ J jW cE K q KW G S A) = idxC aR A nT := by
  simp [encIdx, idxC, length_rowZ]

theorem fst_lt_of_mem_rowZ {J jW cE K q KW G S A c : ℕ} {p : ℕ × ℕ} (h : p ∈ rowZ J jW cE K q KW G S A c) :
    p.1 < A := by
  simp only [rowZ, List.mem_map, List.mem_range] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ha

/-- **The builder followed by `ecCore`.** -/
theorem ecB_pt {T : Type} {tg : T → ℕ} {nos : List (NOp T)} {Q₀ : Mem → Prop} (hS : StableM Q₀)
    {J jW cE K q KW G S A nT a KE cW resp Bb : ℕ}
    (hnT : nT = 8 * (J + 1)) (hpw : jW < Bb) (h4 : 4 ≤ Bb) (hKE : KE < 2 ^ Bb)
    (hV : 8 * (J * cE + J + jW + cE + K + q + KW + G + S + A + nT + 16) < 2 ^ Bb)
    (hresp : resp = cW + KE + A) (htg : ∀ t, tg t < nT)
    (hIn : ∀ m, Q₀ m → HeapAt m a (encNLU (encT tg) nos))
    (hLk : ∀ t tgt, NOp.look t tgt ∈ nos → tgt.length = KE) :
    PT (buildP ecP) (bA J jW cE K q KW G S A nT a (encNLU (encT tg) nos).length cW (cW + KE) resp) Q₀
      (nos.flatMap (entOut tg KE cW resp (rowZ J jW cE K q KW G S A)))
      (wBuild jW A nT + (1 + (4 + 11 * (encNLU (encT tg) nos).length +
        (nos.map (wEnt tg KE (rowZ J jW cE K q KW G S A))).sum))) (max (Bb + 1) Bb) := by
  refine buildP_pt hS hnT hpw hV (fun h0 => ?_)
  set rows := rowZ J jW cE K q KW G S A
  have W : EcOK tg nos a KE cW resp (h0 + jW + 1 + nT * (A * 2)) nT (fun c => h0 + jW + 1 + c * (A * 2)) rows
      (fun m => Q₀ m ∧ HeapAt m (h0 + jW + 1) (rowsC J jW cE K q KW G S A nT) ∧
        HeapAt m (h0 + jW + 1 + nT * (A * 2)) (idxC (h0 + jW + 1) A nT)) :=
    { hS := stableM_and hS (stableM_and heapAt_stable heapAt_stable)
      hIn := fun m hm => hIn m hm.1
      hI := fun m hm => by rw [encIdx_rowZ]; exact hm.2.2
      hR := fun m hm c hc => heapAt_flat (fun c => length_encRow_rowZ J jW cE K q KW G S A c) nT hm.2.1 c hc
      hLk := fun t tgt h => ⟨hLk t tgt h, htg t, fun p hp => by
        have := fst_lt_of_mem_rowZ hp; omega⟩
      hKr := by omega }
  have hcore := ecCore_pt W
  unfold ecP eEnv bA
  simp only [List.cons_append, List.nil_append]
  refine pt_mono (pt_bindN .sub (v 13) (v 12) (by wsr) (by wsr) (x := KE)
    ((app_sub' (Nat.le_add_right cW KE)).trans (by rw [Nat.add_sub_cancel_left]))
    (lt_of_lt_of_le hKE (Nat.pow_le_pow_right two_pos le_rfl))
    (pt_call (by rfl) (by rfl) (allWS_spec (by decide)) (by rfl) (by rfl) (pt_mono hcore le_rfl h4))) le_rfl
    (by omega)

end TW5

end LP

end IBC

end LinearQuerySynthesis

