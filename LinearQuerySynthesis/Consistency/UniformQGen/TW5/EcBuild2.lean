import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcBuild

set_option autoImplicit false

/-!
`buildP_pt`: over `bA`, from a memory with a stable fact `Q₀`, `buildP ec` writes what `ec` writes
at the levels `eEnv … h0` (`h0` the heap length at entry) from a memory with `Q₀`, the rows `rowsC`
at `h0 + jW + 1` and the index `idxC` right after them; work `wBuild jW A nT` plus the work of `ec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- The levels of the rows loop. -/
def rEnv (J jW cE K q KW G S A nT a Lin cW cWK resp h0 : ℕ) : List ℤ :=
  bA J jW cE K q KW G S A nT a Lin cW cWK resp ++ [(h0 : ℤ), ((h0 + jW + 1 : ℕ) : ℤ), ((jW + 3 : ℕ) : ℤ),
    ((K * 3 : ℕ) : ℤ), ((K * 3 + q : ℕ) : ℤ), ((K * 2 : ℕ) : ℤ), ((K * 2 + G : ℕ) : ℤ),
    ((K * 2 + G + 1 : ℕ) : ℤ), ((G + 1 : ℕ) : ℤ), ((A * 2 : ℕ) : ℤ)]

theorem heapAt_stable {a : ℕ} {l : List ℤ} : StableM fun m => HeapAt m a l :=
  fun _ P env h => heapAt_run h P env

theorem stableM_and {P R : Mem → Prop} (hP : StableM P) (hR : StableM R) : StableM fun m => P m ∧ R m :=
  fun m X env h => ⟨hP m X env h.1, hR m X env h.2⟩

theorem rowP_ws : rowP.WS 16 := by
  have h := (rowP_ph (Q := fun _ => False) (fun _ _ _ h => h) (fun _ h => h.elim) rfl rfl
    (J := 0) (cE := 0) (K := 0) (q := 0) (KW := 0) (G := 0) (S := 0) (A := 0) (h0 := 0) (jW := 0) (tc := 0)
    (Bb := 10) (by norm_num) (by norm_num)).1.ws
  simpa [rArgs] using h

theorem idxP_ph {Q₀ : Mem → Prop} (hS : StableM Q₀) {J jW cE K q KW G S A nT a Lin cW cWK resp h0 Bb tc : ℕ} (hc : tc < nT) :
    PH idxP (eEnv J jW cE K q KW G S A nT a Lin cW cWK resp h0 ++ [(tc : ℤ)])
      (fun m => Q₀ m ∧ HeapAt m (h0 + jW + 1) (rowsC J jW cE K q KW G S A nT)) [] 6 Bb
      [((h0 + jW + 1 + tc * (A * 2) : ℕ) : ℤ), (A : ℤ)] := by
  have hle : tc * (A * 2) ≤ nT * (A * 2) := Nat.mul_le_mul_right _ hc.le
  unfold idxP eEnv bA
  simp only [List.cons_append, List.nil_append]
  refine ph_mono (W := 1 + (1 + (2 + 2))) ?_ (by norm_num) le_rfl
  refine ph_bindP .mul (v 26) (v 24) (by wsr) (by wsr) (x := tc * (A * 2)) (app_mul' _ _)
    (fun m hm => by have := hm.2.1; rw [length_rowsC] at this; omega) ?_
  flat
  refine ph_bindP .add (v 16) (v 27) (by wsr) (by wsr) (x := h0 + jW + 1 + tc * (A * 2)) (app_add' _ _)
    (fun m hm => by have := hm.2.1; rw [length_rowsC] at this; omega) ?_
  flat
  exact ph_eq (ph_mono (ph_seq (ph_push (v 28) (by wsr) rfl)
    (Q' := fun m => Q₀ m ∧ HeapAt m (h0 + jW + 1) (rowsC J jW cE K q KW G S A nT))
    (fun m hm => ⟨hS m _ _ hm.1, heapAt_run hm.2 _ _⟩)
    (ph_push (v 8) (by wsr) rfl)) le_rfl (by simp [Atom.lmax])) rfl rfl

theorem idxC_flat (aR A nT : ℕ) :
    (List.range nT).flatMap (fun c => [((aR + c * (A * 2) : ℕ) : ℤ), (A : ℤ)]) = idxC aR A nT := rfl

theorem rowsC_flat (J jW cE K q KW G S A nT : ℕ) :
    (List.range nT).flatMap (fun c => encRow (rowZ J jW cE K q KW G S A c)) = rowsC J jW cE K q KW G S A nT := rfl

set_option maxHeartbeats 1000000 in
theorem restP_pt {Q₀ : Mem → Prop} (hS : StableM Q₀) {ec : LProg}
    {J jW cE K q KW G S A nT a Lin cW cWK resp h0 Bb : ℕ} {oE : List ℤ} {WE BE : ℕ}
    (hnT : nT = 8 * (J + 1)) (hV : 8 * (J * cE + J + jW + cE + K + q + KW + G + S + A + nT + 16) < 2 ^ Bb)
    (hec : PT ec (eEnv J jW cE K q KW G S A nT a Lin cW cWK resp h0)
      (fun m => Q₀ m ∧ HeapAt m (h0 + jW + 1) (rowsC J jW cE K q KW G S A nT) ∧
        HeapAt m (h0 + jW + 1 + nT * (A * 2)) (idxC (h0 + jW + 1) A nT)) oE WE BE) :
    PT (restP ec) (bA J jW cE K q KW G S A nT a Lin cW cWK resp ++ [(h0 : ℤ)] ++ [((h0 + jW + 1 : ℕ) : ℤ)])
      (fun m => Q₀ m ∧ HeapAt m h0 (pwL jW) ∧ m.heap.length = h0 + jW + 1) oE
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((2 + nT * (wRow A + 2)) + (1 + ((2 + nT * (6 + 2)) + WE)))))))))))
      (max Bb (max Bb BE)) := by
  have hb : ∀ x, x ≤ 8 * (J * cE + J + jW + cE + K + q + KW + G + S + A + nT + 16) →
      x < 2 ^ (max Bb (max Bb BE)) :=
    fun x hx => lt_of_lt_of_le (lt_of_le_of_lt hx hV) (Nat.pow_le_pow_right two_pos (le_max_left _ _))
  have hSp : StableM fun m => Q₀ m ∧ HeapAt m h0 (pwL jW) := stableM_and hS heapAt_stable
  have hSr : StableM fun m => Q₀ m ∧ HeapAt m (h0 + jW + 1) (rowsC J jW cE K q KW G S A nT) :=
    stableM_and hS heapAt_stable
  -- the rows loop
  have hrows : PH (.loop (v 9) (rowP.call 16 26 [v 0, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 22, v 23, v 15, v 1,
      v 17, v 18, v 19, v 25])) (rEnv J jW cE K q KW G S A nT a Lin cW cWK resp h0)
      (fun m => Q₀ m ∧ HeapAt m h0 (pwL jW)) [] (2 + nT * (wRow A + 2)) Bb (rowsC J jW cE K q KW G S A nT) := by
    refine ph_eq (ph_loopC (v 9) (by wsr) rfl (C := nT) (by exact Int.toNat_natCast nT) hSp
      (by simpa [rEnv, bA] using ws_call (k := 16) (d := 26) (args := [v 0, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 22, v 23,
        v 15, v 1, v 17, v 18, v 19, v 25]) rfl (allWS_spec (by decide)) rowP 0 rowP_ws)
      (fun _ => []) (wRow A) Bb _ (fun c hc => ?_)) (by simp) (rowsC_flat _ _ _ _ _ _ _ _ _ _)
    have hc8 : c / 8 ≤ J := by have := Nat.div_lt_of_lt_mul (m := c) (n := 8) (k := J + 1) (by omega); omega
    exact ph_call (by rfl) (by rfl) (allWS_spec (by decide)) (by rfl) (by rfl)
      (rowP_ph (Q := fun m => Q₀ m ∧ HeapAt m h0 (pwL jW)) (J := J) (cE := cE) (K := K) (q := q) (KW := KW)
        (G := G) (S := S) (A := A) (h0 := h0) (jW := jW) (tc := c) (Bb := Bb) hSp (fun m hm => hm.2) rfl rfl hc8
        (by omega))
  -- the index loop
  have hidx : PH (.loop (v 9) idxP) (eEnv J jW cE K q KW G S A nT a Lin cW cWK resp h0)
      (fun m => Q₀ m ∧ HeapAt m (h0 + jW + 1) (rowsC J jW cE K q KW G S A nT)) [] (2 + nT * (6 + 2)) Bb
      (idxC (h0 + jW + 1) A nT) :=
    ph_eq (ph_loopC (v 9) (by wsr) rfl (C := nT) (by exact Int.toNat_natCast nT) hSr
      (by simp [idxP, LProg.WS, Atom.WS, eEnv, bA]) (fun _ => []) 6 Bb _ (fun c hc => idxP_ph hS hc))
      (by simp) (idxC_flat _ _ _)
  unfold restP bA
  simp only [List.cons_append, List.nil_append]
  refine pt_bindN .add (v 1) (c 3) (by wsr) (by wsr) (x := jW + 3) (app_add' _ 3) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 3) (c 3) (by wsr) (by wsr) (x := K * 3) (app_mul' _ 3) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 18) (v 4) (by wsr) (by wsr) (x := K * 3 + q) (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 3) (c 2) (by wsr) (by wsr) (x := K * 2) (app_mul' _ 2) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 20) (v 6) (by wsr) (by wsr) (x := K * 2 + G) (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 21) (c 1) (by wsr) (by wsr) (x := K * 2 + G + 1) (app_add' _ 1) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .add (v 6) (c 1) (by wsr) (by wsr) (x := G + 1) (app_add' _ 1) (hb _ (by omega)) ?_
  flat
  refine pt_bindN .mul (v 8) (c 2) (by wsr) (by wsr) (x := A * 2) (app_mul' _ 2) (hb _ (by omega)) ?_
  flat
  simp only [rEnv, bA, List.cons_append, List.nil_append] at hrows
  simp only [eEnv, bA, List.cons_append, List.nil_append] at hidx hec
  refine pt_seqP (pt_weak hrows.1 (fun m hm => ⟨hm.1, hm.2.1⟩)) (fun m hm => ?_) ?_
    (Q' := fun m => Q₀ m ∧ HeapAt m (h0 + jW + 1) (rowsC J jW cE K q KW G S A nT) ∧
      m.heap.length = h0 + jW + 1 + nT * (A * 2))
  · have e := hrows.2 m ⟨hm.1, hm.2.1⟩
    refine ⟨hS m _ _ hm.1, heapAt_of_eq e hm.2.2, ?_⟩
    rw [e, List.length_append, hm.2.2, length_rowsC]
  refine pt_hlen (x := ((h0 + jW + 1 + nT * (A * 2) : ℕ) : ℤ)) (fun m hm => by rw [hm.2.2]) ?_
  flat
  refine pt_seqP (pt_weak hidx.1 (fun m hm => ⟨hm.1, hm.2.1⟩)) (fun m hm => ?_) hec
  have e := hidx.2 m ⟨hm.1, hm.2.1⟩
  exact ⟨hS m _ _ hm.1, heapAt_ext e hm.2.1, heapAt_of_eq e hm.2.2⟩

/-- **The twin of the builder.** -/
theorem buildP_pt {Q₀ : Mem → Prop} (hS : StableM Q₀) {ec : LProg}
    {J jW cE K q KW G S A nT a Lin cW cWK resp Bb : ℕ} {oE : List ℤ} {WE BE : ℕ}
    (hnT : nT = 8 * (J + 1)) (hpw : jW < Bb)
    (hV : 8 * (J * cE + J + jW + cE + K + q + KW + G + S + A + nT + 16) < 2 ^ Bb)
    (hec : ∀ h0 : ℕ, PT ec (eEnv J jW cE K q KW G S A nT a Lin cW cWK resp h0)
      (fun m => Q₀ m ∧ HeapAt m (h0 + jW + 1) (rowsC J jW cE K q KW G S A nT) ∧
        HeapAt m (h0 + jW + 1 + nT * (A * 2)) (idxC (h0 + jW + 1) A nT)) oE WE BE) :
    PT (buildP ec) (bA J jW cE K q KW G S A nT a Lin cW cWK resp) Q₀ oE (wBuild jW A nT + WE)
      (max (Bb + 1) BE) := by
  refine pt_exists (R := fun h0 m => m.heap.length = h0) 0 (fun h0 => ?_) (fun m _ => ⟨_, rfl⟩)
  unfold buildP
  refine pt_mono (W := 1 + ((2 + (2 + jW * (6 + 2))) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((2 + nT * (wRow A + 2)) + (1 + ((2 + nT * (6 + 2)) + WE))))))))))))))
    (B := max (max 1 Bb) (max Bb (max Bb BE))) ?_ (by unfold wBuild; omega) (by omega)
  refine pt_hlen (x := (h0 : ℤ)) (fun m hm => by rw [hm.2]) ?_
  refine pt_seqP (pw2P_ph hS hpw).1 (fun m hm => ?_) ?_
    (Q' := fun m => Q₀ m ∧ HeapAt m h0 (pwL jW) ∧ m.heap.length = h0 + jW + 1)
  · have e := (pw2P_ph (J := J) (cE := cE) (K := K) (q := q) (KW := KW) (G := G) (S := S) (A := A) (nT := nT)
      (a := a) (Lin := Lin) (cW := cW) (cWK := cWK) (resp := resp) hS hpw).2 m hm
    refine ⟨hS m _ _ hm.1, heapAt_of_eq e hm.2, ?_⟩
    rw [e, List.length_append, hm.2, length_pwL]; ring
  exact pt_hlen (x := ((h0 + jW + 1 : ℕ) : ℤ)) (fun m hm => by rw [hm.2.2]) (restP_pt hS hnT hV (hec h0))

end TW5

end LP

end IBC

end LinearQuerySynthesis

