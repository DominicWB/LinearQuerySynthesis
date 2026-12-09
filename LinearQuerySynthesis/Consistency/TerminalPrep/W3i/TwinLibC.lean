import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPBase
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibB
set_option autoImplicit false

/-! Proofs of `revRows_twin`, `adjC_twin` and `adjNL_twin` of `TwinIface.lean`, under the same names. -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem

theorem four_le_two_pow {Z : ℕ} (hZ : 2 ≤ Z) : 4 ≤ 2 ^ Z :=
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ

/-! ### Loops that output one value per step and keep the heap -/

section OutIter

variable {g : ℕ → Mem → Mem} {f : ℕ → ℤ} {H : List ℤ} {K : ℕ}

theorem iterM_out (hg : ∀ i buf, i < K → g i ⟨buf, H⟩ = ⟨buf ++ [f i], H⟩) :
    ∀ (r i : ℕ) (buf : List ℤ), i + r ≤ K → iterM g i r ⟨buf, H⟩ = ⟨buf ++ (List.range' i r).map f, H⟩
  | 0, i, buf, _ => by simp [iterM]
  | r + 1, i, buf, h => by
    rw [iterM, hg i buf (by omega), iterM_out hg r (i + 1) _ (by omega), List.range'_succ]
    simp

theorem iterW_out (hg : ∀ i buf, i < K → g i ⟨buf, H⟩ = ⟨buf ++ [f i], H⟩) {w : ℕ → Mem → ℕ} {c : ℕ}
    (hw : ∀ i buf, i < K → w i ⟨buf, H⟩ = c) :
    ∀ (r i : ℕ) (buf : List ℤ), i + r ≤ K → iterW g w i r ⟨buf, H⟩ = r * c + 2 * r
  | 0, _, _, _ => by simp [iterW]
  | r + 1, i, buf, h => by
    simp only [iterW]
    rw [hw i buf (by omega), hg i buf (by omega), iterW_out hg hw r (i + 1) _ (by omega)]
    ring

theorem iterF_out (hg : ∀ i buf, i < K → g i ⟨buf, H⟩ = ⟨buf ++ [f i], H⟩) {F : ℕ → Mem → Prop} {L₀ : ℕ}
    (hF : ∀ i buf, i < K → buf.length = L₀ + i → F i ⟨buf, H⟩) :
    ∀ (r i : ℕ) (buf : List ℤ), i + r ≤ K → buf.length = L₀ + i → iterF g F i r ⟨buf, H⟩
  | 0, _, _, _, _ => trivial
  | r + 1, i, buf, h, hb => by
    refine ⟨hF i buf (by omega) hb, ?_⟩
    rw [hg i buf (by omega)]
    exact iterF_out hg hF r (i + 1) _ (by omega)
      (by simp only [List.length_append, List.length_singleton, hb]; omega)

end OutIter

theorem map_getD_range' (l : List ℤ) : (List.range' 0 l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem adjRow_eq (r : List ℤ) (h : r ≠ []) :
    [adjTag (r.getD 0 0)] ++ (List.range' 0 (r.length - 1)).map (fun i => r.getD (i + 1) 0) = adjRow r := by
  cases r with
  | nil => exact absurd rfl h
  | cons x r' =>
    simp only [adjRow, List.getD_cons_zero, List.getD_cons_succ, List.length_cons, Nat.add_sub_cancel,
      List.singleton_append]
    rw [map_getD_range']

/-! ### One row -/

/-- The copy loop of `rowP` (depth `12`). -/
def rowInner : LProg :=
  .bind .add (.var 5) (.var 12) (.bind .add (.var 13) (.lit 1) (.hget (.var 14) (.out (.var 15))))

/-- The twelve values `rowP` binds before its copy loop. -/
def rowEnv (a L s j t : ℤ) : List ℤ :=
  [a, L, s, j, j * s, a + j * s, t, if t = 1 then 1 else 0, if t = 2 then 1 else 0,
    t + (if t = 1 then 1 else 0), adjTag t, s - 1]

section Inner

variable {E : List ℤ} {b : ℤ}

theorem rowInner_run (hl : E.length = 12) (hb : E.getD 5 0 = b) (i : ℕ) (buf H : List ℤ) :
    rowInner.run (E ++ [(i : ℤ)]) ⟨buf, H⟩ = ⟨buf ++ [H.getD (b + i + 1).toNat 0], H⟩ := by
  have e5 : (E ++ [(i : ℤ)]).getD 5 0 = b := by rw [getD_snoc_lt (by omega), hb]
  have e12 : (E ++ [(i : ℤ)]).getD 12 0 = (i : ℤ) := getD_snoc_len (by omega)
  have e13 : (E ++ [(i : ℤ)] ++ [b + i]).getD 13 0 = b + i := getD_snoc_len (by simp [hl])
  have e14 : (E ++ [(i : ℤ)] ++ [b + i] ++ [b + i + 1]).getD 14 0 = b + i + 1 := getD_snoc_len (by simp [hl])
  have e15 : (E ++ [(i : ℤ)] ++ [b + i] ++ [b + i + 1] ++ [H.getD (b + i + 1).toNat 0]).getD 15 0 =
      H.getD (b + i + 1).toNat 0 := getD_snoc_len (by simp [hl])
  simp only [rowInner, LProg.run, Atom.ev, Op.app, e5, e12, e13, e14, e15]


theorem rowInner_fits (hl : E.length = 12) (hb : E.getD 5 0 = b) (i Z : ℕ) (buf H : List ℤ)
    (h1 : (b + i).natAbs < 2 ^ Z) (h2 : (b + i + 1).natAbs < 2 ^ Z) (h3 : (b + i + 1).toNat < H.length)
    (h4 : buf.length + 1 < 2 ^ Z) : rowInner.Fits Z (E ++ [(i : ℤ)]) ⟨buf, H⟩ := by
  have e5 : (E ++ [(i : ℤ)]).getD 5 0 = b := by rw [getD_snoc_lt (by omega), hb]
  have e12 : (E ++ [(i : ℤ)]).getD 12 0 = (i : ℤ) := getD_snoc_len (by omega)
  have e13 : (E ++ [(i : ℤ)] ++ [b + i]).getD 13 0 = b + i := getD_snoc_len (by simp [hl])
  have e14 : (E ++ [(i : ℤ)] ++ [b + i] ++ [b + i + 1]).getD 14 0 = b + i + 1 := getD_snoc_len (by simp [hl])
  simp only [rowInner, LProg.Fits, Atom.ev, Op.app, e5, e12, e13, e14]
  exact ⟨h1, h2, h3, h4⟩

end Inner

theorem rowP_run_eq (a L s j t : ℤ) (m : Mem) (ht : m.heap.getD (a + j * s).toNat 0 = t) :
    rowP.run [a, L, s, j] m =
      iterM (fun i m' => rowInner.run (rowEnv a L s j t ++ [(i : ℤ)]) m') 0 (s - 1).toNat
        ⟨m.buf ++ [adjTag t], m.heap⟩ := by
  subst ht; rfl

theorem rowP_work_eq (a L s j t : ℤ) (m : Mem) (ht : m.heap.getD (a + j * s).toNat 0 = t) :
    rowP.work [a, L, s, j] m =
      1 + (1 + (2 + (1 + (1 + (1 + (1 + (2 + (1 + (2 + iterW
        (fun i m' => rowInner.run (rowEnv a L s j t ++ [(i : ℤ)]) m')
        (fun i m' => rowInner.work (rowEnv a L s j t ++ [(i : ℤ)]) m') 0
        (s - 1).toNat ⟨m.buf ++ [adjTag t], m.heap⟩))))))))) := by
  subst ht; rfl

theorem rowP_fits_iff (Z : ℕ) (a L s j t : ℤ) (m : Mem) (ht : m.heap.getD (a + j * s).toNat 0 = t) :
    rowP.Fits Z [a, L, s, j] m ↔
      (j * s).natAbs < 2 ^ Z ∧ (a + j * s).natAbs < 2 ^ Z ∧ (a + j * s).toNat < m.heap.length ∧
        (if t = 1 then (1 : ℤ) else 0).natAbs < 2 ^ Z ∧ (if t = 2 then (1 : ℤ) else 0).natAbs < 2 ^ Z ∧
        (t + if t = 1 then 1 else 0).natAbs < 2 ^ Z ∧ (adjTag t).natAbs < 2 ^ Z ∧
        m.buf.length + 1 < 2 ^ Z ∧ (s - 1).natAbs < 2 ^ Z ∧
        iterF (fun i m' => rowInner.run (rowEnv a L s j t ++ [(i : ℤ)]) m')
          (fun i m' => rowInner.Fits Z (rowEnv a L s j t ++ [(i : ℤ)]) m') 0
          (s - 1).toNat ⟨m.buf ++ [adjTag t], m.heap⟩ := by
  subst ht; exact Iff.rfl

section Row

variable {a s j q : ℕ} {L : ℤ} {r : List ℤ} {m : Mem}

theorem rowP_cast (hq : j * s = q) : ((a : ℤ) + (j : ℤ) * (s : ℤ)) = ((a + q : ℕ) : ℤ) := by
  rw [← hq]; push_cast; ring

theorem rowP_head (hq : j * s = q) (hs : r.length = s) (h1 : 1 ≤ s) (hH : HeapAt m (a + q) r) :
    m.heap.getD ((a : ℤ) + (j : ℤ) * (s : ℤ)).toNat 0 = r.getD 0 0 := by
  rw [rowP_cast hq, Int.toNat_natCast]; simpa using hH.2 0 (by omega)

theorem rowInner_out (t : ℤ) (hq : j * s = q) (hs : r.length = s) (hH : HeapAt m (a + q) r) :
    ∀ i buf, i < s - 1 →
      rowInner.run (rowEnv (a : ℤ) L (s : ℤ) (j : ℤ) t ++ [(i : ℤ)]) ⟨buf, m.heap⟩ =
        ⟨buf ++ [r.getD (i + 1) 0], m.heap⟩ := by
  intro i buf hi
  rw [rowInner_run (E := rowEnv (a : ℤ) L (s : ℤ) (j : ℤ) t) (b := ((a + q : ℕ) : ℤ)) rfl (rowP_cast hq) i buf m.heap]
  have e : (((a + q : ℕ) : ℤ) + (i : ℤ) + 1).toNat = a + q + (i + 1) := by omega
  rw [e, hH.2 (i + 1) (by omega)]

theorem rowP_run (hq : j * s = q) (hs : r.length = s) (h1 : 1 ≤ s) (hH : HeapAt m (a + q) r) :
    rowP.run [(a : ℤ), L, (s : ℤ), (j : ℤ)] m = ⟨m.buf ++ adjRow r, m.heap⟩ := by
  rw [rowP_run_eq _ _ _ _ _ m (rowP_head hq hs h1 hH), show ((s : ℤ) - 1).toNat = s - 1 by omega,
    iterM_out (g := fun i m' => rowInner.run (rowEnv (a : ℤ) L (s : ℤ) (j : ℤ) (r.getD 0 0) ++ [(i : ℤ)]) m')
      (rowInner_out _ hq hs hH) (s - 1) 0 _ (by omega), List.append_assoc]
  subst hs
  rw [adjRow_eq r (by intro h; subst h; simp at h1)]

theorem rowP_work (hq : j * s = q) (hs : r.length = s) (h1 : 1 ≤ s) (hH : HeapAt m (a + q) r) :
    rowP.work [(a : ℤ), L, (s : ℤ), (j : ℤ)] m = 8 * s + 5 := by
  rw [rowP_work_eq _ _ _ _ _ m (rowP_head hq hs h1 hH), show ((s : ℤ) - 1).toNat = s - 1 by omega,
    iterW_out (g := fun i m' => rowInner.run (rowEnv (a : ℤ) L (s : ℤ) (j : ℤ) (r.getD 0 0) ++ [(i : ℤ)]) m')
      (w := fun i m' => rowInner.work (rowEnv (a : ℤ) L (s : ℤ) (j : ℤ) (r.getD 0 0) ++ [(i : ℤ)]) m')
      (c := 6) (rowInner_out _ hq hs hH) (fun _ _ _ => rfl) (s - 1) 0 _ (by omega)]
  omega

theorem getD_mem_of_lt {l : List ℤ} {n : ℕ} (h : n < l.length) : l.getD n 0 ∈ l := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.getD_mem, *]

theorem rowP_fits {Z : ℕ} (hq : j * s = q) (hs : r.length = s) (h1 : 1 ≤ s) (hH : HeapAt m (a + q) r)
    (hZ : 2 ≤ Z) (hE : EnvB Z [(a : ℤ), L, (s : ℤ), (j : ℤ)]) (hM : MemB Z m)
    (hroom : m.buf.length + (8 * s + 5) < 2 ^ Z) : rowP.Fits Z [(a : ℤ), L, (s : ℤ), (j : ℤ)] m := by
  have h4 := four_le_two_pow hZ
  have hlen := hH.1
  have hZl := hM.2.2.2
  have hsZ : (s : ℤ).natAbs < 2 ^ Z := hE _ (by simp)
  simp only [Int.natAbs_natCast] at hsZ
  have ht := rowP_head hq hs h1 hH
  have htZ : (r.getD 0 0).natAbs < 2 ^ Z := by
    rw [← ht, rowP_cast hq, Int.toNat_natCast]
    exact hM.2.1 _ (getD_mem_of_lt (by omega))
  have hjs : ((j : ℤ) * (s : ℤ)) = ((q : ℕ) : ℤ) := by rw [← hq]; push_cast; ring
  rw [rowP_fits_iff Z _ _ _ _ _ m ht, rowP_cast hq, hjs, show ((s : ℤ) - 1).toNat = s - 1 by omega]
  refine ⟨by omega, by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by unfold adjTag; split_ifs <;> omega, by omega, by omega, ?_⟩
  refine iterF_out (g := fun i m' => rowInner.run (rowEnv (a : ℤ) L (s : ℤ) (j : ℤ) (r.getD 0 0) ++ [(i : ℤ)]) m')
    (L₀ := m.buf.length + 1) (rowInner_out _ hq hs hH) (fun i buf hi hbl => ?_) (s - 1) 0 _ (by omega)
    (by simp)
  exact rowInner_fits (E := rowEnv (a : ℤ) L (s : ℤ) (j : ℤ) (r.getD 0 0)) (b := ((a + q : ℕ) : ℤ)) rfl
    (rowP_cast hq) i Z buf m.heap (by omega) (by omega)
    (by omega) (by omega)

end Row

theorem rowP_lit {Z : ℕ} (hZ : 2 ≤ Z) : rowP.Lit Z := by
  have h4 := four_le_two_pow hZ
  simp only [rowP, LProg.Lit, Atom.Lit, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ### Rows of a fixed stride, backwards -/

theorem len_flatten_take (s : ℕ) : ∀ (rows : List (List ℤ)) (j : ℕ), (∀ r ∈ rows, r.length = s) →
    j ≤ rows.length → ((rows.take j).flatten).length = j * s
  | [], j, _, hj => by simp at hj; subst hj; simp
  | r :: rs, 0, _, _ => by simp
  | r :: rs, j + 1, h, hj => by
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, h r (by simp)]
    rw [len_flatten_take s rs j (fun x hx => h x (by simp [hx])) (by simp at hj; omega)]
    ring

theorem heapAt_row {m : Mem} {a s : ℕ} {rows : List (List ℤ)} (hr : ∀ r ∈ rows, r.length = s)
    (hH : HeapAt m a rows.flatten) {j : ℕ} (hj : j < rows.length) : HeapAt m (a + j * s) rows[j] := by
  have e : rows.flatten = (rows.take j).flatten ++ (rows[j] ++ (rows.drop (j + 1)).flatten) := by
    rw [← List.flatten_cons, ← List.drop_eq_getElem_cons hj, ← List.flatten_append, List.take_append_drop]
  rw [e] at hH
  have h := TW5.heapAt_take (TW5.heapAt_drop hH)
  rwa [len_flatten_take s rows j hr hj.le] at h

/-- `rowP` as a twin over `[a, L, s, j]`. -/
theorem rowP_twin (rows : List (List ℤ)) (s a : ℕ) (hs : 1 ≤ s) (hr : ∀ r ∈ rows, r.length = s) :
    IsTwin rowP 4 (fun ys m => ∃ j : ℕ, ys = [(a : ℤ), (rows.length : ℤ), (s : ℤ), (j : ℤ)] ∧
        j < rows.length ∧ HeapAt m a rows.flatten)
      (fun ys _ => adjRow (rows.getD (ys.getD 3 0).toNat [])) (fun _ => 8 * s + 5) (fun _ => 2) := by
  refine ⟨by simp [rowP, LProg.WS, Atom.WS], ?_, ?_, ?_⟩
  · rintro ys m - ⟨j, rfl, hj, hH⟩
    rw [rowP_run rfl (hr _ (List.getElem_mem hj)) hs (heapAt_row hr hH hj)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · rintro ys m - ⟨j, rfl, hj, hH⟩
    exact (rowP_work rfl (hr _ (List.getElem_mem hj)) hs (heapAt_row hr hH hj)).le
  · rintro Z ys m - ⟨j, rfl, hj, hH⟩ hBZ hE hM h1 -
    have F := rowP_fits rfl (hr _ (List.getElem_mem hj)) hs (heapAt_row hr hH hj) hBZ hE hM h1
    exact ⟨F, memB_run rowP _ m (rowP_lit hBZ) hE hM F⟩

theorem flatMap_rev (rows : List (List ℤ)) (g : List ℤ → List ℤ) :
    (List.range rows.length).flatMap (fun i : ℕ => g (rows.getD (rows.length - 1 - i) [])) =
      (rows.reverse.map g).flatten := by
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < rows.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show rows.length - 1 - i < rows.length by omega), Option.getD_some]

/-- **Rows of stride `s` backwards, first cells by `adjTag`.** -/
theorem revRows_twin (rows : List (List ℤ)) (s a : ℕ) (hs : 1 ≤ s) (hr : ∀ r ∈ rows, r.length = s) :
    IsTwin revRowsP 3 (fun xs m => xs = [(a : ℤ), (rows.length : ℤ), (s : ℤ)] ∧ HeapAt m a rows.flatten)
      (fun _ _ => (rows.reverse.map adjRow).flatten) (fun _ => rows.length * (8 * s + 12) + 4)
      (fun _ => 2) := by
  have hL := IsTwin.revLoop
    (pre := fun xs m => xs = [(a : ℤ), (rows.length : ℤ), (s : ℤ)] ∧ HeapAt m a rows.flatten)
    (rowP_twin rows s a hs hr) (c := .var 1) (show 1 < 3 by omega) (fun _ => rows.length)
    (fun _ => 8 * s + 5) (fun _ => 2)
    (fun xs m _ hp => by rw [hp.1]; simp [Atom.ev])
    (fun xs m i _ hp hi => ⟨i, by rw [hp.1]; rfl, hi, hp.2⟩)
    (fun xs m i _ hp _ => ⟨hp.1, TW5.heapAt_run hp.2 _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ _ _ _ _ _ => le_refl _) (fun _ _ _ _ => trivial)
  refine hL.mono (fun _ _ _ h => h) (fun xs m _ hp => ?_) (fun _ => by nlinarith) (fun _ => le_refl _)
  simp only [hp.1]
  have e : ∀ i : ℕ, ([(a : ℤ), (rows.length : ℤ), (s : ℤ)] ++ [((rows.length - 1 - i : ℕ) : ℤ)]).getD 3 0 =
      ((rows.length - 1 - i : ℕ) : ℤ) := fun i => rfl
  simp only [e, Int.toNat_natCast]
  exact flatMap_rev rows adjRow

/-- **The adjoint of a heap-held numbered circuit** (`ECirc.adj`; with `adj_map` for `ECirc.map`). -/
theorem adjC_twin (c : List (EG ℕ)) (a : ℕ) :
    IsTwin adjCP 2 (fun xs m => xs = [(a : ℤ), (c.length : ℤ)] ∧ HeapAt m a (encC c))
      (fun _ _ => encC (ECirc.adj c)) (fun _ => 36 * c.length + 4) (fun _ => 2) := by
  have hR := revRows_twin (c.map encG) 3 a (by norm_num) (by
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨g, _, rfl⟩ := hr
    exact length_encG g)
  have hC := hR.callT (d := 2) (args := [.var 0, .var 1, .lit 3]) rfl
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [Atom.WS])
    (fun xs m => xs = [(a : ℤ), (c.length : ℤ)] ∧ HeapAt m a (encC c))
    (fun ys m _ hp => by
      obtain ⟨rfl, hH⟩ := hp
      refine ⟨by simp [argVals, Atom.ev], ?_⟩
      rwa [← encC_eq])
    (fun _ => 36 * c.length + 4) (fun _ => 2)
    (fun _ _ _ _ => by simp only [List.length_map]; omega)
    (fun Z ys m _ _ h => ⟨h, by
      have h4 := four_le_two_pow h
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · trivial
      · trivial
      · show (3 : ℤ).natAbs < 2 ^ Z; omega⟩)
  exact hC.mono (fun _ _ _ h => h) (fun _ _ _ _ => (encC_adj c).symm) (fun _ => le_refl _) (fun _ => le_refl _)


end LP

end IBC

end LinearQuerySynthesis

