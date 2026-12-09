import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBIter

set_option autoImplicit false

/-!
Zero state, then `M` restoring steps: the state on top of the heap is the iterate of `rstep`
(`restore_spec`, `restore_fits`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q

/-- The encoding of a restoring state at the top of the heap. -/
def encRY (L : ℕ) (x : ℕ × ℕ) : List ℤ := bitsOf L x.1 ++ bitsOf L x.2

theorem heapAt_nil (m : Mem) : HeapAt m 0 [] := ⟨by simp, by simp⟩

theorem tab_zero_run (L : ℕ) (m : Mem) :
    tabP.run [0, (L : ℤ), 0, 0, -1, (L : ℤ)] m = ⟨m.buf, m.heap ++ bitsOf L 0⟩ ∧
      tabP.work [0, (L : ℤ), 0, 0, -1, (L : ℤ)] m ≤ 2 + L * 13 := by
  obtain ⟨h1, h2⟩ := tab_runZ (a := 0) (s := L) (len := L) (l := []) (A := 0) (S := (L : ℤ)) (N := (L : ℤ))
    (v0 := 0) (v1 := 0) (e := -1) Nat.cast_zero.symm rfl rfl (by simp) (heapAt_nil m)
  rw [tabL_zeros le_rfl] at h1
  exact ⟨h1, h2⟩

theorem tab_zero_fits {Z : ℕ} (L : ℕ) (m : Mem) (hZ4 : 4 ≤ 2 ^ Z)
    (hroom : m.heap.length + (2 + L * 13) < 2 ^ Z) : tabP.Fits Z [0, (L : ℤ), 0, 0, -1, (L : ℤ)] m :=
  tab_fitsZ (a := 0) (s := L) (len := L) (l := []) Nat.cast_zero.symm rfl rfl (by simp) (heapAt_nil m) bits_nil
    (by norm_num) (by norm_num) hZ4 hroom

section Restore

variable {L s aSrc M f aDv n V dv : ℕ}

/-- The heap facts kept by the restoring iteration. -/
def RQ (aSrc n V f aDv L dv : ℕ) (h : List ℤ) : Prop :=
  HeapAt ⟨[], h⟩ aSrc (bitsOf n V) ∧ (f = 0 → HeapAt ⟨[], h⟩ aDv (bitsOf L dv))

theorem rq_mono (aSrc n V f aDv L dv : ℕ) : HMono (RQ aSrc n V f aDv L dv) :=
  fun h t hh => ⟨hmono_heapAt _ _ h t hh.1, fun hf => hmono_heapAt _ _ h t (hh.2 hf)⟩

theorem iterB_step (hs : s = 1 ∨ s = 2) (hf : f = 0 ∨ f = 1) (hn : s * M ≤ n) (hV : V < 2 ^ n)
    (hdv : dv < 2 ^ L) :
    ∀ i < M, ∀ (x : ℕ × ℕ) (m : Mem) (G : List ℤ), m.heap = G ++ encRY L x →
      RQ aSrc n V f aDv L dv m.heap → (fun (_ : ℕ) (x : ℕ × ℕ) => x.1 < 2 ^ L ∧ x.2 < 2 ^ L) i x →
      (iterB.run ([(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] ++ [(i : ℤ)]) m).buf = m.buf ∧
      (∃ G', (iterB.run ([(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] ++ [(i : ℤ)]) m).heap =
        G' ++ encRY L (rstep L s M V f dv i x)) ∧
      iterB.work ([(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] ++ [(i : ℤ)]) m ≤ 72 * L + 40 ∧
      (fun (_ : ℕ) (x : ℕ × ℕ) => x.1 < 2 ^ L ∧ x.2 < 2 ^ L) (i + 1) (rstep L s M V f dv i x) := by
  intro i hi x m G hm hq hx
  obtain ⟨r, y⟩ := x
  have hm' : m.heap = G ++ bitsOf L r ++ bitsOf L y := by rw [hm, encRY, List.append_assoc]
  have e : [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] ++ [(i : ℤ)] =
      [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ), (i : ℤ)] := rfl
  rw [e]
  have hR := iterB_run (V := V) (dv := dv) (r := r) (y := y) hs hf hi hn hm' hq.1 hq.2
  obtain ⟨l1, l2, -⟩ := iter_lists (L := L) (M := M) (i := i) (n := n) hs hf hV hx.1 hx.2 hdv
  refine ⟨by rw [hR], ⟨m.heap ++ (iTl L s M V n i r ++ iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L),
    ?_⟩, iterB_work hs hf hi hn hm' hq.1 hq.2, rstep_lt _ _ _ _ _ _ _ _⟩
  rw [hR]
  simp only [iPush, encRY]
  rw [← l1, ← l2]
  simp only [iTl, iDl, List.append_assoc]

theorem restore_spec (hs : s = 1 ∨ s = 2) (hf : f = 0 ∨ f = 1) (hn : s * M ≤ n) (hV : V < 2 ^ n)
    (hdv : dv < 2 ^ L) {m : Mem} (hSrc : HeapAt m aSrc (bitsOf n V)) (hDv : f = 0 → HeapAt m aDv (bitsOf L dv)) :
    (restoreP.run [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] m).buf = m.buf ∧
    (∃ G', (restoreP.run [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] m).heap =
      G' ++ encRY L (itF (rstep L s M V f dv) 0 M (0, 0))) ∧
    restoreP.work [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] m ≤
      6 + 26 * L + M * (72 * L + 42) := by
  have h0 := tab_zero_run L m
  have h1 := tab_zero_run L ⟨m.buf, m.heap ++ bitsOf L 0⟩
  have hq0 : RQ aSrc n V f aDv L dv (m.heap ++ bitsOf L 0 ++ bitsOf L 0) :=
    ⟨heapAt_ext (b := m.buf) (b' := []) (heapAt_ext (b := m.buf) (b' := m.buf) hSrc),
      fun h0 => heapAt_ext (b := m.buf) (b' := []) (heapAt_ext (b := m.buf) (b' := m.buf) (hDv h0))⟩
  obtain ⟨c1, c2, -, c4, -⟩ := top_loop (env := [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)])
    (body := iterB) (K := M) (w := 72 * L + 40) (Q := RQ aSrc n V f aDv L dv) (enc := encRY L)
    (F := rstep L s M V f dv) (P := fun _ x => x.1 < 2 ^ L ∧ x.2 < 2 ^ L) (c := .var 3) (by simp)
    (rq_mono _ _ _ _ _ _ _) (iterB_step hs hf hn hV hdv)
    (m := ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L 0⟩) (G := m.heap) (x := (0, 0))
    (by simp [encRY]) hq0 (by simp)
  have er : restoreP.run [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] m =
      (LProg.loop (.var 3) iterB).run [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)]
        ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L 0⟩ := by
    simp only [restoreP, LProg.run]
    rw [callR (d := 6) tabP]; on_goal 2 => ws_tac
    rw [callR (d := 6) tabP]; on_goal 2 => ws_tac
    args_tac
    rw [h0.1, h1.1]
  refine ⟨by rw [er, c1], by rw [er]; exact c2, ?_⟩
  have ew : restoreP.work [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] m =
      tabP.work [0, (L : ℤ), 0, 0, -1, (L : ℤ)] m +
        (tabP.work [0, (L : ℤ), 0, 0, -1, (L : ℤ)] ⟨m.buf, m.heap ++ bitsOf L 0⟩ +
          (LProg.loop (.var 3) iterB).work [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)]
            ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L 0⟩) := by
    simp only [restoreP, LProg.work]
    rw [callW (d := 6) tabP]; on_goal 2 => ws_tac
    rw [callW (d := 6) tabP]; on_goal 2 => ws_tac
    rw [callR (d := 6) tabP]; on_goal 2 => ws_tac
    rw [callR (d := 6) tabP]; on_goal 2 => ws_tac
    args_tac
    rw [h0.1, h1.1]
  rw [ew]
  have := h0.2
  have := h1.2
  have e42 : 72 * L + 40 + 2 = 72 * L + 42 := by omega
  rw [e42] at c4
  omega

theorem restore_fits {Z : ℕ} (hs : s = 1 ∨ s = 2) (hf : f = 0 ∨ f = 1) (hn : s * M ≤ n) (hV : V < 2 ^ n)
    (hdv : dv < 2 ^ L) {m : Mem} (hSrc : HeapAt m aSrc (bitsOf n V)) (hDv : f = 0 → HeapAt m aDv (bitsOf L dv))
    (hZ4 : 4 ≤ 2 ^ Z) (hMZ : M < 2 ^ Z)
    (hroom : m.heap.length + (6 + 26 * L + M * (72 * L + 42)) < 2 ^ Z)
    (hbuf : m.buf.length + M * (72 * L + 42) < 2 ^ Z) :
    restoreP.Fits Z [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)] m := by
  have h0 := tab_zero_run L m
  have h1 := tab_zero_run L ⟨m.buf, m.heap ++ bitsOf L 0⟩
  have hq0 : RQ aSrc n V f aDv L dv (m.heap ++ bitsOf L 0 ++ bitsOf L 0) :=
    ⟨heapAt_ext (b := m.buf) (b' := []) (heapAt_ext (b := m.buf) (b' := m.buf) hSrc),
      fun h0 => heapAt_ext (b := m.buf) (b' := []) (heapAt_ext (b := m.buf) (b' := m.buf) (hDv h0))⟩
  have hl := top_loop_fits (env := [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ)]) (Z := Z)
    (body := iterB) (K := M) (w := 72 * L + 40) (Q := RQ aSrc n V f aDv L dv) (enc := encRY L)
    (F := rstep L s M V f dv) (P := fun _ x => x.1 < 2 ^ L ∧ x.2 < 2 ^ L) (c := .var 3) (by simp)
    (rq_mono _ _ _ _ _ _ _) (iterB_step hs hf hn hV hdv)
    (fun i hi x m' G hm hq hx hZ' _ => by
      obtain ⟨r, y⟩ := x
      have hm' : m'.heap = G ++ bitsOf L r ++ bitsOf L y := by rw [hm, encRY, List.append_assoc]
      exact iterB_fits (V := V) (dv := dv) hs hf hi hn hm' hq.1 hq.2 hZ4 hMZ hZ')
    (m := ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L 0⟩) (G := m.heap) (x := (0, 0))
    (by simp [encRY]) hq0 (by simp)
    (by simp only [List.length_append, length_bitsOf]; rw [show 72 * L + 40 + 2 = 72 * L + 42 by omega]; omega)
    (by rw [show 72 * L + 40 + 2 = 72 * L + 42 by omega]; exact hbuf)
  simp only [restoreP, LProg.Fits]
  rw [callF (d := 6) tabP]; on_goal 2 => ws_tac
  rw [callF (d := 6) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 6) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [h0.1]
  rw [callR (d := 6) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [h1.1]
  exact ⟨tab_zero_fits L m hZ4 (by omega), tab_zero_fits L _ hZ4 (by simp; omega), hl⟩

end Restore

end W5aa

end LP

end IBC

end LinearQuerySynthesis
