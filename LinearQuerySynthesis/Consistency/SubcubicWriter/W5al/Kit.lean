import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.KitP
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5g.Adjoint

set_option autoImplicit false

/-! # The kit, proved (`size_twin`, `resize_twin`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace Kit

open IBC IBC.LP IBC.LP.W5al

/-! ## The bit size -/

/-- The heap top of a memory is `v`. -/
def TopIs (m : Mem) (v : ℕ) : Prop := 0 < m.heap.length ∧ m.heap.getD (m.heap.length - 1) 0 = (v : ℤ)

/-- The output of one halving step at step `t`. -/
def gS (x t : ℕ) : List ℤ := if x / 2 ^ t ≠ 0 then [1] else []

theorem len_flat_gS (x : ℕ) : ∀ mm, ((List.range mm).flatMap (gS x)).length = min mm x.size
  | 0 => by simp
  | mm + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, len_flat_gS x mm]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, gS]
    by_cases h : mm < x.size
    · have h2 : 2 ^ mm ≤ x := Nat.lt_size.1 h
      have h3 : x / 2 ^ mm ≠ 0 := by
        rw [Ne, Nat.div_eq_zero_iff]; push Not; exact ⟨by positivity, h2⟩
      simp [h3]; omega
    · have h2 : ¬ 2 ^ mm ≤ x := fun hh => h (Nat.lt_size.2 hh)
      have h3 : ¬ x / 2 ^ mm ≠ 0 := by
        rw [not_not, Nat.div_eq_zero_iff]; right; omega
      simp [h3]; omega

theorem len_flat_size {x mm : ℕ} (h : x < 2 ^ mm) : ((List.range mm).flatMap (gS x)).length = x.size := by
  rw [len_flat_gS]
  have := Nat.size_le.2 h
  omega

theorem halfStep_run (a0 a1 a2 a3 : ℤ) (m : Mem) (h0 : 0 < m.heap.length) :
    halfStep.run [a0, a1, a2, a3] m =
      ⟨if m.heap.getD (m.heap.length - 1) 0 ≠ 0 then m.buf ++ [1] else m.buf,
        m.heap ++ [m.heap.getD (m.heap.length - 1) 0 / 2]⟩ := by
  have e1 : ((((m.heap.length : ℤ) - 1).toNat)) = m.heap.length - 1 := by omega
  simp only [halfStep, LProg.run, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e1]
  simp only [ne_eq]
  split_ifs <;> rfl

theorem halfStep_work (a0 a1 a2 a3 : ℤ) (m : Mem) : halfStep.work [a0, a1, a2, a3] m ≤ 10 := by
  simp only [halfStep, LProg.work]
  split <;> simp

theorem halfStep_twin (x mm : ℕ) :
    IsTwin halfStep 4 (fun ys m => ∃ bl t : ℕ, ys = [(x : ℤ), (mm : ℤ), (bl : ℤ), (t : ℤ)] ∧ TopIs m (x / 2 ^ t))
      (fun ys _ => gS x (ys.getD 3 0).toNat) (fun _ => 10) (fun _ => 2) where
  ws := by simp [halfStep, LProg.WS, Atom.WS]
  run ys m _ hp := by
    obtain ⟨bl, t, rfl, h0, h1⟩ := hp
    rw [halfStep_run _ _ _ _ m h0, h1]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, gS]
    generalize x / 2 ^ t = y
    by_cases hv : y = 0
    · simp [hv]
    · simp [hv]
  work ys m _ hp := by
    obtain ⟨bl, t, rfl, -⟩ := hp
    exact halfStep_work _ _ _ _ m
  fits Z ys m _ hp hB hE hM hb hh := by
    obtain ⟨bl, t, rfl, h0, h1⟩ := hp
    have hZ2 : (2 : ℕ) < 2 ^ Z := by
      calc (2 : ℕ) < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hB
    have hlenZ := hM.2.2.2
    have hy : (m.heap.getD (m.heap.length - 1) 0).natAbs < 2 ^ Z := getD_lt_of hM.2.1 _
    have hF : halfStep.Fits Z [(x : ℤ), (mm : ℤ), (bl : ℤ), (t : ℤ)] m := by
      have e1 : ((((m.heap.length : ℤ) - 1).toNat)) = m.heap.length - 1 := by omega
      simp only [halfStep, LProg.Fits, LProg.run, Atom.ev, Op.app, List.getD_cons_succ,
        List.getD_cons_zero, List.cons_append, List.nil_append, e1]
      refine ⟨by omega, by omega, ?_, by omega, ?_⟩
      · have := Int.natAbs_ediv_le_natAbs (m.heap.getD (m.heap.length - 1) 0) 2
        omega
      · split
        · show m.buf.length + 1 < 2 ^ Z; omega
        · trivial
    exact ⟨hF, memB_run _ _ m (lit_of_lmax _ (by rw [show halfStep.lmax = 2 from rfl]; exact hZ2))
      hE hM hF⟩

/-- The loop of `mm` halving steps from the heap top `x`. -/
theorem loopH_twin (x mm : ℕ) :
    IsTwin (.loop (.var 1) halfStep) 3 (fun ys m => ∃ bl : ℕ, ys = [(x : ℤ), (mm : ℤ), (bl : ℤ)] ∧ TopIs m x)
      (fun _ _ => (List.range mm).flatMap (gS x)) (fun _ => 2 + mm * 12) (fun _ => 2) := by
  refine TW5.loop (.var 1) (by simp [Atom.WS]) (halfStep_twin x mm)
    (fun _ _ i m' => TopIs m' (x / 2 ^ i)) (fun _ i => gS x i) ?_ ?_ ?_ ?_ ?_ rfl
  · rintro xs m _ ⟨bl, rfl, hT⟩; simpa using hT
  · rintro xs m i m' _ ⟨bl, rfl, -⟩ hi hI
    refine ⟨⟨bl, i, rfl, hI⟩, by simp, ?_⟩
    obtain ⟨h0, h1⟩ := hI
    show TopIs (halfStep.run [(x : ℤ), (mm : ℤ), (bl : ℤ), (i : ℤ)] m') (x / 2 ^ (i + 1))
    rw [halfStep_run _ _ _ _ m' h0, h1]
    have e2 : ((x / 2 ^ i : ℕ) : ℤ) / 2 = ((x / 2 ^ (i + 1) : ℕ) : ℤ) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; push_cast; rfl
    refine ⟨by simp, ?_⟩
    dsimp only
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, e2]
    rfl
  · rintro xs m _ ⟨bl, rfl, -⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
  · rintro xs m _ ⟨bl, rfl, -⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    simp
  · intro _ _ _ _ _ _; exact le_rfl

/-- **The bit-size twin** `size_twin`. -/
theorem size_twin : ∃ (T : LProg) (c : ℕ), ∀ (x m : ℕ), x < 2 ^ m →
    IsTwin T 2 (fun xs _ => xs = [(x : ℤ), (m : ℤ)]) (fun _ _ => [(x.size : ℤ)])
      (fun _ => c * (m + 1)) (fun _ => c) := by
  refine ⟨sizeP, 24, fun x mm hx => ?_⟩
  have hL := loopH_twin x mm
  have hO : IsTwin (.out (.var 2)) 3 (fun ys _ => ys = [(x : ℤ), (mm : ℤ), (x.size : ℤ)])
      (fun _ _ => [(x.size : ℤ)]) (fun _ => 2) (fun _ => 0) :=
    (TW5.out (.var 2) (by simp [Atom.WS]) _).mono (fun _ _ _ h => h) (fun _ _ _ h => by subst h; rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)
  have hC : IsTwin (.count (.loop (.var 1) halfStep) (.out (.var 2))) 2
      (fun ys m => ys = [(x : ℤ), (mm : ℤ)] ∧ TopIs m x) (fun _ _ => [(x.size : ℤ)])
      (fun _ => 10 + mm * 12) (fun _ => 2) := by
    refine (IsTwin.count hL hO ?_ ?_ (fun _ => 10 + mm * 12) (fun _ => 2) ?_ ?_).mono
      (fun _ _ _ h => h) ?_ (fun _ => le_rfl) (fun _ => le_rfl)
    · rintro xs m _ ⟨rfl, hT⟩; exact ⟨m.buf.length, by simp, hT⟩
    · rintro xs m _ ⟨rfl, hT⟩; simp [len_flat_size hx]
    · intro _ _ _ _; omega
    · intro _ _ _ _; exact ⟨le_rfl, by omega⟩
    · rintro xs m _ ⟨rfl, hT⟩; rfl
  have hP : IsTwin (.push (.var 0)) 2 (fun ys _ => ys = [(x : ℤ), (mm : ℤ)]) (fun _ _ => [])
      (fun _ => 2) (fun _ => 0) :=
    TW5.push (.var 0) (by simp [Atom.WS]) _
  refine (TW5.seq hP hC ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) ?_ ?_
  · rintro xs m _ rfl
    refine ⟨rfl, rfl, ?_⟩
    simp [TopIs, LProg.run, Atom.ev]
  · intro _ _ _ _; rfl
  · intro _; show 2 + (10 + mm * 12) ≤ 24 * (mm + 1); omega
  · intro _; show max 0 2 ≤ 24; omega

/-! ## Resize -/

theorem resize_getD (ws : List ℕ) (V l : ℕ) (hl : l < V) :
    (WiredScreen.resize ws V).getD l 0 = ws.getD (min l (ws.length - 1)) 0 := by
  unfold WiredScreen.resize
  by_cases h : V ≤ ws.length
  · simp only [h, hl, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_take]; rw [← List.getD_eq_getElem?_getD]
    congr 1; omega
  · simp only [h, ↓reduceIte]
    by_cases h2 : l < ws.length
    · rw [List.getD_append _ _ _ _ h2]; congr 1; omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate]
      simp only [show l - ws.length < V - ws.length by omega, ↓reduceIte]
      simp only [Option.getD_some, SLC.topW]
      congr 1; omega

theorem resize_eq (ws : List ℕ) (V : ℕ) :
    WiredScreen.resize ws V = (List.range V).map fun l => ws.getD (min l (ws.length - 1)) 0 := by
  refine List.ext_getElem (by simp [WiredScreen.resize_length]) fun l h1 h2 => ?_
  have hl : l < V := by simpa using h2
  rw [List.getElem_map, List.getElem_range, ← resize_getD ws V l hl, List.getD_eq_getElem _ _ h1]

theorem heap_cell {m : Mem} {a : ℕ} {ws : List ℕ} (hH : HeapAt m a (encL ws)) {j : ℕ}
    (hj : j < ws.length) : m.heap.getD (a + j) 0 = ((ws.getD j 0 : ℕ) : ℤ) := by
  rw [hH.2 j (by simpa [encL] using hj)]
  simp only [encL, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[j]? <;> simp

theorem heap_len {m : Mem} {a : ℕ} {ws : List ℕ} (hH : HeapAt m a (encL ws)) :
    a + ws.length ≤ m.heap.length := by
  simpa [encL] using hH.1

theorem resizeStep_twin (ws : List ℕ) (V a : ℕ) :
    IsTwin resizeStep 4 (fun ys m => ∃ l : ℕ, ys = [(a : ℤ), (ws.length : ℤ), (V : ℤ), (l : ℤ)] ∧
        HeapAt m a (encL ws))
      (fun ys _ => [((ws.getD (min (ys.getD 3 0).toNat (ws.length - 1)) 0 : ℕ) : ℤ)]) (fun _ => 10)
      (fun _ => 1) where
  ws := by simp [resizeStep, readStep, LProg.WS, Atom.WS]
  run ys m _ hp := by
    obtain ⟨l, rfl, hH⟩ := hp
    by_cases hw : ws = []
    · subst hw; simp [resizeStep, LProg.run, Atom.ev]
    · have hpos := List.length_pos_of_ne_nil hw
      have hlt : min l (ws.length - 1) < ws.length := by omega
      have e : ((a : ℤ) + ((l : ℤ) - max ((l : ℤ) - max ((ws.length : ℤ) - 1) 0) 0)).toNat =
          a + min l (ws.length - 1) := by omega
      simp only [resizeStep, readStep, LProg.run, Atom.ev, Op.app, List.getD_cons_succ,
        List.getD_cons_zero, List.cons_append, List.nil_append, Int.toNat_natCast]
      simp only [List.getD_eq_getElem?_getD]
      rw [e, ← List.getD_eq_getElem?_getD, heap_cell hH hlt]
      simp [hw, List.getD_eq_getElem?_getD]
  work ys m _ hp := by
    obtain ⟨l, rfl, hH⟩ := hp
    by_cases hw : ws = []
    · subst hw; simp [resizeStep, LProg.work, Atom.ev]
    · have hne : ((ws.length : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast (List.length_pos_of_ne_nil hw).ne'
      simp [resizeStep, readStep, LProg.work, Atom.ev, hw]
  fits Z ys m _ hp hB hE hM hb hh := by
    obtain ⟨l, rfl, hH⟩ := hp
    have hZ1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
    have hlen := hM.2.2.2
    have hHl := heap_len hH
    have eA : (a : ℤ).natAbs < 2 ^ Z := hE _ (by simp)
    have eW : (ws.length : ℤ).natAbs < 2 ^ Z := hE _ (by simp)
    have eL : (l : ℤ).natAbs < 2 ^ Z := hE _ (by simp)
    simp only [Int.natAbs_natCast] at eA eW eL
    have hF : resizeStep.Fits Z [(a : ℤ), (ws.length : ℤ), (V : ℤ), (l : ℤ)] m := by
      by_cases hw : ws = []
      · subst hw
        simp only [resizeStep, LProg.Fits, Atom.ev, List.getD_cons_succ, List.getD_cons_zero,
          List.length_nil, Nat.cast_zero, ne_eq, not_true_eq_false, ite_false]
        show m.buf.length + 1 < 2 ^ Z; omega
      · have hpos := List.length_pos_of_ne_nil hw
        have hne : ((ws.length : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
        have e : ((a : ℤ) + ((l : ℤ) - max ((l : ℤ) - max ((ws.length : ℤ) - 1) 0) 0)).toNat =
            a + min l (ws.length - 1) := by omega
        simp only [resizeStep, readStep, LProg.Fits, Atom.ev, Op.app, List.getD_cons_succ,
          List.getD_cons_zero, List.cons_append, List.nil_append, ne_eq, hne, not_false_eq_true,
          ite_true]
        simp only [e]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    exact ⟨hF, memB_run _ _ m (lit_of_lmax _ (by rw [show resizeStep.lmax = 1 from rfl]; exact hZ1))
      hE hM hF⟩

theorem flatMap_single (l : List ℕ) (f : ℕ → ℤ) : l.flatMap (fun i => [f i]) = l.map f := by
  induction l <;> simp_all

/-- **Heap-held word resizing twin** `resize_twin`. -/
theorem resize_twin : ∃ (T : LProg) (c : ℕ), ∀ (ws : List ℕ) (V a : ℕ),
    IsTwin T 3 (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => c * (V + 1)) (fun _ => c) := by
  refine ⟨resizeP, 12, fun ws V a => ?_⟩
  refine (IsTwin.loop (resizeStep_twin ws V a) (.var 2) (by simp [Atom.WS]) (fun _ => V) (fun _ => 10)
    ?_ ?_ ?_ ?_ (fun _ => 1) ?_).mono (fun _ _ _ h => h) ?_ ?_ ?_
  · rintro xs m _ ⟨rfl, -⟩; simp [Atom.ev]
  · rintro xs m i _ ⟨rfl, hH⟩ _; exact ⟨i, rfl, hH⟩
  · rintro xs m i _ ⟨rfl, hH⟩ _
    exact ⟨rfl, TW5.heapAt_run hH _ _⟩
  · intro _ _ _ _ _ _; exact le_rfl
  · intro _ _ _ _ _ _; exact le_rfl
  · rintro xs m _ ⟨rfl, -⟩
    rw [resize_eq, flatMap_single]
    simp [encL]
  · intro _; show 2 + V * (10 + 2) ≤ 12 * (V + 1); omega
  · intro _; show 1 ≤ 12; omega

end Kit

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
