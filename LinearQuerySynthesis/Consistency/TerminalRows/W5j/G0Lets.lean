import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E4
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Mux
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0WF
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
set_option autoImplicit false

/-! Supporting definitions and lemmas (`out_le_work`, `twin_imp`, `twin_ex`, `heapAt_matMem`, `heapAt_matMem_new`, `heapAt_self`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/-! ## Generic twin facts -/

theorem out_le_work {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {xs : List ℤ} {m : Mem} (hk : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  have h1 := run_len_work T xs m
  rw [h.run xs m hk hp, List.length_append] at h1
  have := h.work xs m hk hp
  omega

theorem twin_imp {P : Prop} {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (ws : T.WS k) (h : P → IsTwin T k pre out W B) :
    IsTwin T k (fun xs m => P ∧ pre xs m) out W B :=
  ⟨ws, fun xs m hk hp => (h hp.1).run xs m hk hp.2, fun xs m hk hp => (h hp.1).work xs m hk hp.2,
    fun Z xs m hk hp => (h hp.1).fits Z xs m hk hp.2⟩

theorem twin_ex {α : Type} (a0 : α) {T : LProg} {k : ℕ} {pre : α → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ a, IsTwin T k (pre a) out W B) :
    IsTwin T k (fun xs m => ∃ a, pre a xs m) out W B :=
  ⟨(h a0).ws, fun xs m hk ⟨a, hp⟩ => (h a).run xs m hk hp, fun xs m hk ⟨a, hp⟩ => (h a).work xs m hk hp,
    fun Z xs m hk ⟨a, hp⟩ => (h a).fits Z xs m hk hp⟩

theorem heapAt_matMem {m m1 : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m1 a l) (v : List ℤ) :
    HeapAt (matMem m m1 v) a l := by
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [matMem, List.length_append]; have := h.1; omega
  · simp only [matMem]; rw [getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem heapAt_matMem_new (m m1 : Mem) (v : List ℤ) : HeapAt (matMem m m1 v) m1.heap.length v := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.heapAt_matNew, *]

theorem heapAt_self (l : List ℤ) : HeapAt ⟨[], l⟩ 0 l := ⟨by simp, fun j _ => by simp⟩

theorem length_flatMap_range {R : ℕ → List ℕ} {W : ℕ} : ∀ n, (∀ i < n, (R i).length = W) →
    ((List.range n).flatMap R).length = n * W
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_range n (fun i hi => h i (by omega))]
    simp [h n (by omega)]; ring

theorem srcTab_length {n W z0 z1 : ℕ} {R : ℕ → List ℕ} (h : ∀ i < n, (R i).length = W) :
    (srcTab n R z0 z1).length = n * W + 2 := by
  simp [srcTab, length_flatMap_range n h]

/-- **A bind whose value is a function of a hidden parameter** `A`. -/
theorem bindE {k : ℕ} (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k) {body : LProg}
    {Q : ℕ → Mem → Prop} {e : ℕ → List ℤ} {g : ℕ → ℤ} {out : List ℤ} {WB B : ℕ}
    (hT : IsTwin body (k + 1) (fun ys m => ∃ A, ys = e A ++ [g A] ∧ Q A m) (fun _ _ => out)
      (fun _ => WB) (fun _ => B))
    (hg : ∀ A, o.app (a.ev (e A)) (b.ev (e A)) = g A)
    (hv : ∀ Z A m, Q A m → MemB Z m → (g A).natAbs < 2 ^ Z) :
    IsTwin (.bind o a b body) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => out) (fun _ => WB + 1)
      (fun _ => B) :=
  TW5.bind o a b ha hb hT (fun xs m _ ⟨A, hx, hQ⟩ => ⟨A, by rw [hx, hg], hQ⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_rfl)
    (fun Z xs m _ ⟨A, hx, hQ⟩ _ _ hM _ _ => by rw [hx, hg]; exact hv Z A m hQ hM)

/-! ## The canonical circuit of a let-program -/

theorem wcircLets_twin : ∃ (T : LProg) (C : ℕ), ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
    IsTwin T 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
      (fun _ _ => encGtL (wcirc W n (letsProg n es)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
      (fun _ => C) := by
  obtain ⟨T, C, h⟩ := TwinLX.TW9.lcircLE_twin_of TwinLX.TW19.lletsProg_twin
  refine ⟨T, C, fun W n es aE => ?_⟩
  have h1 := h W n (es.map Refined.LX.LE.e) aE
  rw [lletsProg_map_e, lwcirc_map_w] at h1
  exact TW5.weaken h1 (fun _ _ _ hp => ⟨hp.1, hp.2.1, (lletsOK_map_e es n).2 hp.2.2.1, hp.2.2.2⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

/-! ## The compiled let-program at a free wire -/


theorem natAbs_lt_heap {x Z : ℕ} {m : Mem} (hM : MemB Z m) (h : x ≤ m.heap.length) :
    ((x : ℤ)).natAbs < 2 ^ Z := by
  have := hM.2.2.2; omega


end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
