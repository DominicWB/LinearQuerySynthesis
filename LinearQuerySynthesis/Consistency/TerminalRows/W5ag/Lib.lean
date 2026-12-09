import LinearQuerySynthesis.SelCirc.Input
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
set_option autoImplicit false

/-! # A small kit for twins at one argument list (`PT`) -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5ag

open Exec Gen TW5

/-- **A memory fact kept when the heap grows** (it cannot depend on the output). -/
def HMono (Q : Mem → Prop) : Prop := ∀ m m' : Mem, Q m → m.heap <+: m'.heap → Q m'

theorem hmono_heapAt (a : ℕ) (l : List ℤ) : HMono (fun m => HeapAt m a l) := by
  intro m m' h ⟨t, ht⟩
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← ht, List.length_append]; have := h.1; omega
  · rw [← ht, getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem hmono_and {Q R : Mem → Prop} (h1 : HMono Q) (h2 : HMono R) : HMono (fun m => Q m ∧ R m) :=
  fun m m' h hp => ⟨h1 m m' h.1 hp, h2 m m' h.2 hp⟩


theorem HMono.stableM {Q : Mem → Prop} (h : HMono Q) : StableM Q := by
  intro m P env hq
  obtain ⟨t, ht⟩ := run_hprefix P env m
  exact h m _ hq ⟨t, ht.symm⟩

section PT3

variable {L : List ℤ} {Q : Mem → Prop}

/-- **Copy to heap, then continue**, at one argument list. -/
theorem pt_mat {T body : LProg} {v o : List ℤ} {WT BT WB BB : ℕ} (hQ : HMono Q)
    (hT : PT T L Q v WT BT)
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) o WB BB) :
    PT (matP L.length (shiftP T L.length 1) body) L Q o (WT + 7 * v.length + WB + 10) (max BT BB) := by
  have hb' : IsTwin body (L.length + 3)
      (fun xs m => ∃ a : ℕ, xs = L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)] ∧ Q m ∧
        HeapAt m a v)
      (fun _ _ => o) (fun _ => WB) (fun _ => BB) :=
    { ws := by have := (hb 0).ws; simpa using this
      run := fun xs m _ ⟨a, hx, hq, hh⟩ => (hb a).run xs m (by rw [hx]) ⟨hx, hq, hh⟩
      work := fun xs m _ ⟨a, hx, hq, hh⟩ => (hb a).work xs m (by rw [hx]) ⟨hx, hq, hh⟩
      fits := fun Z xs m _ ⟨a, hx, hq, hh⟩ => (hb a).fits Z xs m (by rw [hx]) ⟨hx, hq, hh⟩ }
  refine IsTwin.mat (pre := fun xs m => xs = L ∧ Q m) hT hb' (fun xs m _ hp => ?_) _ _
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  refine ⟨(T.run xs m).heap.length, ?_, hQ m _ hp.2 ⟨t ++ v, ?_⟩, ?_⟩
  · rw [hp.1]; simp [matEnv]
  · show m.heap ++ (t ++ v) = (T.run xs m).heap ++ v
    rw [ht, List.append_assoc]
  · refine ⟨by simp [matMem], fun j hj => ?_⟩
    show ((T.run xs m).heap ++ v).getD ((T.run xs m).heap.length + j) 0 = v.getD j 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]

/-- **A call** of a twin at the values of atoms of the argument list. -/
theorem pt_call {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} {o : List ℤ} (h : IsTwin T k' preT outT WT BT) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS L.length)
    (hpre : ∀ m, Q m → preT (argVals L args) m) (hout : ∀ m, Q m → outT (argVals L args) m = o) :
    PT (T.call k' L.length args) L Q o (WT (argVals L args)) (max (BT (argVals L args)) (argsLmax args)) := by
  have := call (k := L.length) h args hk hargs (fun xs m => xs = L ∧ Q m)
    (fun xs m _ hp => by rw [hp.1]; exact hpre m hp.2)
  exact weaken this (fun _ _ _ hp => hp) (fun xs m _ hp => by rw [hp.1]; exact hout m hp.2)
    (fun xs m _ hp => by rw [hp.1]) (fun xs m _ hp => by rw [hp.1])


end PT3

/-! ### Sizes -/

theorem lt_pow_of_size_le {x Z : ℕ} (h : x.size ≤ Z) : x < 2 ^ Z :=
  lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_le_of_le {x y : ℕ} (h : x ≤ y) : x.size ≤ y.size := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.SelC.size_le_of_le, *]


end W5ag

end LP

end IBC

end LinearQuerySynthesis
