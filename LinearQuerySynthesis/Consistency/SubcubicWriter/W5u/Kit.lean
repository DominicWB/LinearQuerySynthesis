import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dSub
import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA

set_option autoImplicit false

/-! Supporting definitions and lemmas (`HMono`, `hmono_heapAt`, `hmono_and`, `hmono_true`, `HMono.stableM`, `pt_mat_w5u`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- **A memory fact kept when the heap grows.** -/
def HMono (Q : Mem → Prop) : Prop := ∀ m m' : Mem, Q m → m.heap <+: m'.heap → Q m'

theorem hmono_heapAt (a : ℕ) (l : List ℤ) : HMono (fun m => HeapAt m a l) := by
  intro m m' h ⟨t, ht⟩
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← ht, List.length_append]; have := h.1; omega
  · rw [← ht, getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem hmono_and {Q R : Mem → Prop} (h1 : HMono Q) (h2 : HMono R) : HMono (fun m => Q m ∧ R m) :=
  fun m m' h hp => ⟨h1 m m' h.1 hp, h2 m m' h.2 hp⟩

theorem hmono_true : HMono (fun _ => True) := fun _ _ _ _ => trivial

theorem HMono.stableM {Q : Mem → Prop} (h : HMono Q) : StableM Q := by
  intro m P env hq
  obtain ⟨t, ht⟩ := run_hprefix P env m
  exact h m _ hq ⟨t, ht.symm⟩

section PT3

variable {L : List ℤ} {Q : Mem → Prop}

/-- **Copy to heap, then continue**, at one argument list. -/
theorem pt_mat_w5u {T body : LProg} {v o : List ℤ} {WT BT WB BB : ℕ} (hQ : HMono Q)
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
theorem pt_call_w5u {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} {o : List ℤ} (h : IsTwin T k' preT outT WT BT) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS L.length)
    (hpre : ∀ m, Q m → preT (argVals L args) m) (hout : ∀ m, Q m → outT (argVals L args) m = o) :
    PT (T.call k' L.length args) L Q o (WT (argVals L args)) (max (BT (argVals L args)) (argsLmax args)) := by
  have := call (k := L.length) h args hk hargs (fun xs m => xs = L ∧ Q m)
    (fun xs m _ hp => by rw [hp.1]; exact hpre m hp.2)
  exact weaken this (fun _ _ _ hp => hp) (fun xs m _ hp => by rw [hp.1]; exact hout m hp.2)
    (fun xs m _ hp => by rw [hp.1]) (fun xs m _ hp => by rw [hp.1])

/--  A `PT` twin as a target-form twin (`of_pt`). -/
theorem of_pt {P : LProg} {o o' : List ℤ} {W W' B B' : ℕ}
    (h : PT P L Q o W B) (ho : o = o') (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin P L.length (fun xs m => xs = L ∧ Q m) (fun _ _ => o') (fun _ => W') (fun _ => B') :=
  pt_mono (pt_eq h ho) hW hB

end PT3

theorem envB_mem' {Z : ℕ} {L : List ℤ} (h : EnvB Z L) {x : ℕ} (hx : (x : ℤ) ∈ L) : x < 2 ^ Z := by
  have := h _ hx; simpa using this

theorem lt_of_size_le {x Z C : ℕ} (h : x.size + C ≤ Z) : x < 2 ^ Z :=
  lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem size_mono {x y : ℕ} (h : x ≤ y) : x.size ≤ y.size := Nat.size_le_size h

end TW5

end LP

end IBC

end LinearQuerySynthesis
