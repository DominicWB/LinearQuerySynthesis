import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.Candidates.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aLib
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinIfaceDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinMat
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
set_option autoImplicit false

/-!
* `HMono Q`: a memory fact preserved under heap extension (`hmono_heapAt`, `hmono_and`, `hmono_const`).
* `pt_mat`: copy the output of a twin to the heap (`IsTwin.mat`), passing the copy address to the body.
* `pt_callT`, `pt_seqH`: call a twin stated at its own argument list and sequence under `HMono`.
* `twin_out_le`, `pt_out_le`: a twin's output length is bounded by its work.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5

/-- **A memory fact kept when the heap is extended.** -/
def HMono (Q : Mem → Prop) : Prop := ∀ m m' : Mem, (∃ t, m'.heap = m.heap ++ t) → Q m → Q m'

theorem hmono_heapAt (a : ℕ) (l : List ℤ) : HMono (fun m => HeapAt m a l) := by
  rintro m m' ⟨t, ht⟩ h
  refine ⟨by rw [ht, List.length_append]; have := h.1; omega, fun j hj => ?_⟩
  rw [ht, getD_append_lt (by have := h.1; omega)]
  exact h.2 j hj

theorem hmono_and {Q R : Mem → Prop} (h1 : HMono Q) (h2 : HMono R) : HMono (fun m => Q m ∧ R m) :=
  fun m m' ht h => ⟨h1 m m' ht h.1, h2 m m' ht h.2⟩

theorem hmono_const (p : Prop) : HMono (fun _ => p) := fun _ _ _ h => h

theorem stableM_of_hmono {Q : Mem → Prop} (h : HMono Q) : StableM Q :=
  fun m P env hm => h m _ (run_hprefix P env m) hm


/-- **A twin writes at most its work.** -/
theorem twin_out_le : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.out_le_work :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.out_le_work

theorem pt_out_le {P : LProg} {L : List ℤ} {Q : Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT P L Q o W B) {m : Mem} (hm : Q m) : o.length ≤ W :=
  twin_out_le (k := L.length) (pre := fun xs m => xs = L ∧ Q m) (out := fun _ _ => o) h rfl ⟨rfl, hm⟩

/-- **Copy the output of a twin to the heap** (`matP`); the body runs with the length, the new heap
length and the address of the copy bound. -/
theorem pt_mat {T body : LProg} {L : List ℤ} {Q : Mem → Prop} {v ob : List ℤ} {WT BT Wb Bb : ℕ}
    (hQ : HMono Q) (hT : PT T L Q v WT BT)
    (hb : ∀ h0 : ℕ, PT body (L ++ [(v.length : ℤ), ((h0 + v.length : ℕ) : ℤ), (h0 : ℤ)])
      (fun m => Q m ∧ HeapAt m h0 v) ob Wb Bb) :
    PT (matP L.length (shiftP T L.length 1) body) L Q ob (8 * WT + Wb + 10) (max BT Bb) := by
  have ev3 : ∀ h0 : ℕ, (L ++ [(v.length : ℤ), ((h0 + v.length : ℕ) : ℤ), (h0 : ℤ)]).length = L.length + 3 :=
    fun _ => by simp
  have hb' : IsTwin body (L.length + 3)
      (fun ys m => ∃ h0 : ℕ, ys = L ++ [(v.length : ℤ), ((h0 + v.length : ℕ) : ℤ), (h0 : ℤ)] ∧
        Q m ∧ HeapAt m h0 v) (fun _ _ => ob) (fun _ => Wb) (fun _ => Bb) :=
    { ws := by have := (hb 0).ws; rwa [ev3] at this
      run := fun ys m _ => by
        rintro ⟨h0, rfl, hq, hh⟩
        exact (hb h0).run _ m rfl ⟨rfl, hq, hh⟩
      work := fun ys m _ => by
        rintro ⟨h0, rfl, hq, hh⟩
        exact (hb h0).work _ m rfl ⟨rfl, hq, hh⟩
      fits := fun Z ys m _ => by
        rintro ⟨h0, rfl, hq, hh⟩
        exact (hb h0).fits Z _ m rfl ⟨rfl, hq, hh⟩ }
  refine IsTwin.mat hT hb' (fun xs m _ hp => ?_) _ _
    (fun _ m _ hp => by have := pt_out_le hT hp.2; omega)
    (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨rfl, hq⟩ := hp
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  refine ⟨(T.run xs m).heap.length, by simp [matEnv], hQ m _ ⟨t ++ v, ?_⟩ hq, ?_⟩
  · show (T.run xs m).heap ++ v = m.heap ++ (t ++ v)
    rw [ht, List.append_assoc]
  · refine ⟨by simp [matMem], fun j hj => ?_⟩
    show ((T.run xs m).heap ++ v).getD ((T.run xs m).heap.length + j) 0 = v.getD j 0
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- **A call of a twin stated at its own argument list `L'`.** -/
theorem pt_callT {T : LProg} {L L' : List ℤ} {Q Q' : Mem → Prop} {o : List ℤ} {WT BT : ℕ}
    (h : PT T L' Q' o WT BT) (args : List Atom) (hk : args.length = L'.length)
    (hargs : ∀ a ∈ args, a.WS L.length) (hv : argVals L args = L') (hpre : ∀ m, Q m → Q' m) :
    PT (T.call L'.length L.length args) L Q o WT (max BT (argsLmax args)) :=
  TW5.call h args hk hargs (fun xs m => xs = L ∧ Q m) (fun xs m _ hp => ⟨by rw [hp.1, hv], hpre m hp.2⟩)

theorem pt_seqH {P P' : LProg} {L : List ℤ} {Q : Mem → Prop} {o₁ o₂ : List ℤ} {W₁ W₂ B₁ B₂ : ℕ}
    (hQ : HMono Q) (h₁ : PT P L Q o₁ W₁ B₁) (h₂ : PT P' L Q o₂ W₂ B₂) :
    PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) :=
  pt_seq (stableM_of_hmono hQ) h₁ h₂


theorem lt_pow_of_size : type_of% @_root_.LinearQuerySynthesis.IBC.LP.W5ag.lt_pow_of_size_le :=
  @_root_.LinearQuerySynthesis.IBC.LP.W5ag.lt_pow_of_size_le

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
