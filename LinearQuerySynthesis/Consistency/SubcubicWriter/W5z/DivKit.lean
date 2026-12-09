import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivMath
import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
`PT` twins (`Point`) for the composition steps of the division twins:
* `pt_mat`: run a twin, copy its output to the heap, continue (`IsTwin.mat`);
* `pt_call`: call a twin given by an `IsTwin` statement; `pt_callP`: call a `PT` twin;
* `pt_out1`, `pt_seq'`: one output, sequencing with different memory facts;
* `rdTop`, `pt_stLoop`: a loop whose state is the top cell of the heap (each iteration reads it and
 pushes the next state).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

namespace ZK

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

/-- **A call of a `PT` twin** at argument atoms whose values are its argument list. -/
theorem pt_callP {T : LProg} {L' : List ℤ} {Q' : Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT T L' Q' o W B) (args : List Atom) (hk : args.length = L'.length)
    (hargs : ∀ a ∈ args, a.WS L.length) (hv : argVals L args = L') (hq : ∀ m, Q m → Q' m) :
    PT (T.call L'.length L.length args) L Q o W (max B (argsLmax args)) := by
  have := call (k := L.length) h args hk hargs (fun xs m => xs = L ∧ Q m)
    (fun xs m _ hp => by rw [hp.1, hv]; exact ⟨rfl, hq m hp.2⟩)
  exact weaken this (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

/-- A `PT` twin as a target-form twin. -/
theorem of_pt {P : LProg} {o o' : List ℤ} {W W' B B' : ℕ}
    (h : PT P L Q o W B) (ho : o = o') (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin P L.length (fun xs m => xs = L ∧ Q m) (fun _ _ => o') (fun _ => W') (fun _ => B') :=
  pt_mono (pt_eq h ho) hW hB

theorem pt_out1 (a : Atom) (ha : a.WS L.length) : PT (.out a) L Q [a.ev L] 2 a.lmax :=
  weaken (out a ha (fun xs m => xs = L ∧ Q m)) (fun _ _ _ hp => hp)
    (fun xs m _ hp => by rw [hp.1]) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

theorem pt_push1 (a : Atom) (ha : a.WS L.length) : PT (.push a) L Q [] 2 a.lmax :=
  push a ha _

theorem pt_seq' {P P' : LProg} {Q₁ Q₂ : Mem → Prop} {o₁ o₂ : List ℤ} {W₁ W₂ B₁ B₂ : ℕ}
    (h₁ : PT P L Q₁ o₁ W₁ B₁) (h₂ : PT P' L Q₂ o₂ W₂ B₂) (hq : ∀ m, Q m → Q₁ m ∧ Q₂ (P.run L m)) :
    PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) :=
  seq h₁ h₂ (fun xs m _ hp => by
    obtain ⟨rfl, hq'⟩ := hp
    exact ⟨⟨rfl, (hq m hq').1⟩, rfl, (hq m hq').2⟩) (fun _ _ _ _ => rfl)

theorem pt_true {P : LProg} {o : List ℤ} {W B : ℕ} (h : PT P L (fun _ => True) o W B) :
    IsTwin P L.length (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W) (fun _ => B) :=
  weaken h (fun _ _ _ hp => ⟨hp, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)

theorem he_eq {P : LProg} {hs hs' : List ℤ} (h : HE P L Q hs) (e : hs = hs') : HE P L Q hs' := e ▸ h

end PT3

/-! ## Loops with the state on top of the heap -/

/-- Read the top cell of the heap: at depth `k`, bind the heap length (`k`), the top address
(`k + 1`) and the top cell (`k + 2`), then run `body`. -/
def rdTop (k : ℕ) (body : LProg) : LProg :=
  .hlen (.bind .sub (.var k) (.lit 1) (.hget (.var (k + 1)) body))

/-- The top cell of the heap holds `v`. -/
def TopIs (m : Mem) (v : ℤ) : Prop := ∃ h : ℕ, m.heap.length = h + 1 ∧ m.heap.getD h 0 = v

theorem topIs_push (m : Mem) (b : List ℤ) (v : ℤ) : TopIs ⟨b, m.heap ++ [v]⟩ v :=
  ⟨m.heap.length, by simp, by simp [List.getD_eq_getElem?_getD]⟩

theorem run_rdTop {env : List ℤ} {k : ℕ} (hk : env.length = k) (body : LProg) (m : Mem) (h : ℕ) (v : ℤ)
    (hl : m.heap.length = h + 1) (hv : m.heap.getD h 0 = v) :
    (rdTop k body).run env m = body.run (env ++ [((h + 1 : ℕ) : ℤ)] ++ [(h : ℤ)] ++ [v]) m := by
  simp only [rdTop, LProg.run, Atom.ev]
  rw [getD_snoc_len hk.symm]
  have e1 : (m.heap.length : ℤ) = ((h + 1 : ℕ) : ℤ) := by rw [hl]
  rw [e1]
  have e2 : Op.sub.app ((h + 1 : ℕ) : ℤ) 1 = (h : ℤ) := by simp [Op.app]
  rw [e2, getD_snoc_len (by simp [hk]), Int.toNat_natCast, hv]

section RT

variable {L : List ℤ} {Q : Mem → Prop}

theorem pt_rdTop {body : LProg} {v : ℤ} {o : List ℤ} {W B : ℕ} (k : ℕ) (hk : L.length = k) (h : ℕ)
    (hb : PT body (L ++ [((h + 1 : ℕ) : ℤ)] ++ [(h : ℤ)] ++ [v]) Q o W B) :
    PT (rdTop k body) L (fun m => Q m ∧ m.heap.length = h + 1 ∧ m.heap.getD h 0 = v) o
      (1 + (1 + (2 + W))) B := by
  subst hk
  unfold rdTop
  refine pt_hlen (x := ((h + 1 : ℕ) : ℤ)) (fun m hm => by rw [hm.2.1]) ?_
  refine pt_bind .sub (.var L.length) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := (h : ℤ))
    (by simp only [Atom.ev]; rw [getD_snoc_len rfl]; simp [Op.app]) ?_
    (fun Z m _ _ hM hq _ => by have := hM.2.2.2; rw [hq.2.1] at this; simp; omega)
  refine pt_hget (.var (L.length + 1)) (by simp [Atom.WS]) (x := v) (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev]; rw [getD_snoc_len (by simp), Int.toNat_natCast, hm.2.2]
  · simp only [Atom.ev]; rw [getD_snoc_len (by simp), Int.toNat_natCast, hm.2.1]; omega
  · exact pt_weak hb (fun m hm => hm.1)

/-- **A loop whose state is the top heap cell.** Iteration `i` reads the state `st i`, writes
`g i` and pushes exactly `st (i + 1)`. -/
theorem pt_stLoop (hS : StableM Q) (cA : Atom) (hc : cA.WS L.length) (hcB : cA.lmax = 0) {C : ℕ}
    (hC : (cA.ev L).toNat = C) {body : LProg} (hws : body.WS (L.length + 4)) (st : ℕ → ℤ)
    (g : ℕ → List ℤ) (Wb Bb : ℕ)
    (hT : ∀ i < C, ∀ h : ℕ,
      PT body (L ++ [(i : ℤ)] ++ [((h + 1 : ℕ) : ℤ)] ++ [(h : ℤ)] ++ [st i]) Q (g i) Wb Bb)
    (hE : ∀ i < C, ∀ h : ℕ,
      HE body (L ++ [(i : ℤ)] ++ [((h + 1 : ℕ) : ℤ)] ++ [(h : ℤ)] ++ [st i]) Q [st (i + 1)]) :
    PT (.loop cA (rdTop (L.length + 1) body)) L (fun m => Q m ∧ TopIs m (st 0))
      ((List.range C).flatMap g) (2 + C * (Wb + 6)) Bb := by
  have hws' : (rdTop (L.length + 1) body).WS (L.length + 1) := by
    simp only [rdTop, LProg.WS, Atom.WS]
    refine ⟨by omega, trivial, by omega, ?_⟩
    simpa [Nat.add_assoc] using hws
  have key := pt_loopS (L := L) cA hc hcB hC hws' (fun i m => Q m ∧ TopIs m (st i)) g
    (fun _ => 1 + (1 + (2 + Wb))) Bb
    (fun i hi => pt_exists (R := fun h m => m.heap.length = h + 1 ∧ m.heap.getD h 0 = st i) 0
      (fun h => pt_weak (pt_rdTop (L := L ++ [(i : ℤ)]) (L.length + 1) (by simp) h (hT i hi h))
        (fun m hm => ⟨hm.1.1, hm.2⟩))
      (fun m hm => hm.2))
    (fun i hi m hm => by
      obtain ⟨hq, h, hl, hv⟩ := hm
      refine ⟨hS m _ _ hq, ?_⟩
      rw [run_rdTop (by simp) body m h (st i) hl hv]
      have e := hE i hi h m hq
      refine ⟨h + 1, by rw [e]; simp [hl], ?_⟩
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
      rfl)
  refine pt_mono key ?_ le_rfl
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [show 1 + (1 + (2 + Wb)) + 2 = Wb + 6 by omega]

end RT

end ZK

end TW5

end LP

end IBC

end LinearQuerySynthesis
