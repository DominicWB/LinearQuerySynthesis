import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Perm
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4PermA
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Util
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceB
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.Copies
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Wf
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinIfaceDefs
set_option autoImplicit false

/-!
* Heap facts, twins under an existential, and **slots** (what each environment value is), instantiated in `TW10L`
 (paralleling `P_TW4Util` / `P_TW4PermA` in namespace `TW4L`), on the proved
 `IsTwin.mat` (`TwinLibA`) instead of the interface `TwinIface`.
* `zip_twin`: two heap slices of the same length, interleaved (`zipP`); `encPr_ofFn` writes a list
 of pairs as such an interleaving.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW10L

open Exec Gen

/-! ### Heap facts -/

theorem heapAt_mono {m m' : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l)
    (hm : ∃ t, m'.heap = m.heap ++ t) : HeapAt m' a l := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.HeapAt.mono, *]

export _root_.LinearQuerySynthesis.IBC.LP.TW5 (heapAt_run)

theorem heapAt_self (b H v : List ℤ) : HeapAt ⟨b, H ++ v⟩ H.length v := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5aeK.heapAt_append_self, *]

theorem heapAt_zero : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.heapAt_self :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.heapAt_self

theorem heapAt_get : type_of% @_root_.LinearQuerySynthesis.IBC.LP.TW5.heapAt_read :=
  @_root_.LinearQuerySynthesis.IBC.LP.TW5.heapAt_read

export _root_.LinearQuerySynthesis.IBC.LP.TW5 (heapAt_lt)

/-! ### Twins under quantifiers, small literals -/

section Q

variable {T : LProg} {k : ℕ} {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ}

/-- **A twin for every value of a parameter of the precondition** is a twin for the existential. -/
theorem IsTwin.exists {α : Type} [Nonempty α] {P : α → List ℤ → Mem → Prop}
    (h : ∀ x, IsTwin T k (P x) out W B) : IsTwin T k (fun xs m => ∃ x, P x xs m) out W B := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.TW4L.IsTwin.exists, *]

/-- **Weaker bounds and a stronger precondition**, the bounds compared under the precondition. -/
theorem IsTwin.monoP : type_of% @_root_.LinearQuerySynthesis.IBC.LP.TW4L.IsTwin.monoP :=
  @_root_.LinearQuerySynthesis.IBC.LP.TW4L.IsTwin.monoP

end Q

export _root_.LinearQuerySynthesis.IBC.LP.TW4L (lits_of)

export _root_.LinearQuerySynthesis.TwinLX.TW4 (out_len_le)

export _root_.LinearQuerySynthesis.TwinLX.TW4 (fit_of_le)

/-! ### Slots -/

/-- **What an environment value is**: free, a known number, a known heap address holding a list, or
some heap address holding a list plus the offset `c`. -/
inductive Slot where
  | any
  | val (v : ℤ)
  | adr (a : ℕ) (t : List ℤ)
  | tab (t : List ℤ) (c : ℕ)

def Slot.ok : Slot → ℤ → Mem → Prop
  | .any, _, _ => True
  | .val v, y, _ => y = v
  | .adr a t, y, m => y = a ∧ HeapAt m a t
  | .tab t c, y, m => ∃ a : ℕ, y = ((a + c : ℕ) : ℤ) ∧ HeapAt m a t

/-- **The environment matches the slots.** -/
def SlotsOK : List Slot → List ℤ → Mem → Prop
  | [], [], _ => True
  | s :: S, y :: ys, m => s.ok y m ∧ SlotsOK S ys m
  | _, _, _ => False

theorem Slot.ok_mono {s : Slot} {y : ℤ} {m m' : Mem} (h : s.ok y m) (hm : ∃ t, m'.heap = m.heap ++ t) :
    s.ok y m' := by
  cases s with
  | any => trivial
  | val v => exact h
  | adr a t => exact ⟨h.1, heapAt_mono h.2 hm⟩
  | tab t c => obtain ⟨a, h1, h2⟩ := h; exact ⟨a, h1, heapAt_mono h2 hm⟩

theorem slotsOK_mono : ∀ {S : List Slot} {ys : List ℤ} {m m' : Mem}, SlotsOK S ys m →
    (∃ t, m'.heap = m.heap ++ t) → SlotsOK S ys m'
  | [], [], _, _, _, _ => trivial
  | _ :: _, _ :: _, _, _, h, hm => ⟨Slot.ok_mono h.1 hm, slotsOK_mono h.2 hm⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem slotsOK_snoc : ∀ {S : List Slot} {ys : List ℤ} {m : Mem} {s : Slot} {x : ℤ}, SlotsOK S ys m →
    s.ok x m → SlotsOK (S ++ [s]) (ys ++ [x]) m
  | [], [], _, _, _, _, hs => ⟨hs, trivial⟩
  | _ :: _, _ :: _, _, _, _, h, hs => ⟨h.1, slotsOK_snoc h.2 hs⟩
  | [], _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, h, _ => h.elim

theorem slotsOK_get : ∀ {S : List Slot} {ys : List ℤ} {m : Mem}, SlotsOK S ys m → ∀ j,
    (S.getD j .any).ok (ys.getD j 0) m
  | [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _, h, 0 => h.1
  | _ :: _, _ :: _, _, h, j + 1 => slotsOK_get h.2 j
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim

theorem slot_val {S : List Slot} {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) {j : ℕ} {v : ℤ}
    (hs : S.getD j .any = .val v) : ys.getD j 0 = v := by
  have := slotsOK_get h j; rw [hs] at this; exact this

theorem slot_adr {S : List Slot} {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) {j a : ℕ} {t : List ℤ}
    (hs : S.getD j .any = .adr a t) : ys.getD j 0 = a ∧ HeapAt m a t := by
  have := slotsOK_get h j; rw [hs] at this; exact this

theorem slot_tab {S : List Slot} {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) {j c : ℕ} {t : List ℤ}
    (hs : S.getD j .any = .tab t c) : ∃ a : ℕ, ys.getD j 0 = ((a + c : ℕ) : ℤ) ∧ HeapAt m a t := by
  have := slotsOK_get h j; rw [hs] at this; exact this

/-- **A copy to the heap**, recording its length. -/
theorem slotsOK_matV {S : List Slot} {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) (P : LProg)
    (v : List ℤ) :
    SlotsOK (S ++ [.val v.length, .any, .tab v 0]) (ys ++ matEnv (P.run ys m) v)
      (matMem m (P.run ys m) v) := by
  have hm : ∃ t, (matMem m (P.run ys m) v).heap = m.heap ++ t := by
    obtain ⟨t, ht⟩ := run_hprefix P ys m
    exact ⟨t ++ v, by simp [matMem, ht]⟩
  have h0 := slotsOK_mono h hm
  have h1 := slotsOK_snoc (s := .val v.length) (x := (v.length : ℤ)) h0 rfl
  have h2 := slotsOK_snoc (s := .any) (x := (((P.run ys m).heap.length + v.length : ℕ) : ℤ)) h1 trivial
  have h3 := slotsOK_snoc (s := .tab v 0) (x := ((P.run ys m).heap.length : ℤ)) h2
    ⟨_, rfl, heapAt_self _ _ _⟩
  simpa [matEnv] using h3

/-! ### Twins over slotted environments -/

section SlotTwins

variable {k : ℕ} {Q : Prop} {S : List Slot} {out : List ℤ → Mem → List ℤ} {W Bc : ℕ}

/-- **A binding** whose value fills the slot `s`, bounded through the environment or the work. -/
theorem twin_bind_slotW {body : LProg} {s : Slot} (o : Op) {a b : Atom} (ha : a.WS k)
    (hb : b.WS k)
    (h : IsTwin body (k + 1) (fun ys m => Q ∧ SlotsOK (S ++ [s]) ys m) out (fun _ => W) (fun _ => Bc))
    (hok : ∀ ys m, ys.length = k → Q → SlotsOK S ys m → s.ok (o.app (a.ev ys) (b.ev ys)) m)
    (hfit : ∀ Z ys m, ys.length = k → Q → SlotsOK S ys m → Bc ≤ Z → EnvB Z ys → 1 + W < 2 ^ Z →
      (o.app (a.ev ys) (b.ev ys)).natAbs < 2 ^ Z) :
    IsTwin (.bind o a b body) k (fun ys m => Q ∧ SlotsOK S ys m)
      (fun ys m => out (ys ++ [o.app (a.ev ys) (b.ev ys)]) m) (fun _ => 1 + W) (fun _ => Bc) :=
  h.bind o ha hb (fun ys m hl hp => ⟨hp.1, slotsOK_snoc hp.2 (hok ys m hl hp.1 hp.2)⟩) _ _
    (fun _ _ _ _ => le_rfl)
    (fun Z ys m hl hp hZ hE _ h1 _ => ⟨hfit Z ys m hl hp.1 hp.2 hZ hE (by omega), hZ⟩)

/-- **A heap read** `hget a body` whose value fills the slot `s`. -/
theorem twin_hget_slot {body : LProg} {s : Slot} {a : Atom} (ha : a.WS k)
    (h : IsTwin body (k + 1) (fun ys m => Q ∧ SlotsOK (S ++ [s]) ys m) out (fun _ => W) (fun _ => Bc))
    (hok : ∀ ys m, ys.length = k → Q → SlotsOK S ys m →
      s.ok (m.heap.getD (a.ev ys).toNat 0) m ∧ (a.ev ys).toNat < m.heap.length) :
    IsTwin (.hget a body) k (fun ys m => Q ∧ SlotsOK S ys m)
      (fun ys m => out (ys ++ [m.heap.getD (a.ev ys).toNat 0]) m) (fun _ => 2 + W) (fun _ => Bc) :=
  h.hget ha (fun ys m hl hp => ⟨hp.1, slotsOK_snoc hp.2 (hok ys m hl hp.1 hp.2).1⟩) _ _
    (fun _ _ _ _ => le_rfl) (fun _ ys m hl hp hZ _ _ _ _ => ⟨(hok ys m hl hp.1 hp.2).2, hZ⟩)

/-- **A copy to the heap** of what `T` writes; the copy fills a table slot, its length a value slot. -/
theorem twin_mat_slotV {T' body : LProg} {v : List ℤ} {WT : ℕ}
    (hT : IsTwin T' k (fun ys m => Q ∧ SlotsOK S ys m) (fun _ _ => v) (fun _ => WT) (fun _ => Bc))
    (hb : IsTwin body (k + 3) (fun ys m => Q ∧ SlotsOK (S ++ [.val v.length, .any, .tab v 0]) ys m)
      out (fun _ => W) (fun _ => Bc)) :
    IsTwin (matP k (shiftP T' k 1) body) k (fun ys m => Q ∧ SlotsOK S ys m)
      (fun ys m => out (ys ++ matEnv (T'.run ys m) v) (matMem m (T'.run ys m) v))
      (fun _ => WT + 7 * v.length + W + 10) (fun _ => Bc) :=
  IsTwin.mat hT hb (fun _ _ _ hp => ⟨hp.1, slotsOK_matV hp.2 T' v⟩) _ _ (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)

/-- **A call** of a twin writing a fixed list, on arguments read from the slots. -/
theorem twin_call_slot {T' : LProg} {k' d : ℕ} {args : List Atom} {pre : List ℤ → Mem → Prop}
    {v : List ℤ} {WT BT : ℕ} (h : IsTwin T' k' pre (fun _ _ => v) (fun _ => WT) (fun _ => BT))
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS d)
    (hpre : ∀ ys m, ys.length = d → Q → SlotsOK S ys m → pre (argVals ys args) m) (hB : BT ≤ Bc)
    (hlit : ∀ a ∈ args, a.lmax ≤ 18) (h5 : 5 ≤ Bc) :
    IsTwin (T'.call k' d args) d (fun ys m => Q ∧ SlotsOK S ys m) (fun _ _ => v) (fun _ => WT)
      (fun _ => Bc) :=
  h.callT hk hargs _ (fun ys m hl hp => hpre ys m hl hp.1 hp.2) _ _ (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ _ hZ => ⟨hB.trans hZ, lits_of hlit (h5.trans hZ)⟩)

end SlotTwins

/-! ### Two heap slices interleaved -/

/-- One read at `[aA, aB, len, i]`: output the heap cell `var c + i`. -/
def zipStep (c : ℕ) : LProg := .bind .add (.var c) (.var 3) (.hget (.var 4) (.out (.var 5)))

/-- **Interleave two heap slices**, parameters `[aA, aB, len]`. -/
def zipP : LProg := .loop (.var 2) (.seq (zipStep 0) (zipStep 1))

theorem zipStep_run (c : ℕ) (a b l i : ℤ) (m : Mem) (hc : c < 2) :
    (zipStep c).run [a, b, l, i] m =
      ⟨m.buf ++ [m.heap.getD (([a, b].getD c 0) + i).toNat 0], m.heap⟩ := by
  match c, hc with
  | 0, _ => rfl
  | 1, _ => rfl

theorem zipStep_fits (c : ℕ) (a b l i : ℤ) (m : Mem) (hc : c < 2) (Z : ℕ) :
    (zipStep c).Fits Z [a, b, l, i] m ↔
      (([a, b].getD c 0) + i).natAbs < 2 ^ Z ∧ (([a, b].getD c 0) + i).toNat < m.heap.length ∧
        m.buf.length + 1 < 2 ^ Z := by
  match c, hc with
  | 0, _ => exact Iff.rfl
  | 1, _ => exact Iff.rfl

/-- **Two heap slices of the same length, interleaved.** -/
theorem zip_twin (A B : List ℤ) (aA aB : ℕ) (hAB : B.length = A.length) :
    IsTwin zipP 3 (fun xs m => xs = [(aA : ℤ), (aB : ℤ), (A.length : ℤ)] ∧ HeapAt m aA A ∧
        HeapAt m aB B)
      (fun _ _ => (List.range A.length).flatMap fun i => [A.getD i 0, B.getD i 0])
      (fun _ => 12 * A.length + 2) (fun _ => 0) := by
  have hbody : IsTwin (.seq (zipStep 0) (zipStep 1)) 4
      (fun ys m => ∃ i : ℕ, ys = [(aA : ℤ), (aB : ℤ), (A.length : ℤ), (i : ℤ)] ∧ i < A.length ∧
        HeapAt m aA A ∧ HeapAt m aB B)
      (fun ys _ => [A.getD (ys.getD 3 0).toNat 0, B.getD (ys.getD 3 0).toNat 0]) (fun _ => 10)
      (fun _ => 0) := by
    refine ⟨⟨⟨show 0 < 4 by omega, show 3 < 4 by omega, show 4 < 5 by omega, show 5 < 6 by omega⟩,
      ⟨show 1 < 4 by omega, show 3 < 4 by omega, show 4 < 5 by omega, show 5 < 6 by omega⟩⟩,
      ?_, ?_, ?_⟩
    · rintro ys m - ⟨i, rfl, hi, hA, hB⟩
      have eA : m.heap.getD (aA + i) 0 = A.getD i 0 := hA.2 i hi
      have eB : m.heap.getD (aB + i) 0 = B.getD i 0 := hB.2 i (by omega)
      show ((zipStep 1).run _ ((zipStep 0).run _ m)).buf = _
      rw [zipStep_run 0 _ _ _ _ m (by omega), zipStep_run 1 _ _ _ _ _ (by omega)]
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.append_assoc, List.cons_append,
        List.nil_append, Int.toNat_natCast]
      rw [show ((aA : ℤ) + (i : ℤ)).toNat = aA + i by omega,
        show ((aB : ℤ) + (i : ℤ)).toNat = aB + i by omega, eA, eB]
    · rintro ys m - ⟨i, rfl, hi, hA, hB⟩
      simp [LProg.work, zipStep]
    · rintro Z ys m - ⟨i, rfl, hi, hA, hB⟩ - hE hM h1 h2
      have ha := hA.1
      have hb := hB.1
      have hZ := hM.2.2.2
      have F : (LProg.seq (zipStep 0) (zipStep 1)).Fits Z
          [(aA : ℤ), (aB : ℤ), (A.length : ℤ), (i : ℤ)] m := by
        refine ⟨(zipStep_fits 0 _ _ _ _ m (by omega) Z).2 ?_, ?_⟩
        · simp only [List.getD_cons_zero]
          refine ⟨by omega, by omega, by omega⟩
        · rw [zipStep_run 0 _ _ _ _ m (by omega)]
          refine (zipStep_fits 1 _ _ _ _ _ (by omega) Z).2 ?_
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_append, List.length_cons,
            List.length_nil]
          refine ⟨by omega, by omega, by omega⟩
      refine ⟨F, memB_run _ _ m (lit_of_lmax _ ?_) hE hM F⟩
      simp only [LProg.lmax, zipStep, Atom.lmax, max_self]
      positivity
  have hL := IsTwin.loop (pre := fun xs m => xs = [(aA : ℤ), (aB : ℤ), (A.length : ℤ)] ∧
      HeapAt m aA A ∧ HeapAt m aB B) hbody
    (.var 2) (show 2 < 3 by omega) (fun _ => A.length) (fun _ => 10)
    (fun xs m _ hp => by rw [hp.1]; simp [Atom.ev])
    (fun xs m i _ hp hi => ⟨i, by rw [hp.1]; rfl, hi, hp.2⟩)
    (fun xs m i _ hp hi => ⟨hp.1, heapAt_run hp.2.1 _ _, heapAt_run hp.2.2 _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 0) (fun _ _ _ _ _ _ => le_refl _)
  refine hL.mono (fun _ _ _ h => h) (fun xs m _ hp => ?_) (fun _ => by ring_nf; omega)
    (fun _ => le_refl _)
  rw [hp.1]
  refine List.flatMap_congr fun i _ => ?_
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    Int.toNat_natCast]

theorem encL_ofFn_getD {m : ℕ} (p : Fin m → ℕ) (j : Fin m) :
    (encL (List.ofFn p)).getD j 0 = (p j : ℤ) := by
  simp [encL, List.getD_eq_getElem?_getD]

/-- **A list of pairs** is the interleaving of its two columns. -/
theorem range_eq_map_val (n : ℕ) : List.range n = (List.finRange n).map Fin.val :=
  List.ext_getElem (by simp) fun i _ _ => by simp

theorem encPr_ofFn {m : ℕ} (p q : Fin m → ℕ) :
    TwinRC.encPr (List.ofFn fun j => (p j, q j)) = (List.range m).flatMap fun i =>
      [(encL (List.ofFn p)).getD i 0, (encL (List.ofFn q)).getD i 0] := by
  rw [range_eq_map_val, List.flatMap_map, List.ofFn_eq_map, TwinRC.encPr, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  rw [encL_ofFn_getD, encL_ofFn_getD]

end TW10L

end LP

end IBC

end LinearQuerySynthesis
