import LinearQuerySynthesis.Refined.SelPerm
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Tab
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Wf
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `twin_bind_slotW` (a binding whose value is bounded through the environment or the work bound),
  `twin_mat_slotV` (a copy to the heap that also records the length of the copy).
* `lix`: the enumeration index of a wire of `LocW`, and its value on the four blocks; `map_labels`:
  a circuit numbered by `ν` is its index image relabelled through the table `labels.map ν`.
* `lpermCan_map`: the canonical permutation circuit numbered by `ν` is the table relabelling of the
  lowered `permRC` on wire numbers, whose wire maps are `lwordPos` of the index tables (ranges).
* `ofFn_add`, `rows_eq`: the index tables as ranges.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW4L Elem SLC Refined Refined.LX Refined.RS TwinRC

namespace TW4

/-! ### Two slot twins -/

section SlotTwins

variable {k : ℕ} {Q : Prop} {S : List Slot} {out : List ℤ → Mem → List ℤ} {W Bc : ℕ}

/-- **A binding** whose value is bounded through the environment or the work bound. -/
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

/-- **A copy to the heap**, recording its length. -/
theorem slotsOK_matV {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) (P : LProg) (v : List ℤ) :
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

theorem twin_mat_slotV {T' body : LProg} {v : List ℤ} {WT : ℕ}
    (hT : IsTwin T' k (fun ys m => Q ∧ SlotsOK S ys m) (fun _ _ => v) (fun _ => WT) (fun _ => Bc))
    (hb : IsTwin body (k + 3) (fun ys m => Q ∧ SlotsOK (S ++ [.val v.length, .any, .tab v 0]) ys m)
      out (fun _ => W) (fun _ => Bc)) :
    IsTwin (matP k (shiftP T' k 1) body) k (fun ys m => Q ∧ SlotsOK S ys m)
      (fun ys m => out (ys ++ matEnv (T'.run ys m) v) (matMem m (T'.run ys m) v))
      (fun _ => WT + 7 * v.length + W + 10) (fun _ => Bc) :=
  IsTwin.mat hT hb (fun _ _ _ hp => ⟨hp.1, slotsOK_matV hp.2 T' v⟩) _ _ (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)

end SlotTwins

/-- A value below the work bound fits. -/
theorem fit_of_le {Z W v : ℕ} (hv : v ≤ W) (hW : 1 + W < 2 ^ Z) : ((v : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; omega

/-- A value below an environment value fits. -/
theorem fit_of_env {Z : ℕ} {ys : List ℤ} (hE : EnvB Z ys) {j v : ℕ} (hj : j < ys.length)
    (hv : v ≤ (ys.getD j 0).natAbs) : ((v : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  have := hE (ys.getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
  omega

/-! ### Index tables -/

theorem ofFn_add {m : ℕ} (s : ℕ) (f : Fin m → ℕ) (hf : ∀ d : Fin m, f d = s + (d : ℕ)) :
    List.ofFn f = List.range' s m :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [hf]

theorem map_val_finRange : type_of% @_root_.LinearQuerySynthesis.Refined.SelC.finRange_map_val :=
  @_root_.LinearQuerySynthesis.Refined.SelC.finRange_map_val

theorem flatMap_range'_rows (s w : ℕ) : ∀ n : ℕ,
    (List.range n).flatMap (fun i => List.range' (s + w * i) w) = List.range' s (n * w)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range'_rows s w n, List.flatMap_singleton,
      show s + w * n = s + 1 * (n * w) by ring, List.range'_append, Nat.succ_mul]

theorem rows_eq {n w : ℕ} (s : ℕ) (f : Fin n → Fin w → ℕ)
    (hf : ∀ i j, f i j = s + (w * (i : ℕ) + (j : ℕ))) :
    (List.finRange n).flatMap (fun i => (List.finRange w).map (f i)) = List.range' s (n * w) := by
  have h1 : ∀ i : Fin n, (List.finRange w).map (f i) = List.range' (s + w * (i : ℕ)) w := fun i =>
    List.ext_getElem (by simp) fun t h1 h2 => by simp [hf]; ring
  calc (List.finRange n).flatMap (fun i => (List.finRange w).map (f i))
      = ((List.finRange n).map Fin.val).flatMap (fun i => List.range' (s + w * i) w) := by
        rw [List.flatMap_map]; congr 1; funext i; exact h1 i
    _ = List.range' s (n * w) := by rw [map_val_finRange, flatMap_range'_rows]

/-! ### Enumeration indices of the local wires -/

/-- **The enumeration index** of a local wire. -/
def lix (Wd K n G : ℕ) (w : LocW Wd K n G) : ℕ :=
  ((Enum.equiv w : Fin (Enum.card (LocW Wd K n G))) : ℕ)


/-- The index as an embedding. -/
def lemb (Wd K n G : ℕ) : LocW Wd K n G ↪ ℕ :=
  ⟨lix Wd K n G, fun _ _ h => Enum.equiv.injective (Fin.ext h)⟩


theorem lix_pad (Wd K n G : ℕ) (i : Fin n) (j : Fin (Wd - K)) :
    lix Wd K n G (.inr (.inr (.inl (i, j)))) = n * K + (n * K + ((j : ℕ) + (Wd - K) * i)) := rfl

theorem lix_work (Wd K n G : ℕ) (g : Fin G) :
    lix Wd K n G (.inr (.inr (.inr g))) = n * K + (n * K + (n * (Wd - K) + g)) := rfl

theorem labels_getD {α : Type} [Enum α] (ν : α → ℕ) (a : α) :
    ((Enum.labels α).map ν).getD ((Enum.equiv a : Fin (Enum.card α)) : ℕ) 0 = ν a := by
  have hl : ((Enum.equiv a : Fin (Enum.card α)) : ℕ) < ((Enum.labels α).map ν).length := by
    simp [Enum.labels]
  rw [List.getD_eq_getElem _ _ hl]
  simp [Enum.labels]

theorem length_labels_map {α : Type} [Enum α] (ν : α → ℕ) :
    ((Enum.labels α).map ν).length = Enum.card α := by simp [Enum.labels]

theorem ecirc_map_map {α β γ : Type*} (f : β → γ) (g : α → β) (c : ECirc α) :
    ECirc.map f (ECirc.map g c) = ECirc.map (f ∘ g) c := by
  simp only [ECirc.map, List.map_map]
  congr 1
  funext e
  cases e <;> rfl

/-- **A circuit numbered by `ν`** is its index image relabelled through the table `labels.map ν`. -/
theorem map_labels {α : Type} [Enum α] (ν : α → ℕ) (c : ECirc α) :
    ECirc.map ν c = ECirc.map (fun w => ((Enum.labels α).map ν).getD w 0)
      (ECirc.map (fun a => ((Enum.equiv a : Fin (Enum.card α)) : ℕ)) c) := by
  rw [ecirc_map_map]
  congr 1
  funext a
  exact (labels_getD ν a).symm

theorem egOK_index {α : Type} [Enum α] (ν : α → ℕ) (c : ECirc α) :
    ∀ g ∈ ECirc.map (fun a => ((Enum.equiv a : Fin (Enum.card α)) : ℕ)) c,
      egOK ((Enum.labels α).map ν).length g := by
  intro g hg
  simp only [ECirc.map, List.mem_map] at hg
  obtain ⟨g0, -, rfl⟩ := hg
  rw [length_labels_map]
  exact egOK_map _ (fun a => (Enum.equiv a).2) g0

/-! ### The canonical circuit on wire numbers -/

variable (Wd K n G : ℕ)

/-- The data wires, numbered. -/
def inE : Fin (n * K) ↪ ℕ :=
  (⟨Sum.inl, Sum.inl_injective⟩ : Fin (n * K) ↪ LocW Wd K n G).trans (lemb Wd K n G)

/-- The copy wires, numbered. -/
def outE : Fin (n * K) ↪ ℕ :=
  (⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩ :
    Fin (n * K) ↪ LocW Wd K n G).trans (lemb Wd K n G)

/-- The padding and work wires, numbered. -/
def padE (p : Fin n × Fin (Wd - K)) : ℕ := lix Wd K n G (.inr (.inr (.inl p)))

def workE (g : Fin G) : ℕ := lix Wd K n G (.inr (.inr (.inr g)))

/-- The wire maps of the two programs. -/
def fFE : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ :=
  Sum.elim (inE Wd K n G) (Sum.elim (padE Wd K n G) (workE Wd K n G))

def fIE : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ :=
  Sum.elim (outE Wd K n G) (Sum.elim (padE Wd K n G) (workE Wd K n G))

/-- **The canonical permutation circuit on wire numbers.** -/
def permE (dflt : LocW Wd K n G) (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ) : RCirc ℕ :=
  permRC (inE Wd K n G) (outE Wd K n G) (lwordPos Wd K (fFE Wd K n G) (lix Wd K n G dflt)) (n * Wd)
    (lwcirc Wd n (lletsProg n xsF)) (lprogOut Wd n xsF oF)
    (lwordPos Wd K (fIE Wd K n G) (lix Wd K n G dflt)) (n * Wd)
    (lwcirc Wd n (lletsProg n xsI)) (lprogOut Wd n xsI oI)

/-- The index image of the canonical permutation circuit is `permE`. -/
theorem lpermCan_index (dflt : LocW Wd K n G) (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ) :
    ECirc.map (fun a => ((Enum.equiv a : Fin (Enum.card (LocW Wd K n G))) : ℕ))
        (lpermCan Wd K n G dflt xsF xsI oF oI) =
      RCirc.lower (permE Wd K n G dflt xsF xsI oF oI) :=
  GenA2.NatW.lowerPerm_map (lemb Wd K n G) Wd K _ _ _ _ dflt xsF xsI oF oI

/-- **The canonical permutation circuit, numbered**, is the table relabelling of `permE`. -/
theorem lpermCan_map (dflt : LocW Wd K n G) (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ)
    (ν : LocW Wd K n G → ℕ) :
    ECirc.map ν (lpermCan Wd K n G dflt xsF xsI oF oI) =
      ECirc.map (fun w => ((Enum.labels (LocW Wd K n G)).map ν).getD w 0)
        (RCirc.lower (permE Wd K n G dflt xsF xsI oF oI)) := by
  rw [map_labels ν (lpermCan Wd K n G dflt xsF xsI oF oI), lpermCan_index]

theorem egOK_permE (dflt : LocW Wd K n G) (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ)
    (ν : LocW Wd K n G → ℕ) :
    ∀ g ∈ RCirc.lower (permE Wd K n G dflt xsF xsI oF oI),
      egOK ((Enum.labels (LocW Wd K n G)).map ν).length g := by
  rw [← lpermCan_index]
  exact egOK_index ν _

/-! ### The index tables as ranges -/

theorem tab_inE : encL (List.ofFn fun j => inE Wd K n G j) = encL (List.range' 0 (n * K)) := by
  congr 1
  exact ofFn_add 0 _ fun d => by rw [Nat.zero_add]; rfl

theorem tab_outE :
    encL (List.ofFn fun j => outE Wd K n G j) = encL (List.range' (n * K) (n * K)) := by
  congr 1
  exact ofFn_add (n * K) _ fun d => rfl

theorem tab_fF_data :
    encL (List.ofFn fun d : Fin (n * K) => fFE Wd K n G (.inl d)) = encL (List.range' 0 (n * K)) := by
  congr 1
  exact ofFn_add 0 _ fun d => by rw [Nat.zero_add]; rfl

theorem tab_fI_data :
    encL (List.ofFn fun d : Fin (n * K) => fIE Wd K n G (.inl d)) =
      encL (List.range' (n * K) (n * K)) := by
  congr 1
  exact ofFn_add (n * K) _ fun d => rfl

theorem tab_pad (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ)
    (hf : ∀ p, f (.inr (.inl p)) = padE Wd K n G p) :
    encL ((List.finRange n).flatMap fun i =>
        (List.finRange (Wd - K)).map fun j => f (.inr (.inl (i, j)))) =
      encL (List.range' (n * K + n * K) (n * (Wd - K))) := by
  congr 1
  refine rows_eq (n * K + n * K) _ fun i j => ?_
  rw [hf, padE, lix_pad]; ring

theorem tab_work (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ)
    (hf : ∀ g, f (.inr (.inr g)) = workE Wd K n G g) :
    encL (List.ofFn fun g : Fin G => f (.inr (.inr g))) =
      encL (List.range' (n * K + n * K + n * (Wd - K)) G) := by
  congr 1
  refine ofFn_add _ _ fun g => ?_
  rw [hf, workE, lix_work]; ring

theorem lprogOut_tab (Wd n : ℕ) (xs : List LE) {m : ℕ} (o : Fin m → ℕ × ℕ) :
    encL ((List.ofFn o).map (lpo Wd n xs)) = encL (List.ofFn (lprogOut Wd n xs o)) := by
  rw [List.map_ofFn]; rfl

end TW4

end TwinLX

end LinearQuerySynthesis
