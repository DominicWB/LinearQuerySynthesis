import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
* `HeapAt` survives heap growth (`heapAt_mono`, `heapAt_run`); a list appended to the heap sits at the
  old heap length (`heapAt_self`).
* `IsTwin.exists` (a twin for every value of a parameter of the precondition is a twin for the
  existential) and `IsTwin.guard` (a twin under a hypothesis is a twin with the hypothesis in the
  precondition).
* `twin_vals`: a twin whose precondition fixes its parameters writes at most its work bound, and every
  number it writes is below `2^Z` at every admissible width `Z`; `npi_lt` specialises this to a twin
  over `[n, p, i]` writing one number.
* **Slots**: `SlotsOK S ys m` says the environment `ys` matches the slot list `S` (a free value, a
  known value, a known heap address holding a list, or some heap address holding a list, plus an offset); slots grow
  with a binding (`slotsOK_snoc`) or a copy to the heap (`slotsOK_mat`) and survive heap growth.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW14

open Exec Gen

/-! ### Heap facts -/

theorem heapAt_mono {m m' : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l)
    (hm : ∃ t, m'.heap = m.heap ++ t) : HeapAt m' a l := by
  obtain ⟨t, ht⟩ := hm
  refine ⟨?_, fun j hj => ?_⟩
  · rw [ht, List.length_append]; have := h.1; omega
  · rw [ht, List.getD_append _ _ _ _ (by have := h.1; omega)]
    exact h.2 j hj

theorem heapAt_run {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (P : LProg) (env : List ℤ) :
    HeapAt (P.run env m) a l :=
  heapAt_mono h (run_hprefix P env m)

theorem heapAt_self (b H v : List ℤ) : HeapAt ⟨b, H ++ v⟩ H.length v := by
  refine ⟨by simp, fun j hj => ?_⟩
  show (H ++ v).getD (H.length + j) 0 = v.getD j 0
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem heapAt_get {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length) :
    m.heap.getD (a + j) 0 = l.getD j 0 := h.2 j hj

theorem heapAt_lt {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length) :
    a + j < m.heap.length := by have := h.1; omega

/-! ### Twins under quantifiers -/

variable {T : LProg} {k : ℕ} {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ}

/-- **A twin for every value of a parameter of the precondition** is a twin for the existential. -/
theorem IsTwin.exists {α : Type} [Nonempty α] {P : α → List ℤ → Mem → Prop}
    (h : ∀ x, IsTwin T k (P x) out W B) : IsTwin T k (fun xs m => ∃ x, P x xs m) out W B where
  ws := (h (Classical.arbitrary α)).ws
  run xs m hl hp := by obtain ⟨x, hx⟩ := hp; exact (h x).run xs m hl hx
  work xs m hl hp := by obtain ⟨x, hx⟩ := hp; exact (h x).work xs m hl hx
  fits Z xs m hl hp := by obtain ⟨x, hx⟩ := hp; exact (h x).fits Z xs m hl hx

/-- **A twin under a hypothesis** is a twin with the hypothesis in the precondition. -/
theorem IsTwin.guard {Q : Prop} {pre : List ℤ → Mem → Prop} (hws : T.WS k)
    (h : Q → IsTwin T k pre out W B) : IsTwin T k (fun xs m => Q ∧ pre xs m) out W B where
  ws := hws
  run xs m hl hp := (h hp.1).run xs m hl hp.2
  work xs m hl hp := (h hp.1).work xs m hl hp.2
  fits Z xs m hl hp := (h hp.1).fits Z xs m hl hp.2

/-- **Weaker bounds and a stronger precondition**, the bounds compared under the precondition. -/
theorem IsTwin.monoP {pre pre' : List ℤ → Mem → Prop} {out' : List ℤ → Mem → List ℤ} {W' B' : List ℤ → ℕ}
    (h : IsTwin T k pre out W B) (hpre : ∀ xs m, xs.length = k → pre' xs m → pre xs m)
    (hout : ∀ xs m, xs.length = k → pre' xs m → out xs m = out' xs m)
    (hW : ∀ xs m, xs.length = k → pre' xs m → W xs ≤ W' xs)
    (hB : ∀ xs m, xs.length = k → pre' xs m → B xs ≤ B' xs) : IsTwin T k pre' out' W' B' where
  ws := h.ws
  run xs m hl hp := by rw [h.run xs m hl (hpre xs m hl hp), hout xs m hl hp]
  work xs m hl hp := (h.work xs m hl (hpre xs m hl hp)).trans (hW xs m hl hp)
  fits Z xs m hl hp hB' hE hM h1 h2 := by
    have := hW xs m hl hp
    exact h.fits Z xs m hl (hpre xs m hl hp) ((hB xs m hl hp).trans hB') hE hM (by omega) (by omega)

/-- Small literals fit at every width from `5` on. -/
theorem lits_of {Z : ℕ} {args : List Atom} (h : ∀ a ∈ args, a.lmax ≤ 18) (hZ : 5 ≤ Z) :
    ∀ a ∈ args, a.Lit Z := fun a ha =>
  atom_lit_of a (lt_of_le_of_lt (h a ha)
    (lt_of_lt_of_le (by norm_num : 18 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hZ)))

theorem add_lt_two_pow {x y A B : ℕ} (hx : x < 2 ^ A) (hy : y < 2 ^ B) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    x + y < 2 ^ (A + B) := by
  have a2 : 2 ≤ 2 ^ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA
  have b2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  rw [pow_add]
  nlinarith

/-! ### What a twin with fixed parameters writes -/

theorem memB_nil (Z : ℕ) : MemB Z ⟨[], []⟩ :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- **A twin with fixed parameters** writes at most its work bound, every number below `2^Z` at every
admissible width. -/
theorem twin_vals {ys0 v : List ℤ} (h : IsTwin T k (fun xs _ => xs = ys0) (fun _ _ => v) W B)
    (hl : ys0.length = k) :
    v.length ≤ W ys0 ∧
      ∀ Z, B ys0 ≤ Z → EnvB Z ys0 → W ys0 < 2 ^ Z → ∀ x ∈ v, x.natAbs < 2 ^ Z := by
  have hr := h.run ys0 ⟨[], []⟩ hl rfl
  simp only [List.nil_append] at hr
  refine ⟨?_, fun Z hB hE hW x hx => ?_⟩
  · have := run_len_work T ys0 ⟨[], []⟩
    have := h.work ys0 ⟨[], []⟩ hl rfl
    rw [hr] at *
    simp only [List.length_nil, Nat.zero_add] at *
    omega
  · obtain ⟨-, hM⟩ := h.fits Z ys0 ⟨[], []⟩ hl rfl hB hE (memB_nil Z) (by simpa using hW)
      (by simpa using hW)
    exact hM.1 x (by rw [hr]; exact hx)

theorem mul_pow_lt (C j N : ℕ) : C * N ^ j < 2 ^ (C + N * j) := by
  calc C * N ^ j ≤ C * 2 ^ (N * j) := by
        rw [pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ < 2 ^ C * 2 ^ (N * j) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 2 ^ (C + N * j) := (pow_add _ _ _).symm

/-- **The number written by a twin over `[n, p, i]`** is below `2^((C + j + 181)(n + p + 1))`. -/
theorem npi_lt {C j n p i x : ℕ}
    (h : IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)]) (fun _ _ => [(x : ℤ)])
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)))
    (hi : i ≤ 180 * (n + p + 1)) : x < 2 ^ ((C + j + 181) * (n + p + 1)) := by
  set Z := (C + j + 181) * (n + p + 1)
  have hZ1 : C * (n + p + 1) ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have hZ2 : 180 * (n + p + 1) ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have hZ3 : C + (n + p + 1) * j ≤ Z := by
    have : C ≤ C * (n + p + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have : (n + p + 1) * j ≤ j * (n + p + 1) := by rw [Nat.mul_comm]
    have : C * (n + p + 1) + j * (n + p + 1) ≤ Z := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hlt : ∀ y, y ≤ Z → y < 2 ^ Z := fun y hy => lt_of_le_of_lt hy Nat.lt_two_pow_self
  have hE : EnvB Z [(n : ℤ), (p : ℤ), (i : ℤ)] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp only [Int.natAbs_natCast] <;> apply hlt <;> omega
  have hW : C * (n + p + 1) ^ j < 2 ^ Z :=
    lt_of_lt_of_le (mul_pow_lt C j _) (Nat.pow_le_pow_right (by norm_num) hZ3)
  have := (twin_vals h rfl).2 Z hZ1 hE hW (x : ℤ) (by simp)
  simpa using this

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

theorem slotsOK_run {S : List Slot} {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) (P : LProg)
    (env : List ℤ) : SlotsOK S ys (P.run env m) :=
  slotsOK_mono h (run_hprefix P env m)

theorem slotsOK_length : ∀ {S : List Slot} {ys : List ℤ} {m : Mem}, SlotsOK S ys m →
    ys.length = S.length
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, h => by simp [slotsOK_length h.2]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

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

/-- **A heap read through a table slot.** -/
theorem hget_tab {S : List Slot} {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) {j c : ℕ} {t : List ℤ}
    (hs : S.getD j .any = .tab t c) (hc : c < t.length) :
    m.heap.getD (ys.getD j 0).toNat 0 = t.getD c 0 ∧ (ys.getD j 0).toNat < m.heap.length := by
  obtain ⟨a, e, hA⟩ := slot_tab h hs
  rw [e, Int.toNat_natCast]
  exact ⟨heapAt_get hA hc, heapAt_lt hA hc⟩

/-- **An offset into a table** (`bind add (var j) (lit c)`). -/
theorem bind_tab {S : List Slot} {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) {j : ℕ} {t : List ℤ}
    (hs : S.getD j .any = .tab t 0) (c : ℕ) :
    (Slot.tab t c).ok (ys.getD j 0 + c) m ∧ (c < t.length → (ys.getD j 0 + c).natAbs < m.heap.length) := by
  obtain ⟨a, e, hA⟩ := slot_tab h hs
  rw [e]
  refine ⟨⟨a, by push_cast; ring, hA⟩, fun hc => ?_⟩
  have := heapAt_lt hA hc
  rw [show ((a + 0 : ℕ) : ℤ) + (c : ℤ) = ((a + c : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
  exact this

/-- **A copy to the heap** (`matP`): two free values and the address of the copy. -/
theorem slotsOK_mat {S : List Slot} {ys : List ℤ} {m : Mem} (h : SlotsOK S ys m) (P : LProg)
    (v : List ℤ) :
    SlotsOK (S ++ [.any, .any, .tab v 0]) (ys ++ matEnv (P.run ys m) v) (matMem m (P.run ys m) v) := by
  have hm : ∃ t, (matMem m (P.run ys m) v).heap = m.heap ++ t := by
    obtain ⟨t, ht⟩ := run_hprefix P ys m
    exact ⟨t ++ v, by simp [matMem, ht]⟩
  have h0 := slotsOK_mono h hm
  have h1 := slotsOK_snoc (s := .any) (x := (v.length : ℤ)) h0 trivial
  have h2 := slotsOK_snoc (s := .any) (x := (((P.run ys m).heap.length + v.length : ℕ) : ℤ)) h1 trivial
  have h3 := slotsOK_snoc (s := .tab v 0) (x := ((P.run ys m).heap.length : ℤ)) h2
    ⟨_, rfl, heapAt_self _ _ _⟩
  simpa [matEnv] using h3

/-! ### Twins over slotted environments -/

section SlotTwins

variable {Q : Prop} {S : List Slot} {out : List ℤ → Mem → List ℤ} {W Bc : ℕ}

/-- **A binding** `bind o a b body` whose value fills the slot `s`. -/
theorem twin_bind_slot {body : LProg} {s : Slot} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k)
    (h : IsTwin body (k + 1) (fun ys m => Q ∧ SlotsOK (S ++ [s]) ys m) out (fun _ => W) (fun _ => Bc))
    (hok : ∀ ys m, ys.length = k → Q → SlotsOK S ys m → s.ok (o.app (a.ev ys) (b.ev ys)) m)
    (hfit : ∀ Z ys m, ys.length = k → Q → SlotsOK S ys m → Bc ≤ Z → MemB Z m →
      (o.app (a.ev ys) (b.ev ys)).natAbs < 2 ^ Z) :
    IsTwin (.bind o a b body) k (fun ys m => Q ∧ SlotsOK S ys m)
      (fun ys m => out (ys ++ [o.app (a.ev ys) (b.ev ys)]) m) (fun _ => 1 + W) (fun _ => Bc) :=
  h.bind o ha hb (fun ys m hl hp => ⟨hp.1, slotsOK_snoc hp.2 (hok ys m hl hp.1 hp.2)⟩) _ _
    (fun _ _ _ _ => le_rfl) (fun Z ys m hl hp hZ _ hM _ _ => ⟨hfit Z ys m hl hp.1 hp.2 hZ hM, hZ⟩)

/-- **A heap read** `hget a body` whose value fills the slot `s`. -/
theorem twin_hget_slot {body : LProg} {s : Slot} {a : Atom} (ha : a.WS k)
    (h : IsTwin body (k + 1) (fun ys m => Q ∧ SlotsOK (S ++ [s]) ys m) out (fun _ => W) (fun _ => Bc))
    (hok : ∀ ys m, ys.length = k → Q → SlotsOK S ys m →
      s.ok (m.heap.getD (a.ev ys).toNat 0) m ∧ (a.ev ys).toNat < m.heap.length) :
    IsTwin (.hget a body) k (fun ys m => Q ∧ SlotsOK S ys m)
      (fun ys m => out (ys ++ [m.heap.getD (a.ev ys).toNat 0]) m) (fun _ => 2 + W) (fun _ => Bc) :=
  h.hget ha (fun ys m hl hp => ⟨hp.1, slotsOK_snoc hp.2 (hok ys m hl hp.1 hp.2).1⟩) _ _
    (fun _ _ _ _ => le_rfl) (fun _ ys m hl hp hZ _ _ _ _ => ⟨(hok ys m hl hp.1 hp.2).2, hZ⟩)

/-- **A copy to the heap** of what `T` writes; the copy fills a table slot. -/
theorem twin_mat_slot {T' body : LProg} {v : List ℤ} {WT : ℕ}
    (hT : IsTwin T' k (fun ys m => Q ∧ SlotsOK S ys m) (fun _ _ => v) (fun _ => WT) (fun _ => Bc))
    (hb : IsTwin body (k + 3) (fun ys m => Q ∧ SlotsOK (S ++ [.any, .any, .tab v 0]) ys m) out
      (fun _ => W) (fun _ => Bc)) :
    IsTwin (matP k (shiftP T' k 1) body) k (fun ys m => Q ∧ SlotsOK S ys m)
      (fun ys m => out (ys ++ matEnv (T'.run ys m) v) (matMem m (T'.run ys m) v))
      (fun _ => WT + 7 * v.length + W + 10) (fun _ => Bc) :=
  IsTwin.mat hT hb (fun _ _ _ hp => ⟨hp.1, slotsOK_mat hp.2 T' v⟩) _ _ (fun _ _ _ _ => le_rfl)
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

end TW14

end LP

end IBC

end LinearQuerySynthesis
