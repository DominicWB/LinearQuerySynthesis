import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Util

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

namespace TW4L

open Exec Gen







/-! ### Twins under quantifiers -/

variable {T : LProg} {k : ℕ} {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ}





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







theorem slotsOK_length : ∀ {S : List Slot} {ys : List ℤ} {m : Mem}, SlotsOK S ys m →
    ys.length = S.length
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, h => by simp [slotsOK_length h.2]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim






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


end SlotTwins

end TW4L

end LP

end IBC

end LinearQuerySynthesis
