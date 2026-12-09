import LinearQuerySynthesis.RandomSubcubic.QuantumAssembly

/-! Decode the loaded basis word one fixed-width field at a time. The program
scans the public local alphabet, not the exponentially many words.
The counted gates in this file are controlled single-symbol matrix gates;
no elementary decomposition of an equality test or of the symbol itself is assumed. -/
namespace LinearQuerySynthesis.RandomSubcubic.SlotInterpreter
open Matrix LookupUndo UndoBasis
open scoped Matrix
set_option synthInstance.maxSize 2048

variable {A B H T α : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype H] [DecidableEq H] [DecidableEq α] {k : ℕ}

abbrev S (H A B : Type) (k : ℕ) := Reg H (A ⊕ B) k

/-- The i-th field occupies precisely the digits ib,...,(i+1)b-1. -/
def field {g b : ℕ} (i : Fin g) (w : Bits (g*b)) : Bits b := fun j =>
  w ⟨i.val*b+j.val, calc
    i.val*b+j.val < i.val*b+b := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*b := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ g*b := Nat.mul_le_mul_right _ i.isLt⟩

def fields (g b : ℕ) (decodeLetter : Bits b → α) : List (Bits (g*b) → α) :=
  List.ofFn fun i : Fin g => fun w => decodeLetter (field i w)

omit [DecidableEq α] in
@[simp] theorem length_fields (g b : ℕ) (decodeLetter : Bits b → α) :
    (fields g b decodeLetter).length = g := by simp [fields]

/-- One target-independent predicate on a single slot; the complement sector is
always left fixed. -/
def test (gate : α → Matrix A A ℂ) (get : Bits k → α) (a : α) :
    WCirc T k (S H A B k) :=
  .gate (interpreter fun w => if get w = a then active (B := B) (gate a) else 1)

def scan (gate : α → Matrix A A ℂ) (get : Bits k → α) :
    List α → WCirc T k (S H A B k)
  | [] => .gate 1
  | a :: tail => .seq (test gate get a) (scan gate get tail)

omit [Fintype A] [Fintype B] in
/-- The scalar-free identity `active 1 = 1` is needed for the empty word. -/
theorem active_one : active (B := B) (1 : Matrix A A ℂ) = 1 := by
  simp [active, fromBlocks_one]

omit [DecidableEq A] in
theorem active_mul (M N : Matrix A A ℂ) :
    active (B := B) M * active (B := B) N = active (B := B) (M*N) := by
  simp [active, fromBlocks_multiply]

theorem scan_eval (G : T → S H A B k → Bits k) (gate : α → Matrix A A ℂ)
    (get : Bits k → α) (as : List α) (ha : as.Nodup) :
    (scan gate get as).evalW G = interpreter
      (fun w => if get w ∈ as then active (B := B) (gate (get w)) else 1) := by
  induction as with
  | nil =>
    simp only [scan, WCirc.evalW, List.not_mem_nil, ↓reduceIte]
    exact ctrl_one.symm
  | cons a l ih =>
    rcases List.nodup_cons.mp ha with ⟨hn,hl⟩
    simp only [scan, WCirc.evalW, test, ih hl, interpreter, ctrl_mul_ctrl]
    apply congrArg ctrl
    funext hw
    by_cases he : get hw.2 = a
    · simp [he, hn]
    · simp [he]

/-- Scan all letters at every slot. Input slots are in chronological order. -/
def steps (gate : α → Matrix A A ℂ) (as : List α) :
    List (Bits k → α) → WCirc T k (S H A B k)
  | [] => .gate 1
  | get :: tail => .seq (scan gate get as) (steps gate as tail)

theorem steps_eval (G : T → S H A B k → Bits k) (gate : α → Matrix A A ℂ)
    (as : List α) (ha : as.Nodup) (hall : ∀ a, a ∈ as) (fs : List (Bits k → α)) :
    (steps gate as fs).evalW G = interpreter (fun w => active (B := B)
      (UndoBasis.eval gate (fs.map (fun get => get w)))) := by
  induction fs with
  | nil =>
    simp only [steps, WCirc.evalW, List.map_nil, UndoBasis.eval, active_one, interpreter, ctrl_one]
  | cons get tail ih =>
    simp only [steps, WCirc.evalW, ih, scan_eval G gate get as ha, hall, ↓reduceIte,
      interpreter, ctrl_mul_ctrl, List.map_cons, UndoBasis.eval, active_mul]

/-- Forward mixed basis including the fixed row permutation (applied last).
The inverse interpreter below reverses this entire circuit, so a phase on
the active subspace is not thrown away. -/
def forward (P : Matrix (A ⊕ B) (A ⊕ B) ℂ) (gate : α → Matrix A A ℂ)
    (as : List α) (fs : List (Bits k → α)) : WCirc T k (S H A B k) :=
  .seq (steps gate as fs) (.gate (interpreter (fun _ => P)))

theorem forward_eval (G : T → S H A B k → Bits k) (P : Matrix (A ⊕ B) (A ⊕ B) ℂ)
    (gate : α → Matrix A A ℂ) (as : List α) (ha : as.Nodup)
    (hall : ∀ a, a ∈ as) (fs : List (Bits k → α)) :
    (forward P gate as fs).evalW G = interpreter (fun w =>
      mixer P gate (fs.map (fun get => get w))) := by
  simp only [forward, WCirc.evalW, steps_eval G gate as ha hall, interpreter, ctrl_mul_ctrl, mixer]

def recovery (t : T) (P : Matrix (A ⊕ B) (A ⊕ B) ℂ) (gate : α → Matrix A A ℂ)
    (as : List α) (fs : List (Bits k → α)) : WCirc T k (S H A B k) :=
  .seq (.look t lens) (.seq (forward P gate as fs).adj (.look t lens))

theorem recovery_eval (G : T → S H A B k → Bits k) (t : T)
    (P : Matrix (A ⊕ B) (A ⊕ B) ℂ) (gate : α → Matrix A A ℂ)
    (as : List α) (ha : as.Nodup) (hall : ∀ a, a ∈ as) (fs : List (Bits k → α)) :
    (recovery t P gate as fs).evalW G =
      (QuantumAssembly.recover t (fun w => undo P gate (fs.map (fun get => get w)))).evalW G := by
  simp only [recovery, QuantumAssembly.recover, WCirc.evalW, WCirc.evalW_adj,
    forward_eval G P gate as ha hall, interpreter, ctrl_conjTranspose, undo_eq_adjoint]


/-- All gates of the scanned circuit, including its behaviour at malformed
payloads, are unitary when the local instruction matrices are unitary. -/
theorem recovery_unitary (t : T) {P : Matrix (A ⊕ B) (A ⊕ B) ℂ}
    (hP : P ∈ unitaryGroup _ ℂ) {gate : α → Matrix A A ℂ}
    (hg : ∀ a, gate a ∈ unitaryGroup A ℂ) (as : List α) (fs : List (Bits k → α)) :
    (recovery (H := H) t P gate as fs).IsUnitary := by
  have hs (get : Bits k → α) (xs : List α) :
      (scan (H := H) (T := T) (B := B) gate get xs).IsUnitary := by
    induction xs with
    | nil => exact (unitaryGroup _ ℂ).one_mem
    | cons a tl ih =>
      refine ⟨ctrl_mem_unitaryGroup (fun hw => ?_), ih⟩
      dsimp only
      split
      · exact active_unitary (hg a)
      · exact (unitaryGroup _ ℂ).one_mem
  have ht : (steps (H := H) (T := T) (B := B) gate as fs).IsUnitary := by
    induction fs with
    | nil => exact (unitaryGroup _ ℂ).one_mem
    | cons get tl ih => exact ⟨hs get as, ih⟩
  have hf : (forward (T := T) (H := H) P gate as fs).IsUnitary :=
    ⟨ht, ctrl_mem_unitaryGroup (fun _ => hP)⟩
  exact ⟨trivial, WCirc.isUnitary_adj hf, trivial⟩

/-- Count fixed matrix gates. Scanning one symbol counts as one controlled
single-symbol operation and may still need several elementary gates. -/
def fixed {Y : Type} : WCirc T k Y → ℕ
  | .gate _ => 1
  | .look _ _ => 0
  | .seq a b => fixed a + fixed b

private theorem fixed_adj {Y : Type} (c : WCirc T k Y) : fixed c.adj = fixed c := by
  induction c with
  | gate _ => rfl
  | look _ _ => rfl
  | seq _ _ ha hb => simp [WCirc.adj, fixed, ha, hb, Nat.add_comm]

omit [Fintype A] [Fintype B] [Fintype H] in
private theorem scan_counts (gate : α → Matrix A A ℂ) (get : Bits k → α) (as : List α) :
    (scan (T := T) (H := H) (B := B) gate get as).queries = 0 ∧
    fixed (scan (T := T) (H := H) (B := B) gate get as) = as.length+1 := by
  induction as with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih => simp [scan, test, fixed, ih.1, ih.2, Nat.add_comm]

omit [Fintype A] [Fintype B] [Fintype H] in
private theorem steps_counts (gate : α → Matrix A A ℂ) (as : List α) (fs : List (Bits k → α)) :
    (steps (T := T) (H := H) (B := B) gate as fs).queries = 0 ∧
    fixed (steps (T := T) (H := H) (B := B) gate as fs) = fs.length * (as.length+1) + 1 := by
  induction fs with
  | nil => simp [steps, fixed]
  | cons get tail ih =>
    obtain ⟨hq,hc⟩ := scan_counts (T := T) (H := H) (B := B) gate get as
    simp only [steps, WCirc.queries_seq, hq, ih.1, Nat.zero_add, fixed, hc, ih.2,
      List.length_cons, Nat.add_mul, Nat.one_mul, true_and]
    omega

theorem recovery_counts (t : T) (P : Matrix (A ⊕ B) (A ⊕ B) ℂ)
    (gate : α → Matrix A A ℂ) (as : List α) (fs : List (Bits k → α)) :
    (recovery (H := H) t P gate as fs).queries = 2 ∧
    fixed (recovery (H := H) t P gate as fs) = fs.length * (as.length+1) + 2 := by
  obtain ⟨hq,hc⟩ := steps_counts (T := T) (H := H) (B := B) gate as fs
  simp [recovery, forward, fixed, fixed_adj, hq, hc, Nat.add_assoc]

end LinearQuerySynthesis.RandomSubcubic.SlotInterpreter
