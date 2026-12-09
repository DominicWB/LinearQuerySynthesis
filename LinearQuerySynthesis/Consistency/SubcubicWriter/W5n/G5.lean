import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Fin

set_option autoImplicit false

/-! Supporting definitions and lemmas (`args`, `heap_facts`, `codesP2_twin`, `codes_twin`, `tapeR`, `codesC`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5

/-- The parameters of the decoder: levels, code width, seed bits, seeds per depth, tape length,
heap addresses of the tape and of the table. -/
def args (J K sb R t aT aW : ℕ) : List ℤ :=
  [(J : ℤ), (K : ℤ), (sb : ℤ), (R : ℤ), (t : ℤ), (aT : ℤ), (aW : ℤ)]

/-- The facts the decoder reads, from the two heap blocks. -/
theorem heap_facts (J R : ℕ) (ms gs : ℕ → ℕ) (tape : Pipeline.SeedPrefix) (aT aW : ℕ) (m : Mem)
    (hR : ∀ w ∈ tape, w.length = R) (hT : HeapAt m aT (encL tape.flatten)) (hW : HeapAt m aW (tbl J ms gs)) :
    (∀ i < J, m.heap.getD (aW + 2 * i) 0 = ((ms i : ℕ) : ℤ) ∧ m.heap.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) ∧
      aW + 2 * i + 1 < m.heap.length) ∧
    (∀ i < J, J - i - 1 < tape.length → ∀ c < R,
      aT + (tape.length - 1 - (J - i - 1)) * R + c < m.heap.length ∧
      m.heap.getD (aT + (tape.length - 1 - (J - i - 1)) * R + c) 0 =
        (((tape.flatten.getD ((tape.length - 1 - (J - i - 1)) * R + c) 0 : ℕ)) : ℤ)) ∧
    (∀ i < J, J - i - 1 < tape.length → aT + (tape.length - 1 - (J - i - 1)) * R ≤ m.heap.length) := by
  have hW' : HeapAt m aW (encL (tblL J ms gs)) := hW
  have hfl := flatten_length R tape hR
  have hTl := hT.1
  simp only [encL, List.length_map] at hTl
  refine ⟨fun i hi => ?_, fun i hi hj c hc => ?_, fun i hi hj => ?_⟩
  · have hl := tblL_length J ms gs
    obtain ⟨a, b⟩ := tblL_getD J ms gs i hi
    refine ⟨?_, ?_, by have := heapAt_encL_lt hW' (j := 2 * i + 1) (by omega); omega⟩
    · rw [heapAt_encL hW' (by omega), a]
    · rw [show aW + 2 * i + 1 = aW + (2 * i + 1) by omega, heapAt_encL hW' (by omega), b]
  · have hq : (tape.length - 1 - (J - i - 1)) * R + c < tape.flatten.length := by
      rw [hfl]
      have : (tape.length - 1 - (J - i - 1)) * R + R ≤ tape.length * R := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨?_, ?_⟩
    · rw [Nat.add_assoc]; exact heapAt_encL_lt hT hq
    · rw [Nat.add_assoc, heapAt_encL hT hq]
  · have : (tape.length - 1 - (J - i - 1)) * R ≤ tape.length * R := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **G5, explicit program.** -/
theorem codesP2_twin (J K sb R : ℕ) (ms gs : ℕ → ℕ) (tape : Pipeline.SeedPrefix) (aT aW : ℕ)
    (hR : ∀ w ∈ tape, w.length = R) :
    IsTwin codesP2 7 (fun xs m => xs = args J K sb R tape.length aT aW ∧ HeapAt m aT (encL tape.flatten) ∧
        HeapAt m aW (tbl J ms gs))
      (fun _ _ => encCodes (sampled J K sb ms gs tape)) (fun _ => codesW J K sb R gs)
      (fun _ => codesB J sb ms gs) where
  ws := codesP2_ws
  run xs m _ hp := by
    obtain ⟨rfl, hT, hW⟩ := hp
    obtain ⟨h1, h2, -⟩ := heap_facts J R ms gs tape aT aW m hR hT hW
    rcases m with ⟨b, Hh⟩
    rw [encCodes_sampled J K sb R ms gs tape hR]
    exact codesP2_run J K sb R tape.length aT aW ms gs _ Hh b h1 h2
  work xs m _ hp := by
    obtain ⟨rfl, hT, hW⟩ := hp
    obtain ⟨h1, -, -⟩ := heap_facts J R ms gs tape aT aW m hR hT hW
    rcases m with ⟨b, Hh⟩
    exact codesP2_work J K sb R tape.length aT aW gs Hh b fun i hi => ⟨(h1 i hi).2.1, (h1 i hi).2.2⟩
  fits Z xs m _ hp hB hE hM hb hh := by
    obtain ⟨rfl, hT, hW⟩ := hp
    obtain ⟨h1, h2, h3⟩ := heap_facts J R ms gs tape aT aW m hR hT hW
    have hsb : sb + 8 ≤ Z := le_trans (by unfold codesB; omega) hB
    have hZ : 16 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ Z by omega))
    have hlev : ∀ i < J, (gs i + 1) * (16 * ms i + 16).size ≤ Z := fun i hi =>
      le_trans (Finset.le_sup (f := fun i => (gs i + 1) * (16 * ms i + 16).size) (Finset.mem_range.2 hi))
        (le_trans (by unfold codesB; omega) hB)
    have hbd : ∀ i < J, ∀ x ≤ 16 * ms i + 16, x ^ gs i < 2 ^ Z := fun i hi x hx => by
      have hs := Nat.lt_size_self (16 * ms i + 16)
      have hpos : 0 < (16 * ms i + 16).size := by
        rw [Nat.size_pos]; omega
      calc x ^ gs i ≤ (2 ^ (16 * ms i + 16).size) ^ gs i := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ ((16 * ms i + 16).size * gs i) := by rw [← pow_mul]
        _ < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by have := hlev i hi; nlinarith)
    have hE' : ∀ x ∈ args J K sb R tape.length aT aW, x.natAbs < 2 ^ Z := hE
    have hJ : J < 2 ^ Z := by simpa using hE' (J : ℤ) (by simp [args])
    have ht : tape.length < 2 ^ Z := by simpa using hE' (tape.length : ℤ) (by simp [args])
    rcases m with ⟨b, Hh⟩
    have hF := codesP2_fits Z J K sb R tape.length aT aW ms gs _ Hh b h1 h2 h3
      (fun i hi c hc => by
        by_cases hq : (tape.length - 1 - (J - i - 1)) * R + c < tape.flatten.length
        · have := getD_lt_of hM.2.1 (aT + ((tape.length - 1 - (J - i - 1)) * R + c))
          simp only at this
          rw [heapAt_encL hT hq] at this
          simpa using this
        · rw [List.getD_eq_default _ _ (by omega)]; positivity)
      (fun i hi => by
        have hs := Nat.lt_size_self (16 * ms i + 16)
        have := hbd i hi (16 * ms i + 16) le_rfl
        have h1' : 1 ≤ gs i + 1 := by omega
        have := hlev i hi
        have : 2 ^ (16 * ms i + 16).size ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        omega)
      (fun i hi => hbd i hi _ (by unfold alen; split_ifs <;> omega))
      (fun i hi => hbd i hi _ (by unfold GateFields.radix; omega))
      (by omega) hJ ht hZ hh hb
    exact ⟨hF, memB_run codesP2 _ _ (codesP2_lit Z hZ) hE hM hF⟩

/-- **G5, generic form.** One uniform list program decodes a tape whose depths all hold `R` seeds
(the tape on the heap at `aT`, the public table at `aW`) into the code lists `sampled`, with work
`codesW` and fit width `codesB`. -/
theorem codes_twin : ∃ T : LProg, ∀ (J K sb R : ℕ) (ms gs : ℕ → ℕ) (tape : Pipeline.SeedPrefix)
    (aT aW : ℕ), (∀ w ∈ tape, w.length = R) →
    IsTwin T 7 (fun xs m => xs = args J K sb R tape.length aT aW ∧ HeapAt m aT (encL tape.flatten) ∧
        HeapAt m aW (tbl J ms gs))
      (fun _ _ => encCodes (sampled J K sb ms gs tape)) (fun _ => codesW J K sb R gs)
      (fun _ => codesB J sb ms gs) :=
  ⟨codesP2, codesP2_twin⟩

end SampleTwin

namespace SubcubicFile

open IBC IBC.LP SampleTwin RecursiveSchedule

/-- Seeds per depth of a tape: the length of its last-drawn list (every list has it on a legal tape). -/
def tapeR (tape : Pipeline.SeedPrefix) : ℕ := (tape.headD []).length

/--
 **GEN-SAMPLE, machine form.** The code lists of the scheduled configuration decoded from
the tape, with the cost of the decoder on the machine at width `Z`.
-/
def codesC (C₀ n p : ℕ) (tape : Pipeline.SeedPrefix) (Z : ℕ) :
    Exec.Cnt (List (List (OracleRecords.Code (final C₀ n p)))) :=
  ⟨sampled (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
      (GateBank.wires (final C₀ n p)) (ScheduledBank.steps (scheduled C₀ n p) C₀) tape,
    codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
      (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) * Kc Z⟩

/--
 **the value clause** of `codesC`: the code lists of the bank of the quantum theorem
(`tapeBank C₀ n p X tape`, unfolded), level by level, for every input `X`.
-/
theorem codesC_val (C₀ n p : ℕ) (X : OracleRecords.ArrayAt (final C₀ n p) (final C₀ n p).J)
    (tape : Pipeline.SeedPrefix) (Z : ℕ) :
    (codesC C₀ n p tape Z).val = (List.range (final C₀ n p).J).map
      (SampledCodeBank.fill (PhysicalBank.setup (final C₀ n p) (ScheduledBank.steps (scheduled C₀ n p) C₀)
        (ScheduledBank.seedBits C₀ n) X) tape).codes := by
  simp only [codesC, sampled]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hd : SampledCodeBank.depth (final C₀ n p) (SampledCodeBank.depth (final C₀ n p) i) = i := by
    unfold SampledCodeBank.depth; omega
  simp only [SampledCodeBank.fill, PhysicalBank.setup, PublicSelection.candidate, SampledCodes.schedule, hd]
  rfl

/--
 **The cost of `codesC` is a machine cost** (`twin_machine` conclusion): the compiled decoder,
run on the machine from a state holding the parameters and a memory with the tape and the table,
appends the encoded code lists to the output, writes nothing on the tape and costs at most
`(codesC C₀ n p tape Z).cost`.
-/
theorem codesC_machine : ∃ T : LProg, ∀ (C₀ n p : ℕ) (tape : Pipeline.SeedPrefix) (Z aT aW : ℕ)
    (m : Mem) (s : St), (∀ w ∈ tape, w.length = tapeR tape) →
    HeapAt m aT (encL tape.flatten) →
    HeapAt m aW (tbl (final C₀ n p).J (GateBank.wires (final C₀ n p)) (ScheduledBank.steps (scheduled C₀ n p) C₀)) →
    codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n) (GateBank.wires (final C₀ n p))
      (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤ Z →
    T.lmax ≤ Z → 3 + 7 + T.depth < 2 ^ Z →
    EnvB Z (args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
      (tapeR tape) tape.length aT aW) → MemB Z m →
    m.buf.length + codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂)
      (ScheduledBank.seedBits C₀ n) (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Z →
    m.heap.length + codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂)
      (ScheduledBank.seedBits C₀ n) (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Z →
    Inv (args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
      (tapeR tape) tape.length aT aW) m s →
    let xs := args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
      (tapeR tape) tape.length aT aW
    Inv xs (T.run xs m) ((comp 7 T).run s).val ∧
      (T.run xs m).buf = m.buf ++ encCodes (codesC C₀ n p tape Z).val ∧
      ((comp 7 T).run s).val.out = s.out ∧ ((comp 7 T).run s).cost ≤ (codesC C₀ n p tape Z).cost := by
  refine ⟨codesP2, fun C₀ n p tape Z aT aW m s hR hT hW hB hlit hd hE hM hb hh hI => ?_⟩
  intro xs
  have h := codesP2_twin (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
    (tapeR tape) (GateBank.wires (final C₀ n p)) (ScheduledBank.steps (scheduled C₀ n p) C₀) tape aT aW hR
  have hk : xs.length = 7 := rfl
  have hp : xs = xs ∧ HeapAt m aT (encL tape.flatten) ∧ HeapAt m aW _ := ⟨rfl, hT, hW⟩
  obtain ⟨hF, -⟩ := h.fits Z xs m hk hp hB hE hM hb hh
  obtain ⟨i1, -, i3, i4⟩ := comp_spec Z codesP2 7 xs m s hk h.ws
    (lit_of_lmax codesP2 (lt_of_le_of_lt hlit Nat.lt_two_pow_self)) hd hE hM hI hF
  refine ⟨i1, h.run xs m hk hp, i3, le_trans i4 ?_⟩
  exact Nat.mul_le_mul_right _ (h.work xs m hk hp)

/-- On a legal tape (`LegalTape` of D5, unfolded) every depth holds `tapeR tape` seeds. -/
theorem legal_uniform {C₀ n p r : ℕ} {tape : Pipeline.SeedPrefix}
    (h : RecursiveSchedule.Legal (List.range (2 ^ ScheduledBank.seedBits C₀ n))
      (RecursiveTape.candidates C₀ n p r) tape) : ∀ w ∈ tape, w.length = tapeR tape := by
  intro w hw
  cases tape with
  | nil => simp at hw
  | cons x xs =>
    rw [(h w hw).1, tapeR, List.headD_cons, (h x (by simp)).1]

end SubcubicFile

end RandomSubcubic

end LinearQuerySynthesis

