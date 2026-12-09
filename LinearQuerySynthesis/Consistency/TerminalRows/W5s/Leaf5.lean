import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Leaf1
import LinearQuerySynthesis.RandomSubcubic.WiredPhaseEnum
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Leaf3
set_option autoImplicit false

/-!
`rowG` is `RecordTerminalWriter.row` with the record writer's numbers (`cost`, the port bound and the
payload word) as parameters; `rows_twin` writes `rowG … i` for `i < nR` from the payload word and a
table of powers of two on the heap.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5

/-- A row of a terminal table: label bits (or zeros), then the record's payload ports. -/
def rowG (fst : Bool) (d K₁ K₂ b0 cost L2 z o : ℕ) (O : List ℕ) (i : ℕ) : List ℕ :=
  (if fst then RecordTerminalWriter.labelPins d K₁ z o (min i d) else List.replicate K₁ z) ++
    (O.map (WiredProduct.port (b0 + min i d * cost) L2)).take K₂

theorem row_eq (fst : Bool) (a d Q B K₁ K₂ base z o i : ℕ) :
    RecordTerminalWriter.row fst a d Q B K₁ K₂ base z o i =
      rowG fst d K₁ K₂ base (RecordTerminalBatch.cost a Q B)
        (3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length)
        z o (RecordTerminalPayload.out a Q B) i := rfl

/-- The bound on every number the rows twin computes. -/
def rowCap (d b0 cost L2 _z _o : ℕ) : ℕ := b0 + d * cost + L2 + 2 * d + 2

/-- A bind whose value is at most one of two parameters (in absolute value). -/
theorem fit_of_le2 {E : List ℤ} {H : Mem → Prop} {s x y : ℤ} (hx : x ∈ E) (hy : y ∈ E)
    (h : s.natAbs ≤ x.natAbs ∨ s.natAbs ≤ y.natAbs) :
    ∀ Z (m : Mem), H m → 0 ≤ Z → EnvB Z E → MemB Z m → s.natAbs < 2 ^ Z :=
  fun _ _ _ _ hE _ => h.elim (fun h => lt_of_le_of_lt h (hE x hx)) (fun h => lt_of_le_of_lt h (hE y hy))

theorem code_label (d j : ℕ) :
    TermS.codeOf (WiredTerminal.label (d := d) j) =
      j * 2 * (if j < d then 1 else 0) + (1 - (if j < d then 1 else 0)) := by
  unfold WiredTerminal.label
  by_cases h : j < d
  · simp [h, TermS.codeOf]; ring
  · simp [h, TermS.codeOf]

theorem bit_mod (c K k : ℕ) (hk : k < K) : c % 2 ^ K / 2 ^ k % 2 = c / 2 ^ k % 2 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.WiredPhaseGrid.digit_mod, *]

theorem lab_cells (fst : Bool) (d K z o j : ℕ) :
    encL (if fst then RecordTerminalWriter.labelPins d K z o j else List.replicate K z) =
      (List.range K).flatMap fun k => [(z : ℤ) + ((o : ℤ) - (z : ℤ)) *
        ((((if fst then 1 else 0) * (TermS.codeOf (WiredTerminal.label (d := d) j) / 2 ^ k % 2)) : ℕ) : ℤ)] := by
  rw [flatMap_single'']
  apply List.ext_getElem
  · cases fst <;> simp [encL, RecordTerminalWriter.labelPins]
  · intro k h1 h2
    have hk : k < K := by simpa using h2
    have hb := Nat.mod_lt (TermS.codeOf (WiredTerminal.label (d := d) j) / 2 ^ k) (show 0 < 2 by norm_num)
    cases fst with
    | false => simp [encL]
    | true =>
      simp only [encL, List.getElem_map, List.getElem_range, RecordTerminalWriter.labelPins, List.getElem_ofFn,
        ↓reduceIte, one_mul]
      have hv := natBits_apply K (TermS.codeOf (WiredTerminal.label (d := d) j)) ⟨k, hk⟩
      rw [bit_mod _ _ _ hk] at hv
      generalize TermS.codeOf (WiredTerminal.label (d := d) j) / 2 ^ k % 2 = b at hv hb ⊢
      have e : natBits K (TermS.codeOf (WiredTerminal.label (d := d) j)) ⟨k, hk⟩ = 1 ↔ b = 1 := by
        rw [← hv]
        constructor
        · intro h; rw [h]; rfl
        · intro h; exact ZMod.val_injective 2 (by rw [h]; rfl)
      by_cases hb1 : b = 1
      · simp only [e.2 hb1, ↓reduceIte, hb1]; push_cast; ring
      · have hn : ¬ natBits K (TermS.codeOf (WiredTerminal.label (d := d) j)) ⟨k, hk⟩ = 1 := fun h => hb1 (e.1 h)
        simp only [hn, ↓reduceIte, show b = 0 by omega]; push_cast; ring

/-! ## The program -/

/-- One label bit (index `k` at level 26). -/
def labB : LProg :=
  .bind .add (av 11) (av 26) <| .hget (av 27) <| .bind .div (av 22) (av 28) <| .bind .mod (av 29) (al 2) <|
  .bind .mul (av 0) (av 30) <| .bind .mul (av 25) (av 31) <| .bind .add (av 3) (av 32) <| outs [av 33]

/-- One payload port (index `t` at level 26). -/
def locB : LProg :=
  .bind .add (av 9) (av 26) <| .hget (av 27) <| .bind .monus (av 28) (av 8) <| .bind .sub (av 28) (av 29) <|
  .bind .add (av 24) (av 30) <| outs [av 31]

/-- One row (index `i` at level 15). -/
def rowB : LProg :=
  .bind .monus (av 15) (av 5) <| .bind .sub (av 15) (av 16) <| .bind .lt (av 17) (av 5) <|
  .bind .mul (av 17) (al 2) <| .bind .mul (av 19) (av 18) <| .bind .sub (al 1) (av 18) <|
  .bind .add (av 20) (av 21) <| .bind .mul (av 17) (av 7) <| .bind .add (av 6) (av 23) <|
  .bind .sub (av 4) (av 3) <| .seq (.loop (av 1) labB) (.loop (av 14) locB)

/-- `[fst, K₁, K₂, z, o, d, b0, cost, L2, aO, |O|, aP, nR]`: the rows `0, …, nR - 1`. -/
def rowsP : LProg := .bind .monus (av 2) (av 10) <| .bind .sub (av 2) (av 13) <| .loop (av 12) rowB

theorem pow_getD' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.ConnTwin.pow_getD :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.ConnTwin.pow_getD

theorem rows_twin : ∃ (T : LProg) (C : ℕ), ∀ (fst : Bool) (K₁ K₂ z o d b0 cost L2 aO aP nP nR : ℕ)
    (O : List ℕ), K₁ ≤ nP →
    IsTwin T 13 (fun xs m => xs = [((if fst then 1 else 0 : ℕ) : ℤ), (K₁ : ℤ), (K₂ : ℤ), (z : ℤ), (o : ℤ),
        (d : ℤ), (b0 : ℤ), (cost : ℤ), (L2 : ℤ), (aO : ℤ), (O.length : ℤ), (aP : ℤ), (nR : ℤ)] ∧
        HeapAt m aO (encL O) ∧ HeapAt m aP (encL ((List.range nP).map (2 ^ ·))))
      (fun _ _ => (List.range nR).flatMap fun i => encL (rowG fst d K₁ K₂ b0 cost L2 z o O i))
      (fun _ => C * (nR + 1) * (K₁ + K₂ + 1)) (fun _ => (rowCap d b0 cost L2 z o).size + C) := by
  refine ⟨rowsP, 128, fun fst K₁ K₂ z o d b0 cost L2 aO aP nP nR O hKP => ?_⟩
  let H : Mem → Prop := fun m => HeapAt m aO (encL O) ∧ HeapAt m aP (encL ((List.range nP).map (2 ^ ·)))
  have hH : HM H := (hm_heapAt aO (encL O)).and aP _
  obtain ⟨F, hFd⟩ : ∃ F : ℕ, F = if fst then 1 else 0 := ⟨_, rfl⟩
  have hF : F ≤ 1 := by rw [hFd]; split <;> omega
  obtain ⟨cap, hcap⟩ : ∃ cap : ℕ, cap = rowCap d b0 cost L2 z o := ⟨_, rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm : ℕ, mm = min K₂ O.length := ⟨_, rfl⟩
  rw [← hFd, ← hcap]
  have hcap3 : 2 * d + 2 ≤ cap := by rw [hcap, rowCap]; omega
  have hcap4 : b0 + d * cost + L2 ≤ cap := by rw [hcap, rowCap]; omega
  have hdz : ∀ (q : ℕ), q ≤ 1 → (((o : ℤ) - (z : ℤ)) * (q : ℤ)).natAbs ≤ (o : ℤ).natAbs ∨
      (((o : ℤ) - (z : ℤ)) * (q : ℤ)).natAbs ≤ (z : ℤ).natAbs := by
    intro q hq; interval_cases q
    · simp
    · simp; omega
  have hzz : ∀ (q : ℕ), q ≤ 1 → ((z : ℤ) + ((o : ℤ) - (z : ℤ)) * (q : ℤ)).natAbs ≤ (o : ℤ).natAbs ∨
      ((z : ℤ) + ((o : ℤ) - (z : ℤ)) * (q : ℤ)).natAbs ≤ (z : ℤ).natAbs := by
    intro q hq; interval_cases q <;> simp
  -- one row
  have hrow : ∀ i < nR, IsTwin rowB 16 (Pin [(F : ℤ), (K₁ : ℤ), (K₂ : ℤ), (z : ℤ), (o : ℤ), (d : ℤ), (b0 : ℤ),
      (cost : ℤ), (L2 : ℤ), (aO : ℤ), (O.length : ℤ), (aP : ℤ), (nR : ℤ), ((K₂ - O.length : ℕ) : ℤ), (mm : ℤ),
      (i : ℤ)] H) (fun _ _ => encL (rowG fst d K₁ K₂ b0 cost L2 z o O i)) (fun _ => 64 * (K₁ + K₂ + 1))
      (fun _ => cap.size + 64) := by
    intro i hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = min i d := ⟨_, rfl⟩
    obtain ⟨f, hfd⟩ : ∃ f : ℕ, f = if j < d then 1 else 0 := ⟨_, rfl⟩
    have hf : f ≤ 1 := by rw [hfd]; split <;> omega
    have hjd : j ≤ d := by rw [hj]; exact Nat.min_le_right _ _
    have hji : j ≤ i := by rw [hj]; exact Nat.min_le_left _ _
    obtain ⟨c, hcd⟩ : ∃ c : ℕ, c = j * 2 * f + (1 - f) := ⟨_, rfl⟩
    have hj2f : j * 2 * f ≤ j * 2 := by
      have : j * 2 * f ≤ j * 2 * 1 := Nat.mul_le_mul_left (j * 2) hf
      omega
    have hc : c ≤ 2 * d + 1 := by rw [hcd]; omega
    have hcode : c = TermS.codeOf (WiredTerminal.label (d := d) j) := by rw [hcd, hfd, code_label]
    obtain ⟨bj, hbjd⟩ : ∃ bj : ℕ, bj = b0 + j * cost := ⟨_, rfl⟩
    have hjc : j * cost ≤ d * cost := Nat.mul_le_mul_right cost hjd
    have hbj : bj ≤ b0 + d * cost := by rw [hbjd]; omega
    have hcap2 : c ≤ cap := by omega
    -- the flat parameter list of the row body (levels 0 … 25)
    let B16 : List ℤ := [(F : ℤ), (K₁ : ℤ), (K₂ : ℤ), (z : ℤ), (o : ℤ), (d : ℤ), (b0 : ℤ),
      (cost : ℤ), (L2 : ℤ), (aO : ℤ), (O.length : ℤ), (aP : ℤ), (nR : ℤ), ((K₂ - O.length : ℕ) : ℤ), (mm : ℤ),
      (i : ℤ)]
    let E26 : List ℤ := B16 ++ [((i - d : ℕ) : ℤ), ((j : ℕ) : ℤ), ((f : ℕ) : ℤ), ((j * 2 : ℕ) : ℤ),
      ((j * 2 * f : ℕ) : ℤ), ((1 - f : ℕ) : ℤ), ((c : ℕ) : ℤ), ((j * cost : ℕ) : ℤ), ((bj : ℕ) : ℤ),
      (o : ℤ) - (z : ℤ)]
    -- the label bits
    have hlab : ∀ k < K₁, IsTwin labB 27 (Pin (E26 ++ [(k : ℤ)]) H)
        (fun _ _ => [(z : ℤ) + ((o : ℤ) - (z : ℤ)) * (((F * (c / 2 ^ k % 2)) : ℕ) : ℤ)]) (fun _ => 20)
        (fun _ => cap.size + 2) := by
      intro k hk
      have hkP : k < ((List.range nP).map (2 ^ ·)).length := by simp; omega
      have hbit : c / 2 ^ k % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
      have hFb : F * (c / 2 ^ k % 2) ≤ 1 := by nlinarith
      exact weakC (bindP (E := E26 ++ [(k : ℤ)]) (H := H) .add (av 11) (av 26) (by simp [Atom.WS])
        (by simp [Atom.WS]) (by rfl) (s := ((aP + k : ℕ) : ℤ)) (by exact op_add aP k)
        (fit_addr (fun m hm => TW5.heapAt_encL_lt hm.2 hkP))
        (hgetP (av 27) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ k : ℕ) : ℤ))
          (by exact fun m hm => by have := hget_encL hm.2 hkP; rwa [pow_getD' (by omega)] at this)
        (rePin (E' := B16 ++ [((i - d : ℕ) : ℤ), ((j : ℕ) : ℤ), ((f : ℕ) : ℤ), ((j * 2 : ℕ) : ℤ),
            ((j * 2 * f : ℕ) : ℤ), ((1 - f : ℕ) : ℤ), ((c : ℕ) : ℤ), ((j * cost : ℕ) : ℤ), ((bj : ℕ) : ℤ),
            (o : ℤ) - (z : ℤ), (k : ℤ), ((aP + k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)]) (by rfl)
        (bindP .div (av 22) (av 28) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((c / 2 ^ k : ℕ) : ℤ)) (by exact op_div c (2 ^ k))
          (fit_sz (y := cap) (c := 0) (le_trans (Nat.div_le_self _ _) hcap2))
        (bindP .mod (av 29) (al 2) (by simp [Atom.WS]) trivial (by rfl)
          (s := ((c / 2 ^ k % 2 : ℕ) : ℤ)) (by exact op_mod _ 2) (fit_sz (y := 1) (c := 0) hbit)
        (bindP .mul (av 0) (av 30) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((F * (c / 2 ^ k % 2) : ℕ) : ℤ)) (by exact op_mul F _) (fit_sz (y := 1) (c := 0) hFb)
        (bindP .mul (av 25) (av 31) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((o : ℤ) - (z : ℤ)) * (((F * (c / 2 ^ k % 2)) : ℕ) : ℤ)) (by exact op_mul_int _ _)
          (fit_of_le2 (by simp [B16]) (by simp [B16]) (hdz _ hFb))
        (bindP .add (av 3) (av 32) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := (z : ℤ) + ((o : ℤ) - (z : ℤ)) * (((F * (c / 2 ^ k % 2)) : ℕ) : ℤ)) (by exact op_add_int _ _)
          (fit_of_le2 (by simp [B16]) (by simp [B16]) (hzz _ hFb))
          (outsP [av 33] (by simp [Atom.WS]))))))))))
        (fun _ _ _ hp => hp) (by exact rfl) (by simp) (by simp [TW5.argsLmax, Atom.lmax])
    -- the payload ports
    have hloc : ∀ t < mm, IsTwin locB 27 (Pin (E26 ++ [(t : ℤ)]) H)
        (fun _ _ => [((bj + min (O.getD t 0) L2 : ℕ) : ℤ)]) (fun _ => 14) (fun _ => cap.size) := by
      intro t ht
      have htO : t < O.length := by omega
      exact weakC (bindP (E := E26 ++ [(t : ℤ)]) (H := H) .add (av 9) (av 26) (by simp [Atom.WS])
        (by simp [Atom.WS]) (by rfl) (s := ((aO + t : ℕ) : ℤ)) (by exact op_add aO t)
        (fit_addr (fun m hm => TW5.heapAt_encL_lt hm.1 htO))
        (hgetP (av 27) (by simp [Atom.WS]) (by rfl) (s := ((O.getD t 0 : ℕ) : ℤ))
          (by exact fun m hm => hget_encL hm.1 htO)
        (rePin (E' := B16 ++ [((i - d : ℕ) : ℤ), ((j : ℕ) : ℤ), ((f : ℕ) : ℤ), ((j * 2 : ℕ) : ℤ),
            ((j * 2 * f : ℕ) : ℤ), ((1 - f : ℕ) : ℤ), ((c : ℕ) : ℤ), ((j * cost : ℕ) : ℤ), ((bj : ℕ) : ℤ),
            (o : ℤ) - (z : ℤ), (t : ℤ), ((aO + t : ℕ) : ℤ), ((O.getD t 0 : ℕ) : ℤ)]) (by rfl)
        (bindP .monus (av 28) (av 8) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((O.getD t 0 - L2 : ℕ) : ℤ)) (by exact op_monus _ L2)
          (fit_nat (y := O.getD t 0) (by simp [B16]) (Nat.sub_le _ _))
        (bindP .sub (av 28) (av 29) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((min (O.getD t 0) L2 : ℕ) : ℤ)) (by exact op_min _ L2)
          (fit_nat (y := O.getD t 0) (by simp [B16]) (Nat.min_le_left _ _))
        (bindP .add (av 24) (av 30) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((bj + min (O.getD t 0) L2 : ℕ) : ℤ)) (by exact op_add bj _)
          (fit_sz (y := cap) (c := 0) (by have := Nat.min_le_right (O.getD t 0) L2; omega))
          (outsP [av 31] (by simp [Atom.WS]))))))))
        (fun _ _ _ hp => hp) (by exact rfl) (by simp) (by simp [TW5.argsLmax, Atom.lmax])
    have hL1 := loopP (hH := hH) (E := E26) K₁ (av 1) (by simp [Atom.WS]) rfl (by rfl)
      (by exact Int.toNat_natCast _) _ 20 _ (by simp [labB, outs, LProg.WS, Atom.WS]) hlab
    have hL2 := loopP (hH := hH) (E := E26) mm (av 14) (by simp [Atom.WS]) rfl (by rfl)
      (by exact Int.toNat_natCast _) _ 14 _ (by simp [locB, outs, LProg.WS, Atom.WS]) hloc
    have hs := seqC (hH.pin E26) hL1 hL2
    have hfit2 := hdz 1 le_rfl
    simp only [Nat.cast_one, mul_one] at hfit2
    refine weakC (bindP (E := B16) (H := H) .monus (av 15) (av 5) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by rfl) (s := ((i - d : ℕ) : ℤ)) (by exact op_monus i d) (fit_nat (y := i) (by simp [B16]) (Nat.sub_le _ _))
      (bindP .sub (av 15) (av 16) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((j : ℕ) : ℤ))
        (by rw [hj]; exact op_min i d) (fit_nat (y := i) (by simp [B16]) hji)
      (bindP .lt (av 17) (av 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((f : ℕ) : ℤ))
        (by rw [hfd]; exact op_lt j d) (fit_sz (y := 1) (c := 0) hf)
      (bindP .mul (av 17) (al 2) (by simp [Atom.WS]) trivial (by rfl) (s := ((j * 2 : ℕ) : ℤ))
        (by exact op_mul j 2) (fit_sz (y := cap) (c := 0) (by omega))
      (bindP .mul (av 19) (av 18) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((j * 2 * f : ℕ) : ℤ))
        (by exact op_mul (j * 2) f) (fit_sz (y := cap) (c := 0) (by omega))
      (rePin (E' := B16 ++ [((i - d : ℕ) : ℤ), ((j : ℕ) : ℤ), ((f : ℕ) : ℤ), ((j * 2 : ℕ) : ℤ),
          ((j * 2 * f : ℕ) : ℤ)]) (by rfl)
      (bindP .sub (al 1) (av 18) trivial (by simp [Atom.WS]) (by rfl) (s := ((1 - f : ℕ) : ℤ))
        (by exact op_sub hf) (fit_sz (y := 1) (c := 0) (Nat.sub_le _ _))
      (bindP .add (av 20) (av 21) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((c : ℕ) : ℤ))
        (by rw [hcd]; exact op_add _ _) (fit_sz (y := cap) (c := 0) hcap2)
      (bindP .mul (av 17) (av 7) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((j * cost : ℕ) : ℤ))
        (by exact op_mul j cost) (fit_sz (y := cap) (c := 0) (by omega))
      (bindP .add (av 6) (av 23) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((bj : ℕ) : ℤ))
        (by rw [hbjd]; exact op_add b0 _) (fit_sz (y := cap) (c := 0) (by omega))
      (bindP .sub (av 4) (av 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := (o : ℤ) - (z : ℤ))
        (by exact op_sub_int _ _) (fit_of_le2 (by simp [B16]) (by simp [B16]) hfit2)
      (rePin (E' := E26) (by rfl) hs)))))))))))) (fun _ _ _ hp => hp) ?_ ?_ ?_
    · simp only [rowG, encL_append]
      rw [lab_cells, port_take, ← hj, ← hcode, ← hFd, ← hmm, ← hbjd]
    · have : 2 + K₁ * (20 + 2) + (2 + mm * (14 + 2)) ≤ 64 * (K₁ + K₂ + 1) := by
        have : mm ≤ K₂ := by rw [hmm]; exact Nat.min_le_left _ _
        omega
      omega
    · simp only [max_le_iff, Nat.size_one]; omega
  have hl := loopP (hH := hH) (E := [(F : ℤ), (K₁ : ℤ), (K₂ : ℤ), (z : ℤ), (o : ℤ), (d : ℤ), (b0 : ℤ),
      (cost : ℤ), (L2 : ℤ), (aO : ℤ), (O.length : ℤ), (aP : ℤ), (nR : ℤ), ((K₂ - O.length : ℕ) : ℤ), (mm : ℤ)])
    nR (av 12) (by simp [Atom.WS]) rfl (by rfl) (by exact Int.toNat_natCast _) _ _ _
    (by simp [rowB, labB, locB, outs, LProg.WS, Atom.WS]) hrow
  refine weakC (bindP (E := [(F : ℤ), (K₁ : ℤ), (K₂ : ℤ), (z : ℤ), (o : ℤ), (d : ℤ), (b0 : ℤ),
      (cost : ℤ), (L2 : ℤ), (aO : ℤ), (O.length : ℤ), (aP : ℤ), (nR : ℤ)]) (H := H)
    .monus (av 2) (av 10) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((K₂ - O.length : ℕ) : ℤ))
    (by exact op_monus K₂ O.length) (fit_nat (y := K₂) (by simp) (Nat.sub_le _ _))
    (bindP .sub (av 2) (av 13) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((mm : ℕ) : ℤ))
      (by rw [hmm]; exact op_min K₂ O.length) (fit_nat (y := K₂) (by simp) (by rw [hmm]; exact Nat.min_le_left _ _))
      (rePin (by rfl) hl))) (fun _ _ _ hp => hp) rfl ?_ ?_
  · nlinarith
  · simp only [max_le_iff]; omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

