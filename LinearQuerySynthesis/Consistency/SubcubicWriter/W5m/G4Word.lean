import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G4Bit

set_option autoImplicit false

/-! Supporting definitions and lemmas (`px_snoc_lt`, `px_snoc_len`, `map_getD_range`, `flatMap_range_getD`, `pushBits_twin`, `getBits_twin`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.RootTwin

open IBC IBC.LP IBC.LP.TW5

theorem px_snoc_lt {xs : List ℤ} {v : ℤ} {i : ℕ} (h : i < xs.length) : px (xs ++ [v]) i = px xs i := by
  simp only [px, gd_lt h]

theorem px_snoc_len {xs : List ℤ} {v : ℤ} {i : ℕ} (h : xs.length = i) : px (xs ++ [v]) i = v.toNat := by
  simp only [px, gd_snoc h]

theorem map_getD_range (l : List ℤ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem flatMap_range_getD (l : List ℤ) (f : ℤ → List ℤ) :
    (List.range l.length).flatMap (fun i => f (l.getD i 0)) = l.flatMap f := by
  conv_rhs => rw [← map_getD_range l]
  rw [List.flatMap_map]

/-- Push the word (level `9`), then its bits. -/
theorem pushBits_twin : IsTwin (.seq (.push (av 9)) (.loop (av 4) bitP)) 10 (fun _ _ => True)
    (fun xs _ => bitsOf (px xs 4) (xs.getD 9 0)) (fun xs => 2 + (2 + 14 * px xs 4))
    (fun _ => max (av 9).lmax 2) :=
  seq (push (av 9) (by show 9 < 10; omega) (fun _ _ => True)) bits_twin
    (fun xs m _ _ => ⟨trivial, by simp [LProg.run, topH, Atom.ev]⟩) (fun _ _ _ _ => by simp [px])

/-- Read the word at level `8` from the heap, push it, then its bits. -/
theorem getBits_twin : IsTwin (.hget (av 8) (.seq (.push (av 9)) (.loop (av 4) bitP))) 9
    (fun xs m => px xs 8 < m.heap.length)
    (fun xs m => bitsOf (px xs 4) (m.heap.getD (px xs 8) 0)) (fun xs => 6 + 14 * px xs 4) (fun _ => 2) :=
  hget (av 8) (by show 8 < 9; omega) pushBits_twin (fun _ _ _ _ => trivial)
    (fun xs m hk _ => by rw [px_snoc_lt (by omega), gd_snoc hk]; rfl)
    (fun xs m hk _ => by rw [px_snoc_lt (by omega)]; omega)
    (fun _ _ _ _ => by simp [Atom.lmax])
    (fun _ _ _ hp => hp)

/-- The precondition of one word: the words `ws` at the address of level `3`, index (level `7`) in range. -/
def wordPre (ws : List ℤ) (xs : List ℤ) (m : Mem) : Prop :=
  HeapAt m (px xs 3) ws ∧ 0 ≤ xs.getD 3 0 ∧ 0 ≤ xs.getD 7 0 ∧ px xs 7 < ws.length

/-- **One word**: the bits of `ws[w]` (`w` at level `7`), at the width of level `4`. -/
theorem word_twin (ws : List ℤ) : IsTwin wordP 8 (wordPre ws)
    (fun xs _ => bitsOf (px xs 4) (ws.getD (px xs 7) 0)) (fun xs => 7 + 14 * px xs 4) (fun _ => 2) := by
  refine bind .add (av 3) (av 7) (by show 3 < 8; omega) (by show 7 < 8; omega) getBits_twin ?_ ?_ ?_ ?_ ?_
  · intro xs m hk hp
    obtain ⟨hA, h3, h7, hl⟩ := hp
    have hA1 := hA.1
    show px (xs ++ [xs.getD 3 0 + xs.getD 7 0]) 8 < m.heap.length
    rw [px_snoc_len hk]
    simp only [px] at hA1 hl ⊢
    omega
  · intro xs m hk hp
    obtain ⟨hA, h3, h7, hl⟩ := hp
    show _ = bitsOf (px (xs ++ [xs.getD 3 0 + xs.getD 7 0]) 4)
      (m.heap.getD (px (xs ++ [xs.getD 3 0 + xs.getD 7 0]) 8) 0)
    rw [px_snoc_lt (by omega), px_snoc_len hk]
    have e : (xs.getD 3 0 + xs.getD 7 0).toNat = px xs 3 + px xs 7 := by simp only [px]; omega
    rw [e, hA.2 _ hl]
  · intro xs m hk _
    show 1 + (6 + 14 * px (xs ++ [_]) 4) ≤ _
    rw [px_snoc_lt (by omega)]; omega
  · intro _ _ _ _
    exact le_refl _
  · intro Z xs m hk hp _ _ hM _ _
    obtain ⟨hA, h3, h7, hl⟩ := hp
    have hA1 := hA.1
    have hh := hM.2.2.2
    show (xs.getD 3 0 + xs.getD 7 0).natAbs < 2 ^ Z
    simp only [px] at hA1 hl
    omega

/-- The precondition of the word loop: the words at the address of level `3`, their number at level `6`. -/
def wordsPre (ws : List ℤ) (xs : List ℤ) (m : Mem) : Prop :=
  HeapAt m (px xs 3) ws ∧ 0 ≤ xs.getD 3 0 ∧ xs.getD 6 0 = ws.length

theorem wordsPre_stable (ws : List ℤ) : Stable (wordsPre ws) :=
  fun _ _ P env hp => ⟨heapAt_run hp.1 P env, hp.2⟩

/-- **The words**: the bits of every word of `ws`, at the width of level `4`. -/
theorem words_twin (ws : List ℤ) (B : ℕ) (hB : 2 ≤ B) : IsTwin (.loop (av 6) wordP) 7 (wordsPre ws)
    (fun xs _ => ws.flatMap (bitsOf (px xs 4))) (fun xs => 2 + ws.length * (9 + 14 * px xs 4))
    (fun _ => B) := by
  refine weaken (loopS (B := fun _ => B) (av 6) (by show 6 < 7; omega) rfl (wordsPre_stable ws) (word_twin ws)
    ?_ ?_) (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_refl _)
  · intro xs m i hk hp hi
    obtain ⟨hA, h3, h6⟩ := hp
    have hi' : i < ws.length := by
      have : ((av 6).ev xs).toNat = ws.length := by
        show (xs.getD 6 0).toNat = _; rw [h6]; simp
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [px_snoc_lt (by omega)]; exact hA
    · rw [gd_lt (by omega)]; exact h3
    · rw [gd_snoc hk]; omega
    · rw [px_snoc_len hk]; simpa using hi'
  · intro _ _ _ _ _ _
    exact hB
  · intro xs m hk hp
    obtain ⟨-, -, h6⟩ := hp
    have e6 : ((Atom.var 6).ev xs).toNat = ws.length := by
      show (xs.getD 6 0).toNat = _; rw [h6]; simp
    show (List.range ((Atom.var 6).ev xs).toNat).flatMap
        (fun i : ℕ => bitsOf (px (xs ++ [(i : ℤ)]) 4) (ws.getD (px (xs ++ [(i : ℤ)]) 7) 0)) = _
    rw [e6, ← flatMap_range_getD]
    apply List.flatMap_congr
    intro i _
    rw [px_snoc_lt (by omega), px_snoc_len hk]
    simp
  · intro xs m hk hp
    obtain ⟨-, -, h6⟩ := hp
    have e6 : ((Atom.var 6).ev xs).toNat = ws.length := by
      show (xs.getD 6 0).toNat = _; rw [h6]; simp
    show 2 + ∑ j ∈ Finset.range ((Atom.var 6).ev xs).toNat, (7 + 14 * px (xs ++ [(j : ℤ)]) 4 + 2) ≤ _
    rw [e6]
    have : ∀ j ∈ Finset.range ws.length, 7 + 14 * px (xs ++ [(j : ℤ)]) 4 + 2 = 9 + 14 * px xs 4 := by
      intro j _; rw [px_snoc_lt (by omega)]; omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]

end LinearQuerySynthesis.RandomSubcubic.RootTwin
