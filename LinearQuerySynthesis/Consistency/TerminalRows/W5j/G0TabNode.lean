import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0TabStep
set_option autoImplicit false

/-! Supporting definitions and lemmas (`br_lt`, `selNode`, `tab_len`, `chunk_flat`, `rows_read`, `size_mul_le`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/-! ## Pure facts -/

theorem br_lt (K L : ℕ) : brB K L < 2 ^ K := by
  have := brP_le K L K le_rfl
  simp only [Nat.sub_self, pow_zero] at this
  unfold brB; unfold brP at this; omega

/-- Bit `j` of node `s` of leaf `L`, as numbers. -/
def selNode (b w : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (K L s j : ℕ) : List ℤ :=
  [3, (((tabX b w row K L s).getD j 0 : ℕ) : ℤ), (((tabY b w row K L s).getD j 0 : ℕ) : ℤ), 2,
    ((as.getD (K - 1 - s) 0 : ℕ) : ℤ), ((b + 3 * w * (L - pcB K L + s) + 3 * j : ℕ) : ℤ), 3,
    (((tabY b w row K L s).getD j 0 : ℕ) : ℤ), ((b + 3 * w * (L - pcB K L + s) + 3 * j + 1 : ℕ) : ℤ)]

theorem tab_len {b w K L s : ℕ} {row : ℕ → List ℕ} (hrow : ∀ i < 2 ^ K, (row i).length = w) :
    (tabX b w row K L s).length = w ∧ (tabY b w row K L s).length = w := by
  unfold tabX tabY
  split_ifs
  · exact ⟨hrow _ (br_lt K L), hrow _ (br_lt K _)⟩
  · simp

theorem chunk_flat {b w K L s : ℕ} {row : ℕ → List ℕ} (as : List ℕ) (hrow : ∀ i < 2 ^ K, (row i).length = w) :
    encGtL (chunk b w row K L s as) = (List.range w).flatMap fun j => selNode b w row as K L s j := by
  obtain ⟨hx, hy⟩ := tab_len (b := b) (L := L) (s := s) hrow
  unfold chunk
  rw [muxW_flat _ _ _ _ (by rw [hx, hy]), encGtL_flatMap, hx]
  refine List.flatMap_congr (fun j _ => ?_)
  simp only [muxW, selNode, encGtL, encGt, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append]

theorem rows_read {m : Mem} {aR K w : ℕ} {row : ℕ → List ℕ} (h : HeapAt m aR (encRows row K))
    (hrow : ∀ i < 2 ^ K, (row i).length = w) {i j : ℕ} (hi : i < 2 ^ K) (hj : j < w) :
    m.heap.getD (aR + (i * w + j)) 0 = (((row i).getD j 0 : ℕ) : ℤ) ∧ aR + (i * w + j) < m.heap.length := by
  obtain ⟨hl, hg⟩ := flatZ_getD w (fun i => encL (row i)) (2 ^ K) (fun i hi => by simp [encL, hrow i hi])
  have hlt : i * w + j < 2 ^ K * w :=
    calc i * w + j < i * w + w := by omega
      _ = (i + 1) * w := by ring
      _ ≤ 2 ^ K * w := Nat.mul_le_mul_right _ hi
  unfold encRows at h
  refine ⟨?_, by have := h.1; rw [hl] at this; omega⟩
  rw [h.2 _ (by rw [hl]; exact hlt), hg i hi j hj, TW5.encL_getD]

theorem size_mul_le {x Z C : ℕ} (h : x.size + C ≤ Z) : (x + 1) * 2 ^ C ≤ 2 ^ Z := by
  have h1 : x + 1 ≤ 2 ^ x.size := Nat.lt_size_self x
  calc (x + 1) * 2 ^ C ≤ 2 ^ x.size * 2 ^ C := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (x.size + C) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h

/-! ## The node program -/

/-- Level `34` (`t` at `33`): bit `t % w` of node `t / w` of leaf `L` (at `10`). -/
def nodeB : LProg :=
  .bind .div (.var 33) (.var 1) <| .bind .mod (.var 33) (.var 1) <| .bind .sub (.var 10) (.var 15) <|
  .bind .add (.var 36) (.var 34) <| .bind .mul (.var 1) (.lit 3) <| .bind .mul (.var 38) (.var 37) <|
  .bind .add (.var 0) (.var 39) <| .bind .mul (.var 35) (.lit 3) <| .bind .add (.var 40) (.var 41) <|
  .bind .add (.var 42) (.lit 1) <|
  .bind .add (.var 3) (.var 4) <| .bind .sub (.var 44) (.lit 1) <| .bind .sub (.var 45) (.var 34) <|
  .hget (.var 46) <|
  .bind .add (.var 7) (.var 34) <| .hget (.var 48) <|
  .bind .mul (.var 1) (.var 25) <| .bind .add (.var 2) (.var 50) <| .bind .add (.var 51) (.var 35) <|
  .hget (.var 52) <|
  .bind .mul (.var 1) (.var 31) <| .bind .add (.var 2) (.var 54) <| .bind .add (.var 55) (.var 35) <|
  .hget (.var 56) <|
  .bind .sub (.var 42) (.var 38) <| .bind .add (.var 58) (.lit 2) <|
  .bind .mul (.var 38) (.var 49) <| .bind .sub (.var 42) (.var 60) <| .bind .add (.var 61) (.lit 2) <|
  .bind .eq (.var 34) (.lit 0) <| .bind .sub (.lit 1) (.var 63) <|
  .bind .mul (.var 63) (.var 53) <| .bind .mul (.var 64) (.var 59) <| .bind .add (.var 65) (.var 66) <|
  .bind .mul (.var 63) (.var 57) <| .bind .mul (.var 64) (.var 62) <| .bind .add (.var 68) (.var 69) <|
  TW5.outs [.lit 3, .var 67, .var 70, .lit 2, .var 47, .var 42, .lit 3, .var 70, .var 43]

/-- What the node program needs of its parameters (level `33`). -/
def NodeQ (b w aR aZ K : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (xs : List ℤ) (m : Mem) : Prop :=
  ∃ (aP L : ℕ), L < 2 ^ K ∧ xs.getD 0 0 = b ∧ xs.getD 1 0 = w ∧ xs.getD 2 0 = aR ∧ xs.getD 3 0 = aZ ∧
    xs.getD 4 0 = K ∧ xs.getD 7 0 = aP ∧ xs.getD 10 0 = L ∧ xs.getD 15 0 = (pcB K L : ℕ) ∧
    xs.getD 25 0 = (brB K L : ℕ) ∧ xs.getD 31 0 = (brB K (L - 1) : ℕ) ∧
    xs.getD 32 0 = ((tOB K L * w : ℕ) : ℤ) ∧
    HeapAt m aR (encRows row K) ∧ HeapAt m aZ (encL as) ∧ HeapAt m aP (pows K)

theorem nodeB_twin (b w aR aZ K : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (hK : as.length = K)
    (hrow : ∀ i < 2 ^ K, (row i).length = w) (BB : ℕ)
    (hBB : ∀ Z, BB ≤ Z → (b + 3 * w * 2 ^ K + 2 ^ K + K + 1) * 16 ≤ 2 ^ Z) (hB3 : 3 ≤ BB)
    {Q : List ℤ → Mem → Prop} (hQ : ∀ xs m, Q xs m → NodeQ b w aR aZ K row as xs m) :
    IsTwin nodeB 34 (fun ys m => ∃ (xs : List ℤ) (t : ℕ), ys = xs ++ [(t : ℤ)] ∧ xs.length = 33 ∧
        t < (xs.getD 32 0).toNat ∧ Q xs m)
      (fun ys _ => selNode b w row as K (ys.getD 10 0).toNat ((ys.getD 33 0).toNat / w)
        ((ys.getD 33 0).toNat % w)) (fun _ => 59) (fun _ => BB) := by
  refine TW5.ofFits (by simp [nodeB, TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp only [nodeB, TW5.outs, LProg.lmax, Atom.lmax]; simp; omega)
  all_goals
    first
    | (rintro ys m - ⟨xs, t, rfl, hxl, ht, hq⟩)
    | (rintro Z ys m - ⟨xs, t, rfl, hxl, ht, hq⟩ hB - hM h1 -)
  all_goals
    obtain ⟨aP, L, hL, f0, f1, f2, f3, f4, f7, f10, f15, f25, f31, f32, hR, hZ, hP⟩ := hQ xs m hq
    rw [f32, Int.toNat_natCast] at ht
    have g0 : ∀ l, (xs ++ l).getD 0 0 = b := fun l => by rw [getD_pre' _ _ (by omega), f0]
    have g1 : ∀ l, (xs ++ l).getD 1 0 = w := fun l => by rw [getD_pre' _ _ (by omega), f1]
    have g2 : ∀ l, (xs ++ l).getD 2 0 = aR := fun l => by rw [getD_pre' _ _ (by omega), f2]
    have g3 : ∀ l, (xs ++ l).getD 3 0 = aZ := fun l => by rw [getD_pre' _ _ (by omega), f3]
    have g4 : ∀ l, (xs ++ l).getD 4 0 = K := fun l => by rw [getD_pre' _ _ (by omega), f4]
    have g7 : ∀ l, (xs ++ l).getD 7 0 = aP := fun l => by rw [getD_pre' _ _ (by omega), f7]
    have g10 : ∀ l, (xs ++ l).getD 10 0 = L := fun l => by rw [getD_pre' _ _ (by omega), f10]
    have g15 : ∀ l, (xs ++ l).getD 15 0 = (pcB K L : ℕ) := fun l => by rw [getD_pre' _ _ (by omega), f15]
    have g25 : ∀ l, (xs ++ l).getD 25 0 = (brB K L : ℕ) := fun l => by rw [getD_pre' _ _ (by omega), f25]
    have g31 : ∀ l, (xs ++ l).getD 31 0 = (brB K (L - 1) : ℕ) := fun l => by
      rw [getD_pre' _ _ (by omega), f31]
    obtain ⟨s, hs⟩ : ∃ s, s = t / w := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = t % w := ⟨_, rfl⟩
    have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
    have hsT : s < tOB K L := hs ▸ Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hjw : j < w := hj ▸ Nat.mod_lt _ hw
    have hsK : s < K := lt_of_lt_of_le hsT (tO_le K L)
    have hpc := pc_le K L hL
    have e1 : (t : ℤ) / (w : ℤ) = (s : ℤ) := by rw [hs, Int.natCast_div]
    have e2 : (t : ℤ) % (w : ℤ) = (j : ℤ) := by rw [hj, Int.natCast_mod]
    obtain ⟨idx, hidx⟩ : ∃ idx, idx = L - pcB K L + s := ⟨_, rfl⟩
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = b + 3 * w * idx + 3 * j := ⟨_, rfl⟩
    have e36 : (L : ℤ) - ((pcB K L : ℕ) : ℤ) = ((L - pcB K L : ℕ) : ℤ) := by omega
    have e37 : ((L - pcB K L : ℕ) : ℤ) + (s : ℤ) = (idx : ℤ) := by rw [hidx]; push_cast; ring
    have e38 : (w : ℤ) * 3 = ((3 * w : ℕ) : ℤ) := by push_cast; ring
    have e39 : ((3 * w : ℕ) : ℤ) * (idx : ℤ) = ((3 * w * idx : ℕ) : ℤ) := by push_cast; ring
    have e40 : (b : ℤ) + ((3 * w * idx : ℕ) : ℤ) + (j : ℤ) * 3 = (kk : ℤ) := by rw [hkk]; push_cast; ring
    have e44 : (aZ : ℤ) + (K : ℤ) - 1 - (s : ℤ) = ((aZ + (K - 1 - s) : ℕ) : ℤ) := by omega
    have e50 : (w : ℤ) * ((brB K L : ℕ) : ℤ) = ((brB K L * w : ℕ) : ℤ) := by push_cast; ring
    have e52 : (aR : ℤ) + ((brB K L * w : ℕ) : ℤ) + (j : ℤ) = ((aR + (brB K L * w + j) : ℕ) : ℤ) := by
      push_cast; ring
    have e54 : (w : ℤ) * ((brB K (L - 1) : ℕ) : ℤ) = ((brB K (L - 1) * w : ℕ) : ℤ) := by push_cast; ring
    have e56 : (aR : ℤ) + ((brB K (L - 1) * w : ℕ) : ℤ) + (j : ℤ) =
        ((aR + (brB K (L - 1) * w + j) : ℕ) : ℤ) := by push_cast; ring
    have e60 : ((3 * w : ℕ) : ℤ) * ((2 ^ s : ℕ) : ℤ) = ((3 * w * 2 ^ s : ℕ) : ℤ) := by push_cast; ring
    obtain ⟨hsel, hselL⟩ : m.heap.getD (aZ + (K - 1 - s)) 0 = ((as.getD (K - 1 - s) 0 : ℕ) : ℤ) ∧
        aZ + (K - 1 - s) < m.heap.length :=
      ⟨TW5.heapAt_encL hZ (by omega), TW5.heapAt_encL_lt hZ (by omega)⟩
    obtain ⟨hPs, hPsL⟩ := pows_read hP (i := s) (by omega)
    obtain ⟨hxr, hxrL⟩ := rows_read hR hrow (br_lt K L) hjw
    obtain ⟨hyr, hyrL⟩ := rows_read hR hrow (br_lt K (L - 1)) hjw
    have e43 : (kk : ℤ) + 1 = ((kk + 1 : ℕ) : ℤ) := by push_cast; ring
    have hX : (if (s : ℤ) = 0 then (1 : ℤ) else 0) * ((((row (brB K L)).getD j 0) : ℕ) : ℤ) +
        (1 - (if (s : ℤ) = 0 then (1 : ℤ) else 0)) * ((kk : ℤ) - ((3 * w : ℕ) : ℤ) + 2) =
        (((tabX b w row K L s).getD j 0 : ℕ) : ℤ) := by
      unfold tabX
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; simp
      · have hs0 : (s : ℤ) ≠ 0 := by omega
        have hs0' : s ≠ 0 := by omega
        have hi1 : ((idx - 1 : ℕ) : ℤ) = (idx : ℤ) - 1 := by omega
        simp only [hs0, hs0', ↓reduceIte, zero_mul, sub_zero, one_mul, zero_add]
        rw [List.getD_eq_getElem _ _ (by simpa using hjw), List.getElem_map, List.getElem_range, ← hidx, hkk]
        push_cast [hi1]; ring
    have hY : (if (s : ℤ) = 0 then (1 : ℤ) else 0) * ((((row (brB K (L - 1))).getD j 0) : ℕ) : ℤ) +
        (1 - (if (s : ℤ) = 0 then (1 : ℤ) else 0)) * ((kk : ℤ) - ((3 * w * 2 ^ s : ℕ) : ℤ) + 2) =
        (((tabY b w row K L s).getD j 0 : ℕ) : ℤ) := by
      unfold tabY
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; simp
      · have hs0 : (s : ℤ) ≠ 0 := by omega
        have hs0' : s ≠ 0 := by omega
        have hle := left_le K L s h0 hsT hL
        have hi1 : ((idx - 2 ^ s : ℕ) : ℤ) = (idx : ℤ) - ((2 ^ s : ℕ) : ℤ) := by rw [hidx]; omega
        simp only [hs0, hs0', ↓reduceIte, zero_mul, sub_zero, one_mul, zero_add]
        rw [List.getD_eq_getElem _ _ (by simpa using hjw), List.getElem_map, List.getElem_range, ← hidx, hkk]
        push_cast [hi1]; ring
  · simp only [nodeB, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      List.getD_append_right, hxl, Nat.reduceSub, Nat.reduceLeDiff, List.getD_cons_succ,
      List.getD_cons_zero, g0, g1, g2, g3, g4, g7, g10, g15, g25, g31, e1, e2, e36, e37, e38, e39, e40, e43, e44,
      Int.toNat_natCast, hsel, TW5.toNat_cast_add, hPs, e50, e52, hxr, e54, e56, hyr, e60, hX, hY,
      TW5.outs_run, List.map_cons, List.map_nil, selNode, ← hs, ← hj]
    rw [hkk, hidx]
  · simp [nodeB, LProg.work, TW5.outs_work]
  · clear hX hY
    have h16 := hBB Z hB
    have hHL := hM.2.2.2
    have htK : tOB K L * w ≤ K * w := Nat.mul_le_mul_right _ (tO_le K L)
    have hKw : K * w ≤ 2 ^ K * w := Nat.mul_le_mul_right _ (le_of_lt Nat.lt_two_pow_self)
    have hw2 : w ≤ 2 ^ K * w := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    have e3 : 3 * w * 2 ^ K = 3 * (2 ^ K * w) := by ring
    have hst : s ≤ t := by rw [hs]; exact Nat.div_le_self _ _
    have hidxB : 3 * w * idx ≤ 3 * (2 ^ K * w) + 3 * (K * w) := by
      calc 3 * w * idx ≤ 3 * w * (2 ^ K + K) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hkkB : kk ≤ b + 3 * (2 ^ K * w) + 3 * (K * w) + 3 * w := by rw [hkk]; omega
    have hidx2 : idx ≤ 2 ^ K + K := by rw [hidx]; omega
    have hK2 : K < 2 ^ K := Nat.lt_two_pow_self
    have hZl : aZ + K ≤ m.heap.length := by have := hZ.1; simp [encL, hK] at this; omega
    have h2s : 3 * w * 2 ^ s ≤ 3 * (2 ^ K * w) := by
      rw [← e3]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hxB : (row (brB K L)).getD j 0 < 2 ^ Z := by
      have := heap_lt hM hxrL; rw [hxr] at this; simpa using this
    have hyB : (row (brB K (L - 1))).getD j 0 < 2 ^ Z := by
      have := heap_lt hM hyrL; rw [hyr] at this; simpa using this
    clear hs hj hidx hkk
    simp only [nodeB, LProg.Fits, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      List.getD_append_right, hxl, Nat.reduceSub, Nat.reduceLeDiff, List.getD_cons_succ,
      List.getD_cons_zero, g0, g1, g2, g3, g4, g7, g10, g15, g25, g31, e1, e2, e36, e37, e38, e39, e40, e43, e44,
      Int.toNat_natCast, hsel, TW5.toNat_cast_add, hPs, e50, e52, hxr, e54, e56, hyr, e60]
    clear e1 e2 e36 e37 e38 e39 e40 e43 e44 e50 e52 e54 e56 e60 g0 g1 g2 g3 g4 g7 g10 g15 g25 g31 f0 f1 f2 f3
      f4 f7 f10 f15 f25 f31 f32 hsel hPs hxr hyr hq hR hZ hP
    split_ifs
    all_goals
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, TW5.outs_fits _ _ _ (by simp; omega)⟩
    all_goals omega

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
