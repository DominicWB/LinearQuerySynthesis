import LinearQuerySynthesis.Exec.RowCost
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top11
set_option autoImplicit false

/-! Supporting definitions and lemmas (`size_add_le'`, `size_poly`, `payCap_size`, `preCount_size'`, `esSize`, `paySize`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

/-! ## Bit lengths -/

theorem size_add_le' (u v : ℕ) : (u + v).size ≤ max u.size v.size + 1 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Exec.size_add_le, *]

theorem size_poly {x K j n : ℕ} (hn : 1 ≤ n) (h : x ≤ K * n ^ j) : x.size ≤ (K + j) * n := by
  rw [Nat.size_le]
  have h1 : n ^ j ≤ 2 ^ (n * j) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le j
  have h2 : 0 < 2 ^ (n * j) := Nat.two_pow_pos _
  have h3 : K < 2 ^ K := Nat.lt_two_pow_self
  have h4 : x < 2 ^ K * 2 ^ (n * j) :=
    lt_of_le_of_lt (le_trans h (Nat.mul_le_mul_left K h1)) (Nat.mul_lt_mul_of_pos_right h3 h2)
  rw [← pow_add] at h4
  exact lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

theorem payCap_size (W a Q B : ℕ) : (payCap W a Q B).size ≤ W + 10 * a + Q.size + B.size + 2 := by
  unfold payCap
  rw [Nat.size_le]
  have hQ := Nat.lt_size_self Q
  have hB := Nat.lt_size_self B
  have e1 : 2 ^ Q.size ≤ 2 ^ (Q.size + B.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ B.size ≤ 2 ^ (Q.size + B.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : Q + B + 2 ≤ 2 ^ (Q.size + B.size + 1) := by rw [pow_succ]; omega
  have h2 : 2 ^ (5 * a) * (Q + B + 2) ≤ 2 ^ (5 * a + (Q.size + B.size + 1)) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ h1
  have h3 : W + 5 * a < 2 ^ (W + 5 * a) := Nat.lt_two_pow_self
  have h4 : 2 ^ (5 * a + (Q.size + B.size + 1)) ≤ 2 ^ (W + 10 * a + Q.size + B.size + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (W + 5 * a) ≤ 2 ^ (W + 10 * a + Q.size + B.size + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show W + 10 * a + Q.size + B.size + 2 = (W + 10 * a + Q.size + B.size + 1) + 1 by omega, pow_succ]
  omega

/-! ## Program sizes -/

theorem preCount_size' (W k : ℕ) : (RecordTerminalIndex.preCount W k).size = 5 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [RecordTerminalIndex.preCount, RecordTerminalIndex.boundary, WExp.size_geZ, WExp.size, ih]; omega

theorem esSize (W d Q : ℕ) : letsSize (RecordTerminalIndex.es W d Q) = 5 * d + 43 := by
  have h : letsSize (RecordTerminalIndex.es W d Q) = 5 * d + 1 + 42 := by
    conv_lhs => simp [letsSize, RecordTerminalIndex.es, preCount_size', RecordTerminalIndex.enable,
      RecordTerminalIndex.secondIndex, RecordTerminalIndex.evenFlag, RecordTerminalIndex.small,
      RecordTerminalIndex.half, WExp.size_geZ, WExp.size]
  omega

theorem paySize (W a Q B : ℕ) : letsSize [RecordTerminalPayload.payload W a Q B] = 48 := by
  conv_lhs => simp [letsSize, RecordTerminalPayload.payload, RecordTerminalPayload.remE, RecordTerminalPayload.sat,
    WExp.divE, WExp.size_geZ, WExp.size]

theorem LG_le (d a Q : ℕ) : (RecordTerminalIndex.gates d a Q).length ≤ 2 + 6 * Idx.W d a ^ 2 * (5 * d + 43) := by
  have h := wcirc_len_le (Idx.W d a) (d + 3) (letsProg (d + 3) (RecordTerminalIndex.es (Idx.W d a) d Q))
  rw [letsProg_length (es_ok _ d Q), esSize] at h
  exact h

theorem Lc_le (a Q B : ℕ) :
    (RecordTerminalPayload.code a Q B).length ≤ 2 + 6 * RecordTerminalPayload.width a ^ 2 * 48 := by
  have h := wcirc_len_le (RecordTerminalPayload.width a) 3
    (letsProg 3 [RecordTerminalPayload.payload (RecordTerminalPayload.width a) a Q B])
  rw [letsProg_length (pay_ok _ a Q B), paySize] at h
  exact h

theorem W_eq (a : ℕ) : RecordTerminalPayload.width a = 1000 * a + 604 := by
  unfold RecordTerminalPayload.width; ring

theorem Wp_eq (d a : ℕ) : Idx.W d a = 40 * a + 82 := by
  unfold Idx.W RecordTerminalIndex.width; ring

/-! ## Bounds in the size `s0` of the parameters -/

/-- The size of the connector's parameters that its work and its numbers depend on. -/
def s0 (d a Q B K₁ K₂ : ℕ) : ℕ := d + a + Q.size + B.size + K₁ + K₂ + 1

section Bounds

variable (d a Q B K₁ K₂ base : ℕ)

theorem s0_ge : 1 ≤ s0 d a Q B K₁ K₂ ∧ d + 1 ≤ s0 d a Q B K₁ K₂ ∧ a + 1 ≤ s0 d a Q B K₁ K₂ ∧
    K₁ + K₂ + 1 ≤ s0 d a Q B K₁ K₂ ∧ Q.size + B.size + 1 ≤ s0 d a Q B K₁ K₂ := by
  unfold s0; omega

theorem pows (n : ℕ) (h : 1 ≤ n) : n ≤ n ^ 2 ∧ n ^ 2 ≤ n ^ 3 ∧ n ^ 3 ≤ n ^ 4 ∧ 1 ≤ n := by
  refine ⟨?_, Nat.pow_le_pow_right h (by norm_num), Nat.pow_le_pow_right h (by norm_num), h⟩
  calc n = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ 2 := Nat.pow_le_pow_right h (by norm_num)

theorem LG_le3 : (RecordTerminalIndex.gates d a Q).length ≤ 2 ^ 23 * s0 d a Q B K₁ K₂ ^ 3 := by
  obtain ⟨h1, hd, ha, -, -⟩ := s0_ge d a Q B K₁ K₂
  have e1 : 6 * Idx.W d a ^ 2 * (5 * d + 43) ≤ 6 * (122 * s0 d a Q B K₁ K₂) ^ 2 * (48 * s0 d a Q B K₁ K₂) := by
    rw [Wp_eq]; gcongr <;> omega
  have e2 : 6 * (122 * s0 d a Q B K₁ K₂) ^ 2 * (48 * s0 d a Q B K₁ K₂) = 4286592 * s0 d a Q B K₁ K₂ ^ 3 := by ring
  have e4 : 1 ≤ s0 d a Q B K₁ K₂ ^ 3 := Nat.one_le_pow _ _ h1
  have := LG_le d a Q
  omega

theorem Lc_le2 : (RecordTerminalPayload.code a Q B).length ≤ 2 ^ 30 * s0 d a Q B K₁ K₂ ^ 2 := by
  obtain ⟨h1, -, ha, -, -⟩ := s0_ge d a Q B K₁ K₂
  have e1 : 6 * RecordTerminalPayload.width a ^ 2 * 48 ≤ 6 * (1605 * s0 d a Q B K₁ K₂) ^ 2 * 48 := by
    rw [W_eq]; gcongr; omega
  have e2 : 6 * (1605 * s0 d a Q B K₁ K₂) ^ 2 * 48 = 741895200 * s0 d a Q B K₁ K₂ ^ 2 := by ring
  have e4 : 1 ≤ s0 d a Q B K₁ K₂ ^ 2 := Nat.one_le_pow _ _ h1
  have := Lc_le a Q B
  omega

theorem cost_le2 : RecordTerminalBatch.cost a Q B ≤ 2 ^ 31 * s0 d a Q B K₁ K₂ ^ 2 := by
  obtain ⟨h1, -, ha, -, -⟩ := s0_ge d a Q B K₁ K₂
  obtain ⟨p1, -, -, -⟩ := pows (s0 d a Q B K₁ K₂) h1
  have := Lc_le2 d a Q B K₁ K₂
  have hW := W_eq a
  unfold RecordTerminalBatch.cost
  omega

/-- Every number of the connector, apart from `base`, is at most `2^34 s0^4`. -/
theorem nPre_le : nPre d a Q base ≤ base + 2 ^ 24 * s0 d a Q B K₁ K₂ ^ 4 := by
  obtain ⟨h1, hd, ha, -, -⟩ := s0_ge d a Q B K₁ K₂
  obtain ⟨p1, p2, p3, -⟩ := pows (s0 d a Q B K₁ K₂) h1
  have := LG_le3 d a Q B K₁ K₂
  have e1 : (d + 3) * Idx.W d a ≤ (3 * s0 d a Q B K₁ K₂) * (122 * s0 d a Q B K₁ K₂) := by
    rw [Wp_eq]; gcongr <;> omega
  have e2 : (3 * s0 d a Q B K₁ K₂) * (122 * s0 d a Q B K₁ K₂) = 366 * s0 d a Q B K₁ K₂ ^ 2 := by ring
  have hW := W_eq a
  unfold nPre
  omega

theorem dcost_le : (d + 1) * RecordTerminalBatch.cost a Q B ≤ 2 ^ 31 * s0 d a Q B K₁ K₂ ^ 3 := by
  obtain ⟨h1, hd, -, -, -⟩ := s0_ge d a Q B K₁ K₂
  calc (d + 1) * RecordTerminalBatch.cost a Q B ≤ s0 d a Q B K₁ K₂ * (2 ^ 31 * s0 d a Q B K₁ K₂ ^ 2) :=
        Nat.mul_le_mul hd (cost_le2 d a Q B K₁ K₂)
    _ = 2 ^ 31 * s0 d a Q B K₁ K₂ ^ 3 := by ring

theorem cT_le : cT d a Q B base ≤ base + 2 ^ 32 * s0 d a Q B K₁ K₂ ^ 4 := by
  obtain ⟨h1, -, -, -, -⟩ := s0_ge d a Q B K₁ K₂
  obtain ⟨p1, p2, p3, -⟩ := pows (s0 d a Q B K₁ K₂) h1
  have := nPre_le d a Q B K₁ K₂ base
  have := dcost_le d a Q B K₁ K₂
  unfold cT
  omega

theorem nPre2_le : nPre2 d a Q B K₁ base ≤ base + 2 ^ 33 * s0 d a Q B K₁ K₂ ^ 4 := by
  obtain ⟨h1, hd, ha, hK, -⟩ := s0_ge d a Q B K₁ K₂
  obtain ⟨p1, p2, p3, -⟩ := pows (s0 d a Q B K₁ K₂) h1
  have := cT_le d a Q B K₁ K₂ base
  have e : nPre2 d a Q B K₁ base = cT d a Q B base + 5 * a + d + K₁ + 1 := by unfold nPre2 cT; ring
  omega

theorem yTail_le : yTail d a Q B K₁ K₂ base ≤ base + 2 ^ 33 * s0 d a Q B K₁ K₂ ^ 4 := by
  obtain ⟨h1, hd, ha, hK, -⟩ := s0_ge d a Q B K₁ K₂
  obtain ⟨p1, p2, p3, -⟩ := pows (s0 d a Q B K₁ K₂) h1
  have := cT_le d a Q B K₁ K₂ base
  have hP := pow_hI d a
  have hw := wq_le a K₁ K₂
  have e1 : 9 * wq a K₁ K₂ * 2 ^ hI d a ≤ 9 * s0 d a Q B K₁ K₂ * (2 * s0 d a Q B K₁ K₂) := by
    gcongr <;> omega
  have e2 : 9 * s0 d a Q B K₁ K₂ * (2 * s0 d a Q B K₁ K₂) = 18 * s0 d a Q B K₁ K₂ ^ 2 := by ring
  unfold yTail
  omega

theorem rowCap_le (z o : ℕ) : rowCap d (nPre d a Q base + 1) (RecordTerminalBatch.cost a Q B)
    (RecordTerminalPayload.width a * 3 + (RecordTerminalPayload.code a Q B).length) z o ≤
      base + 2 ^ 33 * s0 d a Q B K₁ K₂ ^ 4 := by
  obtain ⟨h1, hd, ha, hK, -⟩ := s0_ge d a Q B K₁ K₂
  obtain ⟨p1, p2, p3, -⟩ := pows (s0 d a Q B K₁ K₂) h1
  have := nPre_le d a Q B K₁ K₂ base
  have h2 : d * RecordTerminalBatch.cost a Q B ≤ (d + 1) * RecordTerminalBatch.cost a Q B :=
    Nat.mul_le_mul_right _ (by omega)
  have := dcost_le d a Q B K₁ K₂
  have := Lc_le2 d a Q B K₁ K₂
  have hW := W_eq a
  unfold rowCap
  omega

theorem big_le : nPre2 d a Q B K₁ base + 3 * RecordTerminalPayload.width a +
    (RecordTerminalPayload.code a Q B).length + RecordTerminalPayload.width a + d + 1 ≤
      base + 2 ^ 34 * s0 d a Q B K₁ K₂ ^ 4 := by
  obtain ⟨h1, hd, ha, hK, -⟩ := s0_ge d a Q B K₁ K₂
  obtain ⟨p1, p2, p3, -⟩ := pows (s0 d a Q B K₁ K₂) h1
  have := nPre2_le d a Q B K₁ K₂ base
  have := Lc_le2 d a Q B K₁ K₂
  have hW := W_eq a
  omega

/-- The work of the five pieces, each at most `2^35 s0^4`. -/
theorem works_le :
    a + 1 ≤ 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 ∧
    (d + 3) * (Idx.W d a + 1) ^ 2 + (RecordTerminalIndex.gates d a Q).length + 1 ≤ 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 ∧
    (d + 3) * (Idx.W d a + 1) ^ 3 + (RecordTerminalIndex.gates d a Q).length + 1 ≤ 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 ∧
    (d + 1) * (RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length + 1) +
        ((d + 1) * (Idx.W d a + 1) ^ 2 + (RecordTerminalIndex.gates d a Q).length) +
        (eP d a K₁ + (RecordTerminalPayload.width a + 1) ^ 2 + 1) ≤ 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 ∧
    wTail d a K₁ K₂ + wPre3 d a K₁ K₂ + (eP d a K₁ + (RecordTerminalPayload.width a + 1) ^ 2 + 1) +
        ((d + 1) * (Idx.W d a + 1) ^ 2 + (RecordTerminalIndex.gates d a Q).length) ≤
      2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 := by
  obtain ⟨h1, hd, ha, hK, -⟩ := s0_ge d a Q B K₁ K₂
  obtain ⟨p1, p2, p3, -⟩ := pows (s0 d a Q B K₁ K₂) h1
  set n := s0 d a Q B K₁ K₂ with hn
  have hLG := LG_le3 d a Q B K₁ K₂
  have hLc := Lc_le2 d a Q B K₁ K₂
  rw [← hn] at hLG hLc
  have hW := W_eq a
  have hWp := Wp_eq d a
  have q1 : (d + 3) * (Idx.W d a + 1) ^ 2 ≤ (3 * n) * (123 * n) ^ 2 := by rw [hWp]; gcongr <;> omega
  have q1' : (d + 1) * (Idx.W d a + 1) ^ 2 ≤ (3 * n) * (123 * n) ^ 2 := by rw [hWp]; gcongr <;> omega
  have q2 : (d + 3) * (Idx.W d a + 1) ^ 3 ≤ (3 * n) * (123 * n) ^ 3 := by rw [hWp]; gcongr <;> omega
  have q3 : (d + 5) * (Idx.W d a + 1) ^ 3 ≤ (5 * n) * (123 * n) ^ 3 := by rw [hWp]; gcongr <;> omega
  have q4 : (RecordTerminalPayload.width a + 1) ^ 2 ≤ (1605 * n) ^ 2 := by rw [hW]; gcongr; omega
  have q5 : (RecordTerminalPayload.width a + 1) ^ 3 ≤ (1605 * n) ^ 3 := by rw [hW]; gcongr; omega
  have q6 : (d + 1) * (RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length + 1) ≤
      n * (1605 * n + 2 ^ 30 * n ^ 2 + n) := Nat.mul_le_mul hd (by rw [hW]; omega)
  have q7 : (2 * d + 2) * (K₁ + K₂ + 1) ≤ (2 * n) * n := by gcongr; omega
  have q8 : wTail d a K₁ K₂ ≤ (2 * n) * (3 * n) := by
    unfold wTail
    have := pow_hI d a
    have := hI_le d a
    have := wq_le a K₁ K₂
    gcongr <;> omega
  have r1 : (3 * n) * (123 * n) ^ 2 = 45387 * n ^ 3 := by ring
  have r2 : (3 * n) * (123 * n) ^ 3 = 5582601 * n ^ 4 := by ring
  have r3 : (5 * n) * (123 * n) ^ 3 = 9304335 * n ^ 4 := by ring
  have r4 : (1605 * n) ^ 2 = 2576025 * n ^ 2 := by ring
  have r5 : (1605 * n) ^ 3 = 4134520125 * n ^ 3 := by ring
  have r6 : n * (1605 * n + 2 ^ 30 * n ^ 2 + n) = 1606 * n ^ 2 + 2 ^ 30 * n ^ 3 := by ring
  have r7 : (2 * n) * n = 2 * n ^ 2 := by ring
  have r8 : (2 * n) * (3 * n) = 6 * n ^ 2 := by ring
  have heP : eP d a K₁ ≤ 7 * n := by unfold eP; omega
  have hw3 : wPre3 d a K₁ K₂ ≤ 2 ^ 33 * n ^ 4 := by unfold wPre3; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Bounds

/-- `connSize` with the length `wA` counted by its bit length. -/
def connSizeW (d a Q B K₁ K₂ nT nN wF wA : ℕ) : ℕ := d + a + Q.size + B.size + K₁ + K₂ + nT + nN + wF + wA.size + 1

theorem s0_le_W (d a Q B K₁ K₂ nT nN wF wA : ℕ) : s0 d a Q B K₁ K₂ ≤ connSizeW d a Q B K₁ K₂ nT nN wF wA := by
  unfold s0 connSizeW; omega

theorem connSizeW_le (d a Q B K₁ K₂ nT nN wF wA : ℕ) :
    connSizeW d a Q B K₁ K₂ nT nN wF wA ≤ connSize d a Q B K₁ K₂ nT nN wF wA := by
  have := size_le_self' wA
  unfold connSizeW connSize; omega

/-! ## The connector -/

theorem connector_twinS' : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ : ℕ)
    (Ts Ns : List ℕ) (F A : ℕ → List ℕ) (wF wA aT aN aF aA : ℕ),
    (∀ j ≤ d, (F j).length = wF) → (∀ k < d, (A k).length = wA) →
    IsTwin T 19 (fun xs m => xs = cArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA ∧
        HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns) ∧ HeapAt m aF (encWords (d + 1) F) ∧
        HeapAt m aA (encWords d A))
      (fun _ _ => encCirc (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Ts Ns F A))
      (fun _ => C * s0 d a Q B K₁ K₂ ^ 4)
      (fun _ => (base + C * s0 d a Q B K₁ K₂ ^ 4).size +
        C * s0 d a Q B K₁ K₂) := by
  obtain ⟨TA, CA, hA⟩ := pieceA
  obtain ⟨TB, CB, hB⟩ := pieceB
  obtain ⟨TC, CC, hC⟩ := pieceC
  obtain ⟨TD, CD, hD⟩ := pieceD
  obtain ⟨TE, CE, hE⟩ := pieceE
  obtain ⟨C, hCd⟩ : ∃ C : ℕ, C = 2 ^ 40 * (CA + CB + CC + CD + CE + 1) := ⟨_, rfl⟩
  refine ⟨.seq TA (.seq TB (.seq TC (.seq TD TE))), C,
    fun d a Q B K₁ K₂ base z o q₁ q₂ Ts Ns F A wF wA aT aN aF aA hF hA' => ?_⟩
  have hH := hC_hm d aT aN aF aA Ts Ns F A
  have hM := hH.pin (cArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA)
  refine weakC (seqC hM (hA d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA _ hH) <|
    seqC hM (hB d a Q B K₁ K₂ base z o q₁ q₂ aT aN wF aF wA aA Ts Ns F A hF) <|
    seqC hM (hC d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA _ hH) <|
    seqC hM (hD d a Q B K₁ K₂ base z o q₁ q₂ aT aN wF aF wA aA Ts Ns F A hF hA')
      (hE d a Q B K₁ K₂ base z o q₁ q₂ aT aN wF aF wA aA Ts Ns F A))
    (fun _ _ _ hp => hp) (conn_enc d a Q B K₁ K₂ base z o q₁ q₂ Ts Ns F A).symm ?_ ?_
  · obtain ⟨w1, w2, w3, w4, w5⟩ := works_le d a Q B K₁ K₂
    obtain ⟨h1, -, -, -, -⟩ := s0_ge d a Q B K₁ K₂
    have hS4 : 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 ≤ 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 := le_rfl
    have f1 := Nat.mul_le_mul_left CA (le_trans w1 hS4)
    have f2 := Nat.mul_le_mul_left CB (le_trans w2 hS4)
    have f3 := Nat.mul_le_mul_left CC (le_trans w3 hS4)
    have f4 := Nat.mul_le_mul_left CD (le_trans w4 hS4)
    have f5 := Nat.mul_le_mul_left CE (le_trans w5 hS4)
    have e : C * s0 d a Q B K₁ K₂ ^ 4 =
        32 * (CA * (2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4)) +
        32 * (CB * (2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4)) +
        32 * (CC * (2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4)) +
        32 * (CD * (2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4)) +
        32 * (CE * (2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4)) +
        32 * (2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4) := by
      rw [hCd]; ring
    rw [e]
    omega
  · obtain ⟨h1, hd, ha, hK, hqb⟩ := s0_ge d a Q B K₁ K₂
    obtain ⟨p1, p2, p3, -⟩ := pows (s0 d a Q B K₁ K₂) h1
    obtain ⟨w1, w2, w3, w4, w5⟩ := works_le d a Q B K₁ K₂
    have v1 := nPre_le d a Q B K₁ K₂ base
    have v2 := yTail_le d a Q B K₁ K₂ base
    have v3 := rowCap_le d a Q B K₁ K₂ base z o
    have v4 := nPre2_le d a Q B K₁ K₂ base
    have v5 := big_le d a Q B K₁ K₂ base
    have hW := W_eq a
    have hWp := Wp_eq d a
    have hpc := payCap_size (RecordTerminalPayload.width a) a Q B
    have hn4 : 2 ^ 34 * s0 d a Q B K₁ K₂ ^ 4 ≤ C * s0 d a Q B K₁ K₂ ^ 4 := by
      rw [hCd]
      exact Nat.mul_le_mul_right _ (by omega)
    -- the numbers that contain `base`
    have z0 := size_mono (show base ≤ base + C * s0 d a Q B K₁ K₂ ^ 4 by omega)
    have z1 := size_mono (show nPre d a Q base ≤ base + C * s0 d a Q B K₁ K₂ ^ 4 by
      omega)
    have z2 := size_mono (show yTail d a Q B K₁ K₂ base ≤
      base + C * s0 d a Q B K₁ K₂ ^ 4 by omega)
    have z3 := size_mono (show rowCap d (nPre d a Q base + 1) (RecordTerminalBatch.cost a Q B)
      (RecordTerminalPayload.width a * 3 + (RecordTerminalPayload.code a Q B).length) z o ≤
      base + C * s0 d a Q B K₁ K₂ ^ 4 by omega)
    have z4 := size_mono (show nPre2 d a Q B K₁ base ≤
      base + C * s0 d a Q B K₁ K₂ ^ 4 by omega)
    have z5' := size_mono (show nPre2 d a Q B K₁ base + 3 * RecordTerminalPayload.width a +
      (RecordTerminalPayload.code a Q B).length + RecordTerminalPayload.width a + d + 1 ≤
      base + C * s0 d a Q B K₁ K₂ ^ 4 by omega)
    have z5 : (nPre2 d a Q B K₁ base + 3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length +
        base + RecordTerminalPayload.width a + d + 1).size ≤
        (base + C * s0 d a Q B K₁ K₂ ^ 4).size + 1 := by
      have e : nPre2 d a Q B K₁ base + 3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length +
          base + RecordTerminalPayload.width a + d + 1 = base + (nPre2 d a Q B K₁ base +
          3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length +
          RecordTerminalPayload.width a + d + 1) := by ring
      rw [e]
      have := size_add_le' base (nPre2 d a Q B K₁ base + 3 * RecordTerminalPayload.width a +
        (RecordTerminalPayload.code a Q B).length + RecordTerminalPayload.width a + d + 1)
      omega
    -- the numbers linear in `s0`
    have l1 : (2 * d + 3).size ≤ 3 * s0 d a Q B K₁ K₂ := le_trans (size_le_self' _) (by omega)
    have l2 : (d + 1).size ≤ s0 d a Q B K₁ K₂ := le_trans (size_le_self' _) hd
    have l3 : (K₁ + K₂ + d + 5).size ≤ 5 * s0 d a Q B K₁ K₂ := le_trans (size_le_self' _) (by omega)
    have l4 : (payCap (RecordTerminalPayload.width a) a Q B).size ≤ 2048 * s0 d a Q B K₁ K₂ := by omega
    have l5 : eP d a K₁ ≤ 7 * s0 d a Q B K₁ K₂ := by unfold eP; omega
    have hP4 : (d + 3) * Idx.W d a ≤ (d + 3) * (Idx.W d a + 1) ^ 3 := by
      apply Nat.mul_le_mul_left
      calc Idx.W d a ≤ (Idx.W d a + 1) ^ 1 := by rw [pow_one]; omega
        _ ≤ (Idx.W d a + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have l6 := size_poly (K := (CC + 1) * 2 ^ 35) (j := 4) h1 (x := (d + 3) * Idx.W d a +
      CC * ((d + 3) * (Idx.W d a + 1) ^ 3)) (by
        have := Nat.mul_le_mul_left CC (show (d + 3) * (Idx.W d a + 1) ^ 3 ≤ 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 by omega)
        have e : (CC + 1) * 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 =
          CC * (2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4) + 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 := by ring
        omega)
    have hw3 : wPre3 d a K₁ K₂ ≤ 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 := by omega
    have hEw := Nat.mul_le_mul_left CE hw3
    have eE : (CE + 1) * 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 =
        CE * (2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4) + 2 ^ 35 * s0 d a Q B K₁ K₂ ^ 4 := by ring
    have l7 := size_poly (K := (CE + 1) * 2 ^ 35) (j := 4) h1 (x := (d + 3) * Idx.W d a +
      CE * wPre3 d a K₁ K₂) (by omega)
    have l8 := size_poly (K := (CE + 1) * 2 ^ 35) (j := 4) h1 (x := 3 * RecordTerminalPayload.width a +
      CE * wPre3 d a K₁ K₂) (by omega)
    have e6 : ((CC + 1) * 2 ^ 35 + 4) * s0 d a Q B K₁ K₂ =
        2 ^ 35 * (CC * s0 d a Q B K₁ K₂) + (2 ^ 35 + 4) * s0 d a Q B K₁ K₂ := by ring
    have e7 : ((CE + 1) * 2 ^ 35 + 4) * s0 d a Q B K₁ K₂ =
        2 ^ 35 * (CE * s0 d a Q B K₁ K₂) + (2 ^ 35 + 4) * s0 d a Q B K₁ K₂ := by ring
    rw [e6] at l6
    rw [e7] at l7 l8
    have k1 := Nat.mul_le_mul_right (s0 d a Q B K₁ K₂) (show CA ≤ CA + CB + CC + CD + CE + 1 by omega)
    have k2 := Nat.mul_le_mul_right (s0 d a Q B K₁ K₂) (show CB ≤ CA + CB + CC + CD + CE + 1 by omega)
    have k3 := Nat.mul_le_mul_right (s0 d a Q B K₁ K₂) (show CC ≤ CA + CB + CC + CD + CE + 1 by omega)
    have k4 := Nat.mul_le_mul_right (s0 d a Q B K₁ K₂) (show CD ≤ CA + CB + CC + CD + CE + 1 by omega)
    have k5 := Nat.mul_le_mul_right (s0 d a Q B K₁ K₂) (show CE ≤ CA + CB + CC + CD + CE + 1 by omega)
    have k6 := Nat.mul_le_mul_right (s0 d a Q B K₁ K₂) (show 1 ≤ CA + CB + CC + CD + CE + 1 by omega)
    have c1 := Nat.le_mul_of_pos_right CA h1
    have c2 := Nat.le_mul_of_pos_right CB h1
    have c3 := Nat.le_mul_of_pos_right CC h1
    have c4 := Nat.le_mul_of_pos_right CD h1
    have c5 := Nat.le_mul_of_pos_right CE h1
    have hCSW : 2 ^ 40 * ((CA + CB + CC + CD + CE + 1) * s0 d a Q B K₁ K₂) ≤
        C * s0 d a Q B K₁ K₂ := by
      rw [hCd]; exact le_of_eq (by ring)
    simp only [max_le_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega


/-- The connector with the fit term `C * connSizeW`, from `connector_twinS'`. -/
theorem connector_twinW' : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ : ℕ)
    (Ts Ns : List ℕ) (F A : ℕ → List ℕ) (wF wA aT aN aF aA : ℕ),
    (∀ j ≤ d, (F j).length = wF) → (∀ k < d, (A k).length = wA) →
    IsTwin T 19 (fun xs m => xs = cArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA ∧
        HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns) ∧ HeapAt m aF (encWords (d + 1) F) ∧
        HeapAt m aA (encWords d A))
      (fun _ _ => encCirc (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Ts Ns F A))
      (fun _ => C * (connSize d a Q B K₁ K₂ Ts.length Ns.length wF wA) ^ 6)
      (fun _ => (base + C * (connSize d a Q B K₁ K₂ Ts.length Ns.length wF wA) ^ 6).size +
        C * connSizeW d a Q B K₁ K₂ Ts.length Ns.length wF wA) := by
  obtain ⟨T, C, h⟩ := connector_twinS'
  refine ⟨T, C, fun d a Q B K₁ K₂ base z o q₁ q₂ Ts Ns F A wF wA aT aN aF aA hF hA => ?_⟩
  have hnW := s0_le_W d a Q B K₁ K₂ Ts.length Ns.length wF wA
  have hWS := connSizeW_le d a Q B K₁ K₂ Ts.length Ns.length wF wA
  have h1 := (s0_ge d a Q B K₁ K₂).1
  have h4 : C * s0 d a Q B K₁ K₂ ^ 4 ≤ C * connSize d a Q B K₁ K₂ Ts.length Ns.length wF wA ^ 6 :=
    Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (le_trans hnW hWS) 4)
      (Nat.pow_le_pow_right (by omega) (by norm_num)))
  exact weakC (h d a Q B K₁ K₂ base z o q₁ q₂ Ts Ns F A wF wA aT aN aF aA hF hA) (fun _ _ _ hp => hp) rfl h4
    (Nat.add_le_add (size_mono (Nat.add_le_add_left h4 _)) (Nat.mul_le_mul_left _ hnW))

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
