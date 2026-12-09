import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Select
set_option autoImplicit false

/-!
Leaves `L < 2^K` in post-order (left subtree first); leaf `L` closes `tOB K L` internal nodes (its
trailing ones); node `s` of leaf `L` is the `(L - pcB K L + s)`-th node; leaf `L` holds row `brB K L`
(the bit reversal of `L`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open SLC

/-! ## Bits -/

/-- Bit `d` of `L`. -/
def bitB (L d : ℕ) : ℕ := L / 2 ^ d % 2

/-- The ones among the low `K` bits. -/
def pcB (K L : ℕ) : ℕ := ∑ d ∈ Finset.range K, bitB L d

/-- The trailing ones among the low `K` bits: the `d < K` with `2^(d+1) ∣ L + 1`. -/
def tOB (K L : ℕ) : ℕ := ∑ d ∈ Finset.range K, if (L + 1) % 2 ^ (d + 1) = 0 then 1 else 0

/-- The low `K` bits of `L` reversed. -/
def brB (K L : ℕ) : ℕ := ∑ d ∈ Finset.range K, bitB L d * 2 ^ (K - 1 - d)

theorem bit_le_one (L d : ℕ) : bitB L d ≤ 1 := by unfold bitB; omega

theorem bit_hi {L K : ℕ} (h : L < 2 ^ K) : bitB L K = 0 := by simp [bitB, Nat.div_eq_of_lt h]

theorem pow_split {K d : ℕ} (hd : d < K) : 2 ^ K = 2 ^ d * (2 * 2 ^ (K - d - 1)) := by
  rw [← pow_succ', ← pow_add]; congr 1; omega

theorem bit_lo {K L d : ℕ} (hd : d < K) : bitB (2 ^ K + L) d = bitB L d := by
  unfold bitB
  rw [pow_split hd, Nat.mul_add_div (by positivity), Nat.mul_add_mod]

theorem bit_top {K L : ℕ} (h : L < 2 ^ K) : bitB (2 ^ K + L) K = 1 := by
  unfold bitB
  rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt h]

theorem pc_lo {K L : ℕ} (h : L < 2 ^ K) : pcB (K + 1) L = pcB K L := by
  unfold pcB; rw [Finset.sum_range_succ, bit_hi h, Nat.add_zero]

theorem pc_hi {K L : ℕ} (h : L < 2 ^ K) : pcB (K + 1) (2 ^ K + L) = pcB K L + 1 := by
  unfold pcB
  rw [Finset.sum_range_succ, bit_top h]
  congr 1
  exact Finset.sum_congr rfl (fun d hd => bit_lo (Finset.mem_range.1 hd))

theorem br_lo {K L : ℕ} (h : L < 2 ^ K) : brB (K + 1) L = 2 * brB K L := by
  unfold brB
  rw [Finset.sum_range_succ, bit_hi h, Nat.zero_mul, Nat.add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.mem_range] at hd
  rw [show K + 1 - 1 - d = (K - 1 - d) + 1 by omega, pow_succ]; ring

theorem br_hi {K L : ℕ} (h : L < 2 ^ K) : brB (K + 1) (2 ^ K + L) = 2 * brB K L + 1 := by
  unfold brB
  rw [Finset.sum_range_succ, bit_top h, Finset.mul_sum, show K + 1 - 1 - K = 0 by omega, pow_zero]
  congr 1
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.mem_range] at hd
  rw [bit_lo hd, show K + 1 - 1 - d = (K - 1 - d) + 1 by omega, pow_succ]; ring

theorem tO_lo {K L : ℕ} (h : L < 2 ^ K) : tOB (K + 1) L = tOB K L := by
  unfold tOB
  have : ¬ (L + 1) % 2 ^ (K + 1) = 0 := by
    rw [Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]; omega
  rw [Finset.sum_range_succ]
  simp only [this, ↓reduceIte, Nat.add_zero]

theorem tO_hi {K L : ℕ} (h : L < 2 ^ K) :
    tOB (K + 1) (2 ^ K + L) = tOB K L + (if L + 1 = 2 ^ K then 1 else 0) := by
  unfold tOB
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Finset.mem_range] at hd
    have e : 2 ^ K + L + 1 = 2 ^ (d + 1) * 2 ^ (K - d - 1) + (L + 1) := by
      rw [← pow_add, show d + 1 + (K - d - 1) = K by omega]; ring
    rw [e, Nat.mul_add_mod]
  · by_cases hL : L + 1 = 2 ^ K
    · have : (2 ^ K + L + 1) % 2 ^ (K + 1) = 0 := by
        rw [show 2 ^ K + L + 1 = 2 ^ (K + 1) by rw [pow_succ]; omega, Nat.mod_self]
      simp only [this, hL, ↓reduceIte]
    · have : ¬ (2 ^ K + L + 1) % 2 ^ (K + 1) = 0 := by
        rw [Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]; omega
      simp only [this, hL, ↓reduceIte]

theorem tO_le (K L : ℕ) : tOB K L ≤ K := by
  unfold tOB
  calc _ ≤ ∑ d ∈ Finset.range K, 1 := Finset.sum_le_sum (fun d _ => by split_ifs <;> omega)
    _ = K := by simp

theorem pc_le : ∀ (K L : ℕ), L < 2 ^ K → pcB K L ≤ L
  | 0, L, _ => by simp [pcB]
  | K + 1, L, h => by
    by_cases hL : L < 2 ^ K
    · rw [pc_lo hL]; exact pc_le K L hL
    · obtain ⟨L', rfl⟩ : ∃ L', L = 2 ^ K + L' := ⟨L - 2 ^ K, by omega⟩
      have hL' : L' < 2 ^ K := by rw [pow_succ] at h; omega
      rw [pc_hi hL']
      have := pc_le K L' hL'
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      omega

theorem tO_zero (K : ℕ) : tOB K 0 = 0 := by
  unfold tOB
  refine Finset.sum_eq_zero (fun d _ => ?_)
  have : (0 + 1) % 2 ^ (d + 1) = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  simp only [this, one_ne_zero, ↓reduceIte]

theorem ones : ∀ K : ℕ, tOB K (2 ^ K - 1) = K ∧ pcB K (2 ^ K - 1) = K
  | 0 => by simp [tOB, pcB]
  | K + 1 => by
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have e : 2 ^ (K + 1) - 1 = 2 ^ K + (2 ^ K - 1) := by rw [pow_succ]; omega
    obtain ⟨a, b⟩ := ones K
    rw [e, tO_hi (by omega), pc_hi (by omega), a, b]
    simp only [show 2 ^ K - 1 + 1 = 2 ^ K by omega, ↓reduceIte]
    refine ⟨?_, ?_⟩ <;> simp

theorem tO_pos_odd {K L : ℕ} (h : 0 < tOB K L) : L ≠ 0 := by
  rintro rfl; rw [tO_zero] at h; omega

/-- The left child of node `s ≥ 1` lies `2^s` nodes back. -/
theorem left_le : ∀ (K L s : ℕ), 1 ≤ s → s < tOB K L → L < 2 ^ K → 2 ^ s ≤ L - pcB K L + s
  | 0, L, s, _, h, _ => by simp [tOB] at h
  | K + 1, L, s, hs, h, hL => by
    by_cases hlo : L < 2 ^ K
    · rw [tO_lo hlo] at h; rw [pc_lo hlo]; exact left_le K L s hs h hlo
    · obtain ⟨L', rfl⟩ : ∃ L', L = 2 ^ K + L' := ⟨L - 2 ^ K, by omega⟩
      have hL' : L' < 2 ^ K := by rw [pow_succ] at hL; omega
      rw [tO_hi hL'] at h
      rw [pc_hi hL']
      have hp := pc_le K L' hL'
      have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      by_cases hs' : s < tOB K L'
      · have := left_le K L' s hs hs' hL'
        omega
      · have hE : L' + 1 = 2 ^ K := by
          by_contra hne; simp only [hne, ↓reduceIte, Nat.add_zero] at h; omega
        obtain ⟨a, b⟩ := ones K
        have eL : L' = 2 ^ K - 1 := by omega
        rw [eL] at h hs' ⊢
        rw [b]
        simp only [show 2 ^ K - 1 + 1 = 2 ^ K by omega, ↓reduceIte, a] at h
        have hsK : s = K := by rw [a] at hs'; omega
        subst hsK
        have : 2 ≤ 2 ^ s := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
        omega

/-- `2^K - 1` internal nodes. -/
theorem sum_tO : ∀ K : ℕ, ∑ L ∈ Finset.range (2 ^ K), tOB K L = 2 ^ K - 1
  | 0 => by simp [tOB]
  | K + 1 => by
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    have h1 : ∑ L ∈ Finset.range (2 ^ K), tOB (K + 1) L = 2 ^ K - 1 := by
      rw [← sum_tO K]
      exact Finset.sum_congr rfl (fun L hL => tO_lo (Finset.mem_range.1 hL))
    have h2 : ∑ L ∈ Finset.range (2 ^ K), tOB (K + 1) (2 ^ K + L) = 2 ^ K - 1 + 1 := by
      rw [Finset.sum_congr rfl (fun L hL => tO_hi (Finset.mem_range.1 hL)), Finset.sum_add_distrib, sum_tO K]
      congr 1
      have h0 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      have hc : ∀ L ∈ Finset.range (2 ^ K),
          (if L + 1 = 2 ^ K then 1 else 0) = (if 2 ^ K - 1 = L then 1 else 0) := by
        intro L hL
        by_cases h : L + 1 = 2 ^ K
        · simp only [h, show 2 ^ K - 1 = L by omega, ↓reduceIte]
        · simp only [h, show ¬ 2 ^ K - 1 = L by omega, ↓reduceIte]
      rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq]
      simp only [Finset.mem_range, show 2 ^ K - 1 < 2 ^ K by omega, ↓reduceIte]
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    omega

/-! ## The closed form -/

/-- The right input of node `s` of leaf `L`: a row at `s = 0`, else the outputs of node `s - 1`. -/
def tabX (b w : ℕ) (row : ℕ → List ℕ) (K L s : ℕ) : List ℕ :=
  if s = 0 then row (brB K L) else (List.range w).map fun i => b + 3 * w * (L - pcB K L + s - 1) + 2 + 3 * i

/-- The left input of node `s` of leaf `L`: the row of leaf `L - 1` at `s = 0`, else the outputs of the
node `2^s` back. -/
def tabY (b w : ℕ) (row : ℕ → List ℕ) (K L s : ℕ) : List ℕ :=
  if s = 0 then row (brB K (L - 1)) else
    (List.range w).map fun i => b + 3 * w * (L - pcB K L + s - 2 ^ s) + 2 + 3 * i

/-- Node `s` of leaf `L`. -/
def chunk (b w : ℕ) (row : ℕ → List ℕ) (K L s : ℕ) (as : List ℕ) : List Gt :=
  muxW (b + 3 * w * (L - pcB K L + s)) (as.getD (K - 1 - s) 0) (tabX b w row K L s) (tabY b w row K L s)

def tabCF (b w : ℕ) (row : ℕ → List ℕ) (as : List ℕ) : List Gt :=
  (List.range (2 ^ as.length)).flatMap fun L => (List.range (tOB as.length L)).flatMap fun s =>
    chunk b w row as.length L s as

theorem chunk_lo {b w K L s z : ℕ} {zs : List ℕ} {row : ℕ → List ℕ} (hL : L < 2 ^ K) (hs : s < tOB K L) :
    chunk b w row (K + 1) L s (z :: zs) = chunk b w (fun i => row (2 * i)) K L s zs := by
  have hsK : s < K := lt_of_lt_of_le hs (tO_le K L)
  unfold chunk tabX tabY
  rw [pc_lo hL, show K + 1 - 1 - s = (K - 1 - s) + 1 by omega, List.getD_cons_succ, br_lo hL,
    br_lo (show L - 1 < 2 ^ K by omega)]

theorem chunk_hi {b w K L s z : ℕ} {zs : List ℕ} {row : ℕ → List ℕ} (hL : L < 2 ^ K) (hs : s < tOB K L) :
    chunk b w row (K + 1) (2 ^ K + L) s (z :: zs) =
      chunk (b + 3 * w * (2 ^ K - 1)) w (fun i => row (2 * i + 1)) K L s zs := by
  have hsK : s < K := lt_of_lt_of_le hs (tO_le K L)
  have hp := pc_le K L hL
  have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hpos : 2 ^ K + L - (pcB K L + 1) + s = (2 ^ K - 1) + (L - pcB K L + s) := by omega
  unfold chunk tabX tabY
  rw [pc_hi hL, hpos, show K + 1 - 1 - s = (K - 1 - s) + 1 by omega, List.getD_cons_succ]
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0
    have hL1 : L ≠ 0 := tO_pos_odd hs
    simp only [↓reduceIte]
    rw [br_hi hL, show 2 ^ K + L - 1 = 2 ^ K + (L - 1) by omega, br_hi (show L - 1 < 2 ^ K by omega)]
    congr 1; ring
  · have hl := left_le K L s h0 hs hL
    simp only [show s ≠ 0 by omega, ↓reduceIte]
    congr 1
    · ring
    · refine List.map_congr_left (fun i _ => ?_)
      rw [show 2 ^ K - 1 + (L - pcB K L + s) - 1 = (2 ^ K - 1) + (L - pcB K L + s - 1) by omega]; ring
    · refine List.map_congr_left (fun i _ => ?_)
      rw [show 2 ^ K - 1 + (L - pcB K L + s) - 2 ^ s = (2 ^ K - 1) + (L - pcB K L + s - 2 ^ s) by omega]; ring

theorem chunk_root {b w z : ℕ} {zs : List ℕ} {row : ℕ → List ℕ}
    (hrow : ∀ i < 2 ^ (zs.length + 1), (row i).length = w) :
    chunk b w row (zs.length + 1) (2 ^ zs.length + (2 ^ zs.length - 1)) zs.length (z :: zs) =
      muxW (b + 3 * w * (2 ^ zs.length - 1) + 3 * w * (2 ^ zs.length - 1)) z
        (RecordTerminalTable.emit (b + 3 * w * (2 ^ zs.length - 1)) (fun i => row (2 * i + 1)) zs).out
        (RecordTerminalTable.emit b (fun i => row (2 * i)) zs).out := by
  generalize hK : zs.length = K at hrow ⊢
  have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  obtain ⟨-, hpc⟩ := ones K
  have epos : 2 ^ K + (2 ^ K - 1) - (K + 1) + K = (2 ^ K - 1) + (2 ^ K - 1) := by
    have h3 : K < 2 ^ K := Nat.lt_two_pow_self
    generalize 2 ^ K = P at h1 h3 ⊢; omega
  have hrowE : ∀ i < 2 ^ K, (row (2 * i)).length = w := fun i hi => hrow _ (by rw [pow_succ]; omega)
  have hrowO : ∀ i < 2 ^ K, (row (2 * i + 1)).length = w := fun i hi => hrow _ (by rw [pow_succ]; omega)
  unfold chunk tabX tabY
  rw [pc_hi (show 2 ^ K - 1 < 2 ^ K by omega), hpc, show K + 1 - 1 - K = 0 by omega, List.getD_cons_zero,
    epos]
  rw [table_out _ w _ zs (by rw [hK]; exact hrowO), table_out _ w _ zs (by rw [hK]; exact hrowE), hK]
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · have hz : zs = [] := List.eq_nil_of_length_eq_zero (by rw [hK]; exact h0)
    subst hz h0
    simp [brB, bitB]
  · have hz : zs ≠ [] := by intro h; rw [h] at hK; simp at hK; omega
    have h2' : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) h0
    simp only [show K ≠ 0 by omega, hz, ↓reduceIte]
    have h2 : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) h0
    congr 1
    · ring
    · refine List.map_congr_left (fun i _ => ?_)
      rw [show 2 ^ K - 1 + (2 ^ K - 1) - 1 = (2 ^ K - 1) + (2 ^ K - 2) by omega]; ring
    · refine List.map_congr_left (fun i _ => ?_)
      rw [show 2 ^ K - 1 + (2 ^ K - 1) - 2 ^ K = 2 ^ K - 2 by omega]

theorem flatMap_range_last {α : Type} (N : ℕ) (hN : 1 ≤ N) (A R : ℕ → List α) :
    (List.range N).flatMap (fun L => A L ++ if L + 1 = N then R L else []) =
      (List.range N).flatMap A ++ R (N - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hc : ∀ L ∈ List.range M, (A L ++ if L + 1 = M + 1 then R L else []) = A L := by
    intro L hL; rw [List.mem_range] at hL
    simp only [show L + 1 ≠ M + 1 by omega, ↓reduceIte, List.append_nil]
  rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_congr hc]
  simp

theorem flatMap_range_add_ite {α : Type} (t : ℕ) (c : Prop) [Decidable c] (G : ℕ → List α) :
    (List.range (t + if c then 1 else 0)).flatMap G = (List.range t).flatMap G ++ if c then G t else [] := by
  by_cases h : c
  · simp [h, List.range_succ, List.flatMap_append]
  · simp [h]

theorem emit_cf (w : ℕ) (as : List ℕ) : ∀ (b : ℕ) (row : ℕ → List ℕ), (∀ i < 2 ^ as.length, (row i).length = w) →
    (RecordTerminalTable.emit b row as).code = tabCF b w row as := by
  induction as with
  | nil => intro b row _; simp [RecordTerminalTable.emit, tabCF, tOB]
  | cons z zs ih =>
    intro b row hrow
    have hK : (z :: zs).length = zs.length + 1 := rfl
    have hrowE : ∀ i < 2 ^ zs.length, (row (2 * i)).length = w := fun i hi => hrow _ (by rw [hK, pow_succ]; omega)
    have hrowO : ∀ i < 2 ^ zs.length, (row (2 * i + 1)).length = w :=
      fun i hi => hrow _ (by rw [hK, pow_succ]; omega)
    obtain ⟨leE, -⟩ := emit_len b w zs (fun i => row (2 * i)) hrowE
    obtain ⟨leO, -⟩ := emit_len (b + 3 * w * (2 ^ zs.length - 1)) w zs (fun i => row (2 * i + 1)) hrowO
    have e1 : (RecordTerminalTable.emit b row (z :: zs)).code =
        (RecordTerminalTable.emit b (fun i => row (2 * i)) zs).code ++
          ((RecordTerminalTable.emit (b + 3 * w * (2 ^ zs.length - 1)) (fun i => row (2 * i + 1)) zs).code ++
            muxW (b + 3 * w * (2 ^ zs.length - 1) + 3 * w * (2 ^ zs.length - 1)) z
              (RecordTerminalTable.emit (b + 3 * w * (2 ^ zs.length - 1)) (fun i => row (2 * i + 1)) zs).out
              (RecordTerminalTable.emit b (fun i => row (2 * i)) zs).out) := by
      simp only [RecordTerminalTable.emit, leE, leO]
    have h1 : 1 ≤ 2 ^ zs.length := Nat.one_le_two_pow
    rw [e1, ih b (fun i => row (2 * i)) hrowE, ih (b + 3 * w * (2 ^ zs.length - 1)) (fun i => row (2 * i + 1)) hrowO,
      ← chunk_root (z := z) (b := b) hrow]
    have hA : ((List.range (2 ^ zs.length)).flatMap fun L => (List.range (tOB (zs.length + 1) L)).flatMap fun s =>
        chunk b w row (zs.length + 1) L s (z :: zs)) =
        (List.range (2 ^ zs.length)).flatMap fun L => (List.range (tOB zs.length L)).flatMap fun s =>
          chunk b w (fun i => row (2 * i)) zs.length L s zs := by
      refine List.flatMap_congr (fun L hL => ?_)
      rw [List.mem_range] at hL
      rw [tO_lo hL]
      exact List.flatMap_congr (fun s hs => chunk_lo hL (List.mem_range.1 hs))
    have hB : ((List.range (2 ^ zs.length)).flatMap fun L =>
        (List.range (tOB (zs.length + 1) (2 ^ zs.length + L))).flatMap fun s =>
          chunk b w row (zs.length + 1) (2 ^ zs.length + L) s (z :: zs)) =
        ((List.range (2 ^ zs.length)).flatMap fun L => (List.range (tOB zs.length L)).flatMap fun s =>
          chunk (b + 3 * w * (2 ^ zs.length - 1)) w (fun i => row (2 * i + 1)) zs.length L s zs) ++
        chunk b w row (zs.length + 1) (2 ^ zs.length + (2 ^ zs.length - 1)) zs.length (z :: zs) := by
      rw [List.flatMap_congr (fun L hL => by rw [tO_hi (List.mem_range.1 hL), flatMap_range_add_ite]),
        flatMap_range_last _ h1, (ones zs.length).1]
      rw [List.flatMap_congr (fun L hL => List.flatMap_congr (fun s hs =>
        chunk_hi (List.mem_range.1 hL) (List.mem_range.1 hs)))]
    unfold tabCF
    rw [hK, pow_succ, Nat.mul_two, List.range_add, List.flatMap_append, List.flatMap_map, hA, hB]

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
