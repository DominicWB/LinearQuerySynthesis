import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dSub
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HComb

set_option autoImplicit false

/-!
* `bseq`: the running bases of a candidate batch (`WiredScreenBank.batch`), `batch_gs`, `batch_lanes`,
  `batch_len`;
* `muxGates_length`: the selector's gate count `2 + 3 (1 + K + m) |ls|` (`SelectArray.select`);
* `gauss_length`: `WiredRowsGaussian.gates` has `s s (6 V)` gates;
* `make_payload_length`, `lanes_payload`: every lane of the level's selector has `matrixWidth d outW`
  payload wires;
* the front's measures (`frontX`, `candW_eq`, `frontWork_eq`) and the public numbers read from the
  parameter list (`fa_*`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot WiredScreenBank
open IBC.LP.HorE

/-! ## Running bases of a batch -/

section Batch

variable {C : Config}

/-- **The running bases**: candidate `j` of `batch f b us` starts at `bseq f b us j`. -/
def bseq (f : Builder C) (b : ℕ) (us : List (Code C)) : ℕ → ℕ
  | 0 => b
  | j + 1 => bseq f b us j + (f (bseq f b us j) (us.getD j 0)).gs.length

theorem bseq_cons (f : Builder C) (b : ℕ) (u : Code C) (us : List (Code C)) :
    ∀ j, bseq f b (u :: us) (j + 1) = bseq f (b + (f b u).gs.length) us j
  | 0 => rfl
  | j + 1 => by
    rw [bseq, bseq_cons f b u us j, bseq, List.getD_cons_succ]

theorem batch_gs (f : Builder C) : ∀ (b : ℕ) (us : List (Code C)),
    (batch f b us).gs = (List.range us.length).flatMap fun j => (f (bseq f b us j) (us.getD j 0)).gs
  | b, [] => rfl
  | b, u :: us => by
    simp only [batch]
    rw [batch_gs f _ us, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun j _ => ?_
    rw [Nat.succ_eq_add_one, bseq_cons, List.getD_cons_succ]

theorem batch_lanes (f : Builder C) : ∀ (b : ℕ) (us : List (Code C)),
    (batch f b us).lanes = (List.range us.length).map fun j =>
      (f (bseq f b us j) (us.getD j 0)).lane (us.getD j 0)
  | b, [] => rfl
  | b, u :: us => by
    simp only [batch]
    rw [batch_lanes f _ us, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [bseq_cons, List.getD_cons_succ]

theorem batch_len (f : Builder C) : ∀ (b : ℕ) (us : List (Code C)),
    b + (batch f b us).gs.length = bseq f b us us.length
  | b, [] => rfl
  | b, u :: us => by
    simp only [batch, List.length_append, List.length_cons]
    rw [bseq_cons, ← batch_len f _ us]
    omega

theorem bseq_le (f : Builder C) (b : ℕ) (us : List (Code C)) (G : ℕ)
    (hG : ∀ j < us.length, (f (bseq f b us j) (us.getD j 0)).gs.length ≤ G) :
    ∀ j ≤ us.length, bseq f b us j ≤ b + j * G
  | 0, _ => by simp [bseq]
  | j + 1, hj => by
    have h1 := bseq_le f b us G hG j (by omega)
    have h2 := hG j (by omega)
    rw [bseq, Nat.succ_mul]
    omega

theorem bseq_mono (f : Builder C) (b : ℕ) (us : List (Code C)) : ∀ j, b ≤ bseq f b us j
  | 0 => le_rfl
  | j + 1 => (bseq_mono f b us j).trans (by rw [bseq]; omega)

end Batch

/-! ## The selector's gate count -/

theorem select_length (base : ℕ) (fb : List ℕ) :
    ∀ cs : List SelectArray.Candidate, (∀ c ∈ cs, c.bits.length = fb.length) →
      (SelectArray.gates (SelectArray.select base fb cs)).length = 3 * fb.length * cs.length ∧
        (SelectArray.select base fb cs).out.length = fb.length
  | [], _ => by simp [SelectArray.select, SelectArray.gates]
  | c :: cs, h => by
    obtain ⟨ih1, ih2⟩ := select_length base fb cs fun c' hc' => h c' (by simp [hc'])
    have hc := h c (by simp)
    have eqw : c.bits.length = (SelectArray.select base fb cs).out.length := hc.trans ih2.symm
    refine ⟨?_, ?_⟩
    · simp only [SelectArray.select]
      rw [SelectArray.gates_extend, List.length_append, ih1, muxW_length _ _ _ _ eqw, hc,
        List.length_cons]
      ring
    · simp only [SelectArray.select, SelectArray.extend]
      rw [Refined.XC.muxOut_length _ _ _ eqw, hc]

theorem muxGates_length {K : ℕ} (t m : ℕ) (ls : List (WiredChoice.Lane K))
    (hm : ∀ l ∈ ls, l.payload.length = m) :
    (WiredChoice.gates t m ls).length = 2 + 3 * (1 + K + m) * ls.length := by
  have h := (select_length (t + 2) (List.replicate (WiredChoice.width K m) t) (ls.map (WiredChoice.row t))
    (by
      intro c hc
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
      simp [WiredChoice.row, WiredChoice.width, hm l hl]; omega)).1
  simp only [List.length_replicate, List.length_map, WiredChoice.width] at h
  simp only [WiredChoice.gates, WiredChoice.plan, List.length_append, WiredChoice.width, WiredChoice.prefixG,
    List.length_cons, List.length_nil, h]

/-! ## The realification gate count -/

theorem gauss_length (s V base z₀ z₁ : ℕ) (ptr : Fin s → Fin s → Fin 2 → List ℕ) :
    (WiredRowsGaussian.gates s V base z₀ z₁ ptr).length = s * s * (6 * V) := by
  unfold WiredRowsGaussian.gates
  refine WiredRowsGaussian.neg_length _ _ _ _ _ _ fun j hj => ?_
  simp only [WiredRowsGaussian.imag, hj, ↓reduceDIte, WiredScreen.resize_length]

/-! ## Payloads of the level's candidates -/

section Payload

variable {C : Config} (S : WiredScreenCandidate.Public C)

theorem make_payload_length (b : ℕ) (u : Code C) :
    (S.make b u).payload.length = WiredChoice.matrixWidth S.d S.outW := by
  simp only [WiredScreenCandidate.Public.make, WiredScreenJoin.piece, WiredScreenBank.payload_length]

theorem lanes_payload (b : ℕ) (us : List (Code C)) :
    ∀ l ∈ (batch S.make b us).lanes, l.payload.length = WiredChoice.matrixWidth S.d S.outW := by
  intro l hl
  rw [batch_lanes] at hl
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
  exact make_payload_length S _ _

end Payload

/-! ## The front's measures -/

section Measures

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- The size factor of the front's work measure. -/
noncomputable def frontX : ℕ := frontKer H + frontDim H ^ 2 * (frontWid H + 1) ^ 4

theorem candW_eq : candW H = frontCnt H ^ 2 * frontX H := rfl

theorem frontWork_eq : frontWork H = frontCnt H ^ 4 * frontX H := rfl

theorem frontX_pos : 1 ≤ frontX H := by
  have h1 : 1 ≤ frontDim H ^ 2 := Nat.one_le_pow _ _ (by unfold frontDim; omega)
  have h2 : 1 ≤ (frontWid H + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul h1 h2
  unfold frontX; omega

theorem cnt_ds : H.ds.length + 4 ≤ frontCnt H := by unfold frontCnt; omega

theorem cnt_K : H.C.K₁ + H.C.K₂ ≤ frontCnt H := by unfold frontCnt; omega

theorem cnt_four : 4 ≤ frontCnt H := by unfold frontCnt; omega

theorem cnt_KL : H.C.K + H.C.L ≤ frontCnt H := by unfold frontCnt; omega

/-- `c ≤ frontCnt^j` for `c ≤ frontCnt`, `j ≥ 1`. -/
theorem le_cnt_pow {c j : ℕ} (hc : c ≤ frontCnt H) (hj : 1 ≤ j) : c ≤ frontCnt H ^ j :=
  hc.trans (Nat.le_self_pow (by omega) _)

theorem cnt_pow_le {j l : ℕ} (h : j ≤ l) : frontCnt H ^ j ≤ frontCnt H ^ l :=
  Nat.pow_le_pow_right (by have := cnt_four H; omega) h

theorem candW_le : candW H ≤ frontWork H := by
  rw [candW_eq, frontWork_eq]
  exact Nat.mul_le_mul_right _ (cnt_pow_le H (by omega))

/-- `(|ds| + 1) · candW ≤ frontWork`. -/
theorem ds_candW_le : (H.ds.length + 1) * candW H ≤ frontWork H := by
  rw [candW_eq, frontWork_eq]
  have h1 : H.ds.length + 1 ≤ frontCnt H := by have := cnt_ds H; omega
  have h2 : (H.ds.length + 1) * frontCnt H ^ 2 ≤ frontCnt H ^ 4 := by
    calc (H.ds.length + 1) * frontCnt H ^ 2 ≤ frontCnt H * frontCnt H ^ 2 := Nat.mul_le_mul_right _ h1
      _ = frontCnt H ^ 3 := by ring
      _ ≤ frontCnt H ^ 4 := cnt_pow_le H (by omega)
  calc (H.ds.length + 1) * (frontCnt H ^ 2 * frontX H) = ((H.ds.length + 1) * frontCnt H ^ 2) * frontX H := by
        ring
    _ ≤ frontCnt H ^ 4 * frontX H := Nat.mul_le_mul_right _ h2

theorem dim_le : H.d + H.C.drop (i + 1) + 1 ≤ frontDim H := le_rfl

theorem outW_le : H.F.layout.outW ≤ frontWid H := by unfold frontWid; omega

theorem kW_le : H.F.K.W ≤ frontWid H := by unfold frontWid; omega

/-- `d · d · w ≤ frontX` for `d ≤ frontDim`, `w ≤ frontWid`. -/
theorem ddw_le {d w : ℕ} (hd : d ≤ frontDim H) (hw : w ≤ frontWid H) : d * d * w ≤ frontX H := by
  have h1 : d * d ≤ frontDim H ^ 2 := by rw [sq]; exact Nat.mul_le_mul hd hd
  have h2 : w ≤ (frontWid H + 1) ^ 4 := by
    calc w ≤ frontWid H + 1 := by omega
      _ ≤ (frontWid H + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have := Nat.mul_le_mul h1 h2
  unfold frontX; omega

end Measures

/-! ## The public numbers on the parameter list -/

section Args

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (r : List ℤ)

theorem frontArgs_getD (j : ℕ) (hj : j < 36) :
    (frontArgs H aK aU ++ r).getD j 0 = (((frontPub H).getD j 0 : ℕ) : ℤ) := by
  have hl : (frontPub H).length = 36 := by simp [frontPub]
  rw [frontArgs, List.append_assoc, getD_append_lt (by simp [encL, hl]; omega), TW5.encL_getD]

theorem frontArgs_getD_ext (j : ℕ) (x : ℤ) (hj : (frontArgs H aK aU).length = j) :
    (frontArgs H aK aU ++ x :: r).getD j 0 = x := by
  rw [← hj]; exact getD_append_len_zero _ x r

end Args

/-! ## Heap conditions -/

theorem hp_buildQ {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS : ℕ) (ys : List ℤ) :
    HP (BuildQ H aK aU aS ys) := by
  intro m m' t h e
  exact ⟨h.1, ⟨hp_heapAt _ _ m m' t h.2.1.1 e, hp_heapAt _ _ m m' t h.2.1.2 e⟩,
    hp_heapAt _ _ m m' t h.2.2 e⟩

theorem hp_horHeap {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS aG : ℕ)
    (grid : List ℕ) : HP (HorHeap H aK aU aS aG grid) :=
  (hp_buildQ H aK aU aS _).and (hp_heapAt _ _)

end HorW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
