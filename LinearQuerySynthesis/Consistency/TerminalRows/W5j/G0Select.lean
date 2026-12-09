import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
set_option autoImplicit false

/-! `select_twin`: one loop over `t < |cs| w`, chunk `i = t / w` (candidate `|cs| - 1 - i`), bit `j = t % w`. -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/-! ## Pure facts -/

/-- The empty candidate, the default of `getD`. -/
def dC : SelectArray.Candidate := ⟨0, []⟩

theorem range_mul_flatMap {β : Type} (w : ℕ) (hw : 0 < w) (g : ℕ → ℕ → List β) : ∀ r : ℕ,
    (List.range (r * w)).flatMap (fun t => g (t / w) (t % w)) =
      (List.range r).flatMap (fun i => (List.range w).flatMap (fun j => g i j))
  | 0 => by simp
  | r + 1 => by
    rw [show (r + 1) * w = r * w + w by ring, List.range_add, List.flatMap_append, List.flatMap_map,
      range_mul_flatMap w hw g r, List.range_succ, List.flatMap_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.flatMap_congr (fun j hj => ?_)
    rw [List.mem_range] at hj
    rw [show r * w + j = j + w * r by ring, Nat.add_mul_div_left _ _ hw, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]

/-- The chunk inputs: the fallback first, then the outputs of the previous chunk. -/
def selOut (base w : ℕ) (fb : List ℕ) (i : ℕ) : List ℕ :=
  if i = 0 then fb else (List.range w).map fun t => base + 3 * w * (i - 1) + 2 + 3 * t

theorem gates_select (base w : ℕ) (fb : List ℕ) (hfb : fb.length = w) :
    ∀ cs : List SelectArray.Candidate, (∀ c ∈ cs, c.bits.length = w) →
      SelectArray.gates (SelectArray.select base fb cs) =
        (List.range cs.length).flatMap fun i =>
          muxW (base + 3 * w * i) (cs.getD (cs.length - 1 - i) dC).flag (cs.getD (cs.length - 1 - i) dC).bits
            (selOut base w fb i)
  | [], _ => by simp [SelectArray.select, SelectArray.gates]
  | c :: cs, hc => by
    have ih := gates_select base w fb hfb cs (fun c' h => hc c' (by simp [h]))
    obtain ⟨h1, h2⟩ := select_next_out base w fb cs hfb (fun c' h => hc c' (by simp [h]))
    rw [SelectArray.select, SelectArray.gates_extend, ih, h1, h2, List.length_cons, List.range_succ,
      List.flatMap_append]
    congr 1
    · refine List.flatMap_congr (fun i hi => ?_)
      rw [List.mem_range] at hi
      have e : cs.length + 1 - 1 - i = (cs.length - 1 - i) + 1 := by omega
      rw [e, List.getD_cons_succ]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_sub_cancel, Nat.sub_self,
        List.getD_cons_zero, selOut]
      by_cases h : cs = []
      · subst h; simp
      · have : cs.length ≠ 0 := by simpa using h
        simp [h, this]

/-- One step of the selection, as numbers. -/
def selY (base w : ℕ) (fb : List ℕ) (i j : ℕ) : ℕ :=
  if i = 0 then fb.getD j 0 else base + 3 * w * (i - 1) + 2 + 3 * j

def selG (base w : ℕ) (fb : List ℕ) (cs : List SelectArray.Candidate) (i j : ℕ) : List ℤ :=
  [3, (((cs.getD (cs.length - 1 - i) dC).bits.getD j 0 : ℕ) : ℤ), ((selY base w fb i j : ℕ) : ℤ), 2,
    ((cs.getD (cs.length - 1 - i) dC).flag : ℤ), ((base + 3 * w * i + 3 * j : ℕ) : ℤ), 3,
    ((selY base w fb i j : ℕ) : ℤ), ((base + 3 * w * i + 3 * j + 1 : ℕ) : ℤ)]

theorem select_flat (base w : ℕ) (fb : List ℕ) (cs : List SelectArray.Candidate) (hfb : fb.length = w)
    (hc : ∀ c ∈ cs, c.bits.length = w) :
    encGtL (SelectArray.gates (SelectArray.select base fb cs)) =
      (List.range (cs.length * w)).flatMap fun t => selG base w fb cs (t / w) (t % w) := by
  rw [gates_select base w fb hfb cs hc, encGtL_flatMap]
  have hin : ∀ i ∈ List.range cs.length,
      encGtL (muxW (base + 3 * w * i) (cs.getD (cs.length - 1 - i) dC).flag (cs.getD (cs.length - 1 - i) dC).bits
        (selOut base w fb i)) = (List.range w).flatMap fun j => selG base w fb cs i j := by
    intro i hi
    rw [List.mem_range] at hi
    have hq : cs.length - 1 - i < cs.length := by omega
    have hb : (cs.getD (cs.length - 1 - i) dC).bits.length = w := by
      rw [List.getD_eq_getElem _ _ hq]; exact hc _ (List.getElem_mem hq)
    have ho : (selOut base w fb i).length = w := by unfold selOut; split_ifs <;> simp [hfb]
    rw [muxW_flat _ _ _ _ (by rw [hb, ho]), encGtL_flatMap, hb]
    refine List.flatMap_congr (fun j hj => ?_)
    rw [List.mem_range] at hj
    have hy : (selOut base w fb i).getD j 0 = selY base w fb i j := by
      unfold selOut selY
      split_ifs
      · rfl
      · rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp
    simp only [muxW, hy, encGtL, encGt, selG, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append]
  rw [List.flatMap_congr hin]
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  · rw [range_mul_flatMap w hw (selG base w fb cs) cs.length]

/-- `flat_getD` for integer blocks. -/
theorem flatZ_getD (W : ℕ) (R : ℕ → List ℤ) : ∀ n : ℕ, (∀ i < n, (R i).length = W) →
    ((List.range n).flatMap R).length = n * W ∧
      ∀ i < n, ∀ b < W, ((List.range n).flatMap R).getD (i * W + b) 0 = (R i).getD b 0
  | 0, _ => by simp
  | n + 1, hR => by
    obtain ⟨hl, hg⟩ := flatZ_getD W R n (fun i hi => hR i (by omega))
    have hn := hR n (by omega)
    rw [List.range_succ, List.flatMap_append]
    refine ⟨by simp [hl, hn, Nat.succ_mul], fun i hi b hb => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · have hlt : i * W + b < ((List.range n).flatMap R).length := by
        rw [hl]; calc i * W + b < i * W + W := by omega
          _ = (i + 1) * W := by ring
          _ ≤ n * W := Nat.mul_le_mul_right _ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
        hg i hi b hb]
    · subst hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
      simp [List.getD_eq_getElem?_getD]

/-- **The candidate records on the heap**: flag at `aC + q (w + 1)`, bits after it. -/
theorem cand_heap {m : Mem} {aC w : ℕ} {cs : List SelectArray.Candidate} (h : HeapAt m aC (cs.flatMap encCand))
    (hc : ∀ c ∈ cs, c.bits.length = w) {q : ℕ} (hq : q < cs.length) :
    m.heap.getD (aC + q * (w + 1)) 0 = (((cs.getD q dC).flag : ℕ) : ℤ) ∧
      (∀ j < w, m.heap.getD (aC + q * (w + 1) + 1 + j) 0 = ((((cs.getD q dC).bits.getD j 0) : ℕ) : ℤ)) ∧
      aC + cs.length * (w + 1) ≤ m.heap.length := by
  have hR : ∀ i < cs.length, (encCand (cs.getD i dC)).length = w + 1 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    simp [encCand, encL, hc _ (List.getElem_mem hi)]
  have hf := (flatMap_range_getD' encCand dC cs).symm
  obtain ⟨hl, hg⟩ := flatZ_getD (w + 1) (fun i => encCand (cs.getD i dC)) cs.length hR
  rw [hf] at h
  have hqb : ∀ b < w + 1, q * (w + 1) + b < cs.length * (w + 1) := fun b hb =>
    calc q * (w + 1) + b < q * (w + 1) + (w + 1) := by omega
      _ = (q + 1) * (w + 1) := by ring
      _ ≤ cs.length * (w + 1) := Nat.mul_le_mul_right _ hq
  refine ⟨?_, fun j hj => ?_, by have := h.1; rw [hl] at this; omega⟩
  · have := h.2 (q * (w + 1) + 0) (by rw [hl]; exact hqb _ (by omega))
    rw [hg q hq 0 (by omega)] at this
    simpa [encCand] using this
  · have := h.2 (q * (w + 1) + (1 + j)) (by rw [hl]; exact hqb _ (by omega))
    rw [hg q hq (1 + j) (by omega)] at this
    rw [show aC + q * (w + 1) + 1 + j = aC + (q * (w + 1) + (1 + j)) by ring, this,
      show 1 + j = j + 1 by ring]
    simp only [encCand, List.getD_cons_succ, TW5.encL_getD]

/-! ## The program -/


theorem two_lt_of_size {x Z C : ℕ} (h : x.size + C ≤ Z) (hC : 2 ≤ C) : 2 * x + 2 < 2 ^ Z := by
  have h1 := Nat.lt_size_self x
  have h2 : 2 ^ (x.size + 2) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (x.size + 2) = 4 * 2 ^ x.size := by ring
  omega

/-- Level 7 over `[base, w, aF, aC, r, r w, t]`: chunk `i = t / w`, bit `j = t % w`. -/
def sB : LProg :=
  .bind .div (.var 6) (.var 1) <| .bind .mod (.var 6) (.var 1) <| .bind .sub (.var 4) (.var 7) <|
  .bind .sub (.var 9) (.lit 1) <| .bind .add (.var 1) (.lit 1) <| .bind .mul (.var 10) (.var 11) <|
  .bind .add (.var 3) (.var 12) <| .hget (.var 13) <|
  .bind .add (.var 13) (.var 8) <| .bind .add (.var 15) (.lit 1) <| .hget (.var 16) <|
  .bind .mul (.var 6) (.lit 3) <| .bind .add (.var 0) (.var 18) <| .bind .add (.var 19) (.lit 1) <|
  .bind .add (.var 2) (.var 8) <| .hget (.var 21) <|
  .bind .add (.var 19) (.lit 2) <| .bind .mul (.var 1) (.lit 3) <| .bind .sub (.var 23) (.var 24) <|
  .bind .eq (.var 7) (.lit 0) <| .bind .mul (.var 26) (.var 22) <| .bind .sub (.lit 1) (.var 26) <|
  .bind .mul (.var 28) (.var 25) <| .bind .add (.var 27) (.var 29) <|
  TW5.outs [.lit 3, .var 17, .var 30, .lit 2, .var 14, .var 19, .lit 3, .var 30, .var 20]

def sP : LProg := .bind .mul (.var 4) (.var 1) (.loop (.var 5) sB)

theorem select_twin : ∃ (T : LProg) (C : ℕ), ∀ (base w : ℕ) (fb : List ℕ) (cs : List SelectArray.Candidate)
    (aF aC : ℕ), fb.length = w → (∀ c ∈ cs, c.bits.length = w) →
    IsTwin T 5 (fun xs m => xs = [(base : ℤ), (w : ℤ), (aF : ℤ), (aC : ℤ), (cs.length : ℤ)] ∧
        HeapAt m aF (encL fb) ∧ HeapAt m aC (cs.flatMap encCand))
      (fun _ _ => encGtL (SelectArray.gates (SelectArray.select base fb cs)))
      (fun _ => C * (cs.length * (w + 1) + w + 1)) (fun _ => (base + 3 * w * cs.length).size + C) := by
  refine ⟨sP, 64, fun base w fb cs aF aC hfbl hcs => ?_⟩
  set r := cs.length with hr
  let f : ℕ → List ℤ := fun t => selG base w fb cs (t / w) (t % w)
  have hS := stable_heap2 [(base : ℤ), (w : ℤ), (aF : ℤ), (aC : ℤ), (r : ℤ), ((r * w : ℕ) : ℤ)] aF aC
    (encL fb) (cs.flatMap encCand)
  have hb : IsTwin sB 7 (fun ys m => ∃ (xs : List ℤ) (t : ℕ), ys = xs ++ [(t : ℤ)] ∧ xs.length = 6 ∧
      t < r * w ∧ (xs = [(base : ℤ), (w : ℤ), (aF : ℤ), (aC : ℤ), (r : ℤ), ((r * w : ℕ) : ℤ)] ∧
        HeapAt m aF (encL fb) ∧ HeapAt m aC (cs.flatMap encCand)))
      (fun ys _ => f (ys.getD 6 0).toNat) (fun _ => 45) (fun _ => (base + 3 * w * r).size + 64) := by
    refine TW5.ofFits (by simp [sB, TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [sB, TW5.outs, LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys m - ⟨xs, t, rfl, -, ht, rfl, hF, hC⟩)
      | (rintro Z ys m - ⟨xs, t, rfl, -, ht, rfl, hF, hC⟩ hB - hM h1 -)
    all_goals
      obtain ⟨q, hq⟩ : ∃ q, q = t / w := ⟨_, rfl⟩
      obtain ⟨s, hs⟩ : ∃ s, s = t % w := ⟨_, rfl⟩
      have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
      have hqr : q < r := hq ▸ Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
      have hsw : s < w := hs ▸ Nat.mod_lt _ hw
      have hdm : w * q + s = t := by rw [hq, hs]; exact Nat.div_add_mod t w
      have e1 : (t : ℤ) / (w : ℤ) = (q : ℤ) := by rw [hq, Int.natCast_div]
      have e2 : (t : ℤ) % (w : ℤ) = (s : ℤ) := by rw [hs, Int.natCast_mod]
      obtain ⟨M, hMd⟩ : ∃ M, M = (r - 1 - q) * (w + 1) := ⟨_, rfl⟩
      have em : ((r : ℤ) - (q : ℤ) - 1) * ((w : ℤ) + 1) = (M : ℤ) := by
        have h' : ((r - 1 - q : ℕ) : ℤ) = (r : ℤ) - q - 1 := by omega
        rw [hMd, Nat.cast_mul, h']; push_cast; ring
      have eb : (aC : ℤ) + (M : ℤ) + (s : ℤ) + 1 = ((aC + M + 1 + s : ℕ) : ℤ) := by push_cast; ring
      obtain ⟨hfl, hbit, hlenC⟩ := cand_heap hC hcs (q := r - 1 - q) (by omega)
      rw [← hMd] at hfl hbit
      rw [← hr] at hlenC
      have hbitS := hbit s hsw
      have hfbv := TW5.heapAt_encL hF (j := s) (by rw [hfbl]; exact hsw)
      have hfbL := TW5.heapAt_encL_lt hF (j := s) (by rw [hfbl]; exact hsw)
      have hMr : M + (w + 1) ≤ r * (w + 1) := by
        rw [hMd]
        calc (r - 1 - q) * (w + 1) + (w + 1) = (r - 1 - q + 1) * (w + 1) := by ring
          _ ≤ r * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    · have ek : (base : ℤ) + (t : ℤ) * 3 = ((base + 3 * w * q + 3 * s : ℕ) : ℤ) := by
        rw [← hdm]; push_cast; ring
      have hY : (if (q : ℤ) = 0 then (1 : ℤ) else 0) * ((fb.getD s 0 : ℕ) : ℤ) +
          (1 - (if (q : ℤ) = 0 then (1 : ℤ) else 0)) * (((base + 3 * w * q + 3 * s : ℕ) : ℤ) + 2 - (w : ℤ) * 3) =
          ((selY base w fb q s : ℕ) : ℤ) := by
        unfold selY
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0; simp
        · have hq0 : (q : ℤ) ≠ 0 := by omega
          have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
          have hq0' : q ≠ 0 := by omega
          simp only [hq0, hq0', ↓reduceIte]
          push_cast [hq1]; ring
      simp only [sB, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, e1, e2, em, TW5.toNat_cast_add, eb, Int.toNat_natCast, hfl, hbitS, hfbv, ek, hY,
        TW5.outs_run, List.map_cons, List.map_nil, f, selG, ← hq, ← hs, Nat.cast_succ, ← hr]
    · simp [sB, LProg.work, TW5.outs_work]
    · clear hMd hq hs
      have h2 := two_lt_of_size hB (by norm_num)
      have hX : 3 * w * r = 3 * (r * w) := by ring
      have hrr : r ≤ r * w := Nat.le_mul_of_pos_right r hw
      have hwr : w ≤ r * w := Nat.le_mul_of_pos_left w (by omega)
      have hHL := hM.2.2.2
      have hfbB : fb.getD s 0 < 2 ^ Z := by
        have := heap_lt hM hfbL; rw [hfbv] at this; simpa using this
      simp only [sB, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, e1, e2, em, TW5.toNat_cast_add, eb, Int.toNat_natCast, hfl, hbitS, hfbv]
      split_ifs
      all_goals
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, TW5.outs_fits _ _ _ (by simp; omega)⟩
      all_goals omega
  have hloop := loopF hS (r * w) (.var 5) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f 45 _ hb
  refine TW5.weaken (TW5.bind .mul (.var 4) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) hloop
    (pre := fun xs m => xs = [(base : ℤ), (w : ℤ), (aF : ℤ), (aC : ℤ), (r : ℤ)] ∧
        HeapAt m aF (encL fb) ∧ HeapAt m aC (cs.flatMap encCand))
    (out := fun _ _ => (List.range (r * w)).flatMap f) (W := fun _ => 1 + (2 + r * w * (45 + 2)))
    (B := fun _ => (base + 3 * w * r).size + 64)
    (by rintro xs m - ⟨rfl, hF, hC⟩; exact ⟨by simp [Atom.ev, Op.app], hF, hC⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_)
    (fun _ _ _ hp => hp) (fun _ _ _ _ => (select_flat base w fb cs hfbl hcs).symm) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  · rintro Z xs m - ⟨rfl, -⟩ hB - - - -
    have h2 := two_lt_of_size hB (by norm_num)
    have hX : 3 * w * r = 3 * (r * w) := by ring
    simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
    rw [← Nat.cast_mul]; exact natAbs_cast_lt (by omega)
  · show 1 + (2 + r * w * (45 + 2)) ≤ 64 * (r * (w + 1) + w + 1)
    nlinarith

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
