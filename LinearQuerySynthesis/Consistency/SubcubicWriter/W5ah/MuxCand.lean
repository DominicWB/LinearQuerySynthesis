import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Diag

set_option autoImplicit false

/-!
 # The selector candidate rows from the lane table

`candP` (parameters `t K m aL n`) writes `(ls.map (WiredChoice.row t)).flatMap encCand` from the lane
table `encL (ls.flatMap encLane)` at `aL`: per lane its flag, the wire `t + 1`, the code bits as the
constant wires `t + b` and the payload.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-! ### The lane table -/

/-- A lane with no data (the default of `getD`). -/
def dl (K : ℕ) : WiredChoice.Lane K := ⟨fun _ => 0, 0, []⟩

theorem flatMap_eq_range {α β : Type*} (l : List α) (F : α → List β) (d : α) :
    l.flatMap F = (List.range l.length).flatMap fun r => F (l.getD r d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rfl

theorem encLane_length {K : ℕ} (l : WiredChoice.Lane K) : (encLane l).length = K + l.payload.length + 1 := by
  simp [encLane]

theorem getD_mem {K : ℕ} {ls : List (WiredChoice.Lane K)} {r : ℕ} (hr : r < ls.length) :
    ls.getD r (dl K) ∈ ls := by
  rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr

theorem lanes_length {K m : ℕ} (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m) :
    (ls.flatMap encLane).length = ls.length * (K + m + 1) := by
  rw [flatMap_eq_range ls encLane (dl K)]
  exact flatMap_length_block _ _ _ fun r hr => by
    rw [encLane_length, hp _ (getD_mem (by simpa using hr))]

theorem lanes_getD {K m : ℕ} (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m)
    {r c : ℕ} (hr : r < ls.length) (hc : c < K + m + 1) :
    (ls.flatMap encLane).getD (r * (K + m + 1) + c) 0 = (encLane (ls.getD r (dl K))).getD c 0 := by
  rw [flatMap_eq_range ls encLane (dl K)]
  exact flatMap_getD_block _ _ _ (fun r hr => by
    rw [encLane_length, hp _ (getD_mem (by simpa using hr))]) hr hc 0

theorem encLane_flag {K : ℕ} (l : WiredChoice.Lane K) : (encLane l).getD 0 0 = l.flag := rfl

theorem encLane_word {K : ℕ} (l : WiredChoice.Lane K) {q : ℕ} (hq : q < K) :
    (encLane l).getD (q + 1) 0 = (l.word ⟨q, hq⟩).val := by
  simp only [encLane, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by simpa using hq)]
  simp [List.getD_eq_getElem?_getD, hq]

theorem encLane_pay {K : ℕ} (l : WiredChoice.Lane K) (q : ℕ) :
    (encLane l).getD (K + q + 1) 0 = l.payload.getD q 0 := by
  simp only [encLane, List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem zmod2_val_le (b : ZMod 2) : b.val ≤ 1 := by
  have := ZMod.val_lt b; omega

theorem row_bit (t : ℕ) (b : ZMod 2) : (if b = 1 then t + 1 else t) = t + b.val := by
  fin_cases b <;> rfl

/-! ### The candidate rows, read from the table -/

/-- The flag of lane `r`. -/
def cF {K : ℕ} (ls : List (WiredChoice.Lane K)) (m r : ℕ) : ℤ :=
  (((ls.flatMap encLane).getD (r * (K + m + 1)) 0 : ℕ) : ℤ)

/-- Code bit `q` of lane `r`, as the wire `t + b`. -/
def cK {K : ℕ} (ls : List (WiredChoice.Lane K)) (t m r q : ℕ) : ℤ :=
  ((t + (ls.flatMap encLane).getD (r * (K + m + 1) + (q + 1)) 0 : ℕ) : ℤ)

/-- Payload wire `q` of lane `r`. -/
def cM {K : ℕ} (ls : List (WiredChoice.Lane K)) (m r q : ℕ) : ℤ :=
  (((ls.flatMap encLane).getD (r * (K + m + 1) + (K + q + 1)) 0 : ℕ) : ℤ)

/-- The candidate row of lane `r`, in the program's order. -/
def cBlk {K : ℕ} (ls : List (WiredChoice.Lane K)) (t m r : ℕ) : List ℤ :=
  [cF ls m r] ++ ([((t + 1 : ℕ) : ℤ)] ++ ((List.range K).flatMap (fun q => [cK ls t m r q]) ++
    (List.range m).flatMap (fun q => [cM ls m r q])))

theorem cand_eq (t K m : ℕ) (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m) :
    (List.range ls.length).flatMap (cBlk ls t m) = (ls.map (WiredChoice.row t)).flatMap encCand := by
  rw [List.flatMap_map, flatMap_eq_range ls (fun l => encCand (WiredChoice.row t l)) (dl K)]
  refine List.flatMap_congr fun r hr => ?_
  have hr' : r < ls.length := List.mem_range.1 hr
  have hl := getD_mem (K := K) hr'
  have hpl := hp _ hl
  set l := ls.getD r (dl K) with hldef
  have hF : cF ls m r = (l.flag : ℤ) := by
    rw [cF, ← Nat.add_zero (r * (K + m + 1)), lanes_getD ls hp hr' (by omega), encLane_flag]
  have hK : (List.range K).flatMap (fun q => [cK ls t m r q]) =
      encL ((List.ofFn l.word).map fun b => if b = 1 then t + 1 else t) := by
    rw [encL_map, List.ofFn_eq_map, List.flatMap_map, ← flatMap_finRange_val]
    refine List.flatMap_congr fun q _ => ?_
    rw [cK, lanes_getD ls hp hr' (by omega), encLane_word l q.isLt, row_bit]
  have hM : (List.range m).flatMap (fun q => [cM ls m r q]) = encL l.payload := by
    have hlen : (encL l.payload).length = m := by simp [encL, hpl]
    conv_rhs => rw [← flatMap_range_getD (encL l.payload), hlen]
    refine List.flatMap_congr fun q hq => ?_
    have hq' : q < m := List.mem_range.1 hq
    rw [cM, lanes_getD ls hp hr' (by omega), encLane_pay, TW5.encL_getD]
  rw [cBlk, hF, hK, hM]
  simp [encCand, WiredChoice.row, encL]

theorem cands_length (t K m : ℕ) (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m) :
    ((ls.map (WiredChoice.row t)).flatMap encCand).length = ls.length * (K + m + 2) := by
  rw [List.flatMap_map, flatMap_eq_range ls (fun l => encCand (WiredChoice.row t l)) (dl K)]
  exact flatMap_length_block _ _ _ fun r hr => by
    have := hp _ (getD_mem (K := K) hr)
    simp only [encCand, WiredChoice.row, encL, List.length_cons, List.length_map, List.length_append,
      List.length_ofFn, this]

/-! ### The program -/

/-- Leaf at depth 9 (`t K m aL n K+m w t+1 r`): the flag of lane `r`. -/
def leafF : LProg :=
  .bind .mul (.var 8) (.var 6) (.bind .add (.var 3) (.var 9) (.hget (.var 10) (.out (.var 11))))

/-- Leaf at depth 10 (`… r q`): code bit `q` of lane `r`, plus `t`. -/
def leafK : LProg :=
  .bind .mul (.var 8) (.var 6) (.bind .add (.var 3) (.var 10) (.bind .add (.var 11) (.var 9)
    (.bind .add (.var 12) (.lit 1) (.hget (.var 13) (.bind .add (.var 0) (.var 14) (.out (.var 15)))))))

/-- Leaf at depth 10 (`… r q`): payload wire `q` of lane `r`. -/
def leafM : LProg :=
  .bind .mul (.var 8) (.var 6) (.bind .add (.var 3) (.var 10) (.bind .add (.var 11) (.var 1)
    (.bind .add (.var 12) (.var 9) (.bind .add (.var 13) (.lit 1) (.hget (.var 14) (.out (.var 15)))))))

/-- The candidate rows (parameters `t K m aL n`). -/
def candP : LProg :=
  .bind .add (.var 1) (.var 2) (.bind .add (.var 5) (.lit 1) (.bind .add (.var 0) (.lit 1)
    (.loop (.var 4) (.seq leafF (.seq (.out (.var 7)) (.seq (.loop (.var 1) leafK) (.loop (.var 2) leafM)))))))

/-- The fit width of the selector. -/
def muxB (t K m n : ℕ) : ℕ := (t + 3 * (K + m + 1) * (n + 1)).size + 3

theorem muxB_big {t K m n v : ℕ} (hv : v ≤ t + 3 * (K + m + 1) * (n + 1) + 4) : v < 2 ^ muxB t K m n := by
  have h1 := Nat.lt_size_self (t + 3 * (K + m + 1) * (n + 1))
  have : 2 ^ muxB t K m n = 8 * 2 ^ (t + 3 * (K + m + 1) * (n + 1)).size := by
    simp only [muxB, pow_add]; ring
  rw [this]
  have : 1 ≤ 2 ^ (t + 3 * (K + m + 1) * (n + 1)).size := Nat.one_le_two_pow
  omega

theorem muxB_le {t K m n Z v : ℕ} (hZ : muxB t K m n ≤ Z) (hv : v ≤ t + 3 * (K + m + 1) * (n + 1) + 4) :
    v < 2 ^ Z :=
  lt_of_lt_of_le (muxB_big hv) (Nat.pow_le_pow_right (by norm_num) hZ)

/-- The parameters after the three binds of `candP`. -/
abbrev L8 (t K m aL : ℕ) (ls : List (WiredChoice.Lane K)) : List ℤ := [(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (ls.length : ℤ), ((K + m : ℕ) : ℤ),
  ((K + m + 1 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)]

/-- The lane table on the heap. -/
abbrev QL {K : ℕ} (aL : ℕ) (ls : List (WiredChoice.Lane K)) : Mem → Prop :=
  fun mem => HeapAt mem aL (encL (ls.flatMap encLane))

theorem muxB_one {t K m n : ℕ} : 1 ≤ muxB t K m n := by unfold muxB; omega

theorem table_bound {K m aL : ℕ} {ls : List (WiredChoice.Lane K)} (hp : ∀ l ∈ ls, l.payload.length = m)
    {mem : Mem} (hH : HeapAt mem aL (encL (ls.flatMap encLane))) :
    aL + ls.length * (K + m + 1) ≤ mem.heap.length := by
  have := hH.1; simpa [encL, lanes_length ls hp] using this

theorem row_idx {n w r c : ℕ} (hr : r < n) (hc : c < w) : r * w + c < n * w := by
  have : (r + 1) * w ≤ n * w := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, one_mul] at this; omega

theorem leafF_twin (t K m aL : ℕ) (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m)
    (r : ℕ) (hr : r < ls.length) :
    IsTwin leafF 9 (PE (L8 t K m aL ls ++ [(r : ℤ)]) (QL aL ls)) (fun _ _ => [cF ls m r]) (fun _ => 6)
      (fun _ => muxB t K m ls.length) := by
  refine TW5.ofFits (by simp [leafF, LProg.WS, Atom.WS]) ?_ ?_ ?_ (by intro; simp [leafF, LProg.lmax, Atom.lmax])
  · rintro xs mem - ⟨rfl, hH⟩
    have hi := row_idx (w := K + m + 1) hr (by omega : 0 < K + m + 1)
    have hr' := TW5.heapAt_encL hH (j := r * (K + m + 1) + 0) (by rw [lanes_length ls hp]; omega)
    rw [Nat.add_zero] at hr'
    simp only [leafF, LProg.run, Atom.ev, Op.app, L8, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    simp only [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, hr', cF]
  · rintro xs mem - -
    simp [leafF, LProg.work]
  · rintro Z xs mem - ⟨rfl, hH⟩ - - hM h1 -
    have hi := row_idx (w := K + m + 1) hr (by omega : 0 < K + m + 1)
    have hT := table_bound hp hH
    have hHl := hM.2.2.2
    simp only [leafF, LProg.Fits, Atom.ev, Op.app, L8, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    simp only [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast, Int.toNat_natCast]
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem leafK_twin (t K m aL : ℕ) (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m)
    (r : ℕ) (hr : r < ls.length) (q : ℕ) (hq : q < K) :
    IsTwin leafK 10 (PE (L8 t K m aL ls ++ [(r : ℤ)] ++ [(q : ℤ)]) (QL aL ls)) (fun _ _ => [cK ls t m r q])
      (fun _ => 9) (fun _ => muxB t K m ls.length) := by
  refine TW5.ofFits (by simp [leafK, LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by
    rw [show leafK.lmax = 1 by simp [leafK, LProg.lmax, Atom.lmax]]; exact muxB_one)
  · rintro xs mem - ⟨rfl, hH⟩
    have hi := row_idx (w := K + m + 1) hr (by omega : q + 1 < K + m + 1)
    have hr' := TW5.heapAt_encL hH (j := r * (K + m + 1) + (q + 1)) (by rw [lanes_length ls hp]; omega)
    rw [show aL + (r * (K + m + 1) + (q + 1)) = aL + r * (K + m + 1) + q + 1 by ring] at hr'
    simp only [leafK, LProg.run, Atom.ev, Op.app, L8, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    simp only [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_succ, Int.toNat_natCast, hr', cK]
  · rintro xs mem - -
    simp [leafK, LProg.work]
  · rintro Z xs mem - ⟨rfl, hH⟩ hBZ - hM h1 -
    have hi := row_idx (w := K + m + 1) hr (by omega : q + 1 < K + m + 1)
    have hT := table_bound hp hH
    have hHl := hM.2.2.2
    have hr' := TW5.heapAt_encL hH (j := r * (K + m + 1) + (q + 1)) (by rw [lanes_length ls hp]; omega)
    rw [show aL + (r * (K + m + 1) + (q + 1)) = aL + r * (K + m + 1) + q + 1 by ring] at hr'
    have hb : (ls.flatMap encLane).getD (r * (K + m + 1) + (q + 1)) 0 ≤ 1 := by
      rw [lanes_getD ls hp hr (by omega), encLane_word _ hq]; exact zmod2_val_le _
    have ht : t + 1 < 2 ^ Z := muxB_le hBZ (by omega)
    simp only [leafK, LProg.Fits, Atom.ev, Op.app, L8, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    simp only [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_succ, Int.natAbs_natCast, Int.toNat_natCast, hr']
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem leafM_twin (t K m aL : ℕ) (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m)
    (r : ℕ) (hr : r < ls.length) (q : ℕ) (hq : q < m) :
    IsTwin leafM 10 (PE (L8 t K m aL ls ++ [(r : ℤ)] ++ [(q : ℤ)]) (QL aL ls)) (fun _ _ => [cM ls m r q])
      (fun _ => 9) (fun _ => muxB t K m ls.length) := by
  refine TW5.ofFits (by simp [leafM, LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by
    rw [show leafM.lmax = 1 by simp [leafM, LProg.lmax, Atom.lmax]]; exact muxB_one)
  · rintro xs mem - ⟨rfl, hH⟩
    have hi := row_idx (w := K + m + 1) hr (by omega : K + q + 1 < K + m + 1)
    have hr' := TW5.heapAt_encL hH (j := r * (K + m + 1) + (K + q + 1)) (by rw [lanes_length ls hp]; omega)
    rw [show aL + (r * (K + m + 1) + (K + q + 1)) = aL + r * (K + m + 1) + K + q + 1 by ring] at hr'
    simp only [leafM, LProg.run, Atom.ev, Op.app, L8, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    simp only [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_succ, Int.toNat_natCast, hr', cM]
  · rintro xs mem - -
    simp [leafM, LProg.work]
  · rintro Z xs mem - ⟨rfl, hH⟩ - - hM h1 -
    have hi := row_idx (w := K + m + 1) hr (by omega : K + q + 1 < K + m + 1)
    have hT := table_bound hp hH
    have hHl := hM.2.2.2
    simp only [leafM, LProg.Fits, Atom.ev, Op.app, L8, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    simp only [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_succ, Int.natAbs_natCast, Int.toNat_natCast]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The work of one candidate row. -/
def cWu (K m : ℕ) : ℕ := 6 + (2 + ((2 + K * (9 + 2)) + (2 + m * (9 + 2))))

theorem candBody_twin (t K m aL : ℕ) (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m)
    (r : ℕ) (hr : r < ls.length) :
    IsTwin (.seq leafF (.seq (.out (.var 7)) (.seq (.loop (.var 1) leafK) (.loop (.var 2) leafM)))) 9
      (PE (L8 t K m aL ls ++ [(r : ℤ)]) (QL aL ls)) (fun _ _ => cBlk ls t m r) (fun _ => cWu K m)
      (fun _ => muxB t K m ls.length) := by
  have hQ : MS (QL aL ls) := MS_heapAt
  have hk : (L8 t K m aL ls ++ [(r : ℤ)]).length = 9 := by simp
  have hKl := loopE (k := 9) (L := L8 t K m aL ls ++ [(r : ℤ)]) hQ (.var 1) (by simp [Atom.WS]) hk K
    (by simp [Atom.ev]) (by simp [leafK, LProg.WS, Atom.WS]) (fun q hq => leafK_twin t K m aL ls hp r hr q hq)
  have hMl := loopE (k := 9) (L := L8 t K m aL ls ++ [(r : ℤ)]) hQ (.var 2) (by simp [Atom.WS]) hk m
    (by simp [Atom.ev]) (by simp [leafM, LProg.WS, Atom.WS]) (fun q hq => leafM_twin t K m aL ls hp r hr q hq)
  have hO := out_E (L := L8 t K m aL ls ++ [(r : ℤ)]) (Q := QL aL ls) hk 7 (by omega)
  refine (seqE hQ (leafF_twin t K m aL ls hp r hr) (seqE hQ hO (seqE hQ hKl hMl))).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => ?_) (fun _ => by simp [cWu]) (fun _ => by simp)
  simp [cBlk]

/-- The work of `candP`. -/
def candW (K m n : ℕ) : ℕ := 1 + (1 + (1 + (2 + n * (cWu K m + 2))))

theorem cand_twin (t K m aL : ℕ) (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m) :
    IsTwin candP 5 (PE [(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (ls.length : ℤ)] (QL aL ls))
      (fun _ _ => (ls.map (WiredChoice.row t)).flatMap encCand) (fun _ => candW K m ls.length)
      (fun _ => muxB t K m ls.length) := by
  have hQ : MS (QL aL ls) := MS_heapAt
  have hl := loopE (k := 8) (L := L8 t K m aL ls) hQ (.var 4) (by simp [Atom.WS]) (by simp) ls.length
    (by simp [Atom.ev]) (by simp [leafF, leafK, leafM, LProg.WS, Atom.WS])
    (fun r hr => candBody_twin t K m aL ls hp r hr)
  have hl' := hl.mono (fun _ _ _ h => h) (fun _ _ _ _ => cand_eq t K m ls hp) (fun _ => le_rfl) (fun _ => le_rfl)
  refine (bindE (k := 5) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := K + m)
    (by show (K : ℤ) + (m : ℤ) = _; push_cast; ring)
    (bindE (k := 6) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := K + m + 1)
      (by show ((K + m : ℕ) : ℤ) + 1 = _; push_cast; ring)
      (bindE (k := 7) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := t + 1)
        (by show (t : ℤ) + 1 = _; push_cast; ring) hl' (Or.inl (muxB_big (by omega))))
      (Or.inl (muxB_big (by nlinarith)))) (Or.inl (muxB_big (by nlinarith)))).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => by simp [candW]) (fun _ => le_rfl)

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
