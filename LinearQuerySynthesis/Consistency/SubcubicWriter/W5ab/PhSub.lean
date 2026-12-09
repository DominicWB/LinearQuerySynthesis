import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhPre

set_option autoImplicit false

/-!
`subP` (parameters `[W, b, aR]`) writes `encL (cbits W (c - 2^b))` from the bits `encL (cbits W c ++ r)` at
`aR` (the output of `rootBits_twin_pf`), bit by bit with a borrow flag on the heap (`cbits_sub`,
`borrow_succ`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP IBC.LP.TW5

/-- Output, then push. -/
theorem pt_outPush {L : List ℤ} {Q : Mem → Prop} (hQ : HeapOnly Q) (a c : Atom) (ha : a.WS L.length)
    (hc : c.WS L.length) :
    PT (.seq (.out a) (.push c)) L Q [a.ev L] (2 + 2) (max a.lmax c.lmax) ∧ HE (.seq (.out a) (.push c)) L Q [c.ev L] :=
  ⟨pt_seqH (pt_out a ha) (pt_push c hc) (fun m hm => hQ m _ (by simp [LProg.run]) hm),
    by simpa using he_seqH (he_out (Q := Q) a) (he_push (Q := Q) c) (fun m hm => hQ m _ (by simp [LProg.run]) hm)⟩

theorem op_lt_nat (a b : ℕ) : Op.app .lt (a : ℤ) (b : ℤ) = ((if a < b then 1 else 0 : ℕ) : ℤ) := by
  simp only [Op.app]; split_ifs <;> simp_all

theorem op_le_nat (a b : ℕ) : Op.app .le (a : ℤ) (b : ℤ) = ((if a ≤ b then 1 else 0 : ℕ) : ℤ) := by
  simp only [Op.app]; split_ifs <;> simp_all

theorem op_sub1 (n : ℕ) (hn : n ≤ 1) : Op.app .sub (1 : ℤ) (n : ℤ) = ((1 - n : ℕ) : ℤ) := by
  simp only [Op.app]; omega

theorem op_eq_nat (a b : ℕ) : Op.app .eq (a : ℤ) (b : ℤ) = ((if a = b then 1 else 0 : ℕ) : ℤ) := by
  simp only [Op.app]; split_ifs <;> simp_all

theorem op_monus_nat (a b : ℕ) : Op.app .monus (a : ℤ) (b : ℤ) = ((a - b : ℕ) : ℤ) := by
  simp only [Op.app]; omega

def subBody : LProg :=
  .bind .add (.var 3) (.var 4) (.hget (.var 5) (.bind .add (.var 2) (.var 4) (.hget (.var 7)
  (.bind .lt (.var 4) (.var 1) (.bind .sub (.lit 1) (.var 8) (.bind .mul (.var 10) (.var 6)
  (.bind .monus (.var 11) (.var 9) (.bind .add (.var 9) (.var 12) (.bind .le (.var 1) (.var 4)
  (.bind .mul (.var 14) (.var 6) (.bind .add (.var 8) (.var 15) (.bind .mod (.var 16) (.lit 2)
  (.seq (.out (.var 17)) (.push (.var 13)))))))))))))))

/-- **The bits of `c - 2^b`** (parameters `[W, b, aR]`). -/
def subP : LProg := .hlen (.seq (.push (.lit 1)) (.seq (.loop (.var 0) subBody) .skip))

/-- The borrow flag before bit `t`. -/
def bor (x b t : ℕ) : ℕ := if x % 2 ^ t < 2 ^ b then 1 else 0

theorem bor_zero (x b : ℕ) : bor x b 0 = 1 := by
  simp [bor, Nat.mod_one]

theorem bor_succ (x b t : ℕ) :
    bor x b (t + 1) = (if t < b then 1 else 0) + ((1 - x / 2 ^ t % 2) * bor x b t - (if t < b then 1 else 0)) := by
  have key := borrow_succ x b t
  have hb2 : x / 2 ^ t % 2 < 2 := Nat.mod_lt _ (by norm_num)
  unfold bor
  by_cases h1 : t < b
  · rw [ite_eq_left (key.2 (Or.inl h1)), ite_eq_left h1]; split_ifs <;> omega
  · rw [ite_eq_right h1]
    by_cases h2 : x / 2 ^ t % 2 = 0 <;> by_cases h3 : x % 2 ^ t < 2 ^ b
    · rw [ite_eq_left (key.2 (Or.inr ⟨h2, h3⟩)), ite_eq_left h3, h2]
    · rw [ite_eq_right (fun h => by rcases key.1 h with h | h <;> [exact h1 h; exact h3 h.2]), ite_eq_right h3]
      simp
    · rw [ite_eq_right (fun h => by rcases key.1 h with h | h <;> [exact h1 h; exact h2 h.1]), ite_eq_left h3]
      omega
    · rw [ite_eq_right (fun h => by rcases key.1 h with h | h <;> [exact h1 h; exact h2 h.1]), ite_eq_right h3]
      simp

/-- The output bit `t`. -/
def subBit (x b t : ℕ) : ℕ := (x / 2 ^ t % 2 + if b ≤ t ∧ x % 2 ^ t < 2 ^ b then 1 else 0) % 2

theorem subBit_eq (x b t : ℕ) : subBit x b t = (x / 2 ^ t % 2 + (if b ≤ t then 1 else 0) * bor x b t) % 2 := by
  unfold subBit bor
  by_cases h1 : b ≤ t <;> by_cases h3 : x % 2 ^ t < 2 ^ b
  · rw [ite_eq_left ⟨h1, h3⟩, ite_eq_left h1, ite_eq_left h3]
  · rw [ite_eq_right (fun h => h3 h.2), ite_eq_left h1, ite_eq_right h3]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp

theorem bor_le (x b t : ℕ) : bor x b t ≤ 1 := by unfold bor; split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem subBody_pt {Q : Mem → Prop} (hQ : HMono Q) {W b aR : ℕ} {l : List ℤ} (c : ℤ)
    (hQR : ∀ m, Q m → HeapAt m aR (encL (cbits W c) ++ l)) (H0 : List ℤ) (t : ℕ) (ht : t < W) :
    PT subBody ([(W : ℤ), (b : ℤ), (aR : ℤ)] ++ [(H0.length : ℤ)] ++ [(t : ℤ)])
      (fun m => Q m ∧ m.heap = H0 ++ [1] ++ (List.range t).flatMap (fun i => [((bor (low W c) b (i + 1) : ℕ) : ℤ)]))
      [((subBit (low W c) b t : ℕ) : ℤ)] (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
        (2 + 2)))))))))))))) 2 ∧
    HE subBody ([(W : ℤ), (b : ℤ), (aR : ℤ)] ++ [(H0.length : ℤ)] ++ [(t : ℤ)])
      (fun m => Q m ∧ m.heap = H0 ++ [1] ++ (List.range t).flatMap (fun i => [((bor (low W c) b (i + 1) : ℕ) : ℤ)]))
      [((bor (low W c) b (t + 1) : ℕ) : ℤ)] := by
  set x := low W c
  have hcells : (1 : ℤ) :: (List.range t).flatMap (fun i => [((bor x b (i + 1) : ℕ) : ℤ)]) =
      (List.range (t + 1)).map fun i => ((bor x b i : ℕ) : ℤ) := by
    rw [flatMap_single_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp_def, bor_zero]
  set Qh := fun m : Mem => Q m ∧ m.heap = H0 ++ [1] ++
    (List.range t).flatMap (fun i => [((bor x b (i + 1) : ℕ) : ℤ)])
  have hAt : ∀ m, Qh m → HeapAt m H0.length ((List.range (t + 1)).map fun i => ((bor x b i : ℕ) : ℤ)) := by
    intro m hm
    have := heapAt_of_eq (m := m) (H := H0) (l := (1 : ℤ) :: (List.range t).flatMap
      (fun i => [((bor x b (i + 1) : ℕ) : ℤ)])) (by rw [hm.2]; simp)
    rwa [hcells] at this
  have hR : ∀ m, Qh m → HeapAt m aR (encL (cbits W c)) := fun m hm => heapAt_take (hQR m hm.1)
  have hRl : (encL (cbits W c)).length = W := by simp [encL, cbits]
  have hbit : (encL (cbits W c)).getD t 0 = ((x / 2 ^ t % 2 : ℕ) : ℤ) := by
    rw [encL_getD, cbits_low]; simp [List.getD_eq_getElem?_getD, ht, x]
  have hbor : ((List.range (t + 1)).map fun i => ((bor x b i : ℕ) : ℤ)).getD t 0 = ((bor x b t : ℕ) : ℤ) :=
    getD_range_map _ (by omega)
  have hb1 := bor_le x b t
  have hb2 : x / 2 ^ t % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hnext := bor_succ x b t
  have hout := subBit_eq x b t
  have hQh : HeapOnly Qh := heapOnly_and hQ.heapOnly (heapOnly_eq _)
  have h22 : (2 : ℕ).size ≤ 2 := by decide
  unfold subBody
  constructor
  · refine pt_bindH .add (.var 3) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := H0.length + t)
      (by simp [Atom.ev, Op.app]) (fun m hm => by have := (hAt m hm).1; simp at this; omega) ?_
    refine pt_hgetH (.var 5) (by simp [Atom.WS]) (a := H0.length) (j := t) hAt (by simp [Atom.ev]) (by simp) ?_
    rw [hbor]
    refine pt_bindH .add (.var 2) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := aR + t)
      (by simp [Atom.ev, Op.app]) (fun m hm => by have := (hR m hm).1; omega) ?_
    refine pt_hgetH (.var 7) (by simp [Atom.WS]) (a := aR) (j := t) hR (by simp [Atom.ev]) (by omega) ?_
    rw [hbit]
    refine pt_bindN .lt (.var 4) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := if t < b then 1 else 0)
      (N := 2) (by show Op.app .lt (t : ℤ) (b : ℤ) = _; exact op_lt_nat t b) h22 (by split_ifs <;> omega) ?_
    refine pt_bindN .sub (.lit 1) (.var 8) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := 1 - x / 2 ^ t % 2) (N := 2)
      (by show Op.app .sub (1 : ℤ) ((x / 2 ^ t % 2 : ℕ) : ℤ) = _; exact op_sub1 _ (by omega)) h22 (by omega) ?_
    refine pt_bindN .mul (.var 10) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (1 - x / 2 ^ t % 2) * bor x b t) (N := 2) (by simp [Atom.ev, Op.app]) h22
      (by have := Nat.mul_le_mul (show 1 - x / 2 ^ t % 2 ≤ 1 by omega) hb1; omega) ?_
    refine pt_bindN .monus (.var 11) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (1 - x / 2 ^ t % 2) * bor x b t - (if t < b then 1 else 0)) (N := 2)
      (by show Op.app .monus (((1 - x / 2 ^ t % 2) * bor x b t : ℕ) : ℤ) (((if t < b then 1 else 0 : ℕ)) : ℤ) = _
          exact op_monus_nat _ _) h22
      (by have := Nat.mul_le_mul (show 1 - x / 2 ^ t % 2 ≤ 1 by omega) hb1; omega) ?_
    refine pt_bindN .add (.var 9) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := bor x b (t + 1)) (N := 2) (by rw [hnext]; simp [Atom.ev, Op.app]) h22
      (by have := bor_le x b (t + 1); omega) ?_
    refine pt_bindN .le (.var 1) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := if b ≤ t then 1 else 0)
      (N := 2) (by show Op.app .le (b : ℤ) (t : ℤ) = _; exact op_le_nat b t) h22 (by split_ifs <;> omega) ?_
    refine pt_bindN .mul (.var 14) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (if b ≤ t then 1 else 0) * bor x b t) (N := 2) (by simp [Atom.ev, Op.app]) h22
      (by split_ifs <;> omega) ?_
    refine pt_bindN .add (.var 8) (.var 15) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := x / 2 ^ t % 2 + (if b ≤ t then 1 else 0) * bor x b t) (N := 2) (by simp [Atom.ev, Op.app]) h22
      (by split_ifs <;> omega) ?_
    refine pt_bindN .mod (.var 16) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := subBit x b t)
      (N := 2) (by simp [Atom.ev, Op.app, hout]) h22 (by rw [hout]; omega) ?_
    exact pt_mono (pt_eq (pt_outPush hQh (.var 17) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS])).1
      (by simp [Atom.ev])) le_rfl (by simp [Atom.lmax])
  · refine he_bind .add (.var 3) (.var 4) (x := ((H0.length + t : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hgetH (.var 5) (a := H0.length) (j := t) hAt (by simp [Atom.ev]) (by simp) ?_
    rw [hbor]
    refine he_bind .add (.var 2) (.var 4) (x := ((aR + t : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hgetH (.var 7) (a := aR) (j := t) hR (by simp [Atom.ev]) (by omega) ?_
    rw [hbit]
    refine he_bind .lt (.var 4) (.var 1) (x := ((if t < b then 1 else 0 : ℕ) : ℤ))
      (by show Op.app .lt (t : ℤ) (b : ℤ) = _; exact op_lt_nat t b) ?_
    refine he_bind .sub (.lit 1) (.var 8) (x := ((1 - x / 2 ^ t % 2 : ℕ) : ℤ))
      (by show Op.app .sub (1 : ℤ) ((x / 2 ^ t % 2 : ℕ) : ℤ) = _; exact op_sub1 _ (by omega)) ?_
    refine he_bind .mul (.var 10) (.var 6) (x := (((1 - x / 2 ^ t % 2) * bor x b t : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_
    refine he_bind .monus (.var 11) (.var 9)
      (x := (((1 - x / 2 ^ t % 2) * bor x b t - (if t < b then 1 else 0) : ℕ) : ℤ))
      (by show Op.app .monus (((1 - x / 2 ^ t % 2) * bor x b t : ℕ) : ℤ) (((if t < b then 1 else 0 : ℕ)) : ℤ) = _
          exact op_monus_nat _ _) ?_
    refine he_bind .add (.var 9) (.var 12) (x := ((bor x b (t + 1) : ℕ) : ℤ)) (by rw [hnext]; simp [Atom.ev, Op.app]) ?_
    refine he_bind .le (.var 1) (.var 4) (x := ((if b ≤ t then 1 else 0 : ℕ) : ℤ))
      (by show Op.app .le (b : ℤ) (t : ℤ) = _; exact op_le_nat b t) ?_
    refine he_bind .mul (.var 14) (.var 6) (x := (((if b ≤ t then 1 else 0) * bor x b t : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_
    refine he_bind .add (.var 8) (.var 15) (x := ((x / 2 ^ t % 2 + (if b ≤ t then 1 else 0) * bor x b t : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_
    refine he_bind .mod (.var 16) (.lit 2) (x := ((subBit x b t : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, hout]) ?_
    exact (pt_outPush hQh (.var 17) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS])).2

theorem sub_pt {Q : Mem → Prop} (hQ : HMono Q) {W b aR : ℕ} {l : List ℤ} (c : ℤ) (hb : b < W)
    (hQR : ∀ m, Q m → HeapAt m aR (encL (cbits W c) ++ l)) :
    PT subP [(W : ℤ), (b : ℤ), (aR : ℤ)] Q (encL (cbits W (c - 2 ^ b))) (22 * W + 6) 2 := by
  have h := pt_tab (L := [(W : ℤ), (b : ℤ), (aR : ℤ)]) hQ (.lit 1) (by simp [Atom.WS]) (.var 0) (by simp [Atom.WS])
    rfl (C := W) (fun h0 => by simp [Atom.ev]) (body := subBody) (out := .skip)
    (by simp [subBody, LProg.WS, Atom.WS]) 1 (fun _ => rfl)
    (fun i => [((bor (low W c) b (i + 1) : ℕ) : ℤ)]) (fun t => [((subBit (low W c) b t : ℕ) : ℤ)]) (fun _ => 20) 2
    (fun H0 i hi => pt_mono (subBody_pt hQ c hQR H0 i hi).1 (by norm_num) le_rfl)
    (fun H0 i hi => (subBody_pt hQ c hQR H0 i hi).2)
    (o := []) (Wo := 0) (Bo := 0) (fun h0 => pt_skip)
  refine pt_mono (pt_eq h ?_) (by simp; omega) (by simp [Atom.lmax])
  rw [List.append_nil, cbits_sub W b c hb, flatMap_single_eq]
  simp only [encL, List.map_map, Function.comp_def, subBit, low]

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
