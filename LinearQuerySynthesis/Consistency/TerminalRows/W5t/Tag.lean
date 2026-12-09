import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Mux
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Lib
set_option autoImplicit false

/-!
`test b ps c` in closed form (`test_eq`): the constant `[c / 2^n = 0]`, then for `t < n` (bit
`i = n - 1 - t`) the gates `not ps[i]`, `and (b + 2 t) (bit i of c ? ps[i]: b + 2 t + 1)`.
The twin pushes the table `c / 2^i`, `i ≤ n`, on the heap (`tabP`), writes the constant, then the
`n` blocks (`tagP`, `tag_pt`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GuardTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-! ## Closed form -/

/-- Block `t` of the tag test with `n` pins (bit `n - 1 - t`). -/
def tagBlk (b c n : ℕ) (ps : List ℕ) (t : ℕ) : List Gt :=
  [.not (ps.getD (n - 1 - t) 0), .and (b + 2 * t)
    (if c / 2 ^ (n - 1 - t) % 2 = 1 then ps.getD (n - 1 - t) 0 else b + 2 * t + 1)]

theorem test_eq (b : ℕ) : ∀ (ps : List ℕ) (c : ℕ),
    RecordDispatchTags.test b ps c =
      Gt.const (if c / 2 ^ ps.length = 0 then 1 else 0) ::
        (List.range ps.length).flatMap (tagBlk b c ps.length ps)
  | [], c => by simp [RecordDispatchTags.test]
  | j :: js, c => by
    have hl := RecordDispatchTags.length b js (c / 2)
    have ih := test_eq b js (c / 2)
    simp only [RecordDispatchTags.test, hl]
    rw [ih, List.length_cons, List.range_succ, List.flatMap_append, List.cons_append]
    have hc : c / 2 ^ (js.length + 1) = c / 2 / 2 ^ js.length := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    refine congrArg₂ List.cons (by rw [hc]) ?_
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun t ht => ?_) ?_
    · have ht' : t < js.length := List.mem_range.mp ht
      have e1 : js.length + 1 - 1 - t = (js.length - 1 - t) + 1 := by omega
      simp only [tagBlk, e1, List.getD_cons_succ]
      rw [show c / 2 ^ (js.length - 1 - t + 1) = c / 2 / 2 ^ (js.length - 1 - t) by
        rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]]
    · simp only [tagBlk, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        show js.length + 1 - 1 - js.length = 0 by omega, List.getD_cons_zero, pow_zero, Nat.div_one]
      congr 2

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (encGtL_append)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (encGtL_flatMap)

/-! ## The twin -/

/-- Block `t` (level `8`) over `[b, c, a, n, h0, h0 + n, c / 2^n, e]`. -/
def tagBlkP : LProg :=
  .bind .sub (.var 3) (.var 8) <| .bind .sub (.var 9) (.lit 1) <| .bind .add (.var 2) (.var 10) <|
  .hget (.var 11) <| .bind .add (.var 4) (.var 10) <| .hget (.var 13) <| .bind .mod (.var 14) (.lit 2) <|
  .bind .mul (.lit 2) (.var 8) <| .bind .add (.var 0) (.var 16) <| .bind .add (.var 17) (.lit 1) <|
  .seq (outs [.lit 1, .var 12, .lit 0, .lit 2, .var 17]) (.ite (.var 15) (outs [.var 12]) (outs [.var 18]))

/-- After the table (address at level `4`): the constant, then the blocks. -/
def tagBodyP : LProg :=
  .bind .add (.var 4) (.var 3) <| .hget (.var 5) <| .bind .eq (.var 6) (.lit 0) <|
  .seq (outs [.lit 0, .var 7, .lit 0]) (.loop (.var 3) tagBlkP)

/-- **The tag-test twin** over `[b, c, a, n]`. -/
def tagP : LProg := tabP .div 2 (.var 1) (.var 3) 4 tagBodyP

/-- The table `c / 2^i`. -/
def halfTab (c n : ℕ) : List ℤ := (List.range (n + 1)).map fun i => ((c / 2 ^ i : ℕ) : ℤ)

/-- The heap facts after the table. -/
def tagQ (a h0 c : ℕ) (ps : List ℕ) (m : Mem) : Prop := HeapAt m a (encL ps) ∧ HeapAt m h0 (halfTab c ps.length)

theorem hs_tagQ (a h0 c : ℕ) (ps : List ℕ) : HS (tagQ a h0 c ps) :=
  hs_and (hs_heapAt _ _) (hs_heapAt _ _)

theorem halfTab_getD {c n i : ℕ} (hi : i ≤ n) : (halfTab c n).getD i 0 = ((c / 2 ^ i : ℕ) : ℤ) := by
  simp [halfTab, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hi]

theorem halfTab_length (c n : ℕ) : (halfTab c n).length = n + 1 := by simp [halfTab]

theorem tagBlk_pt (b c a h0 : ℕ) (ps : List ℕ) (e : ℤ) (t : ℕ) (ht : t < ps.length) :
    PT tagBlkP ([(b : ℤ), (c : ℤ), (a : ℤ), (ps.length : ℤ)] ++ [(h0 : ℤ)] ++ [((h0 + ps.length : ℕ) : ℤ)] ++
        [((c / 2 ^ ps.length : ℕ) : ℤ)] ++ [e] ++ [(t : ℤ)])
      (tagQ a h0 c ps) (encGtL (tagBlk b c ps.length ps t)) 30 ((b + 2 * ps.length + 1).size + 2) := by
  set n := ps.length with hn
  have hi : n - 1 - t < n := by omega
  refine pt_mono (W := 1 + (1 + (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + 13)))))))))) ?_ (by norm_num) le_rfl
  refine pt_bind .sub (.var 3) (.var 8) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((n - t : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; omega) ?_ (fun Z m _ hE _ _ _ => ?_)
  swap
  · have := hE (n : ℤ) (by simp); simp at this ⊢; omega
  refine pt_bind .sub (.var 9) (.lit 1) (by simp [Atom.WS]) trivial (x := ((n - 1 - t : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; omega) ?_ (fun Z m _ hE _ _ _ => ?_)
  swap
  · have := hE (n : ℤ) (by simp); simp at this ⊢; omega
  refine pt_bind .add (.var 2) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((a + (n - 1 - t) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hq _ => ?_)
  swap
  · have := hq.1.1; have := hM.2.2.2; simp [encL] at *; omega
  refine pt_hget (.var 11) (by simp [Atom.WS]) (x := ((ps.getD (n - 1 - t) 0 : ℕ) : ℤ))
    (fun m hq => ?_) (fun m hq => ?_) ?_
  · simp only [Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact heapAt_encL hq.1 hi
  · simp only [Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact heapAt_encL_lt hq.1 hi
  refine pt_bind .add (.var 4) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h0 + (n - 1 - t) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hq _ => ?_)
  swap
  · have := hq.2.1; have := hM.2.2.2; simp [halfTab] at *; omega
  refine pt_hget (.var 13) (by simp [Atom.WS]) (x := ((c / 2 ^ (n - 1 - t) : ℕ) : ℤ))
    (fun m hq => ?_) (fun m hq => ?_) ?_
  · simp only [Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    rw [hq.2.2 _ (by rw [halfTab_length]; omega), halfTab_getD (by omega)]
  · simp only [Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    have := hq.2.1; rw [halfTab_length] at this; omega
  refine pt_bind .mod (.var 14) (.lit 2) (by simp [Atom.WS]) trivial
    (x := ((c / 2 ^ (n - 1 - t) % 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z m hB _ _ _ _ => ?_)
  swap
  · have : 1 < 2 ^ Z := one_lt_pow (by omega)
    simp only [Int.natAbs_natCast]; omega
  refine pt_bind .mul (.lit 2) (.var 8) trivial (by simp [Atom.WS]) (x := ((2 * t : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · have := lt_of_size_le hB; simp only [Int.natAbs_natCast]; omega
  refine pt_bind .add (.var 0) (.var 16) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((b + 2 * t : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · have := lt_of_size_le hB; simp only [Int.natAbs_natCast]; omega
  refine pt_bind .add (.var 17) (.lit 1) (by simp [Atom.WS]) trivial (x := ((b + 2 * t + 1 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · have := lt_of_size_le hB; simp only [Int.natAbs_natCast]; omega
  have hS := (hs_tagQ a h0 c ps).stable
  have hr : c / 2 ^ (n - 1 - t) % 2 = 0 ∨ c / 2 ^ (n - 1 - t) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hB2 : ∀ (as : List Atom), argsLmax as ≤ 2 → argsLmax as ≤ (b + 2 * n + 1).size + 2 :=
    fun _ h => le_trans h (by omega)
  rcases hr with hr | hr
  · refine pt_eq (pt_mono (pt_seq hS (pt_outs [.lit 1, .var 12, .lit 0, .lit 2, .var 17] (by simp [Atom.WS]))
      (pt_iteF (.var 15) (by simp [Atom.WS]) (by simp [Atom.ev, hr])
        (pt_outs [.var 18] (by simp [Atom.WS])) (by simp [outs, LProg.WS, Atom.WS]))) (by simp) ?_) ?_
    · simp [argsLmax, Atom.lmax]
    · simp [tagBlk, encGtL, encGt, Atom.ev, hr]
  · refine pt_eq (pt_mono (pt_seq hS (pt_outs [.lit 1, .var 12, .lit 0, .lit 2, .var 17] (by simp [Atom.WS]))
      (pt_iteT (.var 15) (by simp [Atom.WS]) (by simp [Atom.ev, hr])
        (pt_outs [.var 12] (by simp [Atom.WS])) (by simp [outs, LProg.WS, Atom.WS]))) (by simp) ?_) ?_
    · simp [argsLmax, Atom.lmax]
    · simp [tagBlk, encGtL, encGt, Atom.ev, hr]

theorem tagBody_pt (b c a h0 : ℕ) (ps : List ℕ) :
    PT tagBodyP ([(b : ℤ), (c : ℤ), (a : ℤ), (ps.length : ℤ)] ++ [(h0 : ℤ)]) (tagQ a h0 c ps)
      (encGtL (RecordDispatchTags.test b ps c)) (12 + 32 * ps.length) ((b + 2 * ps.length + 1).size + 2) := by
  set n := ps.length with hn
  have hS := (hs_tagQ a h0 c ps).stable
  refine pt_mono (W := 1 + (2 + (1 + (6 + (2 + 32 * n))))) ?_ (by omega) le_rfl
  refine pt_bind .add (.var 4) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((h0 + n : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hq _ => ?_)
  swap
  · have h1 := hq.2.1; rw [halfTab_length] at h1; have := hM.2.2.2; simp only [Int.natAbs_natCast]; omega
  refine pt_hget (.var 5) (by simp [Atom.WS]) (x := ((c / 2 ^ n : ℕ) : ℤ)) (fun m hq => ?_) (fun m hq => ?_) ?_
  · simp only [Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    rw [hq.2.2 _ (by rw [halfTab_length]; omega), halfTab_getD le_rfl]
  · simp only [Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    have h1 := hq.2.1; rw [halfTab_length] at h1; omega
  refine pt_bind .eq (.var 6) (.lit 0) (by simp [Atom.WS]) trivial
    (x := if c / 2 ^ n = 0 then 1 else 0) (by simp only [Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Op.app, Nat.cast_eq_zero]) ?_ (fun Z m hB _ _ _ _ => ?_)
  swap
  · have h2 : 1 < 2 ^ Z := one_lt_pow (by omega)
    split_ifs <;> simp [h2]
  have hloop := pt_loop (L := [(b : ℤ), (c : ℤ), (a : ℤ), (n : ℤ)] ++ [(h0 : ℤ)] ++ [((h0 + n : ℕ) : ℤ)] ++
      [((c / 2 ^ n : ℕ) : ℤ)] ++ [if c / 2 ^ n = 0 then 1 else 0]) (Q := tagQ a h0 c ps)
    (.var 3) (by simp [Atom.WS]) rfl (C := n) (by simp [Atom.ev]) hS
    (by simp [tagBlkP, outs, LProg.WS, Atom.WS]) (fun t => encGtL (tagBlk b c n ps t)) (fun _ => 30) _
    (fun t ht => tagBlk_pt b c a h0 ps _ t ht)
  refine pt_eq (pt_mono (pt_seq hS (pt_outs [.lit 0, .var 7, .lit 0] (by simp [Atom.WS])) hloop)
    (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, List.length_cons, List.length_nil]; omega)
    (by simp [argsLmax, Atom.lmax, ← hn])) ?_
  rw [test_eq, encGtL, List.flatMap_cons, ← encGtL, encGtL_flatMap]
  simp only [List.map_cons, List.map_nil, Atom.ev, encGt, List.cons_append, List.nil_append]
  simp only [
    List.getD_cons_succ, List.getD_cons_zero]
  split_ifs <;> rfl

theorem tag_pt (b c a : ℕ) (ps : List ℕ) :
    PT tagP [(b : ℤ), (c : ℤ), (a : ℤ), (ps.length : ℤ)] (fun m => HeapAt m a (encL ps))
      (encGtL (RecordDispatchTags.test b ps c)) (17 + 40 * ps.length) ((b + 2 * ps.length + 1).size + 2) := by
  refine pt_mono (pt_tab (o := .div) (v := 2) (x0 := .var 1) (c := .var 3) (k := 4) (body := tagBodyP) rfl
    (hs_heapAt _ _) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl (fun i => ((c / 2 ^ i : ℕ) : ℤ))
    (K := ps.length) (by simp [Atom.ev]) (by simp [Atom.ev]) (fun i => ?_) (Bt := 0) (fun Z _ hE i _ => ?_)
    (fun h => tagBody_pt b c a h ps)) ?_ ?_
  · have e : c / 2 ^ (i + 1) = c / 2 ^ i / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [e]; simp only [Op.app]; omega
  · have := hE (c : ℤ) (by simp)
    simp only [Int.natAbs_natCast] at this ⊢
    exact lt_of_le_of_lt (Nat.div_le_self _ _) this
  · omega
  · simp [Atom.lmax]


end GuardTwin

end RandomSubcubic

end LinearQuerySynthesis
