import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.PKit

set_option autoImplicit false

/-! Supporting definitions and lemmas (`bitF`, `pAt`, `patch_eq`, `encGt_length`, `encGt_eq`, `tag_eq`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PK

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-! ## Pure facts -/

/-- The bit function of `patchL_twin_pf`. -/
def bitF (bs : List ℕ) (j : ℕ) : ZMod 2 := ((bs.getD j 0 : ℕ) : ZMod 2)

/-- Gate `g` of `patch f j gs`. -/
def pAt (f : ℕ → ZMod 2) (j : ℕ) (gs : List Gt) (g : ℕ) : Gt :=
  if isC (gs.getD g (.const 0)) then .const (f (j + (gs.take g).countP isC)) else gs.getD g (.const 0)

theorem patch_eq (f : ℕ → ZMod 2) : ∀ (gs : List Gt) (j : ℕ),
    RowsTwin.patch f j gs = (List.range gs.length).map (pAt f j gs)
  | [], _ => rfl
  | x :: gs, j => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have ht : ∀ k, (pAt f j (x :: gs) ∘ Nat.succ) k = pAt f (j + if isC x then 1 else 0) gs k := fun k => by
      simp only [Function.comp, pAt, List.getD_cons_succ, List.take_succ_cons, List.countP_cons]
      congr 3
      omega
    rw [List.map_congr_left (fun k _ => ht k)]
    cases x <;> simp [RowsTwin.patch, pAt, isC, patch_eq f gs]

theorem encGt_length (y : Gt) : (encGt y).length = 3 := by cases y <;> rfl

theorem encGt_eq (y : Gt) : encGt y = [(encGt y).getD 0 0, (encGt y).getD 1 0, (encGt y).getD 2 0] := by
  cases y <;> rfl

theorem tag_eq (y : Gt) : (encGt y).getD 0 0 = 0 ↔ isC y = true := by cases y <;> simp [encGt, isC]

theorem encGtL_length : ∀ gs : List Gt, (encGtL gs).length = gs.length * 3
  | [] => rfl
  | x :: gs => by
    rw [encGtL, List.flatMap_cons, List.length_append, ← encGtL, encGtL_length gs, encGt_length,
      List.length_cons]
    ring

theorem flatMap_range_length {α : Type} (g : ℕ → List α) (w : ℕ) :
    ∀ n : ℕ, (∀ j < n, (g j).length = w) → ((List.range n).flatMap g).length = n * w
  | 0, _ => by simp
  | n + 1, hg => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_range_length g w n
      (fun i hi => hg i (by omega)), List.flatMap_cons, List.flatMap_nil, List.append_nil, hg n (by omega)]
    ring

theorem flatMap_range_getD {α : Type} (g : ℕ → List α) (w : ℕ) (d : α) :
    ∀ (n : ℕ), (∀ j < n, (g j).length = w) → ∀ j u, j < n → u < w →
      ((List.range n).flatMap g).getD (j * w + u) d = (g j).getD u d
  | 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, hg, j, u, hj, hu => by
    have hlen := flatMap_range_length g w n (fun i hi => hg i (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_or_ge j n with h | h
    · have hjw : j * w + u < n * w := by
        have : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at this; omega
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hjw),
        flatMap_range_getD g w d n (fun i hi => hg i (by omega)) j u h hu]
    · have hjn : j = n := by omega
      subst hjn
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

theorem eq_map_getD {α : Type} (l : List α) (d : α) : l = (List.range l.length).map fun t => l.getD t d := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem encGtL_getD (gs : List Gt) (g u : ℕ) (hg : g < gs.length) (hu : u < 3) :
    (encGtL gs).getD (g * 3 + u) 0 = (encGt (gs.getD g (.const 0))).getD u 0 := by
  conv_lhs => rw [encGtL, eq_map_getD gs (.const 0), List.flatMap_map]
  exact flatMap_range_getD _ 3 0 gs.length (fun j _ => encGt_length _) g u hg hu

theorem countP_take_succ (gs : List Gt) (g : ℕ) (hg : g < gs.length) :
    (gs.take (g + 1)).countP isC = (gs.take g).countP isC + if isC (gs.getD g (.const 0)) then 1 else 0 := by
  rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem hg]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]

/-! ## Heap effects of a branch -/

section HE2

variable {L : List ℤ} {Q : Mem → Prop}

theorem he_iteT (cA : Atom) {p q : LProg} {hs : List ℤ} (h0 : cA.ev L ≠ 0) (e : HE p L Q hs) :
    HE (.ite cA p q) L Q hs := fun m hm => by
  show (if cA.ev L ≠ 0 then p.run L m else q.run L m).heap = _
  simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
  exact e m hm

theorem he_iteF (cA : Atom) {p q : LProg} {hs : List ℤ} (h0 : cA.ev L = 0) (e : HE q L Q hs) :
    HE (.ite cA p q) L Q hs := fun m hm => by
  show (if cA.ev L ≠ 0 then p.run L m else q.run L m).heap = _
  simp only [ne_eq, h0, not_true_eq_false, ↓reduceIte]
  exact e m hm

end HE2

/-! ## The program -/

/-- The bit of a constant gate (levels: `j` 14, `[j < |bs|]` 15): bit `j` mod 2, or `0`. -/
def cBit : LProg :=
  .ite (.var 15)
    (.bind .add (.var 2) (.var 14) (.hget (.var 16) (.bind .mod (.var 17) (.lit 2)
      (TW5.outs [.lit 0, .var 18, .lit 0]))))
    (TW5.outs [.lit 0, .lit 0, .lit 0])

/-- A constant gate: its number `j` is the heap growth (heap length at level 13, start at level 4). -/
def cB : LProg :=
  .hlen (.bind .sub (.var 13) (.var 4) (.bind .lt (.var 14) (.var 3) (.seq cBit (.push (.lit 0)))))

/-- Gate `g` (level 5): read its three numbers, copy it or patch it. -/
def pBody : LProg :=
  .bind .mul (.var 5) (.lit 3) (.bind .add (.var 0) (.var 6) (.hget (.var 7)
    (.bind .add (.var 7) (.lit 1) (.hget (.var 9) (.bind .add (.var 7) (.lit 2) (.hget (.var 11)
      (.ite (.var 8) (TW5.outs [.var 8, .var 10, .var 12]) cB)))))))

/-- **The patch program**, parameters `[aG, |gs|, aB, |bs|]`. -/
def patchLP : LProg := .hlen (.loop (.var 1) pBody)

section Patch

variable {aG aB h0 : ℕ} {gs : List Gt} {bs : List ℕ}

/-- The state before gate `g`. -/
def pInv (aG aB : ℕ) (gs : List Gt) (bs : List ℕ) (h0 g : ℕ) (m : Mem) : Prop :=
  HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bs) ∧ m.heap.length = h0 + (gs.take g).countP isC

theorem cnt_le (gs : List Gt) (g : ℕ) : (gs.take g).countP isC ≤ gs.length := by
  have := List.countP_le_length (p := isC) (l := gs.take g)
  simp only [List.length_take] at this; omega

theorem rd_gate {g : ℕ} (hg : g < gs.length) (u : ℕ) (hu : u < 3) (m : Mem) (hm : HeapAt m aG (encGtL gs)) (i : ℕ)
    (hi : i = aG + g * 3 + u) : m.heap.getD i 0 = (encGt (gs.getD g (.const 0))).getD u 0 := by
  have hl := encGtL_length gs
  have hlt : g * 3 + u < gs.length * 3 := by omega
  rw [hi, Nat.add_assoc, hm.2 _ (by rw [hl]; exact hlt), encGtL_getD gs g u hg hu]

/-- The parameters, the start and the gate. -/
abbrev pL (aG aB : ℕ) (gs : List Gt) (bs : List ℕ) (h0 g : ℕ) : List ℤ :=
  [(aG : ℤ), (gs.length : ℤ), (aB : ℤ), (bs.length : ℤ)] ++ [(h0 : ℤ)] ++ [(g : ℤ)]

theorem cB_pt (g : ℕ) (hc : isC (gs.getD g (.const 0)) = true) (x8 x10 x12 : ℤ) :
    PT cB (pL aG aB gs bs h0 g ++ [((g * 3 : ℕ) : ℤ)] ++ [((aG + g * 3 : ℕ) : ℤ)] ++ [x8] ++
        [((aG + g * 3 + 1 : ℕ) : ℤ)] ++ [x10] ++ [((aG + g * 3 + 2 : ℕ) : ℤ)] ++ [x12])
      (pInv aG aB gs bs h0 g) (encGt (pAt (bitF bs) 0 gs g)) (1 + (1 + (1 + ((1 + 10) + 2)))) 0 := by
  have hcnt := cnt_le gs g
  have hlG := encGtL_length gs
  set j := (gs.take g).countP isC with hj
  have hout : encGt (pAt (bitF bs) 0 gs g) = [0, ((bs.getD j 0 % 2 : ℕ) : ℤ), 0] := by
    simp only [pAt, hc, ↓reduceIte, Nat.zero_add, encGt, bitF, ZMod.val_natCast]; rfl
  rw [hout]
  unfold cB
  refine pt_hlen (x := ((h0 + j : ℕ) : ℤ)) (fun m hm => by rw [hm.2.2]) ?_
  refine pt_weak (Q := fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bs)) ?_
    (fun m hm => ⟨hm.1, hm.2.1⟩)
  refine pt_bind .sub (.var 13) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hQ.1.1; rw [hlG] at this; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .lt (.var 14) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := if j < bs.length then 1 else 0) (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      split_ifs
      · show 1 < 2 ^ Z; omega
      · show 0 < 2 ^ Z; omega)
  have hS : StableM (fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bs)) :=
    stableM_and (stableM_heapAt _ _) (stableM_heapAt _ _)
  refine pt_mono (pt_eq (pt_seq (B₁ := 0) (B₂ := 0) hS ?_
    (pt_mono (W := 2) (B := 0) (pt_push' (.lit 0) (by simp [Atom.WS])) le_rfl (by simp)))
    (List.append_nil _)) le_rfl (by simp)
  unfold cBit
  by_cases hq : j < bs.length
  · refine pt_iteT (.var 15) (by simp [Atom.WS]) (by simp [Atom.ev, hq]) ?_
      (by simp [TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (W := 1 + (2 + (1 + 6))) ?_ (by norm_num) le_rfl
    refine pt_bind .add (.var 2) (.var 14) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((aB + j : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
        have := heapAt_encL_lt hQ.2 hq
        simp only [Int.natAbs_natCast]; omega)
    have rd : ∀ m : Mem, HeapAt m aB (encL bs) → ∀ i, i = aB + j →
        m.heap.getD i 0 = ((bs.getD j 0 : ℕ) : ℤ) := fun m h i hi => by
      rw [hi]; exact heapAt_encL h hq
    refine pt_hget (.var 16) (by simp [Atom.WS]) (x := ((bs.getD j 0 : ℕ) : ℤ))
      (fun m hm => rd m hm.2 _ (by simp [Atom.ev])) (fun m hm => ?_) ?_
    · have := heapAt_encL_lt hm.2 hq
      simp [Atom.ev]; omega
    refine pt_bind .mod (.var 17) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((bs.getD j 0 % 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
        have := Nat.mod_lt (bs.getD j 0) (show 0 < 2 by norm_num)
        simp only [Int.natAbs_natCast]; omega)
    exact pt_mono (pt_eq (pt_outs [.lit 0, .var 18, .lit 0] (by simp [Atom.WS])) (by simp [Atom.ev]))
      (by simp) (by simp [argsLmax, Atom.lmax])
  · have hd : bs.getD j 0 = 0 := List.getD_eq_default _ _ (by omega)
    refine pt_iteF (.var 15) (by simp [Atom.WS]) (by simp [Atom.ev, hq]) ?_
      (by simp [TW5.outs, LProg.WS, Atom.WS])
    exact pt_mono (pt_eq (pt_outs [.lit 0, .lit 0, .lit 0] (by simp [Atom.WS])) (by rw [hd]; simp [Atom.ev]))
      (by simp) (by simp [argsLmax, Atom.lmax])

theorem pBody_pt (g : ℕ) (hg : g < gs.length) :
    PT pBody (pL aG aB gs bs h0 g) (pInv aG aB gs bs h0 g) (encGt (pAt (bitF bs) 0 gs g))
      (1 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + 16)))))))) 0 := by
  have hlG := encGtL_length gs
  have hb : ∀ (m : Mem), pInv aG aB gs bs h0 g m → aG + g * 3 + 2 < m.heap.length := fun m hm => by
    have := hm.1.1; rw [hlG] at this; omega
  unfold pBody
  refine pt_bind .mul (.var 5) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((g * 3 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hb m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 0) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((aG + g * 3 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hb m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_hget (.var 7) (by simp [Atom.WS]) (x := (encGt (gs.getD g (.const 0))).getD 0 0)
    (fun m hm => rd_gate hg 0 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega))
    (fun m hm => by have := hb m hm; simp [Atom.ev]; omega) ?_
  refine pt_bind .add (.var 7) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((aG + g * 3 + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hb m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_hget (.var 9) (by simp [Atom.WS]) (x := (encGt (gs.getD g (.const 0))).getD 1 0)
    (fun m hm => rd_gate hg 1 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega))
    (fun m hm => by have := hb m hm; simp [Atom.ev]; omega) ?_
  refine pt_bind .add (.var 7) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((aG + g * 3 + 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hb m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_hget (.var 11) (by simp [Atom.WS]) (x := (encGt (gs.getD g (.const 0))).getD 2 0)
    (fun m hm => rd_gate hg 2 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega))
    (fun m hm => by have := hb m hm; simp [Atom.ev]; omega) ?_
  by_cases hc : isC (gs.getD g (.const 0)) = true
  · refine pt_iteF (.var 8) (by simp [Atom.WS]) (by simpa [Atom.ev] using (tag_eq _).2 hc) ?_
      (by simp [TW5.outs, LProg.WS, Atom.WS])
    exact cB_pt g hc _ _ _
  · refine pt_iteT (.var 8) (by simp [Atom.WS]) (by simpa [Atom.ev] using mt (tag_eq _).1 hc) ?_
      (by simp [cB, cBit, TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (pt_eq (pt_outs [.var 8, .var 10, .var 12] (by simp [Atom.WS])) ?_) (by simp)
      (by simp [argsLmax, Atom.lmax])
    have hp : pAt (bitF bs) 0 gs g = gs.getD g (.const 0) := by
      simp only [pAt, hc, Bool.false_eq_true, ↓reduceIte]
    rw [hp, encGt_eq (gs.getD g (.const 0))]
    simp [Atom.ev]

theorem pBody_he (g : ℕ) (hg : g < gs.length) : ∃ hs : List ℤ,
    HE pBody (pL aG aB gs bs h0 g) (pInv aG aB gs bs h0 g) hs ∧
      hs.length = if isC (gs.getD g (.const 0)) then 1 else 0 := by
  have hS : StableM (fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bs)) :=
    stableM_and (stableM_heapAt _ _) (stableM_heapAt _ _)
  set j := (gs.take g).countP isC with hj
  by_cases hc : isC (gs.getD g (.const 0)) = true
  · refine ⟨?hs, ?he, ?hl⟩
    case he =>
        unfold pBody
        refine he_bind .mul (.var 5) (.lit 3) (x := ((g * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_bind .add (.var 0) (.var 6) (x := ((aG + g * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_hget (.var 7) (x := (encGt (gs.getD g (.const 0))).getD 0 0)
          (fun m hm => rd_gate hg 0 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
        refine he_bind .add (.var 7) (.lit 1) (x := ((aG + g * 3 + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_hget (.var 9) (x := (encGt (gs.getD g (.const 0))).getD 1 0)
          (fun m hm => rd_gate hg 1 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
        refine he_bind .add (.var 7) (.lit 2) (x := ((aG + g * 3 + 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_hget (.var 11) (x := (encGt (gs.getD g (.const 0))).getD 2 0)
          (fun m hm => rd_gate hg 2 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
        refine he_iteF (.var 8) (by simpa [Atom.ev] using (tag_eq _).2 hc) ?_
        unfold cB
        refine he_hlen (x := ((h0 + j : ℕ) : ℤ)) (fun m hm => by rw [hm.2.2]) ?_
        refine he_weak (Q := fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bs)) ?_
          (fun m hm => ⟨hm.1, hm.2.1⟩)
        refine he_bind .sub (.var 13) (.var 4) (x := ((j : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
        refine he_bind .lt (.var 14) (.var 3) (x := if j < bs.length then 1 else 0)
          (by simp [Atom.ev, Op.app]) ?_
        exact he_seq (P := cBit) hS (he_noPush (P := cBit) rfl) (he_push (.lit 0))
    case hl => simp only [hc, ↓reduceIte, List.nil_append, List.length_singleton]
  · refine ⟨[], ?_, by simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_nil]⟩
    unfold pBody
    refine he_bind .mul (.var 5) (.lit 3) (x := ((g * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_bind .add (.var 0) (.var 6) (x := ((aG + g * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hget (.var 7) (x := (encGt (gs.getD g (.const 0))).getD 0 0)
      (fun m hm => rd_gate hg 0 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
    refine he_bind .add (.var 7) (.lit 1) (x := ((aG + g * 3 + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hget (.var 9) (x := (encGt (gs.getD g (.const 0))).getD 1 0)
      (fun m hm => rd_gate hg 1 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
    refine he_bind .add (.var 7) (.lit 2) (x := ((aG + g * 3 + 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hget (.var 11) (x := (encGt (gs.getD g (.const 0))).getD 2 0)
      (fun m hm => rd_gate hg 2 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega)) ?_
    exact he_iteT (.var 8) (by simpa [Atom.ev] using mt (tag_eq _).1 hc) (he_noPush rfl)

end Patch

theorem patch_loop {aG aB : ℕ} {gs : List Gt} {bs : List ℕ} (h0 : ℕ) :
    PT (.loop (.var 1) pBody) ([(aG : ℤ), (gs.length : ℤ), (aB : ℤ), (bs.length : ℤ)] ++ [(h0 : ℤ)])
      (pInv aG aB gs bs h0 0) ((List.range gs.length).flatMap fun g => encGt (pAt (bitF bs) 0 gs g))
      (2 + gs.length * 30) 0 := by
  refine pt_mono (pt_loopS (.var 1) (by simp [Atom.WS]) rfl (C := gs.length) (by simp [Atom.ev])
    (by simp [pBody, cB, cBit, TW5.outs, LProg.WS, Atom.WS]) (pInv aG aB gs bs h0) _ (fun _ => 28) 0
    (fun g hg => pt_mono (pBody_pt g hg) (by norm_num) le_rfl) (fun g hg m hm => ?_)) (by simp) le_rfl
  obtain ⟨hs, he, hl⟩ := pBody_he (aG := aG) (aB := aB) (bs := bs) (h0 := h0) g hg
  refine ⟨stableM_heapAt _ _ m _ _ hm.1, stableM_heapAt _ _ m _ _ hm.2.1, ?_⟩
  rw [he m hm, List.length_append, hl, hm.2.2, countP_take_succ gs g hg, Nat.add_assoc]

theorem patch_pt {aG aB : ℕ} {gs : List Gt} {bs : List ℕ} :
    PT patchLP [(aG : ℤ), (gs.length : ℤ), (aB : ℤ), (bs.length : ℤ)]
      (fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bs))
      ((List.range gs.length).flatMap fun g => encGt (pAt (bitF bs) 0 gs g)) (1 + (2 + gs.length * 30)) 0 :=
  pt_exists (R := fun h0 m => m.heap.length = h0) 0
    (fun h0 => pt_hlen (x := (h0 : ℤ)) (fun m hm => by rw [hm.2])
      (pt_weak (patch_loop h0) (fun m hm => ⟨hm.1.1, hm.1.2, by simp [hm.2]⟩)))
    (fun m _ => ⟨_, rfl⟩)

end PK

open PK
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-- **Patch-step twin `patchL_twin_explicit`** (work `33 (|gs| + 1)`, fit width `0`, stronger than `patchL_twin_pf`). -/
theorem patchL_twin_explicit (gs : List Gt) (bs : List ℕ) (aG aB : ℕ) :
    IsTwin patchLP 4 (fun xs mm => xs = [(aG : ℤ), (gs.length : ℤ), (aB : ℤ), (bs.length : ℤ)] ∧
        HeapAt mm aG (encGtL gs) ∧ HeapAt mm aB (encL bs))
      (fun _ _ => encGtL (RowsTwin.patch (fun j => ((bs.getD j 0 : ℕ) : ZMod 2)) 0 gs))
      (fun _ => 33 * (gs.length + 1)) (fun _ => 0) :=
  ofPT patch_pt (by rw [show (fun j => ((bs.getD j 0 : ℕ) : ZMod 2)) = bitF bs from rfl, patch_eq,
    encGtL, List.flatMap_map]) (by omega) le_rfl

/-- **Patch-step twin `patchL_twin_pf`**, derived from `patchL_twin_explicit`. -/
theorem patchL_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (gs : List Gt) (bs : List ℕ) (aG aB : ℕ),
    IsTwin T 4 (fun xs mm => xs = [(aG : ℤ), (gs.length : ℤ), (aB : ℤ), (bs.length : ℤ)] ∧
        HeapAt mm aG (encGtL gs) ∧ HeapAt mm aB (encL bs))
      (fun _ _ => encGtL (RowsTwin.patch (fun j => ((bs.getD j 0 : ℕ) : ZMod 2)) 0 gs))
      (fun _ => C * (gs.length + 1)) (fun _ => C) :=
  ⟨patchLP, 33, fun gs bs aG aB =>
    (patchL_twin_explicit gs bs aG aB).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => Nat.zero_le _)⟩

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

