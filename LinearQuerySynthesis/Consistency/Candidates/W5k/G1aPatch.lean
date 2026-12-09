import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRLib
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aPort
set_option autoImplicit false

/-!
`patch_twin`: the constant gates of a heap-held gate list replaced in order by `finBit W b`. The
number of constant gates seen so far is kept as the heap growth: one cell is pushed per constant gate.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## Pure facts -/

/-- A constant gate. -/
def isCg : Gt → Bool
  | .const _ => true
  | .not _ => false
  | .and _ _ => false
  | .xor _ _ => false

/-- Gate `g` of `patch f j gs`. -/
def pAt (f : ℕ → ZMod 2) (j : ℕ) (gs : List Gt) (g : ℕ) : Gt :=
  if isCg (gs.getD g (.const 0)) then .const (f (j + (gs.take g).countP isCg)) else gs.getD g (.const 0)

theorem patch_eq (f : ℕ → ZMod 2) : ∀ (gs : List Gt) (j : ℕ),
    patch f j gs = (List.range gs.length).map (pAt f j gs)
  | [], _ => rfl
  | x :: gs, j => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have ht : ∀ k, (pAt f j (x :: gs) ∘ Nat.succ) k = pAt f (j + if isCg x then 1 else 0) gs k := fun k => by
      simp only [Function.comp, pAt, List.getD_cons_succ, List.take_succ_cons, List.countP_cons]
      congr 3
      omega
    rw [List.map_congr_left (fun k _ => ht k)]
    cases x <;> simp [patch, pAt, isCg, patch_eq f gs]

theorem encGt_length (y : Gt) : (encGt y).length = 3 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.length_encGt, *]

theorem encGt_eq (y : Gt) : encGt y = [(encGt y).getD 0 0, (encGt y).getD 1 0, (encGt y).getD 2 0] := by
  cases y <;> rfl

theorem tag_eq (y : Gt) : (encGt y).getD 0 0 = 0 ↔ isCg y = true := by cases y <;> simp [encGt, isCg]

theorem encGtL_length : ∀ gs : List Gt, (encGtL gs).length = gs.length * 3
  | [] => rfl
  | x :: gs => by
    rw [encGtL, List.flatMap_cons, List.length_append, ← encGtL, encGtL_length gs, encGt_length,
      List.length_cons]
    ring

theorem encGtL_getD (gs : List Gt) (g u : ℕ) (hg : g < gs.length) (hu : u < 3) :
    (encGtL gs).getD (g * 3 + u) 0 = (encGt (gs.getD g (.const 0))).getD u 0 := by
  conv_lhs => rw [encGtL, eq_map_getD gs (.const 0), List.flatMap_map]
  exact flatMap_range_getD _ 3 0 gs.length (fun j _ => encGt_length _) g u hg hu

theorem countP_take_succ (gs : List Gt) (g : ℕ) (hg : g < gs.length) :
    (gs.take (g + 1)).countP isCg = (gs.take g).countP isCg + if isCg (gs.getD g (.const 0)) then 1 else 0 := by
  rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem hg]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]

theorem pow_div_mod_two (b r : ℕ) : 2 ^ b / 2 ^ r % 2 = if r = b then 1 else 0 := by
  rcases lt_trichotomy r b with h | rfl | h
  · have hne : r ≠ b := h.ne
    simp only [hne, ↓reduceIte]
    rw [Nat.pow_div h.le (by norm_num)]
    obtain ⟨k, hk⟩ : ∃ k, b - r = k + 1 := ⟨b - r - 1, by omega⟩
    rw [hk, pow_succ, Nat.mul_mod_left]
  · simp
  · have hne : r ≠ b := h.ne'
    simp only [hne, ↓reduceIte]
    rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]

theorem finBit_val (W b j : ℕ) : (finBit W b j).val =
    if j / W % 2 = 0 then (if j % W = b then 1 else 0) else WiredRowsFinish.rho b / 2 ^ (j % W) % 2 := by
  unfold finBit
  rw [ZMod.val_natCast]
  by_cases h1 : j / W % 2 = 0
  · simp only [h1, ↓reduceIte, pow_div_mod_two]; split_ifs <;> rfl
  · simp only [h1, ↓reduceIte, Nat.mod_mod]

theorem rhoBits_getD (b W r : ℕ) (hr : r < W) :
    (encL (rhoBits b W)).getD r 0 = ((WiredRowsFinish.rho b / 2 ^ r % 2 : ℕ) : ℤ) := by
  simp [encL, rhoBits, hr]

theorem encL_rhoBits_length (b W : ℕ) : (encL (rhoBits b W)).length = W := by simp [encL, rhoBits]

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

export _root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR (pt_push)

end HE2

/-! ## The program -/

/-- The bit of a constant gate (levels: `j` 15, `j / W` 16, `j / W % 2` 17, `j % W` 18). -/
def cBit : LProg :=
  .ite (.var 17)
    (.bind .add (.var 4) (.var 18) (.hget (.var 19) (TW5.outs [.lit 0, .var 20, .lit 0])))
    (.bind .eq (.var 18) (.var 1) (TW5.outs [.lit 0, .var 19, .lit 0]))

/-- A constant gate: its number `j` is the heap growth (heap length at level 14, start at level 5). -/
def cB : LProg :=
  .hlen (.bind .sub (.var 14) (.var 5) (.bind .div (.var 15) (.var 0) (.bind .mod (.var 16) (.lit 2)
    (.bind .mod (.var 15) (.var 0) (.seq cBit (.push (.lit 0)))))))

/-- Gate `g` (level 6): read its three numbers, copy it or patch it. -/
def pBody : LProg :=
  .bind .mul (.var 6) (.lit 3) (.bind .add (.var 2) (.var 7) (.hget (.var 8)
    (.bind .add (.var 8) (.lit 1) (.hget (.var 10) (.bind .add (.var 8) (.lit 2) (.hget (.var 12)
      (.ite (.var 9) (TW5.outs [.var 9, .var 11, .var 13]) cB)))))))

/-- Parameters `[W, b, aG, n, aR]`. -/
def patchP : LProg := .hlen (.loop (.var 3) pBody)

section Patch

variable {W b aG aR h0 : ℕ} {gs : List Gt}

/-- The state before gate `g`. -/
def pInv (W b aG aR : ℕ) (gs : List Gt) (h0 g : ℕ) (m : Mem) : Prop :=
  HeapAt m aG (encGtL gs) ∧ HeapAt m aR (encL (rhoBits b W)) ∧ m.heap.length = h0 + (gs.take g).countP isCg

theorem cnt_le (gs : List Gt) (g : ℕ) : (gs.take g).countP isCg ≤ gs.length := by
  have := List.countP_le_length (p := isCg) (l := gs.take g)
  simp only [List.length_take] at this; omega

theorem rd_gate {g : ℕ} (hg : g < gs.length) (u : ℕ) (hu : u < 3) (m : Mem) (hm : HeapAt m aG (encGtL gs)) (i : ℕ)
    (hi : i = aG + g * 3 + u) : m.heap.getD i 0 = (encGt (gs.getD g (.const 0))).getD u 0 := by
  have hl := encGtL_length gs
  have hlt : g * 3 + u < gs.length * 3 := by omega
  rw [hi, Nat.add_assoc, hm.2 _ (by rw [hl]; exact hlt), encGtL_getD gs g u hg hu]

/-- The list of one candidate's parameters, with the start and the gate. -/
abbrev pL (W b aG aR : ℕ) (gs : List Gt) (h0 g : ℕ) : List ℤ :=
  [(W : ℤ), (b : ℤ), (aG : ℤ), (gs.length : ℤ), (aR : ℤ)] ++ [(h0 : ℤ)] ++ [(g : ℤ)]

theorem cB_pt (g : ℕ) (hc : isCg (gs.getD g (.const 0)) = true) (x9 x11 x13 : ℤ) :
    PT cB (pL W b aG aR gs h0 g ++ [((g * 3 : ℕ) : ℤ)] ++ [((aG + g * 3 : ℕ) : ℤ)] ++ [x9] ++
        [((aG + g * 3 + 1 : ℕ) : ℤ)] ++ [x11] ++ [((aG + g * 3 + 2 : ℕ) : ℤ)] ++ [x13])
      (pInv W b aG aR gs h0 g) (encGt (pAt (finBit W b) 0 gs g)) (1 + (1 + (1 + (1 + (1 + ((1 + 9) + 2)))))) 0 := by
  have hcnt := cnt_le gs g
  have hlG := encGtL_length gs
  set j := (gs.take g).countP isCg with hj
  have hout : encGt (pAt (finBit W b) 0 gs g) = [0, ((finBit W b j).val : ℤ), 0] := by
    simp only [pAt, hc, ↓reduceIte, Nat.zero_add, encGt]; rfl
  rw [hout]
  unfold cB
  refine pt_hlen (x := ((h0 + j : ℕ) : ℤ)) (fun m hm => by rw [hm.2.2]) ?_
  refine pt_weak (Q := fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aR (encL (rhoBits b W))) ?_
    (fun m hm => ⟨hm.1, hm.2.1⟩)
  refine pt_bind .sub (.var 14) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hQ.1.1; rw [hlG] at this; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .div (.var 15) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j / W : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hQ.1.1; rw [hlG] at this; have := Nat.div_le_self j W
      simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .mod (.var 16) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j / W % 2 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := Nat.mod_lt (j / W) (show 0 < 2 by norm_num)
      simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .mod (.var 15) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j % W : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hQ.1.1; rw [hlG] at this; have := Nat.mod_le j W
      simp only [Int.natAbs_natCast]; omega)
  have hS : StableM (fun m => HeapAt m aG (encGtL gs) ∧ HeapAt m aR (encL (rhoBits b W))) :=
    stableM_and (stableM_heapAt _ _) (stableM_heapAt _ _)
  refine pt_mono (pt_eq (pt_seq (B₁ := 0) (B₂ := 0) hS ?_ (pt_mono (W := 2) (B := 0) (pt_push (.lit 0) (by simp [Atom.WS])) le_rfl (by simp)))
    (List.append_nil _)) le_rfl (by simp)
  unfold cBit
  by_cases hq : j / W % 2 = 0
  · refine pt_iteF (.var 17) (by simp [Atom.WS]) (by simp [Atom.ev, hq]) ?_
      (by simp [TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (W := 1 + 8) ?_ (by norm_num) le_rfl
    refine pt_bind .eq (.var 18) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := if j % W = b then 1 else 0)
      (by simp [Atom.ev, Op.app]; rw [← Int.natCast_mod]; simp only [Nat.cast_inj]) ?_ (fun Z m _ _ _ hQ h => by
        split_ifs
        · show 1 < 2 ^ Z; omega
        · show 0 < 2 ^ Z; omega)
    refine pt_mono (pt_eq (pt_outs [.lit 0, .var 19, .lit 0] (by simp [Atom.WS])) ?_) (by simp)
      (by simp [argsLmax, Atom.lmax])
    rw [finBit_val]
    simp only [hq, ↓reduceIte]
    split_ifs <;> simp [Atom.ev]
  · have hq' : ((j / W % 2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hq
    refine pt_iteT (.var 17) (by simp [Atom.WS]) (by simpa [Atom.ev] using hq') ?_
      (by simp [TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (W := 1 + (2 + 6)) ?_ (by norm_num) le_rfl
    have hW : W ≠ 0 := by rintro rfl; simp at hq
    have hr : j % W < W := Nat.mod_lt _ (Nat.pos_of_ne_zero hW)
    refine pt_bind .add (.var 4) (.var 18) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((aR + j % W : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
        have := hQ.2.1; rw [encL_rhoBits_length] at this
        simp only [Int.natAbs_natCast]; omega)
    refine pt_hget (.var 19) (by simp [Atom.WS]) (x := ((WiredRowsFinish.rho b / 2 ^ (j % W) % 2 : ℕ) : ℤ))
      (fun m hm => ?_) (fun m hm => ?_) ?_
    · have e := hm.2.2 (j % W) (by rw [encL_rhoBits_length]; exact hr)
      rw [rhoBits_getD b W _ hr] at e
      rw [← e]; congr 1
    · have := hm.2.1; rw [encL_rhoBits_length] at this
      simp [Atom.ev]; omega
    refine pt_mono (pt_eq (pt_outs [.lit 0, .var 20, .lit 0] (by simp [Atom.WS])) ?_) (by simp)
      (by simp [argsLmax, Atom.lmax])
    rw [finBit_val]
    simp [Atom.ev, hq]

theorem pBody_pt (g : ℕ) (hg : g < gs.length) :
    PT pBody (pL W b aG aR gs h0 g) (pInv W b aG aR gs h0 g) (encGt (pAt (finBit W b) 0 gs g))
      (1 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + 17)))))))) 0 := by
  have hlG := encGtL_length gs
  have hb : ∀ (m : Mem), pInv W b aG aR gs h0 g m → aG + g * 3 + 2 < m.heap.length := fun m hm => by
    have := hm.1.1; rw [hlG] at this; omega
  unfold pBody
  refine pt_bind .mul (.var 6) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((g * 3 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hb m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 2) (.var 7) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((aG + g * 3 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hb m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_hget (.var 8) (by simp [Atom.WS]) (x := (encGt (gs.getD g (.const 0))).getD 0 0)
    (fun m hm => rd_gate hg 0 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega))
    (fun m hm => by have := hb m hm; simp [Atom.ev]; omega) ?_
  refine pt_bind .add (.var 8) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((aG + g * 3 + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hb m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_hget (.var 10) (by simp [Atom.WS]) (x := (encGt (gs.getD g (.const 0))).getD 1 0)
    (fun m hm => rd_gate hg 1 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega))
    (fun m hm => by have := hb m hm; simp [Atom.ev]; omega) ?_
  refine pt_bind .add (.var 8) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((aG + g * 3 + 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h => by
      have := hb m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_hget (.var 12) (by simp [Atom.WS]) (x := (encGt (gs.getD g (.const 0))).getD 2 0)
    (fun m hm => rd_gate hg 2 (by norm_num) m hm.1 _ (by simp [Atom.ev]; omega))
    (fun m hm => by have := hb m hm; simp [Atom.ev]; omega) ?_
  by_cases hc : isCg (gs.getD g (.const 0)) = true
  · refine pt_iteF (.var 9) (by simp [Atom.WS]) (by simpa [Atom.ev] using (tag_eq _).2 hc) ?_
      (by simp [TW5.outs, LProg.WS, Atom.WS])
    exact cB_pt g hc _ _ _
  · refine pt_iteT (.var 9) (by simp [Atom.WS]) (by simpa [Atom.ev] using mt (tag_eq _).1 hc) ?_
      (by simp [cB, cBit, TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (pt_eq (pt_outs [.var 9, .var 11, .var 13] (by simp [Atom.WS])) ?_) (by simp)
      (by simp [argsLmax, Atom.lmax])
    have hp : pAt (finBit W b) 0 gs g = gs.getD g (.const 0) := by simp only [pAt, hc, Bool.false_eq_true, ↓reduceIte]
    rw [hp, encGt_eq (gs.getD g (.const 0))]
    simp [Atom.ev]

end Patch

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
