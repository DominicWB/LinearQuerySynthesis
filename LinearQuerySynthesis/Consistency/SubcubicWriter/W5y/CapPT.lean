import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapPure

set_option autoImplicit false

/-!
`exprP_pt` (the encoded zeroed expression), `bitsP_pt` (the patch bits), `rangeP_pt` (the source
table). Every number they form is a parameter, a loop counter, a literal at most `12`, or `t - e`
(`|t - e| < 2^Z` as both are parameters or counters): fit width `12`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PK

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

theorem ev_last (L : List ℤ) (x : ℤ) : (Atom.var L.length).ev (L ++ [x]) = x := getD_snoc_eq L x

theorem ev_snoc (L : List ℤ) (x : ℤ) {i : ℕ} (h : i < L.length) : (Atom.var i).ev (L ++ [x]) = L.getD i 0 :=
  getD_append_lt h

theorem natAbs_sub_lt {a b N : ℕ} (ha : a < N) (hb : b < N) : ((a : ℤ) - (b : ℤ)).natAbs < N := by
  rcases Int.natAbs_eq ((a : ℤ) - (b : ℤ)) with h | h <;> omega

theorem stableM_true : StableM (fun _ : Mem => True) := fun _ _ _ _ => trivial

/-! ## The encoded expression -/

theorem blk_pt (W e n i : ℕ) :
    PT (.bind .monus (.var 0) (.lit 1) (TW5.outs blkAtoms)) ([(W : ℤ), (e : ℤ), (n : ℤ)] ++ [(i : ℤ)])
      (fun _ => True) (blkV W i) (1 + 96) 12 := by
  refine pt_bind .monus (.var 0) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((W - 1 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; omega) ?_ (fun Z m _ hE _ _ _ => ?_)
  · exact pt_mono (pt_eq (pt_outs blkAtoms (by simp [blkAtoms, Atom.WS])) (by simp [blkAtoms, blkV, Atom.ev]))
      (by simp [blkAtoms]) (by simp [argsLmax, blkAtoms, Atom.lmax])
  · have := envB_lt hE (x := W) (by simp)
    simp only [Int.natAbs_natCast]; omega

theorem exprP_pt (W e n : ℕ) :
    PT exprP [(W : ℤ), (e : ℤ), (n : ℤ)] (fun _ => True)
      (TwinLX.encLEs ([RowsTwin.zeroCst (WiredOverflow.expr W (2 ^ (e + 1)) n)].map Refined.LX.LE.e))
      (99 * n + 18) 12 := by
  rw [encLEs_zs]
  have h1 : PT (TW5.outs [.lit 1, .lit 0, .lit 0, .lit 0]) [(W : ℤ), (e : ℤ), (n : ℤ)] (fun _ => True)
      [1, 0, 0, 0] 8 12 :=
    pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) (by simp [Atom.ev])) (by simp)
      (by simp [argsLmax, Atom.lmax])
  have h3 : PT (TW5.outs [.lit 6, .lit (-1), .lit 0, .lit 0]) [(W : ℤ), (e : ℤ), (n : ℤ)] (fun _ => True)
      [6, -1, 0, 0] 8 12 :=
    pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) (by simp [Atom.ev])) (by simp)
      (by simp [argsLmax, Atom.lmax])
  have h2 := pt_loop (L := [(W : ℤ), (e : ℤ), (n : ℤ)]) (Q := fun _ => True) (.var 2) (by simp [Atom.WS]) rfl
    (C := n) (by simp [Atom.ev]) stableM_true (body := .bind .monus (.var 0) (.lit 1) (TW5.outs blkAtoms))
    (by simp [blkAtoms, TW5.outs, LProg.WS, Atom.WS]) (blkV W) (fun _ => 1 + 96) 12 (fun i _ => blk_pt W e n i)
  refine pt_mono (pt_seq stableM_true h1 (pt_seq stableM_true h2 h3)) ?_ (by simp)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-! ## The patch bits -/

theorem oneB_pt {Q : Mem → Prop} (L : List ℤ) (t : ℕ) :
    PT (oneB L.length) (L ++ [(t : ℤ)]) Q [if t = 0 then (1 : ℤ) else 0] (1 + 2) 0 := by
  unfold oneB
  have hx : Op.app .eq ((Atom.var L.length).ev (L ++ [(t : ℤ)])) ((Atom.lit 0).ev (L ++ [(t : ℤ)])) =
      if t = 0 then 1 else 0 := by
    rw [ev_last]
    show (if (t : ℤ) = 0 then (1 : ℤ) else 0) = if t = 0 then 1 else 0
    split_ifs <;> omega
  refine pt_bind .eq (.var L.length) (.lit 0) (by simp [Atom.WS]) (by simp [Atom.WS]) hx ?_
    (fun Z m _ _ _ _ h => by split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
  have hv : (Atom.var (L.length + 1)).ev (L ++ [(t : ℤ)] ++ [if t = 0 then (1 : ℤ) else 0]) =
      if t = 0 then 1 else 0 := by
    rw [show L.length + 1 = (L ++ [(t : ℤ)]).length by simp]; exact ev_last _ _
  refine pt_eq (pt_outs [.var (L.length + 1)] (by simp [Atom.WS])) ?_
  simp only [List.map_cons, List.map_nil, hv]

theorem capB_pt {Q : Mem → Prop} (L : List ℤ) (e t : ℕ) (h1 : 1 < L.length) (he : L.getD 1 0 = (e : ℤ)) :
    PT (capB L.length) (L ++ [(t : ℤ)]) Q [if t = e + 1 then (1 : ℤ) else 0] (1 + (1 + 2)) 0 := by
  unfold capB
  have hev1 : (Atom.var 1).ev (L ++ [(t : ℤ)]) = (e : ℤ) := by rw [ev_snoc L _ (by omega), he]
  have hx1 : Op.app .sub ((Atom.var L.length).ev (L ++ [(t : ℤ)])) ((Atom.var 1).ev (L ++ [(t : ℤ)])) =
      (t : ℤ) - (e : ℤ) := by rw [ev_last, hev1]; rfl
  refine pt_bind .sub (.var L.length) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]; omega) hx1 ?_
    (fun Z m _ hE _ _ _ => ?_)
  · have hx2 : Op.app .eq ((Atom.var (L.length + 1)).ev (L ++ [(t : ℤ)] ++ [(t : ℤ) - (e : ℤ)]))
        ((Atom.lit 1).ev (L ++ [(t : ℤ)] ++ [(t : ℤ) - (e : ℤ)])) = if t = e + 1 then 1 else 0 := by
      rw [show L.length + 1 = (L ++ [(t : ℤ)]).length by simp, ev_last]
      show (if (t : ℤ) - (e : ℤ) = 1 then (1 : ℤ) else 0) = if t = e + 1 then 1 else 0
      split_ifs <;> omega
    refine pt_bind .eq (.var (L.length + 1)) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) hx2 ?_
      (fun Z m _ _ _ _ h => by split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
    have hv : (Atom.var (L.length + 2)).ev (L ++ [(t : ℤ)] ++ [(t : ℤ) - (e : ℤ)] ++
        [if t = e + 1 then (1 : ℤ) else 0]) = if t = e + 1 then 1 else 0 := by
      rw [show L.length + 2 = (L ++ [(t : ℤ)] ++ [(t : ℤ) - (e : ℤ)]).length by simp]; exact ev_last _ _
    refine pt_eq (pt_outs [.var (L.length + 2)] (by simp [Atom.WS])) ?_
    simp only [List.map_cons, List.map_nil, hv]
  · have ht : t < 2 ^ Z := envB_lt hE (x := t) (by simp)
    have heZ : e < 2 ^ Z := by
      have hmem : L.getD 1 0 ∈ L ++ [(t : ℤ)] := by
        rw [List.getD_eq_getElem _ _ (by omega)]; simp
      rw [he] at hmem
      exact envB_lt hE hmem
    exact natAbs_sub_lt ht heZ

theorem onesLoop_pt {Q : Mem → Prop} (hS : StableM Q) (L : List ℤ) (W : ℕ) (hW : L.getD 0 0 = (W : ℤ))
    (h0 : 0 < L.length) :
    PT (.loop (.var 0) (oneB L.length)) L Q (onesZ W) (2 + W * 5) 0 := by
  have hC : ((Atom.var 0).ev L).toNat = W := by
    rw [show (Atom.var 0).ev L = L.getD 0 0 from rfl, hW]; simp
  refine pt_mono (pt_loop (.var 0) (by simp [Atom.WS]; omega) rfl (C := W) hC hS
    (by simp [oneB, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 1 + 2) 0 (fun t _ => oneB_pt L t)) ?_ le_rfl
  simp [Finset.sum_const]

theorem capsLoop_pt {Q : Mem → Prop} (hS : StableM Q) (L : List ℤ) (W e : ℕ) (hW : L.getD 0 0 = (W : ℤ))
    (h1 : 1 < L.length) (he : L.getD 1 0 = (e : ℤ)) :
    PT (.loop (.var 0) (capB L.length)) L Q (capsZ W e) (2 + W * 6) 0 := by
  have hC : ((Atom.var 0).ev L).toNat = W := by
    rw [show (Atom.var 0).ev L = L.getD 0 0 from rfl, hW]; simp
  refine pt_mono (pt_loop (.var 0) (by simp [Atom.WS]; omega) rfl (C := W) hC hS
    (by simp [capB, TW5.outs, LProg.WS, Atom.WS]; omega) _ (fun _ => 1 + (1 + 2)) 0
    (fun t _ => capB_pt L e t h1 he)) ?_ le_rfl
  simp [Finset.sum_const]

theorem bitBlk_pt (W e n i : ℕ) :
    PT bitBlk ([(W : ℤ), (e : ℤ), (n : ℤ)] ++ [(i : ℤ)]) (fun _ => True)
      (onesZ W ++ (capsZ W e ++ (onesZ W ++ capsZ W e))) (8 + W * 22) 0 := by
  have hL : ([(W : ℤ), (e : ℤ), (n : ℤ)] ++ [(i : ℤ)]).length = 4 := rfl
  have o := onesLoop_pt (Q := fun _ => True) stableM_true ([(W : ℤ), (e : ℤ), (n : ℤ)] ++ [(i : ℤ)]) W rfl
    (by simp)
  have c := capsLoop_pt (Q := fun _ => True) stableM_true ([(W : ℤ), (e : ℤ), (n : ℤ)] ++ [(i : ℤ)]) W e rfl
    (by simp) rfl
  rw [hL] at o c
  refine pt_mono (pt_seq stableM_true o (pt_seq stableM_true c (pt_seq stableM_true o c))) ?_ (by simp)
  omega

theorem bitsP_pt (W e n : ℕ) :
    PT bitsP [(W : ℤ), (e : ℤ), (n : ℤ)] (fun _ => True) (bitsV W e n)
      (8 + W * 5 + n * (10 + W * 22)) 1 := by
  have h1 : PT (TW5.outs [.lit 0, .lit 1]) [(W : ℤ), (e : ℤ), (n : ℤ)] (fun _ => True) [0, 1] 4 1 :=
    pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) (by simp [Atom.ev])) (by simp)
      (by simp [argsLmax, Atom.lmax])
  have o := onesLoop_pt (Q := fun _ => True) stableM_true [(W : ℤ), (e : ℤ), (n : ℤ)] W rfl (by simp)
  have hl := pt_loop (L := [(W : ℤ), (e : ℤ), (n : ℤ)]) (Q := fun _ => True) (.var 2) (by simp [Atom.WS]) rfl
    (C := n) (by simp [Atom.ev]) stableM_true (body := bitBlk)
    (by simp [bitBlk, oneB, capB, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 8 + W * 22) 0
    (fun i _ => bitBlk_pt W e n i)
  refine pt_mono (pt_seq stableM_true h1 (pt_seq stableM_true o hl)) ?_ (by simp)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  nlinarith

/-! ## The source table -/

theorem rangeP_pt (N : ℕ) : PT rangeP [(N : ℤ)] (fun _ => True) (encL (List.range N)) (2 + N * 4) 0 := by
  refine pt_mono (pt_eq (pt_loop (.var 0) (by simp [Atom.WS]) rfl (C := N) (by simp [Atom.ev]) stableM_true
    (by simp [TW5.outs, LProg.WS, Atom.WS]) (fun t => [(t : ℤ)]) (fun _ => 2) 0
    (fun t _ => pt_eq (pt_outs [.var 1] (by simp [Atom.WS])) (by simp [Atom.ev]))) ?_) ?_ le_rfl
  · rw [flatMap_single]; rfl
  · simp [Finset.sum_const]

end PK

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
