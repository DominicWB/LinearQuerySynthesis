import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ag.Facts

set_option autoImplicit false

/-!
# The resize twin

`resP` (3 parameters: heap address `a` of a nonempty wire list `l`, its length, the width `V`) writes
`WiredScreen.resize l V` as a table read (`resize_eq`), with work `2 + 10 V` and no literal beyond `1`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5ag

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag

/-- Values of the argument list below `2^Z`. -/
theorem envB_get {Z : ℕ} {L : List ℤ} (hE : EnvB Z L) {x : ℕ} (hx : (x : ℤ) ∈ L) : x < 2 ^ Z := by
  have := hE _ hx; simpa using this

theorem flatMap_single {α β : Type} (f : α → β) (l : List α) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

/-- The resize twin: `out l[min t (n-1)]` for `t < V`. -/
def resP : LProg :=
  .loop (av 2)
    (.bind .sub (av 1) (al 1)
      (.bind .monus (av 3) (av 4)
        (.bind .sub (av 3) (av 5)
          (.bind .add (av 0) (av 6)
            (.hget (av 7) (outs [av 8]))))))

theorem resP_pt (a V : ℕ) (l : List ℕ) (hl : l ≠ []) :
    PT resP [(a : ℤ), (l.length : ℤ), (V : ℤ)] (fun m => HeapAt m a (encL l)) (encL (WiredScreen.resize l V))
      (2 + 10 * V) 0 := by
  have hn : 0 < l.length := List.length_pos_of_ne_nil hl
  have hS : StableM (fun m => HeapAt m a (encL l)) := (hmono_heapAt a (encL l)).stableM
  set L : List ℤ := [(a : ℤ), (l.length : ℤ), (V : ℤ)] with hL
  have hbody : ∀ t < V, PT (.bind .sub (av 1) (al 1)
      (.bind .monus (av 3) (av 4)
        (.bind .sub (av 3) (av 5)
          (.bind .add (av 0) (av 6)
            (.hget (av 7) (outs [av 8]))))))
      (L ++ [(t : ℤ)]) (fun m => HeapAt m a (encL l))
      [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)] 8 0 := by
    intro t ht
    have e1 : Op.app .sub ((av 1).ev (L ++ [(t : ℤ)])) ((al 1).ev (L ++ [(t : ℤ)])) =
        ((l.length - 1 : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]; omega
    have e2 : Op.app .monus ((av 3).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)]))
        ((av 4).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)])) = ((t - (l.length - 1) : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]; omega
    have e3 : Op.app .sub ((av 3).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++
          [((t - (l.length - 1) : ℕ) : ℤ)]))
        ((av 5).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)])) =
        ((min t (l.length - 1) : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]; omega
    have e4 : Op.app .add ((av 0).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++
          [((t - (l.length - 1) : ℕ) : ℤ)] ++ [((min t (l.length - 1) : ℕ) : ℤ)]))
        ((av 6).ev (L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)] ++
          [((min t (l.length - 1) : ℕ) : ℤ)])) = ((a + min t (l.length - 1) : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]
    set L5 := L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)] ++
      [((min t (l.length - 1) : ℕ) : ℤ)] ++ [((a + min t (l.length - 1) : ℕ) : ℤ)] with hL5
    have hmin : min t (l.length - 1) < l.length := by omega
    have hO : PT (outs [av 8]) (L5 ++ [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)])
        (fun m => HeapAt m a (encL l)) [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)] 2 0 := by
      have := pt_outs (L := L5 ++ [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)])
        (Q := fun m => HeapAt m a (encL l)) [av 8] (by simp [hL5, hL, Atom.WS])
      refine pt_eq (pt_mono this (by simp) (by simp [argsLmax, Atom.lmax])) ?_
      simp [hL5, hL, Atom.ev]
    have ha7 : ((av 7).ev L5).toNat = a + min t (l.length - 1) := by
      have : (av 7).ev L5 = ((a + min t (l.length - 1) : ℕ) : ℤ) := rfl
      rw [this, Int.toNat_natCast]
    have hG : PT (.hget (av 7) (outs [av 8])) L5 (fun m => HeapAt m a (encL l))
        [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)] 4 0 := by
      have := pt_hget (L := L5) (Q := fun m => HeapAt m a (encL l)) (av 7) (by simp [hL5, hL, Atom.WS])
        (x := ((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ))
        (fun m hm => by rw [ha7]; exact heapAt_encL hm hmin)
        (fun m hm => by rw [ha7]; exact heapAt_encL_lt hm hmin) hO
      simpa using this
    have b4 := pt_bind (L := L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)] ++
        [((min t (l.length - 1) : ℕ) : ℤ)]) (Q := fun m => HeapAt m a (encL l)) .add (av 0) (av 6)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e4 hG
      (fun Z m _ _ hM hm _ => by
        have h1 := heapAt_encL_lt hm hmin
        have h2 := hM.2.2.2
        simp only [Int.natAbs_natCast]; omega)
    have b3 := pt_bind (L := L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)] ++ [((t - (l.length - 1) : ℕ) : ℤ)])
      (Q := fun m => HeapAt m a (encL l)) .sub (av 3) (av 5)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e3 b4
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := t) (by simp)
        simp only [Int.natAbs_natCast]; omega)
    have b2 := pt_bind (L := L ++ [(t : ℤ)] ++ [((l.length - 1 : ℕ) : ℤ)])
      (Q := fun m => HeapAt m a (encL l)) .monus (av 3) (av 4)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e2 b3
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := t) (by simp)
        simp only [Int.natAbs_natCast]; omega)
    have b1 := pt_bind (L := L ++ [(t : ℤ)]) (Q := fun m => HeapAt m a (encL l)) .sub (av 1) (al 1)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS]) e1 b2
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := l.length) (by simp [hL])
        simp only [Int.natAbs_natCast]; omega)
    exact pt_mono b1 (by omega) le_rfl
  have := pt_loop (L := L) (Q := fun m => HeapAt m a (encL l)) (av 2) (by simp [Atom.WS, hL])
    (by simp [Atom.lmax]) (C := V) (by simp [Atom.ev, hL]) hS
    (by simp [LProg.WS, Atom.WS, outs, hL]) (fun t => [((l.getD (min t (l.length - 1)) 0 : ℕ) : ℤ)])
    (fun _ => 8) 0 hbody
  refine pt_eq (pt_mono this (by simp; omega) le_rfl) ?_
  rw [resize_eq l hl V, flatMap_single]
  simp [encL]

end W5ag

end RandomSubcubic

end LinearQuerySynthesis
