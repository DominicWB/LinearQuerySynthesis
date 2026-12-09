import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ag.Lay

set_option autoImplicit false

/-!
# Three small loops for the pins of one read

* `rangeP` (`[V]`): writes `encL (range V)` (the source table of the word compiler);
* `zerosP` (`[K]`): writes `encL (replicate K 0)` (the zero pins);
* `takeP` (`[b, n, a, c]`, a wire list `l` at `a`, `c ≤ |l|`): writes `encL ((l.take c).map (port b n))`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5ag

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

def rangeP : LProg := .loop (av 0) (outs [av 1])

def zerosP : LProg := .loop (av 0) (outs [al 0])

def takeP : LProg :=
  .loop (av 3)
    (.bind .add (av 2) (av 4)
      (.hget (av 5)
        (.bind .monus (av 6) (av 1)
          (.bind .sub (av 6) (av 7)
            (.bind .add (av 0) (av 8)
              (outs [av 9]))))))

theorem rangeP_pt (V : ℕ) (Q : IBC.LP.Mem → Prop) (hS : StableM Q) :
    PT rangeP [(V : ℤ)] Q (encL (List.range V)) (2 + 4 * V) 0 := by
  have := pt_loop (L := [(V : ℤ)]) (Q := Q) (av 0) (by simp [Atom.WS]) (by simp [Atom.lmax]) (C := V)
    (by simp [Atom.ev]) hS (body := outs [av 1]) (by simp [LProg.WS, Atom.WS, outs])
    (fun t => [(t : ℤ)]) (fun _ => 2) 0 (fun t _ => by
      have h := pt_outs (L := [(V : ℤ)] ++ [(t : ℤ)]) (Q := Q) [av 1] (by simp [Atom.WS])
      exact pt_mono (pt_eq h (by simp [Atom.ev])) (by simp) (by simp [argsLmax, Atom.lmax]))
  refine pt_eq (pt_mono this (by simp; omega) le_rfl) ?_
  rw [flatMap_single]; simp [encL]

theorem zerosP_pt (K : ℕ) (Q : IBC.LP.Mem → Prop) (hS : StableM Q) :
    PT zerosP [(K : ℤ)] Q (encL (List.replicate K 0)) (2 + 4 * K) 0 := by
  have := pt_loop (L := [(K : ℤ)]) (Q := Q) (av 0) (by simp [Atom.WS]) (by simp [Atom.lmax]) (C := K)
    (by simp [Atom.ev]) hS (body := outs [al 0]) (by simp [LProg.WS, Atom.WS, outs])
    (fun _ => [(0 : ℤ)]) (fun _ => 2) 0 (fun t _ => by
      have h := pt_outs (L := [(K : ℤ)] ++ [(t : ℤ)]) (Q := Q) [al 0] (by simp [Atom.WS])
      exact pt_mono (pt_eq h (by simp [Atom.ev])) (by simp) (by simp [argsLmax, Atom.lmax]))
  refine pt_eq (pt_mono this (by simp; omega) le_rfl) ?_
  rw [flatMap_single]; simp [encL, List.map_const']

theorem takeP_pt (b n a c : ℕ) (l : List ℕ) (hc : c ≤ l.length) :
    PT takeP [(b : ℤ), (n : ℤ), (a : ℤ), (c : ℤ)] (fun m => HeapAt m a (encL l))
      (encL ((l.take c).map (WiredProduct.port b n))) (2 + 10 * c) (b + n).size := by
  have hS : StableM (fun m => HeapAt m a (encL l)) := (hmono_heapAt a (encL l)).stableM
  set L : List ℤ := [(b : ℤ), (n : ℤ), (a : ℤ), (c : ℤ)] with hL
  have hbody : ∀ t < c, PT (.bind .add (av 2) (av 4)
      (.hget (av 5)
        (.bind .monus (av 6) (av 1)
          (.bind .sub (av 6) (av 7)
            (.bind .add (av 0) (av 8)
              (outs [av 9]))))))
      (L ++ [(t : ℤ)]) (fun m => HeapAt m a (encL l))
      [((b + min (l.getD t 0) n : ℕ) : ℤ)] 8 (b + n).size := by
    intro t ht
    have htl : t < l.length := by omega
    set w := l.getD t 0 with hw
    have e1 : Op.app .add ((av 2).ev (L ++ [(t : ℤ)])) ((av 4).ev (L ++ [(t : ℤ)])) = ((a + t : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]
    have ha5 : ((av 5).ev (L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)])).toNat = a + t := by
      have : (av 5).ev (L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)]) = ((a + t : ℕ) : ℤ) := by simp [Atom.ev, hL]
      rw [this, Int.toNat_natCast]
    have e3 : Op.app .monus ((av 6).ev (L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)]))
        ((av 1).ev (L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)])) = ((w - n : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]; omega
    have e4 : Op.app .sub ((av 6).ev (L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)] ++ [((w - n : ℕ) : ℤ)]))
        ((av 7).ev (L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)] ++ [((w - n : ℕ) : ℤ)])) =
        ((min w n : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]; omega
    have e5 : Op.app .add ((av 0).ev (L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)] ++ [((w - n : ℕ) : ℤ)] ++
          [((min w n : ℕ) : ℤ)]))
        ((av 8).ev (L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)] ++ [((w - n : ℕ) : ℤ)] ++
          [((min w n : ℕ) : ℤ)])) = ((b + min w n : ℕ) : ℤ) := by
      simp [Op.app, Atom.ev, hL]
    set L9 := L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)] ++ [((w - n : ℕ) : ℤ)] ++
      [((min w n : ℕ) : ℤ)] ++ [((b + min w n : ℕ) : ℤ)] with hL9
    have hO : PT (outs [av 9]) L9 (fun m => HeapAt m a (encL l)) [((b + min w n : ℕ) : ℤ)] 2 (b + n).size := by
      have := pt_outs (L := L9) (Q := fun m => HeapAt m a (encL l)) [av 9] (by simp [hL9, hL, Atom.WS])
      exact pt_mono (pt_eq this (by simp [hL9, hL, Atom.ev])) (by simp) (by simp [argsLmax, Atom.lmax])
    have b5 := pt_bind (L := L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)] ++ [((w - n : ℕ) : ℤ)] ++
        [((min w n : ℕ) : ℤ)]) (Q := fun m => HeapAt m a (encL l)) .add (av 0) (av 8)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e5 hO
      (fun Z m hB _ _ _ _ => by
        rw [Int.natAbs_natCast]
        exact lt_pow_of_size_le ((size_le_of_le (by omega)).trans hB))
    have b4 := pt_bind (L := L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)] ++ [((w - n : ℕ) : ℤ)])
      (Q := fun m => HeapAt m a (encL l)) .sub (av 6) (av 7)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e4 b5
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := n) (by simp [hL])
        rw [Int.natAbs_natCast]; omega)
    have b3 := pt_bind (L := L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)] ++ [(w : ℤ)])
      (Q := fun m => HeapAt m a (encL l)) .monus (av 6) (av 1)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e3 b4
      (fun Z m _ hE _ _ _ => by
        have := envB_get hE (x := w) (by simp)
        rw [Int.natAbs_natCast]; omega)
    have b2 := pt_hget (L := L ++ [(t : ℤ)] ++ [((a + t : ℕ) : ℤ)]) (Q := fun m => HeapAt m a (encL l))
      (av 5) (by simp [Atom.WS, hL]) (x := (w : ℤ))
      (fun m hm => by rw [ha5]; exact heapAt_encL hm htl)
      (fun m hm => by rw [ha5]; exact heapAt_encL_lt hm htl) b3
    have b1 := pt_bind (L := L ++ [(t : ℤ)]) (Q := fun m => HeapAt m a (encL l)) .add (av 2) (av 4)
      (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL]) e1 b2
      (fun Z m _ _ hM hm _ => by
        have h1 := heapAt_encL_lt hm htl
        have h2 := hM.2.2.2
        rw [Int.natAbs_natCast]; omega)
    exact pt_mono b1 (by omega) le_rfl
  have := pt_loop (L := L) (Q := fun m => HeapAt m a (encL l)) (av 3) (by simp [Atom.WS, hL])
    (by simp [Atom.lmax]) (C := c) (by simp [Atom.ev, hL]) hS
    (by simp [LProg.WS, Atom.WS, outs, hL]) (fun t => [((b + min (l.getD t 0) n : ℕ) : ℤ)])
    (fun _ => 8) (b + n).size hbody
  refine pt_eq (pt_mono this (by simp; omega) le_rfl) ?_
  rw [flatMap_single]
  apply List.ext_getElem
  · simp [encL]; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [encL, WiredProduct.port, List.getElem?_eq_getElem (show i < l.length by omega)]

end W5ag

end RandomSubcubic

end LinearQuerySynthesis
