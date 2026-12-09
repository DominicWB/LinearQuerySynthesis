import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseCells

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin WiredPhase

theorem finite_loop {Q : IBC.LP.Mem → Prop} {body : LProg} {L : List ℤ} (atC : Atom) {c B : ℕ}
    (hAt : atC.WS L.length) (hLit : atC.lmax=0) (hc : (atC.ev L).toNat=c) (hS : StableM Q)
    (hWS : body.WS (L.length+1)) (f : Fin c → List ℤ) (w : ℕ → ℕ)
    (step : ∀ q : Fin c, PT body (L++[(q.val : ℤ)]) Q (f q) (w q) B) :
    PT (.loop atC body) L Q ((List.finRange c).flatMap f) (2+∑ j ∈ Finset.range c,(w j+2)) B := by
  let g (q : ℕ) := if h : q<c then f ⟨q,h⟩ else []
  apply pt_eq (pt_loop atC hAt hLit hc hS hWS g w B (fun i hi => by simpa [g,hi] using step ⟨i,hi⟩))
  have eqR : List.range c = (List.finRange c).map (fun i : Fin c => i.val) := by apply List.ext_getElem <;> simp
  rw [eqR,List.flatMap_map]
  apply List.flatMap_congr
  intro i hi; simp [g,i.isLt]

theorem row_time (A : Layout) (C : ℕ) (i : Fin A.s) :
    2+∑ j ∈ Finset.range A.s,(cellWork A C i j+2) ≤ 2+A.s*(8*A.W+8)+pairTime A C := by
  have b := Finset.sum_le_sum (s := Finset.range A.s) (f := fun j => cellWork A C i j+2)
    (g := fun j => (if j = i.val then pairTime A C else 0)+(8*A.W+8))
    (fun j hj => by by_cases h : j=i.val <;> simp [cellWork,h,Ne.symm] <;> omega)
  have eqs : (∑ j ∈ Finset.range A.s, ((if j = i.val then pairTime A C else 0)+(8*A.W+8))) =
      pairTime A C+A.s*(8*A.W+8) := by
    rw [Finset.sum_add_distrib]
    simp [i.isLt]
  rw [eqs] at b
  omega

theorem array_twin : ∃ (T : LProg) (C : ℕ), ∀ (A : Layout) (ws : List ℕ) (aE aS B : ℕ), RefFits A C B →
    IsTwin T 14 (fun ys m => ys = refArgs A aE aS ∧ wordHeap A aE aS m)
      (fun _ _ => encAP (fun i j a => (A.numbered ws).refs i j a))
      (fun _ => arrayTime A C) (fun _ => B) := by
  obtain ⟨T,C,hp⟩ := pair_twin
  refine ⟨refArray T,C,fun A ws aE aS B fit => ?_⟩
  have hm : StableM (wordHeap A aE aS) := (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)).stableM
  have w : (refCell T).WS 16 := cell_ws (C:=C) hp
  let R := 2+A.s*(8*A.W+8)+pairTime A C
  have row (i : Fin A.s) :
      PT (.loop (.var 12) (refCell T)) (refArgs A aE aS++[(i.val : ℤ)]) (wordHeap A aE aS)
        ((List.finRange A.s).flatMap fun j => cellVal A ws i j) R B := by
    apply pt_mono (finite_loop (L:=refArgs A aE aS++[(i.val : ℤ)]) (body:=refCell T) (.var 12) (by simp [refArgs,Atom.WS]) rfl (by change (A.s : ℤ).toNat=A.s; rfl)
      hm w (fun j => cellVal A ws i j) (fun j => cellWork A C i j) (fun j => cell_pt (C:=C) hp A ws i j aE aS B fit))
      (row_time A C i) le_rfl
  have out := finite_loop (L := refArgs A aE aS) (.var 12) (by simp [refArgs,Atom.WS]) rfl
    (by change (A.s : ℤ).toNat=A.s; rfl) hm (body:=.loop (.var 12) (refCell T)) (by exact ⟨by simp [refArgs,Atom.WS],w⟩)
    (fun i => (List.finRange A.s).flatMap fun j => cellVal A ws i j) (fun _ => R) row
  apply pt_mono out _ le_rfl
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  unfold R arrayTime
  exact Nat.add_le_add_left (Nat.mul_le_mul_left A.s (by omega)) 2

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
