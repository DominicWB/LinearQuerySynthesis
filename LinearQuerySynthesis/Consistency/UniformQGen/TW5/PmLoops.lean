import LinearQuerySynthesis.Consistency.UniformQGen.TW5.PmGen
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcBuild

set_option autoImplicit false

/-!
Over any level list `L` (the loop counter at level `L.length`):
* `ph_copy`: push the first `cnt` cells of a heap slice;
* `pt_outH`: write the first `cnt` cells of a heap slice;
* `ph_pairs`: push `[k, q]` for `q < cnt`;
* `ph_pushes`: push a list of atoms.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- Push the cells `base + c`, `c < cnt` (`ib` the base, `ic` the count). -/
def copyP (ib ic d : ℕ) : LProg := .loop (v ic) (.bind .add (v ib) (v d) (.hget (v (d + 1)) (.push (v (d + 2)))))

/-- Write the cells `base + c`, `c < cnt`. -/
def outHP' (ib ic d : ℕ) : LProg := .loop (v ic) (.bind .add (v ib) (v d) (.hget (v (d + 1)) (outs [v (d + 2)])))

/-- Push `[k, q]` for `q < cnt`. -/
def pairsP (k : ℤ) (ic d : ℕ) : LProg := .loop (v ic) (.seq (.push (c k)) (.push (v d)))

/-- Push the atoms. -/
def pushes : List Atom → LProg
  | [] => .skip
  | a :: as => .seq (.push a) (pushes as)

theorem flatMap_getD_take (src : List ℤ) : ∀ (cnt : ℕ), cnt ≤ src.length →
    (List.range cnt).flatMap (fun c => [src.getD c 0]) = src.take cnt
  | 0, _ => by simp
  | n + 1, h => by
    have hn : n < src.length := by omega
    rw [List.range_succ, List.flatMap_append, flatMap_getD_take src n (by omega), List.take_add_one,
      List.getElem?_eq_getElem hn]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]

theorem ph_copy {L : List ℤ} {Q : Mem → Prop} (hS : StableM Q) {ib ic : ℕ} {base cnt : ℕ} {src : List ℤ}
    (hib : ib < L.length) (hic : ic < L.length) (hb : L.getD ib 0 = base) (hc : L.getD ic 0 = cnt)
    (hsrc : ∀ m, Q m → HeapAt m base src) (hlen : cnt ≤ src.length) :
    PH (copyP ib ic L.length) L Q [] (2 + cnt * (5 + 2)) 0 (src.take cnt) := by
  have hl : ∀ (y : ℤ), (L ++ [y]).length = L.length + 1 := fun y => by simp
  refine ph_eq (ph_loopC (v ic) hic rfl (C := cnt) (by show (L.getD ic 0).toNat = cnt; rw [hc, Int.toNat_natCast]) hS
    (by simp [LProg.WS, Atom.WS]; omega) (fun _ => []) 5 0 (fun c => [src.getD c 0]) (fun c hc' => ?_))
    (by simp) (flatMap_getD_take src cnt hlen)
  have e1 : (v ib).ev (L ++ [(c : ℤ)]) = (base : ℤ) := by
    show (L ++ [(c : ℤ)]).getD ib 0 = _; rw [getD_append_lt hib, hb]
  have e2 : (v L.length).ev (L ++ [(c : ℤ)]) = (c : ℤ) := getD_snoc_eq L _
  refine ph_mono (W := 1 + (2 + 2)) ?_ (by norm_num) le_rfl
  refine ph_bindP .add (v ib) (v L.length) (by show ib < (L ++ [(c : ℤ)]).length; rw [List.length_append, List.length_singleton]; omega)
    (by show L.length < (L ++ [(c : ℤ)]).length; rw [List.length_append, List.length_singleton]; omega)
    (x := base + c) (by rw [e1, e2]; push_cast; rfl)
    (fun m hm => by have := (hsrc m hm).1; omega) ?_
  refine ph_hget (v (L.length + 1)) (by show _ < _; simp) (x := src.getD c 0) (fun m hm => ?_)
    (fun m hm => ?_) ?_
  · show m.heap.getD ((((L ++ [(c : ℤ)]) ++ [((base + c : ℕ) : ℤ)]).getD (L.length + 1) 0).toNat) 0 = _
    rw [show L.length + 1 = (L ++ [(c : ℤ)]).length by simp, getD_snoc_eq, Int.toNat_natCast]
    exact (hsrc m hm).2 c (by omega)
  · show ((((L ++ [(c : ℤ)]) ++ [((base + c : ℕ) : ℤ)]).getD (L.length + 1) 0).toNat) < _
    rw [show L.length + 1 = (L ++ [(c : ℤ)]).length by simp, getD_snoc_eq, Int.toNat_natCast]
    have := (hsrc m hm).1; omega
  refine ph_mono (ph_push (v (L.length + 2)) (by show _ < _; simp) ?_) le_rfl (le_of_eq rfl)
  show ((L ++ [(c : ℤ)]) ++ [((base + c : ℕ) : ℤ)] ++ [src.getD c 0]).getD (L.length + 2) 0 = _
  rw [show L.length + 2 = ((L ++ [(c : ℤ)]) ++ [((base + c : ℕ) : ℤ)]).length by simp, getD_snoc_eq]

theorem pt_outH {L : List ℤ} {Q : Mem → Prop} (hS : StableM Q) {ib ic : ℕ} {base cnt : ℕ} {src : List ℤ}
    (hib : ib < L.length) (hic : ic < L.length) (hb : L.getD ib 0 = base) (hc : L.getD ic 0 = cnt)
    (hsrc : ∀ m, Q m → HeapAt m base src) (hlen : cnt ≤ src.length) :
    PT (outHP' ib ic L.length) L Q (src.take cnt) (2 + cnt * (5 + 2)) 0 := by
  refine pt_eq (pt_loopC (v ic) hic rfl (C := cnt) (by show (L.getD ic 0).toNat = cnt; rw [hc, Int.toNat_natCast]) hS
    (by simp [outs, LProg.WS, Atom.WS]; omega) (fun c => [src.getD c 0]) 5 0 (fun c hc' => ?_))
    (flatMap_getD_take src cnt hlen)
  have e1 : (v ib).ev (L ++ [(c : ℤ)]) = (base : ℤ) := by
    show (L ++ [(c : ℤ)]).getD ib 0 = _; rw [getD_append_lt hib, hb]
  have e2 : (v L.length).ev (L ++ [(c : ℤ)]) = (c : ℤ) := getD_snoc_eq L _
  refine pt_mono (W := 1 + (2 + 2)) ?_ (by norm_num) le_rfl
  refine pt_bind .add (v ib) (v L.length) (by show ib < (L ++ [(c : ℤ)]).length; rw [List.length_append, List.length_singleton]; omega)
    (by show L.length < (L ++ [(c : ℤ)]).length; rw [List.length_append, List.length_singleton]; omega)
    (x := ((base + c : ℕ) : ℤ)) (by rw [e1, e2]; push_cast; rfl) ?_
    (fun _ m _ _ hM hq _ => natLt hM (by have := (hsrc m hq).1; omega))
  refine pt_hget (v (L.length + 1)) (by show _ < _; simp) (x := src.getD c 0) (fun m hm => ?_)
    (fun m hm => ?_) ?_
  · show m.heap.getD ((((L ++ [(c : ℤ)]) ++ [((base + c : ℕ) : ℤ)]).getD (L.length + 1) 0).toNat) 0 = _
    rw [show L.length + 1 = (L ++ [(c : ℤ)]).length by simp, getD_snoc_eq, Int.toNat_natCast]
    exact (hsrc m hm).2 c (by omega)
  · show ((((L ++ [(c : ℤ)]) ++ [((base + c : ℕ) : ℤ)]).getD (L.length + 1) 0).toNat) < _
    rw [show L.length + 1 = (L ++ [(c : ℤ)]).length by simp, getD_snoc_eq, Int.toNat_natCast]
    have := (hsrc m hm).1; omega
  refine pt_mono (pt_eq (pt_outs [v (L.length + 2)] (by simp [Atom.WS])) ?_) (by norm_num) (le_of_eq rfl)
  show [((L ++ [(c : ℤ)]) ++ [((base + c : ℕ) : ℤ)] ++ [src.getD c 0]).getD (L.length + 2) 0] = _
  rw [show L.length + 2 = ((L ++ [(c : ℤ)]) ++ [((base + c : ℕ) : ℤ)]).length by simp, getD_snoc_eq]

theorem ph_pairs {L : List ℤ} {Q : Mem → Prop} (hS : StableM Q) (k : ℤ) {ic cnt : ℕ}
    (hic : ic < L.length) (hc : L.getD ic 0 = cnt) :
    PH (pairsP k ic L.length) L Q [] (2 + cnt * (4 + 2)) k.natAbs
      ((List.range cnt).flatMap fun q : ℕ => [k, (q : ℤ)]) := by
  refine ph_eq (ph_loopC (v ic) hic rfl (C := cnt) (by show (L.getD ic 0).toNat = cnt; rw [hc, Int.toNat_natCast]) hS
    (by simp [LProg.WS, Atom.WS]) (fun _ => []) 4 k.natAbs _ (fun q hq => ?_)) (by simp) rfl
  refine ph_eq (ph_mono (ph_seq (ph_push (c k) trivial rfl) (fun m hm => hS m _ _ hm)
    (ph_push (v L.length) (by show _ < _; simp) (getD_snoc_eq L _))) le_rfl (by simp [Atom.lmax])) rfl rfl

theorem ph_pushes {L : List ℤ} {Q : Mem → Prop} (hS : StableM Q) :
    ∀ (as : List Atom), (∀ a ∈ as, a.WS L.length) →
      PH (pushes as) L Q [] (2 * as.length) (argsLmax as) (as.map (Atom.ev L))
  | [], _ => ⟨pt_skip, he_noPush rfl⟩
  | a :: as, h => by
    have h1 := ph_push (Q := Q) a (h a (by simp)) rfl
    have h2 := ph_pushes hS as (fun b hb => h b (by simp [hb]))
    refine ph_eq (ph_mono (ph_seq h1 (fun m hm => hS m _ _ hm) h2) (by simp; omega) ?_) rfl rfl
    simp [argsLmax, Atom.lmax]

end TW5

end LP

end IBC

end LinearQuerySynthesis

