import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptValues
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5s.Mid5

set_option autoImplicit false

/-!
# Pinned `count`, sizes from a table of powers

* `countP`: `count p body` in the pinned style (`ConnTwin.Pin`): `p` runs for every value of the
 bound output length, `body` gets the length of `p`'s output.
* `size_twin`: from a table `2^0, …, 2^(nP-1)` on the heap, the zeros `[0]` for every `k < S` with
 `2^k ≤ x`; its length is `x.size` when `x < 2^S` (`size_len`), so a `count` of it binds `x.size`
 (also `Nat.clog 2 (x + 1)`, `clog_eq_size`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin

section Count

variable {E : List ℤ} {H : Mem → Prop} {k : ℕ}

/-- **A pinned count**: `p` for every value at the counter level, `body` with the length of its output. -/
theorem countP (hH : HM H) (hk : E.length = k) {p body : LProg} {v u : List ℤ} {wp bp wb bb : ℕ}
    (hp : ∀ t : ℤ, IsTwin p (k + 1) (Pin (E ++ [t]) H) (fun _ _ => v) (fun _ => wp) (fun _ => bp))
    (hb : IsTwin body (k + 1) (Pin (E ++ [(v.length : ℤ)]) H) (fun _ _ => u) (fun _ => wb) (fun _ => bb)) :
    IsTwin (.count p body) k (Pin E H) (fun _ _ => u) (fun _ => 4 + wp + wb) (fun _ => max bp bb) := by
  have hp' : IsTwin p (k + 1) (fun ys m => ∃ t : ℤ, Pin (E ++ [t]) H ys m) (fun _ _ => v) (fun _ => wp)
      (fun _ => bp) := exPre hp
  refine IsTwin.count hp' hb ?_ ?_ _ _ ?_ ?_
  · rintro xs m - ⟨rfl, hm⟩; exact ⟨_, rfl, hm⟩
  · rintro xs m - ⟨rfl, hm⟩
    refine ⟨rfl, hH m _ ?_ hm⟩
    obtain ⟨t, ht⟩ := run_hprefix p (xs ++ [(m.buf.length : ℤ)]) m
    exact ⟨t, ht⟩
  · intro _ _ _ _; exact le_refl _
  · intro _ _ _ _; exact ⟨le_max_left _ _, le_max_right _ _⟩

end Count

/-! ## Sizes -/

theorem op_le (x y : ℕ) : Op.app .le (x : ℤ) (y : ℤ) = ((if x ≤ y then 1 else 0 : ℕ) : ℤ) := by
  simp only [Op.app]
  by_cases h : x ≤ y
  · simp [h]
  · simp [h]

/-- One step: `[0]` if `2^k ≤ x` (environment `[x, S, aP, k]`). -/
def sizeB : LProg :=
  .bind .add (av 2) (av 3) <| .hget (av 4) <| .bind .le (av 5) (av 0) <| .ite (av 6) (outs [al 0]) .skip

/-- `[x, S, aP]`: one `0` for every `k < S` with `2^k ≤ x`. -/
def sizeP : LProg := .loop (av 1) sizeB

theorem size_twin : ∃ (T : LProg) (C : ℕ), ∀ (x S aP nP : ℕ), S ≤ nP →
    IsTwin T 3 (fun xs m => xs = [(x : ℤ), (S : ℤ), (aP : ℤ)] ∧ HeapAt m aP (encL ((List.range nP).map (2 ^ ·))))
      (fun _ _ => (List.range S).flatMap fun k => if 2 ^ k ≤ x then [(0 : ℤ)] else [])
      (fun _ => C * (S + 1)) (fun _ => C) := by
  refine ⟨sizeP, 16, fun x S aP nP hS => ?_⟩
  let H : Mem → Prop := fun m => HeapAt m aP (encL ((List.range nP).map (2 ^ ·)))
  have hH : HM H := hm_heapAt _ _
  have hb : ∀ k < S, IsTwin sizeB 4 (Pin [(x : ℤ), (S : ℤ), (aP : ℤ), (k : ℤ)] H)
      (fun _ _ => if 2 ^ k ≤ x then [(0 : ℤ)] else []) (fun _ => 9) (fun _ => 1) := by
    intro k hk
    have hkP : k < ((List.range nP).map (2 ^ ·)).length := by simp; omega
    have hws : (outs [al 0]).WS 7 := by simp [outs, LProg.WS, Atom.WS]
    have hfl : (if 2 ^ k ≤ x then 1 else 0) ≤ 1 := by split <;> omega
    by_cases h2 : 2 ^ k ≤ x
    · have hi := iteT (k := 7) (E := [(x : ℤ), (S : ℤ), (aP : ℤ), (k : ℤ), ((aP + k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ),
          ((if 2 ^ k ≤ x then 1 else 0 : ℕ) : ℤ)]) (H := H) (c := av 6) (by simp [Atom.WS])
          (by simp [Atom.ev, h2]) (outsP [al 0] (by simp [Atom.WS])) (q := .skip) trivial
      refine weakC (bindP (E := [(x : ℤ), (S : ℤ), (aP : ℤ), (k : ℤ)]) (H := H) .add (av 2) (av 3)
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((aP + k : ℕ) : ℤ)) (by exact op_add aP k)
        (fit_addr (fun m hm => TW5.heapAt_encL_lt hm hkP))
        (hgetP (av 4) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ k : ℕ) : ℤ))
          (by exact fun m hm => by have := hget_encL hm hkP; rwa [pow_getD' (by omega)] at this)
        (bindP .le (av 5) (av 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((if 2 ^ k ≤ x then 1 else 0 : ℕ) : ℤ)) (by exact op_le _ _)
          (fit_sz (y := 1) (c := 0) hfl) hi))) (fun _ _ _ hp => hp) (by simp [h2, Atom.ev]) (by simp) ?_
      simp [TW5.argsLmax, Atom.lmax]
    · have hi := iteF (k := 7) (E := [(x : ℤ), (S : ℤ), (aP : ℤ), (k : ℤ), ((aP + k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ),
          ((if 2 ^ k ≤ x then 1 else 0 : ℕ) : ℤ)]) (H := H) (c := av 6) (by simp [Atom.WS])
          (by simp [Atom.ev, h2]) (TW5.skip _) (p := outs [al 0]) hws
      refine weakC (bindP (E := [(x : ℤ), (S : ℤ), (aP : ℤ), (k : ℤ)]) (H := H) .add (av 2) (av 3)
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((aP + k : ℕ) : ℤ)) (by exact op_add aP k)
        (fit_addr (fun m hm => TW5.heapAt_encL_lt hm hkP))
        (hgetP (av 4) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ k : ℕ) : ℤ))
          (by exact fun m hm => by have := hget_encL hm hkP; rwa [pow_getD' (by omega)] at this)
        (bindP .le (av 5) (av 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((if 2 ^ k ≤ x then 1 else 0 : ℕ) : ℤ)) (by exact op_le _ _)
          (fit_sz (y := 1) (c := 0) hfl) hi))) (fun _ _ _ hp => hp) (by simp [h2]) (by simp) ?_
      simp
  have hl := loopP (hH := hH) (E := [(x : ℤ), (S : ℤ), (aP : ℤ)]) S (av 1) (by simp [Atom.WS]) rfl
    (by rfl) (by exact Int.toNat_natCast _) _ _ _ (by simp [sizeB, outs, LProg.WS, Atom.WS]) hb
  exact weakC hl (fun _ _ _ hp => hp) rfl (by nlinarith) (by omega)

theorem size_len (x S : ℕ) (h : x < 2 ^ S) :
    ((List.range S).flatMap fun k => if 2 ^ k ≤ x then [(0 : ℤ)] else []).length = x.size := by
  have hs : x.size ≤ S := Nat.size_le.mpr h
  induction S with
  | zero => simp at h; subst h; simp
  | succ S ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    by_cases hx : x < 2 ^ S
    · rw [ih hx (Nat.size_le.mpr hx)]
      have : ¬ 2 ^ S ≤ x := by omega
      simp [this]
    · have hS : x.size = S + 1 := by
        apply le_antisymm hs
        rw [Nat.succ_le_iff, Nat.lt_size]; omega
      have hall : ∀ k ∈ List.range S, 2 ^ k ≤ x := by
        intro k hk
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_of_lt (List.mem_range.mp hk))
        omega
      have e : ((List.range S).flatMap fun k => if 2 ^ k ≤ x then [(0 : ℤ)] else []) =
          (List.range S).flatMap fun _ => [(0 : ℤ)] :=
        List.flatMap_congr (fun k hk => by simp [hall k hk])
      rw [e, hS]
      have : 2 ^ S ≤ x := by omega
      simp [this]



end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis

