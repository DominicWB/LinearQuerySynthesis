import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Cards
import LinearQuerySynthesis.Consistency.GenA2U5aNum
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.NumsVal

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
The data wires are `0, …, n - 1`; the address wires are the word buffer and the address fields
(`card (WL J) + u`), then the history (`(v / gW) sE + K₁ + v % gW`); the response is
`card (WL J) + KM + card AW`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open Elem Elem.GenQ NatW PrepGW Bin WireA

theorem ofFn_coe {α : Type*} (m : ℕ) (f : ℕ → α) :
    List.ofFn (fun j : Fin m => f j) = (List.range m).map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- The number of a grid wire is its position `gPos`. -/
theorem num_GW (L m : ℕ) (g : GridQ.GW L m) : num g = gPos L m g := by
  rcases g with k | ⟨u, h, j⟩
  · rfl
  · rw [num_grid_inr]
    simp only [gPos, WireA.rOff, WireA.eS, Finset.mul_sum]
    ring

theorem num_σG_symm (L m t : ℕ) (h : t < bgridBits L m) : num ((σG L m).symm ⟨t, h⟩) = t := by
  rw [num_GW, ← σG_apply, Equiv.apply_symm_apply]

variable (n p : ℕ)

theorem num_ιChE : ∀ (i : ℕ) (j : Fin (Prm.K₁ n p)), num (ιChE n p i j) = j
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem num_hwE : ∀ (i l : ℕ) (g : GridQ.GW (Prm.L n p) (fieldDeg n)), 1 ≤ l → l ≤ i →
    num (hwE n p i l g) = (i - l) * ewxN n p + Prm.K₁ n p + num g
  | 0, _, _, h1, h2 => by omega
  | i + 1, l, g, h1, h2 => by
    by_cases hl : l = i + 1
    · rw [hwE_succ_pos n p i hl g]
      show Prm.K₁ n p + num g = _
      rw [hl, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    · rw [hwE_succ_neg n p i hl g]
      show Enum.card (EWXE n p) + num (hwE n p i l g) = _
      rw [card_EWXE, num_hwE i l g h1 (by omega)]
      have e : i + 1 - l = (i - l) + 1 := by omega
      rw [e]
      ring


theorem gW_eq : OW.gW n p = gWN n p := by
  show bgridBits (Prm.L n p) (fieldDeg n) = estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)
  unfold bgridBits eSF
  rw [Fin.sum_univ_eq_sum_range (fun u => eu (Prm.L n p) (u + 1)) (Prm.L n p)]

theorem nums_sE : (numsE n p).sE = ewxN n p := card_EWXE n p

theorem nums_width : (numsE n p).width = ctopN n p := by
  show Fintype.card (CTop n p) = _
  rw [Enum.card_eq, card_CTop]

theorem nums_width3 : (numsE n p).width3 = ctopN n p + (2 + (2 * ((ctopN n p - n) + 2) + 3)) := by
  show Fintype.card (CTop n p ⊕ Sc (dWE n p)) = _
  rw [Enum.card_eq, Enum.card_sum, card_CTop]
  show _ + Enum.card (Fin 2 ⊕ Fin (2 * rk (dWE n p) + 3)) = _
  rw [Enum.card_sum, Enum.card_fin, Enum.card_fin]
  show _ + (2 + (2 * Fintype.card ({x // ∀ j, dWE n p j ≠ x} ⊕ Fin 2) + 3)) = _
  rw [Fintype.card_sum, card_compl_range, Fintype.card_fin, Enum.card_eq, card_CTop]

theorem nums_data : (numsE n p).data = List.range n := by
  show List.ofFn (fun j => num (Sum.inl (dWE n p j) : XTop n p)) = _
  have h : ∀ j : Fin n, num (Sum.inl (dWE n p j) : XTop n p) = j := fun j => by
    rw [num_inl, dWE_apply]
    show num (ιChE n p (Prm.J n) (Fin.castLE (hnKE n p) j)) = _
    rw [num_ιChE]
    rfl
  simp only [h]
  rw [ofFn_coe n (fun x => x), List.map_id']

theorem nums_resp : (numsE n p).resp = wlN n p (Prm.J n) + kmN n p + awN n p := by
  show num (Sum.inl (respW (WL n p (Prm.J n)) (OW.KM n p (rCh n p)) (AW n p)) : XTop n p) = _
  rw [num_inl]
  unfold respW
  rw [num_inr, num_inr]
  have h0 : num () = 0 := rfl
  rw [h0, card_WL, Enum.card_sum, Enum.card_fin, KM_eq, card_AW]
  ring

theorem nums_rq0 : (numsE n p).rq0 = twrxN n p + wpeN n p := by
  show Enum.card (WRE n p 0) + Enum.card (WPE n p) = _
  rw [card_WRE, card_WPE]
  ring

theorem nums_addrIn : (numsE n p).addrIn =
    (List.range (kmN n p)).map (fun u => wlN n p (Prm.J n) + u) ++
      ((List.range (awN n p)).map (fun a => wlN n p (Prm.J n) + kmN n p + a) ++
        (List.range (Prm.J n * gWN n p)).map
          (fun v => v / gWN n p * ewxN n p + Prm.K₁ n p + v % gWN n p)) := by
  show List.ofFn (fun u => num (Sum.inl (awE n p u) : XTop n p)) = _
  have hf : (fun u => num (Sum.inl (awE n p u) : XTop n p)) =
      Fin.append (fun k : Fin (OW.KM n p (rCh n p)) => wlN n p (Prm.J n) + (k : ℕ))
        (Fin.append (fun a : Fin (OW.jW n + 3 + OW.locW n p) => wlN n p (Prm.J n) + kmN n p + (a : ℕ))
          (fun v : Fin (Prm.J n * OW.gW n p) =>
            (v : ℕ) / gWN n p * ewxN n p + Prm.K₁ n p + (v : ℕ) % gWN n p)) := by
    funext u
    rw [num_inl]
    show num (awA (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (rCh n p) (hwE n p (Prm.J n)) u) = _
    unfold awA
    refine Fin.addCases (fun k => ?_) (fun v => ?_) u
    · rw [Fin.append_left, Fin.append_left]
      unfold bufW
      rw [num_inr, num_inl, num_inl, num_fin, card_WL]
    · rw [Fin.append_right, Fin.append_right]
      refine Fin.addCases (fun a => ?_) (fun w => ?_) v
      · rw [Fin.append_left, Fin.append_left]
        unfold auxW
        rw [num_inr, num_inl, num_inr, num_fin, Enum.card_fin, card_WL, KM_eq]
        ring
      · rw [Fin.append_right, Fin.append_right]
        unfold histWire
        rw [num_inl, num_inl]
        have hw := w.2
        have hpos : 0 < OW.gW n p := gW_pos_of hw
        have hlt : (w : ℕ) / OW.gW n p < Prm.J n := (Nat.div_lt_iff_lt_mul hpos).2 hw
        have h1 : 1 ≤ Prm.J n - (w : ℕ) / OW.gW n p :=
          Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hlt)
        have e : Prm.J n - (Prm.J n - (w : ℕ) / OW.gW n p) = (w : ℕ) / OW.gW n p :=
          Nat.sub_sub_self hlt.le
        rw [num_hwE n p (Prm.J n) _ _ h1 (Nat.sub_le _ _), num_σG_symm, e]
        generalize (w : ℕ) = x
        rw [gW_eq]
  rw [hf, List.ofFn_fin_append, List.ofFn_fin_append,
    ofFn_coe _ (fun u => wlN n p (Prm.J n) + u), ofFn_coe _ (fun a => wlN n p (Prm.J n) + kmN n p + a),
    ofFn_coe _ (fun v => v / gWN n p * ewxN n p + Prm.K₁ n p + v % gWN n p), KM_eq, gW_eq]
  have hAW : OW.jW n + 3 + OW.locW n p = awN n p := by simp only [OW.jW, OW.locW, awN]; ring
  rw [hAW]

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
