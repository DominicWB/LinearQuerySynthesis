import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhWB

set_option autoImplicit false

/-!
`pinsP` (parameters `[K, L, W, z₀, aW, nws]`) writes `encL (pack K L W z₀ (numberPin K L ws))` from the
register word `ws` at `aW` (`nws = |ws|`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP IBC.LP.TW5

theorem flatMap_range_mul_gen {α : Type} (g : ℕ → List α) (b : ℕ) :
    ∀ a : ℕ, (List.range (a * b)).flatMap g = (List.range a).flatMap fun i => (List.range b).flatMap fun j => g (i * b + j)
  | 0 => by simp
  | a + 1 => by
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, flatMap_range_mul_gen g b a, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]

/-- Pin `u` of input word `q`. -/
def pinV (K L z : ℕ) (ws : List ℕ) (q u : ℕ) : ℕ :=
  if u < K then ws.getD (WiredPhaseGrid.offset K L q + u) 0 else z

theorem pack_eq (K L W z : ℕ) (ws : List ℕ) :
    WiredPhaseGrid.pack K L W z (WiredPhase.Layout.numberPin K L ws) =
      (List.range (L + 1)).flatMap fun q => (List.range W).map fun u => pinV K L z ws q u := by
  unfold WiredPhaseGrid.pack
  rw [show List.ofFn (fun j : Fin ((L + 1) * W) =>
      if j.val % W < K then WiredPhase.Layout.numberPin K L ws (j.val / W) (j.val % W) else z) =
      (List.range ((L + 1) * W)).map (fun j => if j % W < K then WiredPhase.Layout.numberPin K L ws (j / W) (j % W)
        else z) from List.ext_getElem (by simp) (fun i h1 h2 => by simp)]
  rw [← flatMap_single_eq, flatMap_range_mul_gen]
  refine List.flatMap_congr fun q _ => ?_
  rw [← flatMap_single_eq]
  refine List.flatMap_congr fun u hu => ?_
  have hd := divmod_add (m := W) (t := q) (List.mem_range.mp hu)
  simp only [hd.1, hd.2, pinV, WiredPhase.Layout.numberPin]

def pinA : LProg :=
  .bind .eq (.var 7) (.lit 0) (.bind .monus (.var 7) (.lit 1) (.bind .mul (.var 10) (.var 1)
  (.bind .add (.var 12) (.var 11) (.bind .mul (.var 0) (.var 13) (.bind .add (.var 14) (.var 8)
  (.bind .lt (.var 15) (.var 5) (.ite (.var 16) (.bind .add (.var 4) (.var 15) (.hget (.var 17) (.out (.var 18))))
    (.out (.lit 0)))))))))

def pinB : LProg := .bind .lt (.var 8) (.var 0) (.ite (.var 9) pinA (.out (.var 3)))

/-- **The input pins** (parameters `[K, L, W, z₀, aW, nws]`). -/
def pinsP : LProg := .bind .add (.var 1) (.lit 1) (.loop (.var 6) (.loop (.var 2) pinB))

/-- The bound of the numbers of `pinsP`. -/
def nPin (K L W n : ℕ) : ℕ := K * (L + 1) + L + W + n + 2

def pinWB : ℕ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2)))))))))))

theorem pinB_pt {Q : Mem → Prop} (K L W z aW q u : ℕ) (ws : List ℕ) (hq : q < L + 1) (huW : u < W)
    (hQW : ∀ mm, Q mm → HeapAt mm aW (encL ws)) :
    PT pinB ([(K : ℤ), (L : ℤ), (W : ℤ), (z : ℤ), (aW : ℤ), (ws.length : ℤ)] ++ [((L + 1 : ℕ) : ℤ)] ++ [(q : ℤ)] ++
      [(u : ℤ)]) Q [((pinV K L z ws q u : ℕ) : ℤ)] pinWB (nPin K L W ws.length).size := by
  have hN : (nPin K L W ws.length).size ≤ (nPin K L W ws.length).size := le_rfl
  have h1 : 1 ≤ nPin K L W ws.length := by unfold nPin; omega
  have hsel : (if q = 0 then 1 else 0) * L + (q - 1) = if q = 0 then L else q - 1 := by split_ifs <;> simp_all
  have hoff : WiredPhaseGrid.offset K L q = K * (if q = 0 then L else q - 1) := rfl
  have hKs : K * (if q = 0 then L else q - 1) ≤ K * (L + 1) := Nat.mul_le_mul_left _ (by split_ifs <;> omega)
  unfold pinB pinWB
  refine pt_bindN .lt (.var 8) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := if u < K then 1 else 0)
    (N := nPin K L W ws.length) (by show Op.app .lt (u : ℤ) (K : ℤ) = _; exact op_lt_nat u K) hN
    (by split_ifs <;> omega) ?_
  by_cases hu : u < K
  · apply pt_iteT (.var 9)
    · simp [Atom.WS]
    · simp [Atom.ev, hu]
    swap
    · simp [LProg.WS, Atom.WS]
    unfold pinA
    refine pt_bindN .eq (.var 7) (.lit 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := if q = 0 then 1 else 0)
      (N := nPin K L W ws.length) (by show Op.app .eq (q : ℤ) ((0 : ℕ) : ℤ) = _; exact op_eq_nat q 0) hN
      (by split_ifs <;> omega) ?_
    refine pt_bindN .monus (.var 7) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := q - 1)
      (N := nPin K L W ws.length) (by show Op.app .monus (q : ℤ) ((1 : ℕ) : ℤ) = _; exact op_monus_nat q 1) hN
      (by unfold nPin; omega) ?_
    refine pt_bindN .mul (.var 10) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (if q = 0 then 1 else 0) * L) (N := nPin K L W ws.length) (by simp [Atom.ev, Op.app]) hN
      (by unfold nPin; split_ifs <;> omega) ?_
    refine pt_bindN .add (.var 12) (.var 11) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := if q = 0 then L else q - 1) (N := nPin K L W ws.length) (by rw [← hsel]; simp [Atom.ev, Op.app]) hN
      (by unfold nPin; split_ifs <;> omega) ?_
    refine pt_bindN .mul (.var 0) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := WiredPhaseGrid.offset K L q) (N := nPin K L W ws.length) (by rw [hoff]; simp [Atom.ev, Op.app]) hN
      (by unfold nPin; rw [hoff]; omega) ?_
    refine pt_bindN .add (.var 14) (.var 8) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := WiredPhaseGrid.offset K L q + u) (N := nPin K L W ws.length) (by simp [Atom.ev, Op.app]) hN
      (by unfold nPin; rw [hoff]; omega) ?_
    refine pt_bindN .lt (.var 15) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := if WiredPhaseGrid.offset K L q + u < ws.length then 1 else 0) (N := nPin K L W ws.length)
      (by show Op.app .lt ((WiredPhaseGrid.offset K L q + u : ℕ) : ℤ) (ws.length : ℤ) = _; exact op_lt_nat _ _) hN
      (by split_ifs <;> omega) ?_
    have hpv : pinV K L z ws q u = ws.getD (WiredPhaseGrid.offset K L q + u) 0 := by simp [pinV, hu]
    by_cases hi : WiredPhaseGrid.offset K L q + u < ws.length
    · apply pt_iteT (.var 16)
      · simp [Atom.WS]
      · simp [Atom.ev, hi]
      · refine pt_bindH .add (.var 4) (.var 15) (by simp [Atom.WS]) (by simp [Atom.WS])
          (x := aW + (WiredPhaseGrid.offset K L q + u)) (by simp [Atom.ev, Op.app])
          (fun mm hm => by have := (hQW mm hm).1; simp [encL] at this; omega) ?_
        refine pt_hgetH (.var 17) (by simp [Atom.WS]) (a := aW) (j := WiredPhaseGrid.offset K L q + u) hQW
          (by show ((aW + (WiredPhaseGrid.offset K L q + u) : ℕ) : ℤ).toNat = _; exact Int.toNat_natCast _)
          (by simp [encL]; exact hi) ?_
        rw [encL_getD, ← hpv]
        exact pt_mono (pt_eq (pt_out (.var 18) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl (by simp [Atom.lmax])
      · simp [LProg.WS, Atom.WS]
    · apply pt_iteF (.var 16)
      · simp [Atom.WS]
      · simp [Atom.ev, hi]
      · rw [hpv, List.getD_eq_default _ _ (by omega)]
        exact pt_mono (pt_eq (pt_out (.lit 0) (by simp [Atom.WS])) (by simp [Atom.ev])) (by omega)
          (by simp [Atom.lmax])
      · simp [LProg.WS, Atom.WS]
  · apply pt_iteF (.var 9)
    · simp [Atom.WS]
    · simp [Atom.ev, hu]
    · exact pt_mono (pt_eq (pt_out (.var 3) (by simp [Atom.WS])) (by simp [Atom.ev, pinV, hu])) (by omega)
        (by simp [Atom.lmax])
    · simp [pinA, LProg.WS, Atom.WS]

theorem pins_pt {Q : Mem → Prop} (hQ : HMono Q) (K L W z aW : ℕ) (ws : List ℕ)
    (hQW : ∀ mm, Q mm → HeapAt mm aW (encL ws)) :
    PT pinsP [(K : ℤ), (L : ℤ), (W : ℤ), (z : ℤ), (aW : ℤ), (ws.length : ℤ)] Q
      (encL (WiredPhaseGrid.pack K L W z (WiredPhase.Layout.numberPin K L ws)))
      (1 + (2 + ∑ _q ∈ Finset.range (L + 1), ((2 + ∑ _u ∈ Finset.range W, (pinWB + 2)) + 2)))
      (nPin K L W ws.length).size := by
  have hS : StableM Q := hQ.stableM
  unfold pinsP
  refine pt_bindN .add (.var 1) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := L + 1)
    (N := nPin K L W ws.length) (by simp [Atom.ev, Op.app]) le_rfl (by unfold nPin; omega) ?_
  refine pt_eq (pt_loop (.var 6) (by simp [Atom.WS]) rfl (C := L + 1) (by simp [Atom.ev]) hS
    (by simp [pinB, pinA, LProg.WS, Atom.WS]) _ _ _ (fun q hq => pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := W)
      (by simp [Atom.ev]) hS (by simp [pinB, pinA, LProg.WS, Atom.WS]) _ _ _
      (fun u hu => pinB_pt K L W z aW q u ws hq hu hQW))) ?_
  rw [pack_eq, encL_flatMap']
  refine List.flatMap_congr fun q _ => ?_
  rw [flatMap_single_eq]; simp [encL]

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
