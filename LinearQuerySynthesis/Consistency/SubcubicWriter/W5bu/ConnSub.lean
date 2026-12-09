import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bu.ConnMath
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.Kit

set_option autoImplicit false

/-!
# B3C: modular `PT` sub-programs for `RecordTerminalPort.connector`

* `natGP`: `encGtL (SLC.natG W Q)` by bit-serial halving;
* `pad0P`: zero-padded prefix `(List.range W).map (fun t => ws.getD t 0)` from heap;
* `idxPinsP`: `encL (RecordTerminalRead.Idx.P d a (RecordTerminalPort.index d a Tw Nw F))` using `PlanTwin.Kit.resize_twin`;
* `portTakeP`: `encL (RecordTerminalRead.Idx.idword d a Q base₁ j)` using `W5bt.locTakeP`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bu

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC GateTwin W5bt

/-! ## `natGP`: `[W, Q]` → `encGtL (SLC.natG W Q)` -/

/-- Level 6 over `[W, Q, t, hl, hl-1, st]`: emit `[0, st % 2, 0]`, push `st / 2`. -/
def natGBody : LProg :=
  .bind .mod (.var 5) (.lit 2) (
    .seq (TW5.outs [.lit 0, .var 6, .lit 0])
         (.bind .div (.var 5) (.lit 2) (.push (.var 7))))

/-- `[W, Q]`: `encGtL (SLC.natG W Q)`. -/
def natGP : LProg :=
  .seq (.push (.var 1)) (.loop (.var 0) (rdTop 3 natGBody))

theorem natGBody_ws : natGBody.WS 6 := by
  simp [natGBody, TW5.outs, LProg.WS, Atom.WS]

theorem natGBody_pt {Q : Mem → Prop} (hS : StableM Q) (W Qn t h : ℕ) :
    PT natGBody [(W : ℤ), (Qn : ℤ), (t : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ), ((Qn / 2 ^ t : ℕ) : ℤ)]
      Q [0, (((Qn / 2 ^ t) % 2 : ℕ) : ℤ), 0] 10 2 := by
  set E : List ℤ := [(W : ℤ), (Qn : ℤ), (t : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ), ((Qn / 2 ^ t : ℕ) : ℤ)] with hE
  set E1 : List ℤ := E ++ [(((Qn / 2 ^ t) % 2 : ℕ) : ℤ)] with hE1
  have hout : PT (TW5.outs [.lit 0, .var 6, .lit 0]) E1 Q [0, (((Qn / 2 ^ t) % 2 : ℕ) : ℤ), 0] 6 0 :=
    pt_mono (pt_eq (pt_outs (L := E1) (Q := Q) [.lit 0, .var 6, .lit 0] (by simp [hE1, hE, Atom.WS]))
      (by simp [hE1, hE, Atom.ev])) (by norm_num) (by decide)
  have hdiv : PT (.bind .div (.var 5) (.lit 2) (.push (.var 7))) E1 Q [] 3 0 := by
    have hpush : PT (.push (.var 7)) (E1 ++ [((Qn / 2 ^ (t + 1) : ℕ) : ℤ)]) Q [] 2 0 :=
      pt_mono (pt_push1 (.var 7) (by simp [hE1, hE, Atom.WS])) le_rfl (by simp [Atom.lmax])
    have hb := pt_bind (L := E1) .div (.var 5) (.lit 2) (by simp [hE1, hE, Atom.WS]) (by simp [Atom.WS])
      (x := ((Qn / 2 ^ (t + 1) : ℕ) : ℤ)) (by
        simp only [hE1, hE, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero]
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; push_cast; rfl) hpush
      (fun Z _ _ hEnv _ _ _ => by
        have hv5 : ((Qn / 2 ^ t : ℕ) : ℤ).natAbs < 2 ^ Z := hEnv _ (by simp [hE1, hE])
        simp only [Int.natAbs_natCast] at hv5 ⊢
        calc Qn / 2 ^ (t + 1) = (Qn / 2 ^ t) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
          _ ≤ Qn / 2 ^ t := Nat.div_le_self _ _
          _ < 2 ^ Z := hv5)
    exact pt_mono hb (by norm_num) le_rfl
  have hseq : PT (.seq (TW5.outs [.lit 0, .var 6, .lit 0]) (.bind .div (.var 5) (.lit 2) (.push (.var 7))))
      E1 Q [0, (((Qn / 2 ^ t) % 2 : ℕ) : ℤ), 0] 9 2 :=
    pt_mono (pt_eq (pt_seq hS hout hdiv) (by simp)) (by norm_num) (by norm_num)
  have hall := pt_bind (L := E) .mod (.var 5) (.lit 2) (by simp [hE, Atom.WS]) (by simp [Atom.WS])
    (x := (((Qn / 2 ^ t) % 2 : ℕ) : ℤ)) (by simp [hE, Atom.ev, Op.app]) hseq
    (fun Z _ hB _ _ _ _ => by
      rw [Int.natAbs_natCast]
      have h2 := Nat.mod_lt (Qn / 2 ^ t) (by norm_num : 0 < 2)
      have h4 : (2 : ℕ) ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hB
      omega)
  exact pt_mono hall (by norm_num) le_rfl

theorem natGBody_he {Q : Mem → Prop} (hS : StableM Q) (W Qn t h : ℕ) :
    HE natGBody [(W : ℤ), (Qn : ℤ), (t : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ), ((Qn / 2 ^ t : ℕ) : ℤ)]
      Q [((Qn / 2 ^ (t + 1) : ℕ) : ℤ)] := by
  set E : List ℤ := [(W : ℤ), (Qn : ℤ), (t : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ), ((Qn / 2 ^ t : ℕ) : ℤ)] with hE
  refine he_bind .mod (.var 5) (.lit 2) (x := (((Qn / 2 ^ t) % 2 : ℕ) : ℤ))
    (by simp [hE, Atom.ev, Op.app]) ?_
  have h1 : HE (TW5.outs [.lit 0, .var 6, .lit 0]) (E ++ [(((Qn / 2 ^ t) % 2 : ℕ) : ℤ)]) Q [] :=
    he_noPush rfl
  have h2 : HE (.bind .div (.var 5) (.lit 2) (.push (.var 7))) (E ++ [(((Qn / 2 ^ t) % 2 : ℕ) : ℤ)]) Q
      [((Qn / 2 ^ (t + 1) : ℕ) : ℤ)] := by
    refine he_bind .div (.var 5) (.lit 2) (x := ((Qn / 2 ^ (t + 1) : ℕ) : ℤ)) ?_ ?_
    · simp only [hE, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; push_cast; rfl
    · exact he_eq (he_push (.var 7)) (by simp [hE, Atom.ev])
  exact he_eq (he_seq hS h1 h2) (by simp)

theorem natGP_pt {Q : Mem → Prop} (hS : StableM Q) (W Qn : ℕ) :
    PT natGP [(W : ℤ), (Qn : ℤ)] Q (encGtL (SLC.natG W Qn)) (4 + 16 * W) 2 := by
  have hloop := pt_stLoop (L := [(W : ℤ), (Qn : ℤ)]) (Q := Q) hS (.var 0) (by simp [Atom.WS]) rfl
    (C := W) (by simp [Atom.ev]) (body := natGBody) natGBody_ws
    (fun t => ((Qn / 2 ^ t : ℕ) : ℤ))
    (fun t => [0, (((Qn / 2 ^ t) % 2 : ℕ) : ℤ), 0]) 10 2
    (fun t _ h => by simpa using natGBody_pt hS W Qn t h)
    (fun t _ h => by simpa using natGBody_he hS W Qn t h)
  have hpush := pt_push1 (L := [(W : ℤ), (Qn : ℤ)]) (Q := Q) (.var 1) (by simp [Atom.WS])
  have hseq := pt_seq' hpush hloop (fun m hm => ⟨hm, hS m (.push (.var 1)) _ hm, by
    show TopIs ⟨m.buf, m.heap ++ [(Atom.var 1).ev _]⟩ _
    simpa [Atom.ev] using topIs_push m m.buf (Qn : ℤ)⟩)
  refine pt_mono (pt_eq hseq ?_) ?_ ?_
  · rw [encGtL_natG]; simp
  · simp; omega
  · simp [Atom.lmax]

/-! ## `pad0P`: `[aW, lW, W]` → `encL ((List.range W).map fun t => ws.getD t 0)` -/

def pad0Body : LProg :=
  .bind .lt (.var 3) (.var 1) (
    .ite (.var 4)
      (.bind .add (.var 0) (.var 3) (.hget (.var 5) (.out (.var 6))))
      (.out (.lit 0)))

def pad0P : LProg := .loop (.var 2) pad0Body

theorem pad0P_pt {Q : Mem → Prop} (hS : StableM Q) (aW W : ℕ) (ws : List ℕ)
    (hH : ∀ m, Q m → HeapAt m aW (encL ws)) :
    PT pad0P [(aW : ℤ), (ws.length : ℤ), (W : ℤ)] Q
      (encL ((List.range W).map fun t => ws.getD t 0)) (2 + 9 * W) 1 := by
  have hstep : ∀ t < W,
      PT pad0Body ([(aW : ℤ), (ws.length : ℤ), (W : ℤ)] ++ [(t : ℤ)]) Q
        [((ws.getD t 0 : ℕ) : ℤ)] 7 1 := fun t _ => by
    set E0 : List ℤ := [(aW : ℤ), (ws.length : ℤ), (W : ℤ)] ++ [(t : ℤ)]
    set E1 : List ℤ := E0 ++ [if t < ws.length then (1 : ℤ) else 0]
    have hite : PT (.ite (.var 4) (.bind .add (.var 0) (.var 3) (.hget (.var 5) (.out (.var 6)))) (.out (.lit 0)))
        E1 Q [((ws.getD t 0 : ℕ) : ℤ)] 6 1 := by
      by_cases hlt : t < ws.length
      · have hne : (Atom.var 4).ev E1 ≠ 0 := by simp [E1, E0, Atom.ev, hlt]
        set E2 : List ℤ := E1 ++ [((aW + t : ℕ) : ℤ)]
        set E3 : List ℤ := E2 ++ [((ws.getD t 0 : ℕ) : ℤ)]
        have hout : PT (.out (.var 6)) E3 Q [((ws.getD t 0 : ℕ) : ℤ)] 2 1 :=
          pt_mono (pt_eq (pt_out1 (L := E3) (.var 6) (by simp [E3, E2, E1, E0, Atom.WS]))
            (by simp [E3, E2, E1, E0, Atom.ev])) le_rfl (by simp [Atom.lmax])
        have hget : PT (.hget (.var 5) (.out (.var 6))) E2 Q [((ws.getD t 0 : ℕ) : ℤ)] 4 1 :=
          pt_hget (L := E2) (.var 5) (by simp [E2, E1, E0, Atom.WS]) (x := ((ws.getD t 0 : ℕ) : ℤ))
            (fun m hm => by
              have hc := (hH m hm).2 t (by simpa [encL] using hlt)
              simp only [E2, E1, E0, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
                List.getD_cons_zero, Int.toNat_natCast]
              rw [hc]
              simp only [encL, List.getD_eq_getElem?_getD, List.getElem?_map]
              cases ws[t]? <;> simp)
            (fun m hm => by
              have h1 := (hH m hm).1; simp only [encL, List.length_map] at h1
              simp only [E2, E1, E0, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
                List.getD_cons_zero, Int.toNat_natCast]; omega) hout
        have hadd : PT (.bind .add (.var 0) (.var 3) (.hget (.var 5) (.out (.var 6)))) E1 Q
            [((ws.getD t 0 : ℕ) : ℤ)] 5 1 :=
          pt_bind (L := E1) .add (.var 0) (.var 3) (by simp [E1, E0, Atom.WS]) (by simp [E1, E0, Atom.WS])
            (x := ((aW + t : ℕ) : ℤ)) (by simp [E1, E0, Atom.ev, Op.app]) hget
            (fun Z m _ _ hM hm _ => by
              have h1 := (hH m hm).1; simp only [encL, List.length_map] at h1
              have h2 := hM.2.2.2; simp only [Int.natAbs_natCast]; omega)
        exact pt_mono (pt_iteT (L := E1) (.var 4) (by simp [E1, E0, Atom.WS]) hne hadd
          (by simp [LProg.WS, Atom.WS])) (by norm_num) le_rfl
      · have heq : (Atom.var 4).ev E1 = 0 := by simp [E1, E0, Atom.ev, hlt]
        have hget0 : ws.getD t 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        have ho : PT (.out (.lit 0)) E1 Q [((ws.getD t 0 : ℕ) : ℤ)] 2 1 :=
          pt_mono (pt_eq (pt_out1 (L := E1) (.lit 0) (by simp [Atom.WS])) (by rw [hget0]; rfl))
            le_rfl (by decide)
        exact pt_mono (pt_iteF (L := E1) (.var 4) (by simp [E1, E0, Atom.WS]) heq ho
          (by simp [E1, E0, LProg.WS, Atom.WS])) (by norm_num) le_rfl
    exact pt_bind (L := E0) .lt (.var 3) (.var 1) (by simp [E0, Atom.WS]) (by simp [E0, Atom.WS])
      (x := if t < ws.length then (1 : ℤ) else 0) (by simp [E0, Atom.ev, Op.app]) hite
      (fun Z _ hB _ _ _ _ => by
        have h1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
        split_ifs
        · simpa using h1
        · positivity)
  have hloop := pt_loop (L := [(aW : ℤ), (ws.length : ℤ), (W : ℤ)]) (Q := Q) (.var 2)
    (by simp [Atom.WS]) rfl (C := W) (by simp [Atom.ev]) hS (body := pad0Body)
    (by simp [pad0Body, LProg.WS, Atom.WS]) (fun t => [((ws.getD t 0 : ℕ) : ℤ)]) (fun _ => 7) 1 hstep
  refine pt_mono (pt_eq hloop ?_) ?_ le_rfl
  · rw [W5bt.flatMap_single]; simp [encL]
  · simp [Finset.sum_const, smul_eq_mul]; omega

/-! ## `idxPinsP`: `[d, Widx, aT, lT, aN, lN, aF, wF]` → `encL (Idx.P ...)` -/

/-- Level 10 over `[d, Widx, aT, lT, aN, lN, aF, wF, d+1, k]`: resize `F k` to `Widx`. -/
def idxFBody (TRsz : LProg) : LProg :=
  .bind .mul (.var 9) (.var 7) (
  .bind .add (.var 6) (.var 10) (
  TRsz.call 3 12 [.var 11, .var 7, .var 1]))

/-- `[d, Widx, aT, lT, aN, lN, aF, wF]`: `encL (Idx.P d a (index d a Tw Nw F))`. -/
def idxPinsP (TRsz : LProg) : LProg :=
  .seq (pad0P.call 3 8 [.var 2, .var 3, .var 1]) (
  .seq (pad0P.call 3 8 [.var 4, .var 5, .var 1]) (
  .bind .add (.var 0) (.lit 1) (
  .loop (.var 8) (idxFBody TRsz))))

theorem idxPinsP_pt {TRsz : LProg} {cRsz : ℕ}
    (hRsz : ∀ (ws : List ℕ) (V a : ℕ),
      IsTwin TRsz 3 (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
        (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => cRsz * (V + 1)) (fun _ => cRsz))
    {Q : Mem → Prop} (hS : StableM Q) (d a aT aN aF wF aA wA : ℕ) (Tw Nw : List ℕ) (F A : ℕ → List ℕ)
    (hT : ∀ m, Q m → HeapAt m aT (encL Tw))
    (hN : ∀ m, Q m → HeapAt m aN (encL Nw))
    (hTab : ∀ m, Q m → TabHeap d F A aF wF aA wA m) :
    let Widx := RecordTerminalRead.Idx.W d a
    PT (idxPinsP TRsz) [(d : ℤ), (Widx : ℤ), (aT : ℤ), (Tw.length : ℤ), (aN : ℤ), (Nw.length : ℤ),
        (aF : ℤ), (wF : ℤ)] Q
      (encL (RecordTerminalRead.Idx.P d a (RecordTerminalPort.index d a Tw Nw F)))
      (7 + 18 * Widx + (d + 1) * (cRsz * (Widx + 1) + 4)) ((d + 1).size + cRsz + 2) := by
  intro Widx
  have hwsRsz : TRsz.WS 3 := (hRsz [] 0 0).ws
  set L0 : List ℤ := [(d : ℤ), (Widx : ℤ), (aT : ℤ), (Tw.length : ℤ), (aN : ℤ), (Nw.length : ℤ),
    (aF : ℤ), (wF : ℤ)]
  have hp1 := pt_callP (L := L0) (pad0P_pt hS aT Widx Tw hT) [.var 2, .var 3, .var 1] rfl
    (by simp [L0, Atom.WS]) (by simp [L0, argVals, Atom.ev]) (fun _ hm => hm)
  have hp2 := pt_callP (L := L0) (pad0P_pt hS aN Widx Nw hN) [.var 4, .var 5, .var 1] rfl
    (by simp [L0, Atom.WS]) (by simp [L0, argVals, Atom.ev]) (fun _ hm => hm)
  have hloop : PT (.bind .add (.var 0) (.lit 1) (.loop (.var 8) (idxFBody TRsz))) L0 Q
      ((List.range (d + 1)).flatMap fun k => encL (WiredScreen.resize (F k) Widx))
      (3 + (d + 1) * (cRsz * (Widx + 1) + 4)) ((d + 1).size + cRsz + 2) := by
    have hwsB : (idxFBody TRsz).WS 10 := by
      simp only [idxFBody, LProg.WS, Atom.WS]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        ws_call (args := [.var 11, .var 7, .var 1]) (d := 12) rfl (by simp [Atom.WS]) TRsz 0 hwsRsz⟩
    have hstep : ∀ k < d + 1,
        PT (idxFBody TRsz) (L0 ++ [((d + 1 : ℕ) : ℤ)] ++ [(k : ℤ)]) Q
          (encL (WiredScreen.resize (F k) Widx)) (2 + cRsz * (Widx + 1)) ((d + 1).size + cRsz + 2) := fun k hk => by
      have hkd : k ≤ d := by omega
      set E0 : List ℤ := L0 ++ [((d + 1 : ℕ) : ℤ)] ++ [(k : ℤ)]
      set E1 : List ℤ := E0 ++ [((k * wF : ℕ) : ℤ)]
      set E2 : List ℤ := E1 ++ [((aF + k * wF : ℕ) : ℤ)]
      have hcall : PT (TRsz.call 3 12 [.var 11, .var 7, .var 1]) E2 Q
          (encL (WiredScreen.resize (F k) Widx)) (cRsz * (Widx + 1)) ((d + 1).size + cRsz + 2) := by
        have hc := pt_call (L := E2) (Q := Q) (hRsz (F k) Widx (aF + k * wF)) [.var 11, .var 7, .var 1] rfl
          (by simp [E2, E1, E0, L0, Atom.WS])
          (fun m hm => ⟨by simp [E2, E1, E0, L0, argVals, Atom.ev, (hTab m hm).2.2.1 k hkd],
            heapAt_tabF (hTab m hm) hkd⟩)
          (fun _ _ => rfl)
        refine pt_mono hc le_rfl ?_
        have hlm : argsLmax [.var 11, .var 7, .var 1] = 0 := by decide
        rw [hlm]; exact max_le (by omega) (by omega)
      have hadd := pt_bind (L := E1) .add (.var 6) (.var 10) (by simp [E1, E0, L0, Atom.WS])
        (by simp [E1, E0, L0, Atom.WS]) (x := ((aF + k * wF : ℕ) : ℤ))
        (by simp [E1, E0, L0, Atom.ev, Op.app]) hcall
        (fun Z m _ _ hM hm _ => by
          have ht := hTab m hm
          have h1 := ht.1.1
          have hlen : (encFT d F).length = (d + 1) * wF := by
            rw [encFT, encL, List.length_map,
              flatMap_eq_len F wF (List.range (d + 1)) (fun t ht' => ht.2.2.1 t (by
                rw [List.mem_range] at ht'; omega)), List.length_range]
          rw [hlen] at h1
          have h2 := hM.2.2.2
          have h3 : k * wF ≤ (d + 1) * wF := Nat.mul_le_mul_right wF (by omega)
          simp only [Int.natAbs_natCast]; omega)
      have hmul := pt_bind (L := E0) .mul (.var 9) (.var 7) (by simp [E0, L0, Atom.WS])
        (by simp [E0, L0, Atom.WS]) (x := ((k * wF : ℕ) : ℤ))
        (by simp [E0, L0, Atom.ev, Op.app]) hadd
        (fun Z m _ _ hM hm _ => by
          have ht := hTab m hm
          have h1 := ht.1.1
          have hlen : (encFT d F).length = (d + 1) * wF := by
            rw [encFT, encL, List.length_map,
              flatMap_eq_len F wF (List.range (d + 1)) (fun t ht' => ht.2.2.1 t (by
                rw [List.mem_range] at ht'; omega)), List.length_range]
          rw [hlen] at h1
          have h2 := hM.2.2.2
          have h3 : k * wF ≤ (d + 1) * wF := Nat.mul_le_mul_right wF (by omega)
          simp only [Int.natAbs_natCast]; omega)
      exact pt_mono hmul (by omega) le_rfl
    have hl := pt_loop (L := L0 ++ [((d + 1 : ℕ) : ℤ)]) (Q := Q) (.var 8) (by simp [L0, Atom.WS]) rfl
      (C := d + 1) (by simp [L0, Atom.ev]) hS (by simpa [L0] using hwsB)
      (fun k => encL (WiredScreen.resize (F k) Widx)) (fun _ => 2 + cRsz * (Widx + 1))
      ((d + 1).size + cRsz + 2) hstep
    have hl' : PT (.loop (.var 8) (idxFBody TRsz)) (L0 ++ [((d + 1 : ℕ) : ℤ)]) Q
        ((List.range (d + 1)).flatMap fun k => encL (WiredScreen.resize (F k) Widx))
        (2 + (d + 1) * (cRsz * (Widx + 1) + 4)) ((d + 1).size + cRsz + 2) := by
      refine pt_mono hl ?_ le_rfl
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (d + 1) (by omega)) 2
    have hb := pt_bind (L := L0) .add (.var 0) (.lit 1) (by simp [L0, Atom.WS]) (by simp [Atom.WS])
      (x := ((d + 1 : ℕ) : ℤ)) (by simp [L0, Atom.ev, Op.app]) hl'
      (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (M := d + 1) le_rfl (by omega))
    exact pt_mono hb (by omega) le_rfl
  have hseq := pt_seq hS hp1 (pt_seq hS hp2 hloop)
  refine pt_mono (pt_eq hseq ?_) ?_ ?_
  · rw [idx_P_eq d a Tw Nw F]
    simp only [Widx, encL, List.map_append, List.map_flatMap, List.append_assoc]
  · omega
  · have hlm1 : argsLmax [.var 2, .var 3, .var 1] = 0 := by decide
    have hlm2 : argsLmax [.var 4, .var 5, .var 1] = 0 := by decide
    rw [hlm1, hlm2]; exact max_le (max_le (by omega) (by omega)) (max_le (max_le (by omega) (by omega)) le_rfl)

/-! ## `portTakeP`: `[base₁, totIdx, aR, lR, h]` → `encL ((rs.map (port base₁ totIdx)).take h)` -/

/-- `[base₁, totIdx, aR, lR, h]`: `min h lR` ported wires from heap-held `rs`. -/
def portTakeP : LProg :=
  .bind .monus (.var 4) (.var 3) (
  .bind .sub (.var 4) (.var 5) (
  locTakeP.call 4 7 [.var 0, .var 1, .var 2, .var 6]))

theorem portTakeP_pt {Q : Mem → Prop} (hS : StableM Q) (base₁ totIdx aR h : ℕ) (rs : List ℕ)
    (hH : ∀ m, Q m → HeapAt m aR (encL rs)) :
    PT portTakeP [(base₁ : ℤ), (totIdx : ℤ), (aR : ℤ), (rs.length : ℤ), (h : ℤ)] Q
      (encL ((List.range (min h rs.length)).map fun t => base₁ + min (rs.getD t 0) totIdx))
      (4 + 10 * min h rs.length) ((base₁ + totIdx).size) := by
  set E0 : List ℤ := [(base₁ : ℤ), (totIdx : ℤ), (aR : ℤ), (rs.length : ℤ), (h : ℤ)]
  set E1 : List ℤ := E0 ++ [((h - rs.length : ℕ) : ℤ)]
  set E2 : List ℤ := E1 ++ [((min h rs.length : ℕ) : ℤ)]
  have hc : PT (locTakeP.call 4 7 [.var 0, .var 1, .var 2, .var 6]) E2 Q
      (encL ((List.range (min h rs.length)).map fun t => base₁ + min (rs.getD t 0) totIdx))
      (2 + 10 * min h rs.length) ((base₁ + totIdx).size) := by
    have h0 := pt_callP (L := E2) (locTakeP_pt hS base₁ totIdx aR (min h rs.length) rs (Nat.min_le_right _ _) hH)
      [.var 0, .var 1, .var 2, .var 6] rfl (by simp [E2, E1, E0, Atom.WS])
      (by simp [E2, E1, E0, argVals, Atom.ev]) (fun _ hm => hm)
    have hlm : argsLmax [.var 0, .var 1, .var 2, .var 6] = 0 := by decide
    exact pt_mono h0 le_rfl (by rw [hlm]; exact max_le le_rfl (Nat.zero_le _))
  have h1 := pt_bind (L := E1) .sub (.var 4) (.var 5) (by simp [E1, E0, Atom.WS]) (by simp [E1, E0, Atom.WS])
    (x := ((min h rs.length : ℕ) : ℤ)) (by simp [E1, E0, Atom.ev, Op.app]; omega) hc
    (fun Z _ _ hEnv _ _ _ => by
      have hh : (h : ℤ).natAbs < 2 ^ Z := hEnv _ (by simp [E1, E0])
      simp only [Int.natAbs_natCast] at hh ⊢; omega)
  have h0 := pt_bind (L := E0) .monus (.var 4) (.var 3) (by simp [E0, Atom.WS]) (by simp [E0, Atom.WS])
    (x := ((h - rs.length : ℕ) : ℤ)) (by simp [E0, Atom.ev, Op.app]; omega) h1
    (fun Z _ _ hEnv _ _ _ => by
      have hh : (h : ℤ).natAbs < 2 ^ Z := hEnv _ (by simp [E0])
      simp only [Int.natAbs_natCast] at hh ⊢; omega)
  exact pt_mono h0 (by omega) le_rfl

end W5bu

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
