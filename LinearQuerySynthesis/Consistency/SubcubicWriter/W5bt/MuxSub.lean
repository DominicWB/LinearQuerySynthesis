import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bt.MuxMath

set_option autoImplicit false

/-!
# B3M: modular `PT` sub-programs for `muxC`

* `bitsSelP`: bit-serial `labelPins` without wide powers of two;
* `repP`: `List.replicate K z`;
* `copyHP`: copy a heap slice to output;
* `locTakeP`: `(loc a Q B b').take K₂` from heap-held `RecordTerminalPayload.out a Q B`;
* `rowsP`: `GateTwin.encRows (RecordTerminalWriter.row first...) l`;
* `treeOutP`: `encL (RecordTerminalTable.emit base row as).out` using `GateTwin.table_out` and `affine_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bt

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC GateTwin

/-! ## `bitsSelP`: `[v, K, z, o]` → `if (v / 2^t) % 2 = 1 then o else z` for `t < K` -/

/-- Level 8 over `[v, K, z, o, t, hl, hl-1, st]`: output `o` if `st % 2 ≠ 0` else `z`, push `st / 2`. -/
def bitsSelBody : LProg :=
  .bind .mod (.var 7) (.lit 2) (
    .seq (.ite (.var 8) (.out (.var 3)) (.out (.var 2)))
         (.bind .div (.var 7) (.lit 2) (.push (.var 9))))

/-- `[v, K, z, o]`: `K` low bits of `v` mapped to `z` (0) or `o` (1). -/
def bitsSelP : LProg :=
  .seq (.push (.var 0)) (.loop (.var 1) (rdTop 5 bitsSelBody))

theorem bitsSelBody_ws : bitsSelBody.WS 8 := by
  simp [bitsSelBody, LProg.WS, Atom.WS]

theorem bitsSelBody_pt {Q : Mem → Prop} (hS : StableM Q) (v K z o t h : ℕ) :
    PT bitsSelBody [(v : ℤ), (K : ℤ), (z : ℤ), (o : ℤ), (t : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ),
        ((v / 2 ^ t : ℕ) : ℤ)]
      Q [((if (v / 2 ^ t) % 2 = 1 then o else z : ℕ) : ℤ)] 7 2 := by
  set E : List ℤ := [(v : ℤ), (K : ℤ), (z : ℤ), (o : ℤ), (t : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ),
    ((v / 2 ^ t : ℕ) : ℤ)] with hE
  set E1 : List ℤ := E ++ [(((v / 2 ^ t) % 2 : ℕ) : ℤ)] with hE1
  have hite : PT (.ite (.var 8) (.out (.var 3)) (.out (.var 2))) E1
      Q [((if (v / 2 ^ t) % 2 = 1 then o else z : ℕ) : ℤ)] 3 0 := by
    have h2 := Nat.mod_lt (v / 2 ^ t) (by norm_num : 0 < 2)
    by_cases hb : (v / 2 ^ t) % 2 = 1
    · have hne : (Atom.var 8).ev E1 ≠ 0 := by simp [hE1, hE, Atom.ev, hb]
      have ho : PT (.out (.var 3)) E1 Q [((if (v / 2 ^ t) % 2 = 1 then o else z : ℕ) : ℤ)] 2 0 :=
        pt_eq (pt_out1 (.var 3) (by simp [hE1, hE, Atom.WS])) (by simp [hE1, hE, Atom.ev, hb])
      exact pt_mono (pt_iteT (.var 8) (by simp [hE1, hE, Atom.WS]) hne ho
        (by simp [hE1, hE, LProg.WS, Atom.WS])) (by norm_num) le_rfl
    · have hz : (v / 2 ^ t) % 2 = 0 := by omega
      have heq : (Atom.var 8).ev E1 = 0 := by simp [hE1, hE, Atom.ev, hz]
      have ho : PT (.out (.var 2)) E1 Q [((if (v / 2 ^ t) % 2 = 1 then o else z : ℕ) : ℤ)] 2 0 :=
        pt_eq (pt_out1 (.var 2) (by simp [hE1, hE, Atom.WS])) (by simp [hE1, hE, Atom.ev, hb])
      exact pt_mono (pt_iteF (.var 8) (by simp [hE1, hE, Atom.WS]) heq ho
        (by simp [hE1, hE, LProg.WS, Atom.WS])) (by norm_num) le_rfl
  have hdiv : PT (.bind .div (.var 7) (.lit 2) (.push (.var 9))) E1 Q [] 3 0 := by
    have hpush : PT (.push (.var 9)) (E1 ++ [((v / 2 ^ (t + 1) : ℕ) : ℤ)]) Q [] 2 0 :=
      pt_mono (pt_push1 (.var 9) (by simp [hE1, hE, Atom.WS])) le_rfl (by simp [Atom.lmax])
    have hb := pt_bind (L := E1) .div (.var 7) (.lit 2) (by simp [hE1, hE, Atom.WS]) (by simp [Atom.WS])
      (x := ((v / 2 ^ (t + 1) : ℕ) : ℤ)) (by
        simp only [hE1, hE, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero]
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; push_cast; rfl) hpush
      (fun Z _ _ hEnv _ _ _ => by
        have hv7 : ((v / 2 ^ t : ℕ) : ℤ).natAbs < 2 ^ Z := hEnv _ (by simp [hE1, hE])
        simp only [Int.natAbs_natCast] at hv7 ⊢
        calc v / 2 ^ (t + 1) = (v / 2 ^ t) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
          _ ≤ v / 2 ^ t := Nat.div_le_self _ _
          _ < 2 ^ Z := hv7)
    exact pt_mono hb (by norm_num) le_rfl
  have hseq : PT (.seq (.ite (.var 8) (.out (.var 3)) (.out (.var 2)))
      (.bind .div (.var 7) (.lit 2) (.push (.var 9)))) E1
      Q [((if (v / 2 ^ t) % 2 = 1 then o else z : ℕ) : ℤ)] 6 2 :=
    pt_mono (pt_eq (pt_seq hS hite hdiv) (by simp)) (by norm_num) (by norm_num)
  have hall := pt_bind (L := E) .mod (.var 7) (.lit 2) (by simp [hE, Atom.WS]) (by simp [Atom.WS])
    (x := (((v / 2 ^ t) % 2 : ℕ) : ℤ)) (by simp [hE, Atom.ev, Op.app]) hseq
    (fun Z _ hB _ _ _ _ => by
      rw [Int.natAbs_natCast]
      have h2 := Nat.mod_lt (v / 2 ^ t) (by norm_num : 0 < 2)
      have h4 : (2 : ℕ) ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hB
      omega)
  exact pt_mono hall (by norm_num) le_rfl

theorem bitsSelBody_he {Q : Mem → Prop} (hS : StableM Q) (v K z o t h : ℕ) :
    HE bitsSelBody [(v : ℤ), (K : ℤ), (z : ℤ), (o : ℤ), (t : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ),
        ((v / 2 ^ t : ℕ) : ℤ)]
      Q [((v / 2 ^ (t + 1) : ℕ) : ℤ)] := by
  set E : List ℤ := [(v : ℤ), (K : ℤ), (z : ℤ), (o : ℤ), (t : ℤ), ((h + 1 : ℕ) : ℤ), (h : ℤ),
    ((v / 2 ^ t : ℕ) : ℤ)] with hE
  refine he_bind .mod (.var 7) (.lit 2) (x := (((v / 2 ^ t) % 2 : ℕ) : ℤ))
    (by simp [hE, Atom.ev, Op.app]) ?_
  have h1 : HE (.ite (.var 8) (.out (.var 3)) (.out (.var 2))) (E ++ [(((v / 2 ^ t) % 2 : ℕ) : ℤ)]) Q [] :=
    he_noPush rfl
  have h2 : HE (.bind .div (.var 7) (.lit 2) (.push (.var 9))) (E ++ [(((v / 2 ^ t) % 2 : ℕ) : ℤ)]) Q
      [((v / 2 ^ (t + 1) : ℕ) : ℤ)] := by
    refine he_bind .div (.var 7) (.lit 2) (x := ((v / 2 ^ (t + 1) : ℕ) : ℤ)) ?_ ?_
    · simp only [hE, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; push_cast; rfl
    · exact he_eq (he_push (.var 9)) (by simp [hE, Atom.ev])
  exact he_eq (he_seq hS h1 h2) (by simp)

theorem bitsSelP_pt {Q : Mem → Prop} (hS : StableM Q) (v K z o : ℕ) :
    PT bitsSelP [(v : ℤ), (K : ℤ), (z : ℤ), (o : ℤ)] Q
      (encL ((List.range K).map fun t => if (v / 2 ^ t) % 2 = 1 then o else z))
      (4 + 13 * K) 2 := by
  have hloop := pt_stLoop (L := [(v : ℤ), (K : ℤ), (z : ℤ), (o : ℤ)]) (Q := Q) hS (.var 1)
    (by simp [Atom.WS]) rfl (C := K) (by simp [Atom.ev]) (body := bitsSelBody) bitsSelBody_ws
    (fun t => ((v / 2 ^ t : ℕ) : ℤ))
    (fun t => [((if (v / 2 ^ t) % 2 = 1 then o else z : ℕ) : ℤ)]) 7 2
    (fun t _ h => by simpa using bitsSelBody_pt hS v K z o t h)
    (fun t _ h => by simpa using bitsSelBody_he hS v K z o t h)
  have hpush := pt_push1 (L := [(v : ℤ), (K : ℤ), (z : ℤ), (o : ℤ)]) (Q := Q) (.var 0) (by simp [Atom.WS])
  have hseq := pt_seq' hpush hloop (fun m hm => ⟨hm, hS m (.push (.var 0)) _ hm, by
    show TopIs ⟨m.buf, m.heap ++ [(Atom.var 0).ev _]⟩ _
    simpa [Atom.ev] using topIs_push m m.buf (v : ℤ)⟩)
  refine pt_mono (pt_eq hseq ?_) ?_ ?_
  · simp [encL, flatMap_single]
  · simp; omega
  · simp [Atom.lmax]

/-! ## `repP` and `copyHP` -/

/-- `[K, z]`: `encL (List.replicate K z)`. -/
def repP : LProg := .loop (.var 0) (.out (.var 1))

theorem repP_pt {Q : Mem → Prop} (hS : StableM Q) (K z : ℕ) :
    PT repP [(K : ℤ), (z : ℤ)] Q (encL (List.replicate K z)) (2 + 4 * K) 0 := by
  have hloop := pt_loop (L := [(K : ℤ), (z : ℤ)]) (Q := Q) (.var 0) (by simp [Atom.WS]) rfl
    (C := K) (by simp [Atom.ev]) hS (body := .out (.var 1)) (by simp [LProg.WS, Atom.WS])
    (fun _ => [(z : ℤ)]) (fun _ => 2) 0
    (fun _ _ => pt_eq (pt_out1 (.var 1) (by simp [Atom.WS])) (by simp [Atom.ev]))
  refine pt_mono (pt_eq hloop ?_) ?_ le_rfl
  · simp [encL, flatMap_single]
  · simp [Finset.sum_const, smul_eq_mul]; omega

/-- `[a, len]`: copy `len` heap cells starting at `a`. -/
def copyHP : LProg :=
  .loop (.var 1) (.bind .add (.var 0) (.var 2) (.hget (.var 3) (.out (.var 4))))

theorem copyHP_pt {Q : Mem → Prop} (hS : StableM Q) (a : ℕ) (l : List ℤ)
    (hH : ∀ m, Q m → HeapAt m a l) :
    PT copyHP [(a : ℤ), (l.length : ℤ)] Q l (2 + 7 * l.length) 0 := by
  have hstep : ∀ i < l.length,
      PT (.bind .add (.var 0) (.var 2) (.hget (.var 3) (.out (.var 4))))
        ([(a : ℤ), (l.length : ℤ)] ++ [(i : ℤ)]) Q [l.getD i 0] 5 0 := fun i hi => by
    set E0 : List ℤ := [(a : ℤ), (l.length : ℤ)] ++ [(i : ℤ)]
    set E1 : List ℤ := E0 ++ [((a + i : ℕ) : ℤ)]
    set E2 : List ℤ := E1 ++ [l.getD i 0]
    have hout : PT (.out (.var 4)) E2 Q [l.getD i 0] 2 0 :=
      pt_eq (pt_out1 (L := E2) (.var 4) (by simp [E2, E1, E0, Atom.WS])) (by simp [E2, E1, E0, Atom.ev])
    have hget : PT (.hget (.var 3) (.out (.var 4))) E1 Q [l.getD i 0] 4 0 :=
      pt_hget (L := E1) (.var 3) (by simp [E1, E0, Atom.WS]) (x := l.getD i 0)
        (fun m hm => by simpa [E1, E0, Atom.ev] using (hH m hm).2 i hi)
        (fun m hm => by have := (hH m hm).1; simp [E1, E0, Atom.ev]; omega) hout
    exact pt_bind (L := E0) .add (.var 0) (.var 2) (by simp [E0, Atom.WS]) (by simp [E0, Atom.WS])
      (x := ((a + i : ℕ) : ℤ)) (by simp [E0, Atom.ev, Op.app]) hget
      (fun Z m _ _ hM hm _ => by
        have hlen := (hH m hm).1; have hMlen := hM.2.2.2
        simp only [Int.natAbs_natCast]; omega)
  have hloop := pt_loop (L := [(a : ℤ), (l.length : ℤ)]) (Q := Q) (.var 1) (by simp [Atom.WS]) rfl
    (C := l.length) (by simp [Atom.ev]) hS
    (body := .bind .add (.var 0) (.var 2) (.hget (.var 3) (.out (.var 4))))
    (by simp [LProg.WS, Atom.WS]) (fun i => [l.getD i 0]) (fun _ => 5) 0 hstep
  refine pt_mono (pt_eq hloop ?_) ?_ le_rfl
  · rw [flatMap_single]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem l 0 h2
  · simp [Finset.sum_const, smul_eq_mul]; omega

/-! ## `locTakeP`: `[b', tot, aO, K₂]` → `encL ((loc a Q B b').take K₂)` -/

def locTakeBody : LProg :=
  .bind .add (.var 2) (.var 4) (
  .hget (.var 5) (
  .bind .monus (.var 6) (.var 1) (
  .bind .sub (.var 6) (.var 7) (
  .bind .add (.var 0) (.var 8) (
  .out (.var 9))))))

def locTakeP : LProg := .loop (.var 3) locTakeBody

theorem locTakeP_pt {Q : Mem → Prop} (hS : StableM Q) (b' tot aO K₂ : ℕ) (outW : List ℕ)
    (hK : K₂ ≤ outW.length) (hH : ∀ m, Q m → HeapAt m aO (encL outW)) :
    PT locTakeP [(b' : ℤ), (tot : ℤ), (aO : ℤ), (K₂ : ℤ)] Q
      (encL ((List.range K₂).map fun t => b' + min (outW.getD t 0) tot))
      (2 + 10 * K₂) ((b' + tot).size) := by
  have hstep : ∀ t < K₂,
      PT locTakeBody ([(b' : ℤ), (tot : ℤ), (aO : ℤ), (K₂ : ℤ)] ++ [(t : ℤ)]) Q
        [((b' + min (outW.getD t 0) tot : ℕ) : ℤ)] 8 ((b' + tot).size) := fun t ht => by
    have hto : t < outW.length := by omega
    set E0 : List ℤ := [(b' : ℤ), (tot : ℤ), (aO : ℤ), (K₂ : ℤ)] ++ [(t : ℤ)]
    set u := outW.getD t 0
    set E1 : List ℤ := E0 ++ [((aO + t : ℕ) : ℤ)]
    set E2 : List ℤ := E1 ++ [(u : ℤ)]
    set E3 : List ℤ := E2 ++ [((u - tot : ℕ) : ℤ)]
    set E4 : List ℤ := E3 ++ [((min u tot : ℕ) : ℤ)]
    set E5 : List ℤ := E4 ++ [((b' + min u tot : ℕ) : ℤ)]
    have h5 : PT (.out (.var 9)) E5 Q [((b' + min u tot : ℕ) : ℤ)] 2 ((b' + tot).size) :=
      pt_mono (pt_eq (pt_out1 (L := E5) (.var 9) (by simp [E5, E4, E3, E2, E1, E0, Atom.WS]))
        (by simp [E5, E4, E3, E2, E1, E0, Atom.ev])) le_rfl (Nat.zero_le _)
    have h4 : PT (.bind .add (.var 0) (.var 8) (.out (.var 9))) E4 Q [((b' + min u tot : ℕ) : ℤ)]
        3 ((b' + tot).size) :=
      pt_bind (L := E4) .add (.var 0) (.var 8) (by simp [E4, E3, E2, E1, E0, Atom.WS])
        (by simp [E4, E3, E2, E1, E0, Atom.WS]) (x := ((b' + min u tot : ℕ) : ℤ))
        (by simp [E4, E3, E2, E1, E0, Atom.ev, Op.app]) h5
        (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (Nat.add_le_add_left (Nat.min_le_right _ _) b') hB)
    have h3 : PT (.bind .sub (.var 6) (.var 7) (.bind .add (.var 0) (.var 8) (.out (.var 9)))) E3 Q
        [((b' + min u tot : ℕ) : ℤ)] 4 ((b' + tot).size) :=
      pt_bind (L := E3) .sub (.var 6) (.var 7) (by simp [E3, E2, E1, E0, Atom.WS])
        (by simp [E3, E2, E1, E0, Atom.WS]) (x := ((min u tot : ℕ) : ℤ))
        (by simp [E3, E2, E1, E0, Atom.ev, Op.app]; omega) h4
        (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (le_trans (Nat.min_le_right _ _) (Nat.le_add_left _ _)) hB)
    have h2 : PT (.bind .monus (.var 6) (.var 1) (.bind .sub (.var 6) (.var 7)
        (.bind .add (.var 0) (.var 8) (.out (.var 9))))) E2 Q
        [((b' + min u tot : ℕ) : ℤ)] 5 ((b' + tot).size) :=
      pt_bind (L := E2) .monus (.var 6) (.var 1) (by simp [E2, E1, E0, Atom.WS])
        (by simp [E2, E1, E0, Atom.WS]) (x := ((u - tot : ℕ) : ℤ))
        (by simp [E2, E1, E0, Atom.ev, Op.app]; omega) h3
        (fun Z _ _ hEnv _ _ _ => by
          have hu : (u : ℤ).natAbs < 2 ^ Z := hEnv _ (by simp [E2])
          simp only [Int.natAbs_natCast] at hu ⊢; omega)
    have h1 : PT (.hget (.var 5) (.bind .monus (.var 6) (.var 1) (.bind .sub (.var 6) (.var 7)
        (.bind .add (.var 0) (.var 8) (.out (.var 9)))))) E1 Q
        [((b' + min u tot : ℕ) : ℤ)] 7 ((b' + tot).size) :=
      pt_hget (L := E1) (.var 5) (by simp [E1, E0, Atom.WS]) (x := (u : ℤ))
        (fun m hm => by
          have hcell := (hH m hm).2 t (by simpa [encL] using hto)
          simp only [E1, E0, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
            List.getD_cons_zero, Int.toNat_natCast]
          rw [hcell]
          simp only [u, encL, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases outW[t]? <;> simp)
        (fun m hm => by
          have hlen := (hH m hm).1; simp only [encL, List.length_map] at hlen
          simp only [E1, E0, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
            List.getD_cons_zero, Int.toNat_natCast]; omega) h2
    exact pt_bind (L := E0) .add (.var 2) (.var 4) (by simp [E0, Atom.WS]) (by simp [E0, Atom.WS])
      (x := ((aO + t : ℕ) : ℤ)) (by simp [E0, Atom.ev, Op.app]) h1
      (fun Z m _ _ hM hm _ => by
        have hlen := (hH m hm).1; simp only [encL, List.length_map] at hlen
        have hMlen := hM.2.2.2; simp only [Int.natAbs_natCast]; omega)
  have hloop := pt_loop (L := [(b' : ℤ), (tot : ℤ), (aO : ℤ), (K₂ : ℤ)]) (Q := Q) (.var 3)
    (by simp [Atom.WS]) rfl (C := K₂) (by simp [Atom.ev]) hS (body := locTakeBody)
    (by simp [locTakeBody, LProg.WS, Atom.WS])
    (fun t => [((b' + min (outW.getD t 0) tot : ℕ) : ℤ)]) (fun _ => 8) ((b' + tot).size) hstep
  refine pt_mono (pt_eq hloop ?_) ?_ le_rfl
  · simp [encL, flatMap_single]
  · simp [Finset.sum_const, smul_eq_mul]; omega

/-! ## `rowsP`: `[d, K₁, K₂, b, z, o, tot, cost, aO, p2l]` → `encRows (row first ...) l` -/

/-- Level 11 over `[d, K₁, K₂, b, z, o, tot, cost, aO, p2l, k]`: one writer row. -/
def rowBody (first : Bool) : LProg :=
  .bind .monus (.var 10) (.var 0) (
  .bind .sub (.var 10) (.var 11) (
  .bind .mul (.var 12) (.var 7) (
  .bind .add (.var 3) (.var 13) (
    if first then
      .bind .lt (.var 12) (.var 0) (
      .bind .mul (.lit 2) (.var 12) (
        .seq (.ite (.var 15)
                (bitsSelP.call 4 17 [.var 16, .var 1, .var 4, .var 5])
                (bitsSelP.call 4 17 [.lit 1, .var 1, .var 4, .var 5]))
             (locTakeP.call 4 17 [.var 14, .var 6, .var 8, .var 2])))
    else
      .seq (repP.call 2 15 [.var 1, .var 4])
           (locTakeP.call 4 15 [.var 14, .var 6, .var 8, .var 2])))))

/-- `[d, K₁, K₂, b, z, o, tot, cost, aO, p2l]`: all `p2l = 2^l` rows of `row first`. -/
def rowsP (first : Bool) : LProg := .loop (.var 9) (rowBody first)

theorem rowBody_ws (first : Bool) : (rowBody first).WS 11 := by
  have h1 : bitsSelP.WS 4 := (bitsSelP_pt (Q := fun _ => True) (fun _ _ _ _ => trivial) 0 0 0 0).ws
  have h2 : repP.WS 2 := (repP_pt (Q := fun _ => True) (fun _ _ _ _ => trivial) 0 0).ws
  have h3 : locTakeP.WS 4 := (locTakeP_pt (Q := fun _ => True) (fun _ _ _ _ => trivial) 0 0 0 0 [] le_rfl
    (fun _ _ => by simp [HeapAt, encL])).ws
  cases first
  · simp only [rowBody, Bool.false_eq_true, ↓reduceIte, LProg.WS, Atom.WS]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_, ?_⟩
    · exact ws_call (args := [.var 1, .var 4]) rfl (by simp [Atom.WS]) repP 0 h2
    · exact ws_call (args := [.var 14, .var 6, .var 8, .var 2]) rfl (by simp [Atom.WS]) locTakeP 0 h3
  · simp only [rowBody, ↓reduceIte, LProg.WS, Atom.WS]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, trivial, by norm_num,
      ⟨by norm_num,
       ws_call (args := [.var 16, .var 1, .var 4, .var 5]) rfl (by simp [Atom.WS]) bitsSelP 0 h1,
       ws_call (args := [.lit 1, .var 1, .var 4, .var 5]) rfl (by simp [Atom.WS]) bitsSelP 0 h1⟩,
      ws_call (args := [.var 14, .var 6, .var 8, .var 2]) rfl (by simp [Atom.WS]) locTakeP 0 h3⟩

theorem rowBody_pt {Q : Mem → Prop} (hS : StableM Q) (first : Bool)
    (a d Qn B K₁ K₂ b z o aO p2l k : ℕ) (hK : K₂ ≤ RecordTerminalPayload.width a)
    (hH : ∀ m, Q m → HeapAt m aO (encL (RecordTerminalPayload.out a Qn B))) :
    let tot := 3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Qn B).length
    let cost := RecordTerminalBatch.cost a Qn B
    PT (rowBody first) [(d : ℤ), (K₁ : ℤ), (K₂ : ℤ), (b : ℤ), (z : ℤ), (o : ℤ), (tot : ℤ),
        (cost : ℤ), (aO : ℤ), (p2l : ℤ), (k : ℤ)] Q
      (encL (RecordTerminalWriter.row first a d Qn B K₁ K₂ b z o k))
      (16 + 13 * K₁ + 10 * K₂) ((b + d * cost + tot + 2 * d + 1).size + 2) := by
  intro tot cost
  set j := min k d
  set b' := b + j * cost
  set Bfit := (b + d * cost + tot + 2 * d + 1).size + 2
  set E0 : List ℤ := [(d : ℤ), (K₁ : ℤ), (K₂ : ℤ), (b : ℤ), (z : ℤ), (o : ℤ), (tot : ℤ),
    (cost : ℤ), (aO : ℤ), (p2l : ℤ), (k : ℤ)]
  set E1 : List ℤ := E0 ++ [((k - d : ℕ) : ℤ)]
  set E2 : List ℤ := E1 ++ [(j : ℤ)]
  set E3 : List ℤ := E2 ++ [((j * cost : ℕ) : ℤ)]
  set E4 : List ℤ := E3 ++ [(b' : ℤ)]
  have hjle : j ≤ d := Nat.min_le_right k d
  have hble : b' ≤ b + d * cost := Nat.add_le_add_left (Nat.mul_le_mul_right cost hjle) b
  have hbtot : (b' + tot).size ≤ Bfit := by
    have := Nat.size_le_size (show b' + tot ≤ b + d * cost + tot + 2 * d + 1 by omega)
    omega
  have hKout : K₂ ≤ (RecordTerminalPayload.out a Qn B).length := by rw [payOut_length]; exact hK
  have hbody4 : PT (if first then
        .bind .lt (.var 12) (.var 0) (.bind .mul (.lit 2) (.var 12)
          (.seq (.ite (.var 15) (bitsSelP.call 4 17 [.var 16, .var 1, .var 4, .var 5])
              (bitsSelP.call 4 17 [.lit 1, .var 1, .var 4, .var 5]))
            (locTakeP.call 4 17 [.var 14, .var 6, .var 8, .var 2])))
      else .seq (repP.call 2 15 [.var 1, .var 4]) (locTakeP.call 4 15 [.var 14, .var 6, .var 8, .var 2]))
      E4 Q (encL (RecordTerminalWriter.row first a d Qn B K₁ K₂ b z o k))
      (12 + 13 * K₁ + 10 * K₂) Bfit := by
    cases first
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrep := pt_callP (L := E4) (repP_pt hS K₁ z) [.var 1, .var 4] rfl (by simp [E4, E3, E2, E1, E0, Atom.WS])
        (by simp [E4, E3, E2, E1, E0, argVals, Atom.ev]) (fun _ hm => hm)
      have hloc := pt_callP (L := E4) (locTakeP_pt hS b' tot aO K₂ _ hKout hH)
        [.var 14, .var 6, .var 8, .var 2] rfl (by simp [E4, E3, E2, E1, E0, Atom.WS])
        (by simp [E4, E3, E2, E1, E0, argVals, Atom.ev]) (fun _ hm => hm)
      refine pt_mono (pt_eq (pt_seq hS hrep hloc) ?_) (by omega) ?_
      · rw [row_eq false a d Qn B K₁ K₂ b z o k hK]
        simp only [Bool.false_eq_true, ↓reduceIte, encL, List.map_append, b', j, cost, tot]
      · simp [argsLmax, Atom.lmax]; omega
    · simp only [↓reduceIte]
      set E5 : List ℤ := E4 ++ [if j < d then (1 : ℤ) else 0]
      set E6 : List ℤ := E5 ++ [((2 * j : ℕ) : ℤ)]
      have hwsB : bitsSelP.WS 4 := (bitsSelP_pt hS 0 0 0 0).ws
      have hpref : PT (.ite (.var 15)
            (bitsSelP.call 4 17 [.var 16, .var 1, .var 4, .var 5])
            (bitsSelP.call 4 17 [.lit 1, .var 1, .var 4, .var 5])) E6 Q
          (encL ((List.range K₁).map fun t =>
            if ((if j < d then 2 * j else 1) / 2 ^ t) % 2 = 1 then o else z))
          (5 + 13 * K₁) 2 := by
        by_cases hjd : j < d
        · have hne : (Atom.var 15).ev E6 ≠ 0 := by simp [E6, E5, E4, E3, E2, E1, E0, Atom.ev, hjd]
          have hc := pt_callP (L := E6) (bitsSelP_pt hS (2 * j) K₁ z o)
            [.var 16, .var 1, .var 4, .var 5] rfl (by simp [E6, E5, E4, E3, E2, E1, E0, Atom.WS])
            (by simp [E6, E5, E4, E3, E2, E1, E0, argVals, Atom.ev]) (fun _ hm => hm)
          have hite := pt_iteT (L := E6) (.var 15) (by simp [E6, E5, E4, E3, E2, E1, E0, Atom.WS]) hne hc
            (by
              have hw := ws_call (args := [.lit 1, .var 1, .var 4, .var 5]) (d := 17) rfl (by simp [Atom.WS]) bitsSelP 0 hwsB
              simpa [E6, E5, E4, E3, E2, E1, E0] using hw)
          exact pt_mono (pt_eq hite (by simp [hjd])) (by omega) (by simp [argsLmax, Atom.lmax])
        · have heq : (Atom.var 15).ev E6 = 0 := by simp [E6, E5, E4, E3, E2, E1, E0, Atom.ev, hjd]
          have hc := pt_callP (L := E6) (bitsSelP_pt hS 1 K₁ z o)
            [.lit 1, .var 1, .var 4, .var 5] rfl (by simp [E6, E5, E4, E3, E2, E1, E0, Atom.WS])
            (by simp [E6, E5, E4, E3, E2, E1, E0, argVals, Atom.ev]) (fun _ hm => hm)
          have hite := pt_iteF (L := E6) (.var 15) (by simp [E6, E5, E4, E3, E2, E1, E0, Atom.WS]) heq hc
            (by
              have hw := ws_call (args := [.var 16, .var 1, .var 4, .var 5]) (d := 17) rfl (by simp [Atom.WS]) bitsSelP 0 hwsB
              simpa [E6, E5, E4, E3, E2, E1, E0] using hw)
          exact pt_mono (pt_eq hite (by simp [hjd])) (by omega) (by simp [argsLmax, Atom.lmax])
      have hloc := pt_callP (L := E6) (locTakeP_pt hS b' tot aO K₂ _ hKout hH)
        [.var 14, .var 6, .var 8, .var 2] rfl (by simp [E6, E5, E4, E3, E2, E1, E0, Atom.WS])
        (by simp [E6, E5, E4, E3, E2, E1, E0, argVals, Atom.ev]) (fun _ hm => hm)
      have hseq : PT (.seq (.ite (.var 15) (bitsSelP.call 4 17 [.var 16, .var 1, .var 4, .var 5])
          (bitsSelP.call 4 17 [.lit 1, .var 1, .var 4, .var 5]))
          (locTakeP.call 4 17 [.var 14, .var 6, .var 8, .var 2])) E6 Q
          (encL (RecordTerminalWriter.row true a d Qn B K₁ K₂ b z o k))
          (7 + 13 * K₁ + 10 * K₂) Bfit := by
        refine pt_mono (pt_eq (pt_seq hS hpref hloc) ?_) (by omega) ?_
        · rw [row_eq true a d Qn B K₁ K₂ b z o k hK]
          simp only [↓reduceIte, encL, List.map_append, b', j, cost, tot]
        · simp [argsLmax, Atom.lmax]; omega
      have hmul := pt_bind (L := E5) .mul (.lit 2) (.var 12) (by simp [Atom.WS])
        (by simp [E5, E4, E3, E2, E1, E0, Atom.WS]) (x := ((2 * j : ℕ) : ℤ))
        (by simp [E5, E4, E3, E2, E1, E0, Atom.ev, Op.app]) hseq
        (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (show 2 * j ≤ b + d * cost + tot + 2 * d + 1 by omega) (by omega))
      have hlt := pt_bind (L := E4) .lt (.var 12) (.var 0) (by simp [E4, E3, E2, E1, E0, Atom.WS])
        (by simp [E4, E3, E2, E1, E0, Atom.WS]) (x := if j < d then (1 : ℤ) else 0)
        (by simp [E4, E3, E2, E1, E0, Atom.ev, Op.app]) hmul
        (fun Z _ hB _ _ _ _ => by
          have h1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
          split_ifs
          · simpa using h1
          · positivity)
      exact pt_mono hlt (by omega) le_rfl
  have h3 := pt_bind (L := E3) .add (.var 3) (.var 13) (by simp [E3, E2, E1, E0, Atom.WS])
    (by simp [E3, E2, E1, E0, Atom.WS]) (x := (b' : ℤ)) (by simp [E3, E2, E1, E0, Atom.ev, Op.app, b']) hbody4
    (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (show b' ≤ b + d * cost + tot + 2 * d + 1 by omega) (by omega))
  have h2 := pt_bind (L := E2) .mul (.var 12) (.var 7) (by simp [E2, E1, E0, Atom.WS])
    (by simp [E2, E1, E0, Atom.WS]) (x := ((j * cost : ℕ) : ℤ)) (by simp [E2, E1, E0, Atom.ev, Op.app]) h3
    (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (show j * cost ≤ b + d * cost + tot + 2 * d + 1 by omega) (by omega))
  have h1 := pt_bind (L := E1) .sub (.var 10) (.var 11) (by simp [E1, E0, Atom.WS])
    (by simp [E1, E0, Atom.WS]) (x := (j : ℤ)) (by simp [E1, E0, Atom.ev, Op.app, j]; omega) h2
    (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (show j ≤ b + d * cost + tot + 2 * d + 1 by omega) (by omega))
  have h0 := pt_bind (L := E0) .monus (.var 10) (.var 0) (by simp [E0, Atom.WS]) (by simp [E0, Atom.WS])
    (x := ((k - d : ℕ) : ℤ)) (by simp [E0, Atom.ev, Op.app]; omega) h1
    (fun Z _ _ hEnv _ _ _ => by
      have hkZ : (k : ℤ).natAbs < 2 ^ Z := hEnv _ (by simp [E0])
      simp only [Int.natAbs_natCast] at hkZ ⊢; omega)
  exact pt_mono h0 (by omega) le_rfl

theorem rowsP_pt {Q : Mem → Prop} (hS : StableM Q) (first : Bool)
    (a d Qn B K₁ K₂ b z o aO l : ℕ) (hK : K₂ ≤ RecordTerminalPayload.width a)
    (hH : ∀ m, Q m → HeapAt m aO (encL (RecordTerminalPayload.out a Qn B))) :
    let tot := 3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Qn B).length
    let cost := RecordTerminalBatch.cost a Qn B
    PT (rowsP first) [(d : ℤ), (K₁ : ℤ), (K₂ : ℤ), (b : ℤ), (z : ℤ), (o : ℤ), (tot : ℤ),
        (cost : ℤ), (aO : ℤ), ((2 ^ l : ℕ) : ℤ)] Q
      (GateTwin.encRows (RecordTerminalWriter.row first a d Qn B K₁ K₂ b z o) l)
      (2 + 2 ^ l * (18 + 13 * K₁ + 10 * K₂)) ((b + d * cost + tot + 2 * d + 1).size + 2) := by
  intro tot cost
  have hloop := pt_loop (L := [(d : ℤ), (K₁ : ℤ), (K₂ : ℤ), (b : ℤ), (z : ℤ), (o : ℤ), (tot : ℤ),
      (cost : ℤ), (aO : ℤ), ((2 ^ l : ℕ) : ℤ)]) (Q := Q) (.var 9) (by simp [Atom.WS]) rfl
    (C := 2 ^ l) (by simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast])
    hS (body := rowBody first) (rowBody_ws first)
    (fun k => encL (RecordTerminalWriter.row first a d Qn B K₁ K₂ b z o k))
    (fun _ => 16 + 13 * K₁ + 10 * K₂) ((b + d * cost + tot + 2 * d + 1).size + 2)
    (fun k _ => rowBody_pt hS first a d Qn B K₁ K₂ b z o aO (2 ^ l) k hK hH)
  refine pt_mono (pt_eq hloop rfl) ?_ le_rfl
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ l) (by omega)) 2

/-! ## `treeOutP`: `[base, w, aR, l, p2l]` → `encL (RecordTerminalTable.emit base row as).out` -/

/-- `[base, w, aR, l, p2l]`: output word of `RecordTerminalTable.emit base row as` (using `TAff`). -/
def treeOutP (TAff : LProg) : LProg :=
  .ite (.var 3)
    (.bind .mul (.lit 3) (.var 1) (
     .bind .monus (.var 4) (.lit 2) (
     .bind .mul (.var 5) (.var 6) (
     .bind .add (.var 0) (.var 7) (
     .bind .add (.var 8) (.lit 2) (
     TAff.call 3 10 [.var 9, .lit 3, .var 1]))))))
    (copyHP.call 2 5 [.var 2, .var 1])

theorem treeOutP_pt {TAff : LProg} {CAff : ℕ}
    (hAff : ∀ a s m : ℕ, IsTwin TAff 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => CAff * (m + 1)) (fun _ => (a + s * m).size + CAff))
    {Q : Mem → Prop} (hS : StableM Q) (base w aR : ℕ) (row : ℕ → List ℕ) (as : List ℕ)
    (hrow : ∀ i < 2 ^ as.length, (row i).length = w)
    (hH : ∀ m, Q m → HeapAt m aR (GateTwin.encRows row as.length)) :
    PT (treeOutP TAff) [(base : ℤ), (w : ℤ), (aR : ℤ), (as.length : ℤ), ((2 ^ as.length : ℕ) : ℤ)] Q
      (encL (RecordTerminalTable.emit base row as).out)
      (CAff * (w + 1) + 7 * w + 8) ((base + 3 * w * 2 ^ as.length + 2).size + CAff + 2) := by
  have hwsAff : TAff.WS 3 := (hAff 0 0 0).ws
  have hwsCopy : copyHP.WS 2 := (copyHP_pt hS 0 [] (fun _ _ => by simp [HeapAt])).ws
  have hout := GateTwin.table_out base w row as hrow
  set Bfit := (base + 3 * w * 2 ^ as.length + 2).size + CAff + 2
  set E0 : List ℤ := [(base : ℤ), (w : ℤ), (aR : ℤ), (as.length : ℤ), ((2 ^ as.length : ℕ) : ℤ)]
  unfold treeOutP
  by_cases has : as = []
  · subst has
    have heq : (Atom.var 3).ev E0 = 0 := by simp [E0, Atom.ev]
    have hcopy := pt_callP (L := E0) (copyHP_pt hS aR (encL (row 0)) (fun m hm => heapAt_encRows_zero (hH m hm)))
      [.var 2, .var 1] rfl (by simp [E0, Atom.WS])
      (by simp [E0, argVals, Atom.ev, encL, hrow 0 (by simp)]) (fun _ hm => hm)
    have hwsT : (LProg.bind .mul (.lit 3) (.var 1) (.bind .monus (.var 4) (.lit 2)
        (.bind .mul (.var 5) (.var 6) (.bind .add (.var 0) (.var 7)
        (.bind .add (.var 8) (.lit 2) (TAff.call 3 10 [.var 9, .lit 3, .var 1])))))).WS 5 := by
      simp only [LProg.WS, Atom.WS]
      exact ⟨trivial, by norm_num, by norm_num, trivial, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, trivial,
        ws_call (args := [.var 9, .lit 3, .var 1]) (d := 10) rfl (by simp [Atom.WS]) TAff 0 hwsAff⟩
    have hite := pt_iteF (L := E0) (.var 3) (by simp [E0, Atom.WS]) heq hcopy (by simpa [E0] using hwsT)
    refine pt_mono (pt_eq hite ?_) ?_ ?_
    · rw [hout]; simp
    · simp only [encL, List.length_map, hrow 0 (by simp)]; omega
    · simp [argsLmax, Atom.lmax]
  · have hpos : 0 < as.length := List.length_pos_of_ne_nil has
    have hne : (Atom.var 3).ev E0 ≠ 0 := by simp [E0, Atom.ev]; omega
    have h2 : 2 ≤ 2 ^ as.length := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ as.length := Nat.pow_le_pow_right (by norm_num) hpos
    set start := base + 3 * w * (2 ^ as.length - 2) + 2
    have hstart : start + 3 * w ≤ base + 3 * w * 2 ^ as.length + 2 := by
      have : 3 * w * (2 ^ as.length - 2) + 3 * w ≤ 3 * w * 2 ^ as.length := by
        have : 2 ^ as.length - 2 + 1 ≤ 2 ^ as.length := by omega
        calc 3 * w * (2 ^ as.length - 2) + 3 * w = 3 * w * (2 ^ as.length - 2 + 1) := by ring
          _ ≤ 3 * w * 2 ^ as.length := Nat.mul_le_mul_left _ this
      omega
    set E1 : List ℤ := E0 ++ [((3 * w : ℕ) : ℤ)]
    set E2 : List ℤ := E1 ++ [((2 ^ as.length - 2 : ℕ) : ℤ)]
    set E3 : List ℤ := E2 ++ [((3 * w * (2 ^ as.length - 2) : ℕ) : ℤ)]
    set E4 : List ℤ := E3 ++ [((base + 3 * w * (2 ^ as.length - 2) : ℕ) : ℤ)]
    set E5 : List ℤ := E4 ++ [(start : ℤ)]
    have hc : PT (TAff.call 3 10 [.var 9, .lit 3, .var 1]) E5 Q
        (encL ((List.range w).map fun i => start + 3 * i)) (CAff * (w + 1)) Bfit := by
      have h0 := pt_call (L := E5) (Q := Q) (hAff start 3 w) [.var 9, .lit 3, .var 1] rfl
        (by simp [E5, E4, E3, E2, E1, E0, Atom.WS])
        (fun _ _ => by simp [E5, E4, E3, E2, E1, E0, argVals, Atom.ev]) (fun _ _ => rfl)
      refine pt_mono h0 le_rfl ?_
      have hsz := Nat.size_le_size hstart
      have h2sz : 2 ≤ (base + 3 * w * 2 ^ as.length + 2).size := by
        have h2e : Nat.size 2 = 2 := by decide
        rw [← h2e]; exact Nat.size_le_size (by omega)
      have hlm : argsLmax [.var 9, .lit 3, .var 1] ≤ 4 := by decide
      exact max_le (by omega) (by omega)
    have h4 := pt_bind (L := E4) .add (.var 8) (.lit 2) (by simp [E4, E3, E2, E1, E0, Atom.WS])
      (by simp [Atom.WS]) (x := (start : ℤ)) (by simp [E4, E3, E2, E1, E0, Atom.ev, Op.app, start]) hc
      (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (M := base + 3 * w * 2 ^ as.length + 2) (by omega) (by omega))
    have h3 := pt_bind (L := E3) .add (.var 0) (.var 7) (by simp [E3, E2, E1, E0, Atom.WS])
      (by simp [E3, E2, E1, E0, Atom.WS]) (x := ((base + 3 * w * (2 ^ as.length - 2) : ℕ) : ℤ))
      (by simp [E3, E2, E1, E0, Atom.ev, Op.app]) h4
      (fun Z _ hB _ _ _ _ => natAbs_lt_of_size (M := base + 3 * w * 2 ^ as.length + 2) (by omega) (by omega))
    have h2' := pt_bind (L := E2) .mul (.var 5) (.var 6) (by simp [E2, E1, E0, Atom.WS])
      (by simp [E2, E1, E0, Atom.WS]) (x := ((3 * w * (2 ^ as.length - 2) : ℕ) : ℤ))
      (by simp [E2, E1, E0, Atom.ev, Op.app]) h3
      (fun Z _ hB _ _ _ _ => by
        have : 3 * w * (2 ^ as.length - 2) ≤ 3 * w * 2 ^ as.length := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        exact natAbs_lt_of_size (M := base + 3 * w * 2 ^ as.length + 2) (by omega) (by omega))
    have h1 := pt_bind (L := E1) .monus (.var 4) (.lit 2) (by simp [E1, E0, Atom.WS]) (by simp [Atom.WS])
      (x := ((2 ^ as.length - 2 : ℕ) : ℤ))
      (by simp only [E1, E0, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
            List.getD_cons_zero]; omega) h2'
      (fun Z _ _ hEnv _ _ _ => by
        have h2Z : ((2 ^ as.length : ℕ) : ℤ).natAbs < 2 ^ Z := hEnv _ (by simp [E1, E0])
        simp only [Int.natAbs_natCast] at h2Z ⊢; omega)
    have h0 := pt_bind (L := E0) .mul (.lit 3) (.var 1) (by simp [Atom.WS]) (by simp [E0, Atom.WS])
      (x := ((3 * w : ℕ) : ℤ)) (by simp [E0, Atom.ev, Op.app]) h1
      (fun Z _ hB _ _ _ _ => by
        have : 3 * w ≤ 3 * w * 2 ^ as.length := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        exact natAbs_lt_of_size (M := base + 3 * w * 2 ^ as.length + 2) (by omega) (by omega))
    have hwsC : (copyHP.call 2 5 [.var 2, .var 1]).WS E0.length := by
      have hw := ws_call (args := [.var 2, .var 1]) (d := 5) rfl (by simp [Atom.WS]) copyHP 0 hwsCopy
      simpa [E0] using hw
    have hite := pt_iteT (L := E0) (.var 3) (by simp [E0, Atom.WS]) hne h0 hwsC
    refine pt_mono (pt_eq hite ?_) (by omega) le_rfl
    rw [hout, ite_eq_right has]

end W5bt

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
