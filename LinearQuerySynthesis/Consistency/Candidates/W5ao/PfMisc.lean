import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfElp3
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDec
set_option autoImplicit false

/-! Supporting definitions and lemmas (`hmono_heapOnly`, `pt_out1`, `flatMapNil`, `ptp_bindB`, `ptp_bindA`, `pows_succ`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC

theorem hmono_heapOnly {Q : Mem → Prop} (h : HMono Q) : HeapOnly Q :=
  fun m m' e hq => h m m' ⟨[], by rw [e, List.append_nil]⟩ hq

/-! ## Powers -/

theorem pt_out1 {L : List ℤ} {Q : Mem → Prop} (a : Atom) (ha : a.WS L.length) :
    PT (.out a) L Q [a.ev L] 2 a.lmax :=
  TW5.weaken (TW5.out a ha (fun xs m => xs = L ∧ Q m)) (fun _ _ _ h => h) (fun xs m _ h => by rw [h.1])
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

theorem flatMapNil (l : List ℕ) : l.flatMap (fun _ => ([] : List ℤ)) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem ptp_bindB {L : List ℤ} {Q Q' : Mem → Prop} (o : Op) (a b : Atom) (ha : a.WS L.length)
    (hb : b.WS L.length) {body : LProg} {x : ℤ} {ob : List ℤ} {Wb N : ℕ} (hx : o.app (a.ev L) (b.ev L) = x)
    (hN : x.natAbs ≤ N) (hT : PTP body (L ++ [x]) Q ob Wb (N + 64).size Q') :
    PTP (.bind o a b body) L Q ob (1 + Wb) (N + 64).size Q' :=
  ptp_bind o a b ha hb hx hT (fun Z m hB _ _ _ _ => by have := lt_pow_of_size hB; omega)

theorem ptp_bindA {L : List ℤ} {Q Q' : Mem → Prop} (o : Op) (a b : Atom) (ha : a.WS L.length)
    (hb : b.WS L.length) {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = x)
    (hA : ∀ mm, Q mm → x.natAbs < mm.heap.length) (hT : PTP body (L ++ [x]) Q ob Wb Bb Q') :
    PTP (.bind o a b body) L Q ob (1 + Wb) Bb Q' :=
  ptp_bind o a b ha hb hx hT (fun _ mm _ _ hM hq _ => lt_trans (hA mm hq) hM.2.2.2)

theorem pows_succ (k : ℕ) : pows (k + 1) = pows k ++ [2 ^ (k + 1)] := by
  simp [pows, List.range_succ]

/-- The invariant of the power loop. -/
def pwInv (Q : Mem → Prop) (h0 k : ℕ) (mm : Mem) : Prop := HS 0 [] h0 (encL (pows k)) mm ∧ Q mm

theorem pwStep_ptp {m h0 k N : ℕ} {Q : Mem → Prop} (hQ : HMono Q) (hk : k < m) (hN : 2 ^ m + m + 2 ≤ N) :
    PTP pwStep ([(m : ℤ), (h0 : ℤ)] ++ [(k : ℤ)]) (pwInv Q h0 k) [] 8 (N + 64).size (pwInv Q h0 (k + 1)) := by
  have hpl : ∀ k, (encL (pows k)).length = k + 1 := fun k => by simp [encL, pows_length]
  have h2k : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hk
  refine ptp_mono (W := 1 + (1 + (2 + (1 + 2)))) ?_ (by norm_num) le_rfl
  refine ptp_hlen (x := ((h0 + k + 1 : ℕ) : ℤ)) (fun mm hm => by rw [hm.1.2.2, hpl]; push_cast; ring) ?_
  refine ptp_bindA .sub (.var 3) (.lit 1) (by simp [Atom.WS]) trivial (x := ((h0 + k : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) (fun mm hm => by rw [Int.natAbs_natCast, hm.1.2.2, hpl]; omega) ?_
  refine ptp_hget (.var 4) (by simp [Atom.WS]) (x := ((2 ^ k : ℕ) : ℤ)) (fun mm hm => ?_)
    (fun mm hm => by simp [Atom.ev]; rw [hm.1.2.2, hpl]; omega) ?_
  · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
      Int.toNat_natCast]
    rw [hs_get hm.1 k (by rw [hpl]; omega), encL_getD, pows_getD (by omega)]
  refine ptp_bindB .mul (.var 5) (.lit 2) (by simp [Atom.WS]) trivial (x := ((2 ^ (k + 1) : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, pow_succ]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine ptp_mono (ptp_push' (.var 6) (by simp [Atom.WS]) (v := ((2 ^ (k + 1) : ℕ) : ℤ)) (by simp [Atom.ev])
    (fun mm hm => ⟨?_, hQ mm _ ⟨[_], rfl⟩ hm.2⟩)) le_rfl (by simp [Atom.lmax])
  have := hs_push hm.1 ((2 ^ (k + 1) : ℕ) : ℤ)
  rw [pows_succ, show encL (pows k ++ [2 ^ (k + 1)]) = encL (pows k) ++ [((2 ^ (k + 1) : ℕ) : ℤ)] by
    simp [encL]]
  exact this

theorem pwOut_pt {m h0 k : ℕ} {Q : Mem → Prop} (hk : k < m + 1) :
    PT pwOut ([(m : ℤ), (h0 : ℤ)] ++ [((m + 1 : ℕ) : ℤ)] ++ [(k : ℤ)]) (pwInv Q h0 m) [((2 ^ k : ℕ) : ℤ)] 5 0 := by
  have hpl : (encL (pows m)).length = m + 1 := by simp [encL, pows_length]
  unfold pwOut
  refine pt_mono (W := 1 + (2 + 2 * 1)) ?_ (by norm_num) le_rfl
  refine pt_bind (L := [(m : ℤ), (h0 : ℤ)] ++ [((m + 1 : ℕ) : ℤ)] ++ [(k : ℤ)]) .add (.var 1) (.var 3)
    (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((h0 + k : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z mm _ _ hM hm _ => ?_)
  · refine pt_hget (.var 4) (by simp [Atom.WS]) (x := ((2 ^ k : ℕ) : ℤ)) (fun mm hm => ?_)
      (fun mm hm => by simp [Atom.ev]; have := hm.1.2.2; rw [hpl] at this; omega) ?_
    · simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      rw [hs_get hm.1 k (by rw [hpl]; omega), encL_getD, pows_getD hk]
    · exact pt_mono (pt_eq (pt_out1 (.var 5) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl
        (by simp [Atom.lmax])
  · have := hm.1.2.2; rw [hpl] at this
    rw [Int.natAbs_natCast]; have := hM.2.2.2; omega

theorem pwStep_ws : pwStep.WS 3 := by simp [pwStep, LProg.WS, Atom.WS]

theorem pwOut_ws : pwOut.WS 4 := by simp [pwOut, LProg.WS, Atom.WS]

/-- **The powers `2^0, …, 2^m`.** -/
theorem powP_pt {m N : ℕ} {Q : Mem → Prop} (hQ : HMono Q) (hN : 2 ^ m + m + 2 ≤ N) :
    PT powP [(m : ℤ)] Q (encL (pows m)) (20 * (m + 1)) (N + 64).size := by
  refine pt_exists (j₀ := 0) (R := fun h0 mm => mm.heap.length = h0) (fun h0 => ?_) (fun mm _ => ⟨_, rfl⟩)
  have hpl : ∀ k, (encL (pows k)).length = k + 1 := fun k => by simp [encL, pows_length]
  unfold powP
  refine pt_mono (W := 1 + (2 + ((2 + ∑ i ∈ Finset.range m, (8 + 2)) + (1 + (2 + ∑ i ∈ Finset.range (m + 1),
    (5 + 2)))))) ?_ (by simp only [sum_const_range]; ring_nf; omega) le_rfl
  refine pt_hlen (x := (h0 : ℤ)) (fun mm hm => by rw [hm.2]) ?_
  have hpush : PTP (.push (.lit 1)) [(m : ℤ), (h0 : ℤ)] (fun mm => Q mm ∧ mm.heap.length = h0) [] 2 1
      (pwInv Q h0 0) := by
    refine ptp_push' (.lit 1) trivial (v := 1) rfl (fun mm hm => ⟨⟨?_, ?_, ?_⟩, hQ mm _ ⟨[1], rfl⟩ hm.1⟩)
    · exact ⟨by simp, fun j hj => by simp at hj⟩
    · refine ⟨by simp [hm.2, hpl], fun j hj => ?_⟩
      rw [hpl] at hj
      have : j = 0 := by omega
      subst this
      simp [hm.2, encL, pows]
    · simp [hm.2, hpl]
  have hloop : PTP (.loop (.var 0) pwStep) [(m : ℤ), (h0 : ℤ)] (pwInv Q h0 0) ((List.range m).flatMap fun _ => [])
      (2 + ∑ i ∈ Finset.range m, (8 + 2)) (N + 64).size (pwInv Q h0 m) :=
    ptp_loop (.var 0) (by simp [Atom.WS]) rfl (C := m) (by simp [Atom.ev]) (by simpa using pwStep_ws)
      (pwInv Q h0) (fun _ => []) (fun _ => 8) _ (fun k hk => pwStep_ptp hQ hk hN)
  have hHO : HeapOnly (pwInv Q h0 m) := fun m1 m2 e h =>
    ⟨hs_heapOnly 0 [] h0 _ m1 m2 e h.1, hmono_heapOnly hQ m1 m2 e h.2⟩
  have hout : PTP (.bind .add (.var 0) (.lit 1) (.loop (.var 2) pwOut)) [(m : ℤ), (h0 : ℤ)] (pwInv Q h0 m)
      ((List.range (m + 1)).flatMap fun k => [((2 ^ k : ℕ) : ℤ)]) (1 + (2 + ∑ i ∈ Finset.range (m + 1), (5 + 2)))
      (N + 64).size (pwInv Q h0 m) := by
    refine ptp_bindB .add (.var 0) (.lit 1) (by simp [Atom.WS]) trivial (x := ((m + 1 : ℕ) : ℤ)) (N := N)
      (by simp [Atom.ev, Op.app]) (by simp only [Int.natAbs_natCast]; generalize 2 ^ m = P at hN; omega) ?_
    exact ptp_loop (.var 2) (by simp [Atom.WS]) rfl (C := m + 1) (by simp [Atom.ev]) (by simpa using pwOut_ws)
      (fun _ => pwInv Q h0 m) (fun k => [((2 ^ k : ℕ) : ℤ)]) (fun _ => 5) _
      (fun k hk => ptp_of (pt_mono (pwOut_pt hk) le_rfl (Nat.zero_le _)) rfl hHO)
  have hall := (ptp_seq hpush (ptp_seq hloop hout)).1
  refine pt_mono (pt_eq hall ?_) le_rfl (max_le (by have := six_lt_size N; omega) (max_le le_rfl le_rfl))
  simp only [List.nil_append, flatMapNil, flatMap_single, encL, pows, List.map_map]
  rfl

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
