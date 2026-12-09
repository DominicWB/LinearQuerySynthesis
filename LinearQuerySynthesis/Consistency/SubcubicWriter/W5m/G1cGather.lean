import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGatherVal

set_option autoImplicit false

/-! Supporting definitions and lemmas (`hreads`, `stepsAdr_of`, `HF`, `HF_run`, `G10`, `RowV`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 SLC ComplexWireChain ComplexFeedbackRoute ComplexFeedbackInput

/-- The heap reads of the steps. -/
def hreads : List Step → List Atom
  | [] => []
  | .b _ _ _ :: st => hreads st
  | .h a :: st => a :: hreads st

theorem stepsAdr_of (m : Mem) : ∀ (st : List Step) (k : ℕ) (xs : List ℤ), StepsWS k st → xs.length = k →
    (∀ a ∈ hreads st, (a.ev (sched m xs st)).toNat < m.heap.length) → StepsAdr m xs st
  | [], _, _, _, _, _ => trivial
  | .b o a c :: st, k, xs, hws, hk, h => by
    obtain ⟨-, -, hws'⟩ := hws
    exact stepsAdr_of m st (k + 1) _ hws' (by simp [hk]) h
  | .h a :: st, k, xs, hws, hk, h => by
    obtain ⟨ha, hws'⟩ := hws
    refine ⟨?_, stepsAdr_of m st (k + 1) _ hws' (by simp [hk]) (fun b hb => h b (by simp [hreads, hb]))⟩
    have := h a (by simp [hreads])
    obtain ⟨t, ht⟩ := sched_prefix m (xs ++ [Step.val m xs (.h a)]) st
    have e : sched m xs (.h a :: st) = xs ++ ([Step.val m xs (.h a)] ++ t) := by
      show sched m (xs ++ [Step.val m xs (.h a)]) st = _
      rw [ht, List.append_assoc]
    rw [e, atom_ev_append hk ha] at this
    exact this

section GTwin

variable (d a b W aP aR aC : ℕ) (P : Port (d + d) (d + d)) (rr : Fin a → Fin d) (cc : Fin b → Fin d)

/-- The heap: the source port and the two tables. -/
def HF (m : Mem) : Prop :=
  HeapAt m aP (encPort W P) ∧ HeapAt m aR (encL (List.ofFn fun i => (rr i : ℕ))) ∧
    HeapAt m aC (encL (List.ofFn fun j => (cc j : ℕ)))

theorem HF_run {m : Mem} (h : HF d a b W aP aR aC P rr cc m) (Q : LProg) (env : List ℤ) :
    HF d a b W aP aR aC P rr cc (Q.run env m) :=
  ⟨heapAt_run h.1 Q env, heapAt_run h.2.1 Q env, heapAt_run h.2.2 Q env⟩

def G10 : List ℤ := [(d : ℤ), (a : ℤ), (b : ℤ), (W : ℤ), (aP : ℤ), (aR : ℤ), (aC : ℤ)] ++ encL [a + a, b + b, d + d]

def RowV (I : ℕ) : List ℕ :=
  [if a ≤ I then 1 else 0, (if a ≤ I then 1 else 0) * a, I - (if a ≤ I then a else 0),
    aR + (I - (if a ≤ I then a else 0)), rrN rr (I - (if a ≤ I then a else 0)), (if a ≤ I then d else 0),
    rowN rr I, rowN rr I * (d + d)]

def G19 (I : ℕ) : List ℤ := G10 d a b W aP aR aC ++ [(I : ℤ)] ++ encL (RowV d a aR rr I)

def ColV (I J : ℕ) : List ℕ :=
  [if b ≤ J then 1 else 0, (if b ≤ J then 1 else 0) * b, J - (if b ≤ J then b else 0),
    aC + (J - (if b ≤ J then b else 0)), rrN cc (J - (if b ≤ J then b else 0)), (if b ≤ J then d else 0),
    colN cc J, rowN rr I * (d + d) + colN cc J, (rowN rr I * (d + d) + colN cc J) * W,
    aP + (rowN rr I * (d + d) + colN cc J) * W]

def G30 (I J : ℕ) : List ℤ :=
  G19 d a b W aP aR aC rr I ++ [(J : ℤ)] ++ encL (ColV d a b W aP aC rr cc I J)

def rowSt : List Step :=
  [.b .le (av 1) (av 10), .b .mul (av 11) (av 1), .b .sub (av 10) (av 12), .b .add (av 5) (av 13), .h (av 14),
    .b .mul (av 11) (av 0), .b .add (av 16) (av 15), .b .mul (av 17) (av 9)]

def colSt : List Step :=
  [.b .le (av 2) (av 19), .b .mul (av 20) (av 2), .b .sub (av 19) (av 21), .b .add (av 6) (av 22), .h (av 23),
    .b .mul (av 20) (av 0), .b .add (av 25) (av 24), .b .add (av 18) (av 26), .b .mul (av 27) (av 3),
    .b .add (av 4) (av 28)]

theorem sched_row (I : ℕ) (hI : I < a + a) (m : Mem) (hR : HeapAt m aR (encL (List.ofFn fun i => (rr i : ℕ)))) :
    sched m (G10 d a b W aP aR aC ++ [(I : ℤ)]) (rowSt) = G19 d a b W aP aR aC rr I := by
  have hl := hR.1
  simp only [encL, List.length_map, List.length_ofFn] at hl
  have hk : I - (if a ≤ I then a else 0) < a := by split_ifs <;> omega
  have hr := hR.2 _ (by simp [encL]; exact hk)
  rw [encL_getD] at hr
  simp only [sched, Step.val, rowSt, G10, G19, RowV, encL, List.map_cons, List.map_nil, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  by_cases h : a ≤ I
  · have e1 : ((aR : ℤ) + ((I : ℤ) - 1 * (a : ℤ))).toNat = aR + (I - (if a ≤ I then a else 0)) := by
      simp only [h, ite_true]; omega
    simp only [show ((a : ℤ) ≤ (I : ℤ)) by exact_mod_cast h, ite_true] at e1 ⊢
    rw [e1, hr]
    simp only [rowN, rrN, h, ite_true]
    push_cast [Nat.cast_sub h]
    ring_nf
  · have e1 : ((aR : ℤ) + ((I : ℤ) - 0 * (a : ℤ))).toNat = aR + (I - (if a ≤ I then a else 0)) := by
      simp only [h, ite_false]; omega
    simp only [show ¬ ((a : ℤ) ≤ (I : ℤ)) by exact_mod_cast h, ite_false] at e1 ⊢
    rw [e1, hr]
    simp only [rowN, rrN, h, ite_false, Nat.sub_zero]
    push_cast
    ring_nf

theorem sched_col (I J : ℕ) (hJ : J < b + b) (m : Mem)
    (hC : HeapAt m aC (encL (List.ofFn fun j => (cc j : ℕ)))) :
    sched m (G19 d a b W aP aR aC rr I ++ [(J : ℤ)]) (colSt) = G30 d a b W aP aR aC rr cc I J := by
  have hl := hC.1
  simp only [encL, List.length_map, List.length_ofFn] at hl
  have hk : J - (if b ≤ J then b else 0) < b := by split_ifs <;> omega
  have hr := hC.2 _ (by simp [encL]; exact hk)
  rw [encL_getD] at hr
  simp only [sched, Step.val, colSt, G10, G19, G30, RowV, ColV, encL, List.map_cons, List.map_nil, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  by_cases h : b ≤ J
  · have e1 : ((aC : ℤ) + ((J : ℤ) - 1 * (b : ℤ))).toNat = aC + (J - (if b ≤ J then b else 0)) := by
      simp only [h, ite_true]; omega
    simp only [show ((b : ℤ) ≤ (J : ℤ)) by exact_mod_cast h, ite_true] at e1 ⊢
    rw [e1, hr]
    simp only [colN, rrN, h, ite_true]
    push_cast [Nat.cast_sub h]
    ring_nf
  · have e1 : ((aC : ℤ) + ((J : ℤ) - 0 * (b : ℤ))).toNat = aC + (J - (if b ≤ J then b else 0)) := by
      simp only [h, ite_false]; omega
    simp only [show ¬ ((b : ℤ) ≤ (J : ℤ)) by exact_mod_cast h, ite_false] at e1 ⊢
    rw [e1, hr]
    simp only [colN, rrN, h, ite_false, Nat.sub_zero]
    push_cast
    ring_nf

theorem addr_le (I J t : ℕ) (hI : I < a + a) (hJ : J < b + b) (ht : t < W) :
    aP + (rowN rr I * (d + d) + colN cc J) * W + t < aP + (d + d) * ((d + d) * W) := by
  have h1 := rowN_lt rr I hI
  have h2 := colN_lt cc J hJ
  have h3 : rowN rr I * (d + d) + colN cc J + 1 ≤ (d + d) * (d + d) := by
    have := Nat.mul_le_mul_right (d + d) (show rowN rr I + 1 ≤ d + d by omega)
    rw [Nat.succ_mul] at this; omega
  have h4 := Nat.mul_le_mul_right W h3
  rw [Nat.succ_mul] at h4
  have : (d + d) * (d + d) * W = (d + d) * ((d + d) * W) := by ring
  omega

variable (Bc : ℕ) (hv : ∀ Z, Bc ≤ Z → 8 * (4 * (d + 1) * (d + 1) * (W + 1) + a + b) + 8 ≤ 2 ^ Z)

/-- Wire output of entry `(I, J)` (levels `10`, `19`). -/
def wOut (xs : List ℤ) (t : ℕ) : ℤ := ((extPort P (rowN rr (px xs 10)) (colN cc (px xs 19)) t : ℕ) : ℤ)

theorem px_G30 (I J : ℕ) (l : List ℤ) :
    px (G30 d a b W aP aR aC rr cc I J ++ l) 10 = I ∧ px (G30 d a b W aP aR aC rr cc I J ++ l) 19 = J := by
  simp [px, G30, G19, G10, RowV, encL]

theorem px_G19 (I : ℕ) (l : List ℤ) : px (G19 d a b W aP aR aC rr I ++ l) 10 = I := by
  simp [px, G19, G10, RowV, encL]

theorem wireG_twin : IsTwin wireG 31
    (fun ys m => (∃ I J t : ℕ, I < a + a ∧ J < b + b ∧ t < W ∧ ys = G30 d a b W aP aR aC rr cc I J ++ [(t : ℤ)]) ∧
      HF d a b W aP aR aC P rr cc m)
    (fun ys _ => [wOut d a b P rr cc ys (px ys 30)]) (fun _ => 5) (fun _ => Bc) := by
  have hst : StepsWS 31 [.b .add (av 29) (av 30), .h (av 31)] := by simp [StepsWS, Atom.WS]
  have key : ∀ (I J t : ℕ) (m : Mem), I < a + a → J < b + b → t < W → HF d a b W aP aR aC P rr cc m →
      sched m (G30 d a b W aP aR aC rr cc I J ++ [(t : ℤ)]) [.b .add (av 29) (av 30), .h (av 31)] =
        G30 d a b W aP aR aC rr cc I J ++ [(t : ℤ)] ++
          [(((aP + (rowN rr I * (d + d) + colN cc J) * W + t : ℕ)) : ℤ),
            ((extPort P (rowN rr I) (colN cc J) t : ℕ) : ℤ)] := by
    intro I J t m hI hJ ht hH
    have hr := port_read P hH.1 (rowN rr I) (colN cc J) t (rowN_lt rr I hI) (colN_lt cc J hJ) ht
    simp only [sched, Step.val, G30, G19, G10, RowV, ColV, encL, List.map_cons, List.map_nil, Atom.ev, Op.app,
      List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    have e : (((aP + (rowN rr I * (d + d) + colN cc J) * W : ℕ) : ℤ) + (t : ℤ)).toNat =
        aP + (rowN rr I * (d + d) + colN cc J) * W + t := by omega
    rw [e, hr]
    push_cast
    rfl
  refine steps_twin [.b .add (av 29) (av 30), .h (av 31)] hst (TW5.out (av 32) (by show 32 < 33; omega)
    (fun _ _ => True)) ?_ ?_
  · intro ys m _ hp
    obtain ⟨⟨I, J, t, hI, hJ, ht, rfl⟩, hH⟩ := hp
    rw [key I J t m hI hJ ht hH]
    obtain ⟨h10, h19⟩ := px_G30 d a b W aP aR aC rr cc I J [(t : ℤ)]
    refine ⟨trivial, ?_, by simp [stepsW], by simp [Atom.lmax], ?_⟩
    · simp only [wOut, h10, h19]
      have h30 : px (G30 d a b W aP aR aC rr cc I J ++ [(t : ℤ)]) 30 = t := by
        simp [px, G30, G19, G10, RowV, ColV, encL]
      rw [h30]
      simp [Atom.ev, G30, G19, G10, RowV, ColV, encL]
    · refine stepsAdr_of m _ 31 _ hst (by simp [G30, G19, G10, RowV, ColV, encL]) ?_
      intro x hx
      simp only [hreads, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      rw [key I J t m hI hJ ht hH]
      have hl := hH.1.1
      rw [encPort_length] at hl
      have := addr_le d a b W aP rr cc I J t hI hJ ht
      have e31 : ((av 31).ev (G30 d a b W aP aR aC rr cc I J ++ [(t : ℤ)] ++
          [(((aP + (rowN rr I * (d + d) + colN cc J) * W + t : ℕ)) : ℤ),
            ((extPort P (rowN rr I) (colN cc J) t : ℕ) : ℤ)])).toNat = aP + (rowN rr I * (d + d) + colN cc J) * W + t := by
        simp only [Atom.ev, G30, G19, G10, RowV, ColV, encL, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      rw [e31]
      omega
  · intro Z ys m _ hp _ hE hM
    obtain ⟨⟨I, J, t, hI, hJ, ht, rfl⟩, hH⟩ := hp
    rw [key I J t m hI hJ ht hH]
    have hl := hH.1.1
    rw [encPort_length] at hl
    have := addr_le d a b W aP rr cc I J t hI hJ ht
    have hh := hM.2.2.2
    have hu := getD_lt_of hM.2.1 (aP + (rowN rr I * (d + d) + colN cc J) * W + t)
    rw [port_read P hH.1 (rowN rr I) (colN cc J) t (rowN_lt rr I hI) (colN_lt cc J hJ) ht] at hu
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hE x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp only [Int.natAbs_natCast]; omega
      · exact hu

theorem HFs : Stable (fun xs m => (∃ I J : ℕ, I < a + a ∧ J < b + b ∧ xs = G30 d a b W aP aR aC rr cc I J) ∧
    HF d a b W aP aR aC P rr cc m) := fun _ _ Q env hp => ⟨hp.1, HF_run d a b W aP aR aC P rr cc hp.2 Q env⟩

theorem tLoop_twin : IsTwin (.loop (av 3) wireG) 30
    (fun xs m => (∃ I J : ℕ, I < a + a ∧ J < b + b ∧ xs = G30 d a b W aP aR aC rr cc I J) ∧
      HF d a b W aP aR aC P rr cc m)
    (fun xs _ => encL ((List.range W).map (extPort P (rowN rr (px xs 10)) (colN cc (px xs 19)))))
    (fun _ => 2 + W * 7) (fun _ => Bc) := by
  have e3 : ∀ I J : ℕ, ((av 3).ev (G30 d a b W aP aR aC rr cc I J)).toNat = W := by
    intro I J; simp [Atom.ev, G30, G19, G10, RowV, ColV, encL]
  refine weaken (loopS (B := fun _ => Bc) (av 3) (by show 3 < 30; omega) rfl (HFs d a b W aP aR aC P rr cc)
    (wireG_twin d a b W aP aR aC P rr cc Bc) ?_ (fun _ _ _ _ _ _ => le_refl _)) (fun _ _ _ h => h) ?_ ?_
    (fun _ _ _ _ => le_refl _)
  · intro xs m t _ hp ht
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, hH⟩ := hp
    rw [e3] at ht
    exact ⟨⟨I, J, t, hI, hJ, ht, rfl⟩, hH⟩
  · intro xs m _ hp
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, -⟩ := hp
    obtain ⟨a10, a19⟩ := px_G30 d a b W aP aR aC rr cc I J []
    rw [List.append_nil] at a10 a19
    rw [e3, a10, a19, encL, List.map_map, List.map_eq_flatMap]
    apply List.flatMap_congr
    intro t _
    obtain ⟨b10, b19⟩ := px_G30 d a b W aP aR aC rr cc I J [(t : ℤ)]
    have b30 : px (G30 d a b W aP aR aC rr cc I J ++ [(t : ℤ)]) 30 = t := by
      simp [px, G30, G19, G10, RowV, ColV, encL]
    simp only [wOut, b10, b19, b30, Function.comp_apply]
  · intro xs m _ hp
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, -⟩ := hp
    rw [e3, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem rowN_bound (I : ℕ) (hI : I < a + a) :
    rowN rr I * (d + d) + d + d ≤ (d + d) * (d + d) := by
  have := Nat.mul_le_mul_right (d + d) (show rowN rr I + 1 ≤ d + d by have := rowN_lt rr I hI; omega)
  rw [Nat.succ_mul] at this; omega

include hv in
theorem colG_twin : IsTwin colG 20
    (fun xs m => (∃ I J : ℕ, I < a + a ∧ J < b + b ∧ xs = G19 d a b W aP aR aC rr I ++ [(J : ℤ)]) ∧
      HF d a b W aP aR aC P rr cc m)
    (fun xs _ => encL ((List.range W).map (extPort P (rowN rr (px xs 10)) (colN cc (px xs 19)))))
    (fun _ => 11 + (2 + W * 7)) (fun _ => Bc) := by
  have hst : StepsWS 20 colSt := by simp [colSt, StepsWS, Atom.WS]
  refine steps_twin colSt hst (tLoop_twin d a b W aP aR aC P rr cc Bc) ?_ ?_
  · intro xs m _ hp
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, hH⟩ := hp
    rw [sched_col d a b W aP aR aC rr cc I J hJ m hH.2.2]
    obtain ⟨a10, a19⟩ := px_G30 d a b W aP aR aC rr cc I J []
    rw [List.append_nil] at a10 a19
    have c10 : px (G19 d a b W aP aR aC rr I ++ [(J : ℤ)]) 10 = I := px_G19 d a b W aP aR aC rr I _
    have c19 : px (G19 d a b W aP aR aC rr I ++ [(J : ℤ)]) 19 = J := by simp [px, G19, G10, RowV, encL]
    refine ⟨⟨⟨I, J, hI, hJ, rfl⟩, hH⟩, by rw [a10, a19, c10, c19], by simp [stepsW, colSt], le_refl _, ?_⟩
    refine stepsAdr_of m _ 20 _ hst (by simp [G19, G10, RowV, encL]) ?_
    intro x hx
    simp only [hreads, colSt, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rw [sched_col d a b W aP aR aC rr cc I J hJ m hH.2.2]
    have hl := hH.2.2.1
    simp only [encL, List.length_map, List.length_ofFn] at hl
    have hk : J - (if b ≤ J then b else 0) < b := by split_ifs <;> omega
    simp only [Atom.ev, G30, G19, G10, RowV, ColV, encL, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    omega
  · intro Z xs m _ hp hB hE hM
    obtain ⟨⟨I, J, hI, hJ, rfl⟩, hH⟩ := hp
    rw [sched_col d a b W aP aR aC rr cc I J hJ m hH.2.2, G30]
    refine envB_append hE ?_
    have hZ := hv Z hB
    have hh := hM.2.2.2
    have hl := hH.2.2.1
    simp only [encL, List.length_map, List.length_ofFn] at hl
    have hl2 := hH.1.1
    rw [encPort_length] at hl2
    have h1 := rowN_bound d a rr I hI
    have h2 := colN_lt cc J hJ
    have hk : J - (if b ≤ J then b else 0) < b := by split_ifs <;> omega
    have h3 : rrN cc (J - (if b ≤ J then b else 0)) < d := by
      rw [rrN_eq cc _ hk]; exact (cc _).isLt
    have h4 : (rowN rr I * (d + d) + colN cc J) * W ≤ (d + d) * ((d + d) * W) := by
      calc (rowN rr I * (d + d) + colN cc J) * W ≤ (d + d) * (d + d) * W := Nat.mul_le_mul_right _ (by omega)
        _ = (d + d) * ((d + d) * W) := by ring
    have h5 : (d + d) * (d + d) ≤ 4 * (d + 1) * (d + 1) * (W + 1) := by
      calc (d + d) * (d + d) ≤ 4 * (d + 1) * (d + 1) := by nlinarith
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    have h6 : (d + d) * ((d + d) * W) ≤ 4 * (d + 1) * (d + 1) * (W + 1) := by
      calc (d + d) * ((d + d) * W) ≤ (d + d) * ((d + d) * (W + 1)) := by gcongr; omega
        _ = (d + d) * (d + d) * (W + 1) := by ring
        _ ≤ 4 * (d + 1) * (d + 1) * (W + 1) := Nat.mul_le_mul_right _ (by nlinarith)
    intro n hn
    simp only [ColV, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (split_ifs <;> omega)

include hv in
theorem jLoop_twin : IsTwin (.loop (av 8) colG) 19
    (fun xs m => (∃ I : ℕ, I < a + a ∧ xs = G19 d a b W aP aR aC rr I) ∧ HF d a b W aP aR aC P rr cc m)
    (fun xs _ => (List.range (b + b)).flatMap fun J =>
      encL ((List.range W).map (extPort P (rowN rr (px xs 10)) (colN cc J))))
    (fun _ => 2 + (b + b) * (11 + (2 + W * 7) + 2)) (fun _ => Bc) := by
  have e8 : ∀ I : ℕ, ((av 8).ev (G19 d a b W aP aR aC rr I)).toNat = b + b := by
    intro I; simp [Atom.ev, G19, G10, RowV, encL]
  have hS : Stable (fun xs m => (∃ I : ℕ, I < a + a ∧ xs = G19 d a b W aP aR aC rr I) ∧
      HF d a b W aP aR aC P rr cc m) := fun _ _ Q env hp => ⟨hp.1, HF_run d a b W aP aR aC P rr cc hp.2 Q env⟩
  refine weaken (loopS (B := fun _ => Bc) (av 8) (by show 8 < 19; omega) rfl hS
    (colG_twin d a b W aP aR aC P rr cc Bc hv) ?_ (fun _ _ _ _ _ _ => le_refl _)) (fun _ _ _ h => h) ?_ ?_
    (fun _ _ _ _ => le_refl _)
  · intro xs m J _ hp hJ
    obtain ⟨⟨I, hI, rfl⟩, hH⟩ := hp
    rw [e8] at hJ
    exact ⟨⟨I, J, hI, hJ, rfl⟩, hH⟩
  · intro xs m _ hp
    obtain ⟨⟨I, hI, rfl⟩, -⟩ := hp
    rw [e8]
    apply List.flatMap_congr
    intro J _
    have c19 : px (G19 d a b W aP aR aC rr I ++ [(J : ℤ)]) 19 = J := by simp [px, G19, G10, RowV, encL]
    have c10 := px_G19 d a b W aP aR aC rr I [(J : ℤ)]
    have d10 := px_G19 d a b W aP aR aC rr I []
    rw [List.append_nil] at d10
    rw [c19, c10, d10]
  · intro xs m _ hp
    obtain ⟨⟨I, hI, rfl⟩, -⟩ := hp
    rw [e8, Finset.sum_const, Finset.card_range, smul_eq_mul]

include hv in
theorem rowG_twin : IsTwin rowG 11
    (fun xs m => (∃ I : ℕ, I < a + a ∧ xs = G10 d a b W aP aR aC ++ [(I : ℤ)]) ∧ HF d a b W aP aR aC P rr cc m)
    (fun xs _ => (List.range (b + b)).flatMap fun J =>
      encL ((List.range W).map (extPort P (rowN rr (px xs 10)) (colN cc J))))
    (fun _ => 9 + (2 + (b + b) * (11 + (2 + W * 7) + 2))) (fun _ => Bc) := by
  have hst : StepsWS 11 rowSt := by simp [rowSt, StepsWS, Atom.WS]
  refine steps_twin rowSt hst (jLoop_twin d a b W aP aR aC P rr cc Bc hv) ?_ ?_
  · intro xs m _ hp
    obtain ⟨⟨I, hI, rfl⟩, hH⟩ := hp
    rw [sched_row d a b W aP aR aC rr I hI m hH.2.1]
    have d10 := px_G19 d a b W aP aR aC rr I []
    rw [List.append_nil] at d10
    have c10 : px (G10 d a b W aP aR aC ++ [(I : ℤ)]) 10 = I := by simp [px, G10, encL]
    refine ⟨⟨⟨I, hI, rfl⟩, hH⟩, by rw [d10, c10], by simp [stepsW, rowSt], le_refl _, ?_⟩
    refine stepsAdr_of m _ 11 _ hst (by simp [G10, encL]) ?_
    intro x hx
    simp only [hreads, rowSt, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rw [sched_row d a b W aP aR aC rr I hI m hH.2.1]
    have hl := hH.2.1.1
    simp only [encL, List.length_map, List.length_ofFn] at hl
    have hk : I - (if a ≤ I then a else 0) < a := by split_ifs <;> omega
    simp only [Atom.ev, G19, G10, RowV, encL, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    omega
  · intro Z xs m _ hp hB hE hM
    obtain ⟨⟨I, hI, rfl⟩, hH⟩ := hp
    rw [sched_row d a b W aP aR aC rr I hI m hH.2.1, G19]
    refine envB_append hE ?_
    have hZ := hv Z hB
    have hh := hM.2.2.2
    have hl := hH.2.1.1
    simp only [encL, List.length_map, List.length_ofFn] at hl
    have h1 := rowN_bound d a rr I hI
    have h2 := rowN_lt rr I hI
    have hk : I - (if a ≤ I then a else 0) < a := by split_ifs <;> omega
    have h3 : rrN rr (I - (if a ≤ I then a else 0)) < d := by
      rw [rrN_eq rr _ hk]; exact (rr _).isLt
    have h5 : (d + d) * (d + d) ≤ 4 * (d + 1) * (d + 1) * (W + 1) := by
      calc (d + d) * (d + d) ≤ 4 * (d + 1) * (d + 1) := by nlinarith
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    intro n hn
    simp only [RowV, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (split_ifs <;> omega)

include hv in
theorem iLoop_twin : IsTwin (.loop (av 7) rowG) 10
    (fun xs m => xs = G10 d a b W aP aR aC ∧ HF d a b W aP aR aC P rr cc m)
    (fun _ _ => encPort W (gather P rr cc))
    (fun _ => 2 + (a + a) * (9 + (2 + (b + b) * (11 + (2 + W * 7) + 2)) + 2)) (fun _ => Bc) := by
  have e7 : ((av 7).ev (G10 d a b W aP aR aC)).toNat = a + a := by simp [Atom.ev, G10, encL]
  have hS : Stable (fun xs m => xs = G10 d a b W aP aR aC ∧ HF d a b W aP aR aC P rr cc m) :=
    fun _ _ Q env hp => ⟨hp.1, HF_run d a b W aP aR aC P rr cc hp.2 Q env⟩
  refine weaken (loopS (B := fun _ => Bc) (av 7) (by show 7 < 10; omega) rfl hS
    (rowG_twin d a b W aP aR aC P rr cc Bc hv) ?_ (fun _ _ _ _ _ _ => le_refl _)) (fun _ _ _ h => h) ?_ ?_
    (fun _ _ _ _ => le_refl _)
  · intro xs m I _ hp hI
    obtain ⟨rfl, hH⟩ := hp
    rw [e7] at hI
    exact ⟨⟨I, hI, rfl⟩, hH⟩
  · intro xs m _ hp
    obtain ⟨rfl, -⟩ := hp
    rw [e7, encPort_gather]
    apply List.flatMap_congr
    intro I _
    have c10 : px (G10 d a b W aP aR aC ++ [(I : ℤ)]) 10 = I := by simp [px, G10, encL]
    rw [c10]
  · intro xs m _ hp
    obtain ⟨rfl, -⟩ := hp
    rw [e7, Finset.sum_const, Finset.card_range, smul_eq_mul]

end GTwin

/-- **The signed sub-block, explicit twin (`gather_twin_explicit`)**: work
`3 + (2 + 2 a (13 + 2 b (15 + 7 W)))`, width bound `(4 (d + 1)(d + 1)(W + 1) + a + b).size + 3`. -/
theorem gather_twin_explicit (d a b W : ℕ) (P : Port (d + d) (d + d)) (rr : Fin a → Fin d) (cc : Fin b → Fin d)
    (aP aR aC : ℕ) :
    IsTwin gatherP 7 (fun xs m => xs = [(d : ℤ), (a : ℤ), (b : ℤ), (W : ℤ), (aP : ℤ), (aR : ℤ), (aC : ℤ)] ∧
        HeapAt m aP (encPort W P) ∧ HeapAt m aR (encL (List.ofFn fun i => (rr i : ℕ))) ∧
        HeapAt m aC (encL (List.ofFn fun j => (cc j : ℕ))))
      (fun _ _ => encPort W (gather P rr cc))
      (fun _ => 3 + (2 + (a + a) * (9 + (2 + (b + b) * (11 + (2 + W * 7) + 2)) + 2)))
      (fun _ => (4 * (d + 1) * (d + 1) * (W + 1) + a + b).size + 3) := by
  have hv : ∀ Z, (4 * (d + 1) * (d + 1) * (W + 1) + a + b).size + 3 ≤ Z →
      8 * (4 * (d + 1) * (d + 1) * (W + 1) + a + b) + 8 ≤ 2 ^ Z := fun Z hZ => pow_bound _ 3 Z (le_refl _) hZ
  have hst : StepsWS 7 [.b .add (av 1) (av 1), .b .add (av 2) (av 2), .b .add (av 0) (av 0)] := by
    simp [StepsWS, Atom.WS]
  have hc : sched (⟨[], []⟩ : Mem) [(d : ℤ), (a : ℤ), (b : ℤ), (W : ℤ), (aP : ℤ), (aR : ℤ), (aC : ℤ)]
      [.b .add (av 1) (av 1), .b .add (av 2) (av 2), .b .add (av 0) (av 0)] = G10 d a b W aP aR aC := by
    simp only [sched, Step.val, G10, encL, List.map_cons, List.map_nil, Atom.ev, Op.app, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    rfl
  have hc' : ∀ m : Mem, sched m [(d : ℤ), (a : ℤ), (b : ℤ), (W : ℤ), (aP : ℤ), (aR : ℤ), (aC : ℤ)]
      [.b .add (av 1) (av 1), .b .add (av 2) (av 2), .b .add (av 0) (av 0)] = G10 d a b W aP aR aC := fun _ => hc
  refine steps_twin _ hst (iLoop_twin d a b W aP aR aC P rr cc _ hv) ?_ ?_
  · intro xs m _ hp
    obtain ⟨rfl, hH⟩ := hp
    rw [hc' m]
    exact ⟨⟨rfl, hH⟩, rfl, by simp [stepsW], le_refl _, trivial⟩
  · intro Z xs m _ hp hB hE _
    obtain ⟨rfl, -⟩ := hp
    rw [hc' m, G10]
    refine envB_append hE ?_
    have hZ := hv Z hB
    have h5 : d + d ≤ 4 * (d + 1) * (d + 1) * (W + 1) := by
      calc d + d ≤ 4 * (d + 1) * (d + 1) := by nlinarith
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> omega


end LinearQuerySynthesis.RandomSubcubic.HornerTwin
