import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivBits

set_option autoImplicit false

/-!
`ld_pt`: the long division of `L` ones by `m ≥ 1` writes `tblQ m L` (state `Gs m j < m`);
`cy_pt`: the carry pass writes `kB m L W` from the table on the heap (state `crr … ≤ 1`);
`k_pt`: `kP` writes `kB m L W` for every `m` (`m = 0`: zeros).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace DivZ

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK SLC

theorem lt_size_le {y B Z : ℕ} (hy : y ≤ B) (hZ : B.size ≤ Z) : y < 2 ^ Z :=
  lt_of_le_of_lt hy (lt_of_lt_of_le (Nat.lt_size_self B) (Nat.pow_le_pow_right (by norm_num) hZ))

theorem natAbs_size {y B Z : ℕ} (hy : y ≤ B) (hZ : B.size ≤ Z) : ((y : ℕ) : ℤ).natAbs < 2 ^ Z := by
  simp only [Int.natAbs_natCast]; exact lt_size_le hy hZ

theorem small_lt {y Z : ℕ} (hy : y ≤ 2) (hZ : 2 ≤ Z) : ((y : ℕ) : ℤ).natAbs < 2 ^ Z := by
  have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  simp only [Int.natAbs_natCast]; omega

theorem stableM_heapAt' {Q : Mem → Prop} (hS : StableM Q) (a : ℕ) (l : List ℤ) :
    StableM (fun m => Q m ∧ HeapAt m a l) :=
  fun m P env hq => ⟨hS m P env hq.1, heapAt_run hq.2 P env⟩

/-! ## Long division -/

section LD

variable {Q : Mem → Prop}

theorem qb_cast (m j : ℕ) :
    Op.le.app (m : ℤ) ((2 * Gs m j + 1 : ℕ) : ℤ) = ((qb m j : ℕ) : ℤ) := by
  simp only [Op.app, qb]; split_ifs with h1 h2 h2 <;> push_cast at * <;> omega

theorem ld_sub (m j : ℕ) (hm : 0 < m) :
    Op.sub.app ((2 * Gs m j + 1 : ℕ) : ℤ) ((m * qb m j : ℕ) : ℤ) = ((Gs m (j + 1) : ℕ) : ℤ) := by
  rw [(ld_step m j hm).2]
  have : m * qb m j ≤ 2 * Gs m j + 1 := by
    unfold qb; split_ifs with h
    · rw [Nat.mul_one]; exact h
    · rw [Nat.mul_zero]; omega
  simp only [Op.app]; push_cast [Nat.cast_sub this]; ring

theorem ldBody_pt (hS : StableM Q) (m L j h : ℕ) (hm : 0 < m) :
    PT ldBody ([(m : ℤ), (L : ℤ)] ++ [(j : ℤ)] ++ [((h + 1 : ℕ) : ℤ)] ++ [(h : ℤ)] ++ [((Gs m j : ℕ) : ℤ)]) Q
      [((qb m j : ℕ) : ℤ)] (1 + (1 + (1 + (2 + (1 + (1 + 2)))))) (2 * m + 2).size := by
  have hG := Gs_lt m j hm
  have hG1 := Gs_lt m (j + 1) hm
  have hq := qb_le m j
  have hmq : m * qb m j ≤ m := by
    calc m * qb m j ≤ m * 1 := Nat.mul_le_mul_left _ hq
      _ = m := Nat.mul_one m
  unfold ldBody
  refine pt_bind .mul (.var 5) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((2 * Gs m j : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; ring) ?_ (fun Z mm hB _ _ _ _ => natAbs_size (by omega) hB)
  refine pt_bind .add (.var 6) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((2 * Gs m j + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z mm hB _ _ _ _ => natAbs_size (by omega) hB)
  refine pt_bind .le (.var 0) (.var 7) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((qb m j : ℕ) : ℤ))
    (by simpa [Atom.ev] using qb_cast m j) ?_ (fun Z mm hB _ _ _ _ => natAbs_size (by omega) hB)
  refine pt_mono (pt_eq (pt_seq hS (pt_out1 (.var 8) (by simp [Atom.WS]))
    (pt_bind .mul (.var 0) (.var 8) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((m * qb m j : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app])
      (pt_bind .sub (.var 7) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((Gs m (j + 1) : ℕ) : ℤ))
        (by simpa [Atom.ev] using ld_sub m j hm)
        (pt_mono (B' := (2 * m + 2).size) (pt_push1 (.var 10) (by simp [Atom.WS])) le_rfl (by simp [Atom.lmax]))
        (fun Z mm hB _ _ _ _ => natAbs_size (B := 2 * m + 2) (by omega) hB))
      (fun Z mm hB _ _ _ _ => natAbs_size (B := 2 * m + 2) (by omega) hB)))
    (by simp [Atom.ev])) le_rfl (by simp [Atom.lmax])

theorem ldBody_he (hS : StableM Q) (m L j h : ℕ) (hm : 0 < m) :
    HE ldBody ([(m : ℤ), (L : ℤ)] ++ [(j : ℤ)] ++ [((h + 1 : ℕ) : ℤ)] ++ [(h : ℤ)] ++ [((Gs m j : ℕ) : ℤ)]) Q
      [((Gs m (j + 1) : ℕ) : ℤ)] := by
  unfold ldBody
  refine he_bind .mul (.var 5) (.lit 2) (x := ((2 * Gs m j : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) ?_
  refine he_bind .add (.var 6) (.lit 1) (x := ((2 * Gs m j + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
  refine he_bind .le (.var 0) (.var 7) (x := ((qb m j : ℕ) : ℤ)) (by simpa [Atom.ev] using qb_cast m j) ?_
  refine he_eq (he_seq hS (he_noPush rfl) (he_bind .mul (.var 0) (.var 8) (x := ((m * qb m j : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) (he_bind .sub (.var 7) (.var 9) (x := ((Gs m (j + 1) : ℕ) : ℤ))
      (by simpa [Atom.ev] using ld_sub m j hm) (he_push (.var 10))))) ?_
  simp [Atom.ev]

theorem ld_pt (hS : StableM Q) (m L : ℕ) (hm : 0 < m) :
    PT ldP [(m : ℤ), (L : ℤ)] Q (encL (tblQ m L)) (15 * L + 6) (2 * m + 2).size := by
  unfold ldP
  have hl := pt_stLoop (L := [(m : ℤ), (L : ℤ)]) hS (.var 1) (by simp [Atom.WS]) rfl (C := L)
    (by simp [Atom.ev]) (by simp [ldBody, LProg.WS, Atom.WS]) (fun j => ((Gs m j : ℕ) : ℤ))
    (fun j => [((qb m j : ℕ) : ℤ)]) _ _ (fun j _ h => ldBody_pt hS m L j h hm)
    (fun j _ h => ldBody_he hS m L j h hm)
  refine pt_mono (pt_eq (pt_seq hS (pt_out1 (.lit 0) (by simp [Atom.WS]))
    (pt_seq' (pt_push1 (Q := Q) (.lit 0) (by simp [Atom.WS])) hl
      (fun mm hm' => ⟨hm', hS mm _ _ hm', ?_⟩))) ?_) ?_ (by simp [Atom.lmax])
  · simpa [LProg.run, Atom.ev, Gs_zero] using topIs_push mm mm.buf 0
  · rw [List.nil_append, flatMap_single]; simp [encL, tblQ, Atom.ev]
  · omega

end LD

/-! ## The carry pass -/

section CY

variable {Q : Mem → Prop}

theorem tb_le (m L t : ℕ) : tb m L t ≤ 1 := by
  unfold tb tblQ
  rcases h : L - t with _ | k
  · simp
  · rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases (List.range L)[k]? with _ | j
    · simp
    · simpa using qb_le m j

theorem crr_tb_le (m L t : ℕ) : crr (tb m L) 1 t ≤ 1 := crr_le _ (tb_le m L) 1 le_rfl t

theorem tblQ_length (m L : ℕ) : (tblQ m L).length = L + 1 := by simp [tblQ]

/-- The environment of one step of the carry pass. -/
abbrev cyEnv (m L W n1 n2 a t h : ℕ) : List ℤ :=
  [(m : ℤ), (L : ℤ), (W : ℤ), (n1 : ℤ), (n2 : ℤ), (a : ℤ)] ++ [(t : ℤ)] ++ [((h + 1 : ℕ) : ℤ)] ++ [(h : ℤ)] ++
    [((crr (tb m L) 1 t : ℕ) : ℤ)]

theorem cyBody_pt (hS : StableM Q) (m L W n1 n2 a t h : ℕ) :
    PT cyBody (cyEnv m L W n1 n2 a t h) (fun mm => Q mm ∧ HeapAt mm a (encL (tblQ m L)))
      [(((tb m L t + crr (tb m L) 1 t) % 2 : ℕ) : ℤ)]
      (1 + (1 + (2 + (1 + (1 + (2 + (1 + 2))))))) 2 := by
  have hb := tb_le m L t
  have hc := crr_tb_le m L t
  have hS' := stableM_heapAt' hS a (encL (tblQ m L))
  unfold cyBody
  refine pt_bind .monus (.var 1) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((L - t : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; omega) ?_
    (fun Z mm _ hE _ _ _ => natAbs_le_env hE (x := L) (by simp) (Nat.sub_le _ _))
  refine pt_bind .add (.var 5) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((a + (L - t) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z mm _ _ hM hq _ => by
      have h1 := heapAt_encL_lt hq.2 (j := L - t) (by rw [tblQ_length]; omega)
      have h2 := hM.2.2.2
      simp only [Int.natAbs_natCast]; omega)
  refine pt_hget (.var 11) (by simp [Atom.WS]) (x := ((tb m L t : ℕ) : ℤ))
    (fun mm hq => by
      have := heapAt_encL hq.2 (j := L - t) (by rw [tblQ_length]; omega)
      simpa [Atom.ev, tb] using this)
    (fun mm hq => by
      have := heapAt_encL_lt hq.2 (j := L - t) (by rw [tblQ_length]; omega)
      simpa [Atom.ev] using this) ?_
  refine pt_bind .add (.var 12) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((tb m L t + crr (tb m L) 1 t : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z mm hB _ _ _ _ => small_lt (by omega) hB)
  refine pt_bind .mod (.var 13) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := (((tb m L t + crr (tb m L) 1 t) % 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z mm hB _ _ _ _ => small_lt (by omega) hB)
  refine pt_mono (pt_eq (pt_seq hS' (pt_out1 (.var 14) (by simp [Atom.WS]))
    (pt_bind .div (.var 13) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (((tb m L t + crr (tb m L) 1 t) / 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
      (pt_mono (B' := 2) (pt_push1 (.var 15) (by simp [Atom.WS])) le_rfl (by simp [Atom.lmax]))
      (fun Z mm hB _ _ _ _ => small_lt (by omega) hB)))
    (by simp [Atom.ev])) le_rfl (by simp [Atom.lmax])

theorem cyBody_he (hS : StableM Q) (m L W n1 n2 a t h : ℕ) :
    HE cyBody (cyEnv m L W n1 n2 a t h) (fun mm => Q mm ∧ HeapAt mm a (encL (tblQ m L)))
      [((crr (tb m L) 1 (t + 1) : ℕ) : ℤ)] := by
  have hS' := stableM_heapAt' hS a (encL (tblQ m L))
  unfold cyBody
  refine he_bind .monus (.var 1) (.var 6) (x := ((L - t : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; omega) ?_
  refine he_bind .add (.var 5) (.var 10) (x := ((a + (L - t) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
  refine he_hget (.var 11) (x := ((tb m L t : ℕ) : ℤ))
    (fun mm hq => by
      have := heapAt_encL hq.2 (j := L - t) (by rw [tblQ_length]; omega)
      simpa [Atom.ev, tb] using this) ?_
  refine he_bind .add (.var 12) (.var 9) (x := ((tb m L t + crr (tb m L) 1 t : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_
  refine he_bind .mod (.var 13) (.lit 2) (x := (((tb m L t + crr (tb m L) 1 t) % 2 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_
  refine he_eq (he_seq hS' (he_noPush rfl) (he_bind .div (.var 13) (.lit 2)
    (x := (((tb m L t + crr (tb m L) 1 t) / 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
    (he_push (.var 15)))) ?_
  simp [Atom.ev, crr]

theorem cy_pt (hS : StableM Q) (m L W n1 n2 a : ℕ) (hm : m ≠ 0) :
    PT cyP [(m : ℤ), (L : ℤ), (W : ℤ), (n1 : ℤ), (n2 : ℤ), (a : ℤ)]
      (fun mm => Q mm ∧ HeapAt mm a (encL (tblQ m L))) (encL (kB m L W)) (17 * W + 4) 2 := by
  have hS' := stableM_heapAt' hS a (encL (tblQ m L))
  unfold cyP
  have hl := pt_stLoop (L := [(m : ℤ), (L : ℤ), (W : ℤ), (n1 : ℤ), (n2 : ℤ), (a : ℤ)]) hS' (.var 2)
    (by simp [Atom.WS]) rfl (C := W) (by simp [Atom.ev]) (by simp [cyBody, LProg.WS, Atom.WS])
    (fun t => ((crr (tb m L) 1 t : ℕ) : ℤ)) (fun t => [(((tb m L t + crr (tb m L) 1 t) % 2 : ℕ) : ℤ)]) _ _
    (fun t _ h => cyBody_pt hS m L W n1 n2 a t h) (fun t _ h => cyBody_he hS m L W n1 n2 a t h)
  refine pt_mono (pt_eq (pt_seq' (pt_push1 (.lit 1) (by simp [Atom.WS])) hl
      (fun mm hm' => ⟨hm', hS' mm _ _ hm', ?_⟩)) ?_) ?_ (by simp [Atom.lmax])
  · simpa [LProg.run, Atom.ev, crr] using topIs_push mm mm.buf 1
  · rw [List.nil_append, flatMap_single]; simp [encL, kB, hm]
  · omega

end CY

/-! ## The bits of `K` -/

section K

variable {Q : Mem → Prop}

theorem kThen_pt (hQ : HMono Q) (m L W : ℕ) (hm : 0 < m) :
    PT (matP 3 (shiftP (ldP.call 2 3 [.var 0, .var 1]) 3 1) cyP) [(m : ℤ), (L : ℤ), (W : ℤ)] Q
      (encL (kB m L W)) (22 * L + 17 * W + 27) ((2 * m + 2).size + 2) := by
  have h := pt_mat (L := [(m : ℤ), (L : ℤ), (W : ℤ)]) hQ
    (pt_callP (L := [(m : ℤ), (L : ℤ), (W : ℤ)]) (ld_pt hQ.stableM m L hm) [.var 0, .var 1] rfl
      (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ h => h))
    (fun a => cy_pt hQ.stableM m L W _ _ a (by omega))
  refine pt_mono h ?_ ?_
  · simp only [encL, List.length_map, tblQ_length]; omega
  · simp [argsLmax, Atom.lmax]

theorem k_pt (hQ : HMono Q) (m L W : ℕ) :
    PT kP [(m : ℤ), (L : ℤ), (W : ℤ)] Q (encL (kB m L W)) (22 * L + 17 * W + 40) ((2 * m + 2).size + 2) := by
  unfold kP
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    have h1 := pt_loop (L := [((0 : ℕ) : ℤ), (L : ℤ), (W : ℤ)]) (Q := Q) (.var 2) (by simp [Atom.WS]) rfl
      (C := W) (by simp [Atom.ev]) hQ.stableM (body := .out (.lit 0)) (by simp [LProg.WS, Atom.WS])
      (fun _ => [0]) (fun _ => 2) 0 (fun i _ => pt_out1 (.lit 0) (by simp [Atom.WS]))
    refine pt_mono (pt_eq (pt_iteF (.var 0) (by simp [Atom.WS]) (by simp [Atom.ev]) h1
      (kThen_pt (Q := Q) hQ 1 L W one_pos).ws) ?_) ?_ (by simp)
    · rw [flatMap_single]; simp [encL, kB]
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · refine pt_mono (pt_iteT (.var 0) (by simp [Atom.WS]) (by simp [Atom.ev]; omega) (kThen_pt hQ m L W hm)
      (by simp [LProg.WS, Atom.WS])) (by omega) le_rfl

end K

end DivZ

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
