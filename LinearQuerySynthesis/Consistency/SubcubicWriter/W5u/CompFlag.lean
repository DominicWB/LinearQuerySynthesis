import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompCap

set_option autoImplicit false

/-!
`capFlag_pt`, `guardLive_pt`, and `guardLive_twin_pf`: cap-flag and guard-live programs and twins
using `ovfGates_twin_pf` and `ovfFlag_twin_pf`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecordRoot ComplexFeedbackInput

/-- Size facts of a cap at `A = d² + 1`, `U = w + e + 6`, `M = A U³`. -/
theorem cap_sizes (d w e : ℕ) :
    d * (d * 2) + 1 ≤ 2 * ((d * d + 1) * (w + e + 6) ^ 3) ∧
    d * (d * 2) * (w + e + 5) ≤ 2 * ((d * d + 1) * (w + e + 6) ^ 3) ∧
    (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2 ≤ 2 * ((d * d + 1) * (w + e + 6) ^ 3) ∧
    (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 3 ≤ 2 * ((d * d + 1) * (w + e + 6) ^ 3) ∧
    (w + e + 6) + d * d + 1 ≤ 2 * ((d * d + 1) * (w + e + 6) ^ 3) := by
  have hU1 : 1 ≤ w + e + 6 := by omega
  have hU3 : w + e + 6 ≤ (w + e + 6) ^ 3 := by
    nlinarith [Nat.pow_le_pow_right hU1 (show 1 ≤ 3 by omega), pow_one (w + e + 6)]
  have hU2 : (w + e + 6) ^ 2 ≤ (w + e + 6) ^ 3 := Nat.pow_le_pow_right hU1 (by omega)
  have hA : d * (d * 2) + 1 ≤ 2 * (d * d + 1) := by nlinarith
  have hW : (w + e + 5) + 1 = w + e + 6 := by omega
  rw [hW]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.one_le_pow 3 (w + e + 6) hU1]
  · nlinarith [Nat.zero_le (d * d), Nat.zero_le (d * d * (w + e + 5))]
  · calc (d * (d * 2) + 1) * (w + e + 6) ^ 2 ≤ (2 * (d * d + 1)) * (w + e + 6) ^ 3 := by gcongr
      _ = _ := by ring
  · calc (d * (d * 2) + 1) * (w + e + 6) ^ 3 ≤ (2 * (d * d + 1)) * (w + e + 6) ^ 3 := by gcongr
      _ = _ := by ring
  · nlinarith [Nat.one_le_pow 3 (w + e + 6) hU1, Nat.zero_le (d * d * (w + e + 6) ^ 3)]

/-! ## The cap's flag wire -/

/-- The program of `capFlag_twin_pf_concrete`. -/
def capFlagP (To Tf : LProg) : LProg :=
  .bind .add (.var 2) (.var 3) (.bind .add (.var 4) (.lit 5) (.bind .mul (.var 1) (.var 1)
    (.bind .mul (.var 6) (.lit 2) (.bind .mul (.var 7) (.var 5)
      (matP 9 (shiftP (To.call 3 9 [.var 5, .var 3, .var 7]) 9 1)
        (.bind .div (.var 9) (.lit 3) (.bind .add (.var 8) (.var 12)
          (matP 14 (shiftP (Tf.call 3 14 [.var 5, .var 3, .var 7]) 14 1)
            (.hget (.var 16) (.bind .monus (.var 17) (.var 13) (.bind .monus (.var 17) (.var 18)
              (.bind .add (.var 0) (.var 19) (outs [.var 20])))))))))))))

theorem capFlag_pt (To Tf : LProg) (Co Cf base d w e fl : ℕ) (gs : List Gt)
    (ho : IsTwin To 3 (fun xs _ => xs = [((w + e + 5 : ℕ) : ℤ), (e : ℤ), ((d * (d * 2) : ℕ) : ℤ)])
      (fun _ _ => encGtL gs) (fun _ => Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2)
      (fun _ => ((w + e + 5) + e + d * (d * 2) + 2).size + Co))
    (hf : IsTwin Tf 3 (fun xs _ => xs = [((w + e + 5 : ℕ) : ℤ), (e : ℤ), ((d * (d * 2) : ℕ) : ℤ)])
      (fun _ _ => [(fl : ℤ)]) (fun _ => Cf * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 3)
      (fun _ => ((w + e + 5) + e + d * (d * 2) + 2).size + Cf))
    (hg : 3 * gs.length ≤ Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2) :
    PT (capFlagP To Tf) [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)] (fun _ => True)
      [((base + min fl (d * (d * 2) * (w + e + 5) + gs.length) : ℕ) : ℤ)]
      ((16 * Co + 2 * Cf + 60) * (d * d + 1) * (w + e + 6) ^ 3)
      ((base + (16 * Co + 2 * Cf + 60) * (d * d + 1) * (w + e + 6) ^ 3).size + (16 * Co + 2 * Cf + 60)) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := cap_sizes d w e
  generalize hM : (d * d + 1) * (w + e + 6) ^ 3 = M at s1 s2 s3 s4 s5
  have hCM : (16 * Co + 2 * Cf + 60) * (d * d + 1) * (w + e + 6) ^ 3 = (16 * Co + 2 * Cf + 60) * M := by
    rw [← hM]; ring
  rw [hCM]
  generalize hCdef : 16 * Co + 2 * Cf + 60 = C
  generalize hBq : (base + C * M).size + C = Bq
  set g := gs.length with hgdef
  set N := d * (d * 2) with hN
  set W' := w + e + 5 with hW'
  have t3 : Co * (N + 1) * (W' + 1) ^ 2 ≤ 2 * (Co * M) := by
    calc Co * (N + 1) * (W' + 1) ^ 2 = Co * ((N + 1) * (W' + 1) ^ 2) := by ring
      _ ≤ Co * (2 * M) := Nat.mul_le_mul_left _ s3
      _ = 2 * (Co * M) := by ring
  have t4 : Cf * (N + 1) * (W' + 1) ^ 3 ≤ 2 * (Cf * M) := by
    calc Cf * (N + 1) * (W' + 1) ^ 3 = Cf * ((N + 1) * (W' + 1) ^ 3) := by ring
      _ ≤ Cf * (2 * M) := Nat.mul_le_mul_left _ s4
      _ = 2 * (Cf * M) := by ring
  have hgM : g ≤ 2 * (Co * M) := by linarith [hg, t3]
  have eC : C * M = 16 * (Co * M) + 2 * (Cf * M) + 60 * M := by rw [← hCdef]; ring
  have hm1 : 1 ≤ M := by omega
  have hsz : ∀ Z x, Bq ≤ Z → x ≤ base + C * M → x < 2 ^ Z := fun Z x hZ hx =>
    lt_of_size_le (C := C) (le_trans (Nat.add_le_add_right (size_mono hx) C) (hBq ▸ hZ))
  have hBC : ∀ x c, x ≤ base + C * M → c ≤ C → x.size + c ≤ Bq :=
    fun x c hx hc => hBq ▸ Nat.add_le_add (size_mono hx) hc
  have lvp : (encGtL gs).length = 3 * g := encGtL_len gs
  have hn : N * W' + g ≤ C * M := by linarith [s2, hgM, Nat.zero_le (Cf * M)]
  have big : ∀ x, x ≤ 8 * M → x ≤ base + C * M := fun x hx => by
    linarith [eC, Nat.zero_le (Co * M), Nat.zero_le (Cf * M)]
  unfold capFlagP
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (Co * (N + 1) * (W' + 1) ^ 2 + 7 * (3 * g) +
      (1 + (1 + (Cf * (N + 1) * (W' + 1) ^ 3 + 7 * 1 + (2 + (1 + (1 + (1 + 2)))) + 10))) + 10))))))
    (B := Bq) ?_ (by linarith [t3, t4, hgM, eC, hm1, Nat.zero_le (Co * M), Nat.zero_le (Cf * M)]) le_rfl
  refine pt_bind .add (.var 2) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((w + e : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (w + e) hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  refine pt_bind .add (.var 4) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((W' : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hW']; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z W' hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  refine pt_bind .mul (.var 1) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((d * d : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (d * d) hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  refine pt_bind .mul (.var 6) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((N : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hN]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z N hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  refine pt_bind .mul (.var 7) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((N * W' : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (N * W') hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  have c1 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++ [((W' : ℕ) : ℤ)] ++
      [((d * d : ℕ) : ℤ)] ++ [((N : ℕ) : ℤ)] ++ [((N * W' : ℕ) : ℤ)])
    (Q := fun _ => True) ho [.var 5, .var 3, .var 7] rfl (by simp [Atom.WS])
    (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
  refine pt_mono (pt_mat_w5u (WB := 1 + (1 + (Cf * (N + 1) * (W' + 1) ^ 3 + 7 * 1 + (2 + (1 + (1 + (1 + 2)))) + 10)))
    (BB := Bq) hmono_true c1 (fun ag => ?_)) (by rw [lvp]) ?_
  · refine pt_bind .div (.var 9) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (g : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, lvp]; push_cast; omega) ?_
      (fun Z mm hZ _ _ _ _ => by have := hsz Z g hZ (by linarith [hn, Nat.zero_le (N * W')]); simp; omega)
    refine pt_bind .add (.var 8) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((N * W' + g : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
      (fun Z mm hZ _ _ _ _ => by have := hsz Z (N * W' + g) hZ (by linarith [hn, Nat.zero_le (N * W')]); simp; omega)
    have c2 := pt_call_w5u (L := [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++ [((W' : ℕ) : ℤ)] ++
        [((d * d : ℕ) : ℤ)] ++ [((N : ℕ) : ℤ)] ++ [((N * W' : ℕ) : ℤ)] ++
        [((encGtL gs).length : ℤ), ((ag + (encGtL gs).length : ℕ) : ℤ), (ag : ℤ)] ++ [(g : ℤ)] ++
        [((N * W' + g : ℕ) : ℤ)])
      (Q := fun mm => True ∧ HeapAt mm ag (encGtL gs)) hf [.var 5, .var 3, .var 7] rfl (by simp [Atom.WS])
      (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
    refine pt_mono (pt_mat_w5u (WB := 2 + (1 + (1 + (1 + 2)))) (BB := Bq)
      (hmono_and hmono_true (hmono_heapAt _ _)) c2 (fun af => ?_)) (by simp) ?_
    · refine pt_hget (.var 16) (by simp [Atom.WS]) (x := (fl : ℤ)) (fun mm hq => ?_) (fun mm hq => ?_) ?_
      · have h := hq.2.2 0 (by simp)
        simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, Nat.add_zero] at h ⊢
        simpa using h
      · have h := hq.2.1
        simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at h ⊢
        simp at h; omega
      refine pt_bind .monus (.var 17) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((fl - (N * W' + g) : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; omega) ?_
        (fun Z mm _ _ hM hq _ => by
          have h1 := hq.2.2 0 (by simp)
          have h2 := hM.2.1 _ (getD_mem' (show af + 0 < mm.heap.length by have := hq.2.1; simp at this; omega))
          rw [h1] at h2; simp at h2 ⊢; omega)
      refine pt_bind .monus (.var 17) (.var 18) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((min fl (N * W' + g) : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; omega) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z (N * W' + g) hZ (by linarith [hn, Nat.zero_le (N * W')]); simp; omega)
      refine pt_bind .add (.var 0) (.var 19) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((base + min fl (N * W' + g) : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z (base + (N * W' + g)) hZ (by linarith [hn, Nat.zero_le (N * W')]); simp; omega)
      exact pt_mono (pt_eq (pt_outs [.var 20] (by simp [Atom.WS]))
        (by simp only [List.map_cons, List.map_nil, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero])) (by simp) (by simp [argsLmax, Atom.lmax])
    · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      exact max_le (max_le (hBC _ _ (big _ (by linarith [s1, s5])) (by omega)) (Nat.zero_le _)) le_rfl
  · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    exact max_le (max_le (hBC _ _ (big _ (by linarith [s1, s5])) (by omega)) (Nat.zero_le _)) le_rfl


/-! ## The guard's live wire -/

/-- The program of `guardLive_twin_pf`. -/
def guardLiveP (To : LProg) : LProg :=
  .bind .add (.var 1) (.var 2) (.bind .add (.var 4) (.lit 5) (.bind .mul (.var 3) (.var 3)
    (.bind .mul (.var 6) (.lit 2) (.bind .mul (.var 7) (.var 5)
      (matP 9 (shiftP (To.call 3 9 [.var 5, .var 2, .var 7]) 9 1)
        (.bind .div (.var 9) (.lit 3) (.bind .add (.var 8) (.var 12) (.bind .add (.var 13) (.lit 1)
          (.bind .add (.var 0) (.var 14) (outs [.var 15]))))))))))

theorem guardLive_pt (To : LProg) (Co base w e d : ℕ) (gs : List Gt)
    (ho : IsTwin To 3 (fun xs _ => xs = [((w + e + 5 : ℕ) : ℤ), (e : ℤ), ((d * (d * 2) : ℕ) : ℤ)])
      (fun _ _ => encGtL gs) (fun _ => Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2)
      (fun _ => ((w + e + 5) + e + d * (d * 2) + 2).size + Co))
    (hg : 3 * gs.length ≤ Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2) :
    PT (guardLiveP To) [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ)] (fun _ => True)
      [((base + (d * (d * 2) * (w + e + 5) + gs.length + 1) : ℕ) : ℤ)]
      ((16 * Co + 60) * (d * d + 1) * (w + e + 6) ^ 3)
      ((base + (16 * Co + 60) * (d * d + 1) * (w + e + 6) ^ 3).size + (16 * Co + 60)) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := cap_sizes d w e
  generalize hM : (d * d + 1) * (w + e + 6) ^ 3 = M at s1 s2 s3 s4 s5
  have hCM : (16 * Co + 60) * (d * d + 1) * (w + e + 6) ^ 3 = (16 * Co + 60) * M := by
    rw [← hM]; ring
  rw [hCM]
  generalize hCdef : 16 * Co + 60 = C
  generalize hBq : (base + C * M).size + C = Bq
  set g := gs.length with hgdef
  set N := d * (d * 2) with hN
  set W' := w + e + 5 with hW'
  have t3 : Co * (N + 1) * (W' + 1) ^ 2 ≤ 2 * (Co * M) := by
    calc Co * (N + 1) * (W' + 1) ^ 2 = Co * ((N + 1) * (W' + 1) ^ 2) := by ring
      _ ≤ Co * (2 * M) := Nat.mul_le_mul_left _ s3
      _ = 2 * (Co * M) := by ring
  have hgM : g ≤ 2 * (Co * M) := by linarith [hg, t3]
  have eC : C * M = 16 * (Co * M) + 60 * M := by rw [← hCdef]; ring
  have hm1 : 1 ≤ M := by omega
  have hsz : ∀ Z x, Bq ≤ Z → x ≤ base + C * M → x < 2 ^ Z := fun Z x hZ hx =>
    lt_of_size_le (C := C) (le_trans (Nat.add_le_add_right (size_mono hx) C) (hBq ▸ hZ))
  have hBC : ∀ x c, x ≤ base + C * M → c ≤ C → x.size + c ≤ Bq :=
    fun x c hx hc => hBq ▸ Nat.add_le_add (size_mono hx) hc
  have lvp : (encGtL gs).length = 3 * g := encGtL_len gs
  have hn : N * W' + g + 1 ≤ C * M := by linarith [s2, hgM]
  have big : ∀ x, x ≤ 8 * M → x ≤ base + C * M := fun x hx => by
    linarith [eC, Nat.zero_le (Co * M)]
  unfold guardLiveP
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (Co * (N + 1) * (W' + 1) ^ 2 + 7 * (3 * g) +
      (1 + (1 + (1 + (1 + 2)))) + 10)))))) (B := Bq) ?_
    (by linarith [t3, hgM, eC, hm1, Nat.zero_le (Co * M)]) le_rfl
  refine pt_bind .add (.var 1) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((w + e : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (w + e) hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  refine pt_bind .add (.var 4) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((W' : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hW']; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z W' hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  refine pt_bind .mul (.var 3) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((d * d : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (d * d) hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  refine pt_bind .mul (.var 6) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((N : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hN]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z N hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  refine pt_bind .mul (.var 7) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((N * W' : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (N * W') hZ (big _ (by linarith [s1, s2, s5])); simp; omega)
  have c1 := pt_call_w5u (L := [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++ [((W' : ℕ) : ℤ)] ++
      [((d * d : ℕ) : ℤ)] ++ [((N : ℕ) : ℤ)] ++ [((N * W' : ℕ) : ℤ)])
    (Q := fun _ => True) ho [.var 5, .var 2, .var 7] rfl (by simp [Atom.WS])
    (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
  refine pt_mono (pt_mat_w5u (WB := 1 + (1 + (1 + (1 + 2)))) (BB := Bq) hmono_true c1 (fun ag => ?_)) (by rw [lvp]) ?_
  · refine pt_bind .div (.var 9) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (g : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, lvp]; push_cast; omega) ?_
      (fun Z mm hZ _ _ _ _ => by have := hsz Z g hZ (by linarith [hn, Nat.zero_le (N * W')]); simp; omega)
    refine pt_bind .add (.var 8) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((N * W' + g : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
      (fun Z mm hZ _ _ _ _ => by have := hsz Z (N * W' + g) hZ (by linarith [hn, Nat.zero_le (N * W')]); simp; omega)
    refine pt_bind .add (.var 13) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((N * W' + g + 1 : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
      (fun Z mm hZ _ _ _ _ => by have := hsz Z (N * W' + g + 1) hZ (by linarith [hn, Nat.zero_le (N * W')]); simp; omega)
    refine pt_bind .add (.var 0) (.var 14) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((base + (N * W' + g + 1) : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
      (fun Z mm hZ _ _ _ _ => by have := hsz Z (base + (N * W' + g + 1)) hZ (by linarith [hn, Nat.zero_le (N * W')]); simp; omega)
    exact pt_mono (pt_eq (pt_outs [.var 15] (by simp [Atom.WS]))
      (by simp only [List.map_cons, List.map_nil, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero])) (by simp) (by simp [argsLmax, Atom.lmax])
  · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    exact max_le (max_le (hBC _ _ (big _ (by linarith [s1, s5])) (by omega)) (Nat.zero_le _)) le_rfl

theorem guardLive_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (base w e d : ℕ) (P : ArrayPins d),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ)])
      (fun _ _ => [(WiredScreenGuard.live base w e P : ℤ)])
      (fun _ => C * (d * d + 1) * (w + e + 6) ^ 3)
      (fun _ => (base + C * (d * d + 1) * (w + e + 6) ^ 3).size + C) := by
  obtain ⟨To, Co, ho⟩ := ovfGates_twin_pf
  refine ⟨guardLiveP To, 16 * Co + 60, fun base w e d P => ?_⟩
  have lg := twin_out_len (ho (w + e + 5) e (d * (d * 2))) (xs := [((w + e + 5 : ℕ) : ℤ), (e : ℤ),
    ((d * (d * 2) : ℕ) : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  rw [encGtL_len] at lg
  have key := guardLive_pt To Co base w e d (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (d * (d * 2)))
    (ho _ _ _) lg
  have e1 : WiredScreenGuard.live base w e P = base + (d * (d * 2) * (w + e + 5) +
      (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (d * (d * 2))).length + 1) := by
    simp only [WiredScreenGuard.live, WiredScreenGuard.check, WiredArrayCap.gates, WiredProduct.length]
    rw [List.length_ofFn]
    rfl
  rw [e1]
  exact TW5.weaken key (fun xs _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

