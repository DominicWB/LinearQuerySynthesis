import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aRhoS
set_option autoImplicit false

/-! Supporting definitions and lemmas (`HR`, `P1`, `bits_le`, `P1_ptp`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-- The heap holds, from `h0` on, exactly `X`. -/
abbrev HR (h0 : ℕ) (X : List ℤ) : Mem → Prop := HS 0 [] h0 X

/-- Pass 1 at one bit: the minuend bit `a`, the subtrahend bit `bb`, the shifted root bit `rs`, the borrow
in at level 13; levels from `D`: `a + bb`, `+ borrow`, the difference bit, `bb + borrow`, the borrow out. -/
def P1 (a bb rs : Atom) (D : ℕ) : LProg :=
  .bind .add a bb (.bind .add (.var D) (.var 13) (.bind .mod (.var (D + 1)) (.lit 2)
    (.bind .add bb (.var 13) (.bind .lt a (.var (D + 3))
      (.seq (.push a) (.seq (.push rs) (.seq (.push (.var (D + 2))) (.push (.var (D + 4))))))))))

theorem bits_le (b u p : ℕ) : aB b u p ≤ 1 ∧ bB b u p ≤ 1 ∧ binF (AU b u) (BU b u) p ≤ 1 := by
  refine ⟨by unfold aB; omega, by unfold bB; omega, by unfold binF; split_ifs <;> omega⟩

theorem P1_ptp {b W h0 u p : ℕ} (D : ℕ) (L : List ℤ) (hL : L.length = D) (h13 : 13 < D)
    (a bb rs : Atom) (ha : a.WS D) (hbb : bb.WS D) (hrs : rs.WS D) (ha0 : a.lmax = 0) (hrs0 : rs.lmax = 0)
    (ea : a.ev L = ((aB b u p : ℕ) : ℤ)) (ebb : bb.ev L = ((bB b u p : ℕ) : ℤ))
    (ers : rs.ev L = ((rshB b u p : ℕ) : ℤ)) (e13 : L.getD 13 0 = ((binF (AU b u) (BU b u) p : ℕ) : ℤ)) :
    PTP (P1 a bb rs D) L (HR h0 (S1 b u p)) [] (1 + (1 + (1 + (1 + (1 + ((2 + (2 + (2 + 2)))))))))
      ((b + W + 1).size + 5) (HR h0 (S1 b u (p + 1))) := by
  obtain ⟨h1, h2, h3⟩ := bits_le b u p
  have hs := binF_succ (AU b u) (BU b u) p
  rw [show AU b u / 2 ^ p % 2 = aB b u p from rfl, show BU b u / 2 ^ p % 2 = bB b u p from rfl] at hs
  subst hL
  have ev' : ∀ (c : Atom), c.WS L.length → ∀ news : List ℤ, c.ev (L ++ news) = c.ev L :=
    fun c hc news => atom_ev_append rfl hc news
  unfold P1
  refine ptp_bind .add a bb ha hbb (x := ((aB b u p + bB b u p : ℕ) : ℤ)) (by simp [Op.app, ea, ebb]) ?_
    (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  refine ptp_bind .add (.var L.length) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS]; omega)
    (x := ((aB b u p + bB b u p + binF (AU b u) (BU b u) p : ℕ) : ℤ)) ?_ ?_
    (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  · simp only [Atom.ev, getD_app_len0]
    rw [List.getD_append _ _ _ _ h13, e13]; simp [Op.app]
  refine ptp_bind .mod (.var (L.length + 1)) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := (((aB b u p + bB b u p + binF (AU b u) (BU b u) p) % 2 : ℕ) : ℤ)) ?_ ?_
    (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  · simp only [Atom.ev, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (show L.length ≤ L.length + 1 by omega),
      show L.length + 1 - L.length = 1 by omega]
    simp [Op.app]
  refine ptp_bind .add bb (.var 13) (atom_ws_mono (by simp) hbb) (by simp [Atom.WS]; omega)
    (x := ((bB b u p + binF (AU b u) (BU b u) p : ℕ) : ℤ)) ?_ ?_
    (fun Z mm hB _ _ _ _ => by have := dB_le hB; simp only [Int.natAbs_natCast]; omega)
  · simp only [List.append_assoc]
    rw [ev' bb hbb, ebb]
    simp only [Atom.ev]
    rw [List.getD_append _ _ _ _ h13, e13]; simp [Op.app]
  refine ptp_bind .lt a (.var (L.length + 3)) (atom_ws_mono (by simp) ha) (by simp [Atom.WS])
    (x := ((binF (AU b u) (BU b u) (p + 1) : ℕ) : ℤ)) ?_ ?_
    (fun Z mm hB _ _ _ _ => by
      have := dB_le hB; have : binF (AU b u) (BU b u) (p + 1) ≤ 1 := by unfold binF; split_ifs <;> omega
      simp only [Int.natAbs_natCast]; omega)
  · have e1 : a.ev (L ++ [((aB b u p + bB b u p : ℕ) : ℤ)] ++ [((aB b u p + bB b u p + binF (AU b u) (BU b u) p : ℕ) : ℤ)] ++
        [(((aB b u p + bB b u p + binF (AU b u) (BU b u) p) % 2 : ℕ) : ℤ)] ++
        [((bB b u p + binF (AU b u) (BU b u) p : ℕ) : ℤ)]) = ((aB b u p : ℕ) : ℤ) := by
      simp only [List.append_assoc]; rw [ev' a ha, ea]
    have e2 : Atom.ev (L ++ [((aB b u p + bB b u p : ℕ) : ℤ)] ++ [((aB b u p + bB b u p + binF (AU b u) (BU b u) p : ℕ) : ℤ)] ++
        [(((aB b u p + bB b u p + binF (AU b u) (BU b u) p) % 2 : ℕ) : ℤ)] ++
        [((bB b u p + binF (AU b u) (BU b u) p : ℕ) : ℤ)]) (.var (L.length + 3)) =
        ((bB b u p + binF (AU b u) (BU b u) p : ℕ) : ℤ) := by
      simp only [Atom.ev, List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (show L.length ≤ L.length + 3 by omega),
        show L.length + 3 - L.length = 3 by omega]
      rfl
    rw [e1, e2, app_lt_nat, hs]
  refine ptp_eq (o := [] ++ ([] ++ ([] ++ []))) (ptp_mono (B' := (b + W + 1).size + 5)
    (ptp_seq (B₁ := 0) (B₂ := 0)
      (Q₁ := HR h0 (S1 b u p ++ [((aB b u p : ℕ) : ℤ)])) ?_
      (ptp_seq (B₁ := 0) (B₂ := 0) (Q₁ := HR h0 (S1 b u p ++ [((aB b u p : ℕ) : ℤ)] ++ [((rshB b u p : ℕ) : ℤ)])) ?_
        (ptp_seq (B₁ := 0) (B₂ := 0) (Q₁ := HR h0 (S1 b u p ++ [((aB b u p : ℕ) : ℤ)] ++ [((rshB b u p : ℕ) : ℤ)] ++
            [(((aB b u p + bB b u p + binF (AU b u) (BU b u) p) % 2 : ℕ) : ℤ)])) ?_ ?_))) le_rfl (by simp)) rfl
  · refine ptp_mono (ptp_push' a (atom_ws_mono (by simp) ha) ?_ (fun mm hm => hs_push hm _)) le_rfl (by rw [ha0])
    simp only [List.append_assoc]; rw [ev' a ha, ea]
  · refine ptp_mono (ptp_push' rs (atom_ws_mono (by simp) hrs) ?_ (fun mm hm => hs_push hm _)) le_rfl (by rw [hrs0])
    simp only [List.append_assoc]; rw [ev' rs hrs, ers]
  · refine ptp_push' (.var (L.length + 2)) (by simp [Atom.WS]) ?_ (fun mm hm => hs_push hm _)
    simp only [Atom.ev, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (show L.length ≤ L.length + 2 by omega),
      show L.length + 2 - L.length = 2 by omega]
    rfl
  · refine ptp_push' (.var (L.length + 4)) (by simp [Atom.WS]) (v := ((binF (AU b u) (BU b u) (p + 1) : ℕ) : ℤ)) ?_
      (fun mm hm => ?_)
    · simp only [Atom.ev, List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (show L.length ≤ L.length + 4 by omega),
        show L.length + 4 - L.length = 4 by omega]
      rfl
    · have := hs_push hm ((binF (AU b u) (BU b u) (p + 1) : ℕ) : ℤ)
      rw [S1_succ, show p1 b u p = [((aB b u p : ℕ) : ℤ)] ++ [((rshB b u p : ℕ) : ℤ)] ++
        [(((aB b u p + bB b u p + binF (AU b u) (BU b u) p) % 2 : ℕ) : ℤ)] ++
        [((binF (AU b u) (BU b u) (p + 1) : ℕ) : ℤ)] from rfl]
      simpa only [List.append_assoc] using this

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
