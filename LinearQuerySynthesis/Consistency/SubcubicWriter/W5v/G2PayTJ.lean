import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2PayT
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2PayIfaceJ

set_option autoImplicit false

/-!
The program `payP` of `G2PayA` from the six part twins at the levels `i < J`
(`colGates_twin_lt`, …, `permPins_twin_lt`); the proof mirrors `pay_twin_lt_of_columns` (`G2PayT`) with the
hypothesis `i < (final C₀ n p).J` passed to each part twin.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
/-- Auxiliary specification `pay_twin_lt_of_columns`. -/
theorem pay_twin_lt_of_columns (hcgIn : colGates_twin_lt_stmt) (hcpIn : colPins_twin_lt_stmt) : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = payArgs H aC aπ ∧ HeapAt m aC (encAP H.chosen) ∧
        HeapAt m aπ (encPerm (H.F.bank.perm i)))
      (fun _ _ => encGtL (SubcubicFile.payGates H) ++ encPay8 (SubcubicFile.payPins H))
      (fun _ => tailWork C₀ n p i c j)
      (fun _ => (H.base + H.front.length + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨Tcg, ccg, jcg, hcg⟩ := hcgIn
  obtain ⟨Tcp, ccp, jcp, hcp⟩ := hcpIn
  obtain ⟨Trg, crg, jrg, hrg⟩ := rowGates_twin_lt
  obtain ⟨Trp, crp, jrp, hrp⟩ := rowPins_twin_lt
  obtain ⟨Tpg, cpg, jpg, hpg⟩ := permGates_twin_lt
  obtain ⟨Tpp, cpp, jpp, hpp⟩ := permPins_twin_lt
  refine ⟨payP Tcg Tcp Trg Trp Tpg Tpp, 12 * (ccg + ccp + crg + crp + cpg + cpp + 1) + 9,
    jcg + jcp + jrg + jrp + jpg + jpp, fun C₀ n p i H aC aπ hi => ?_⟩
  set cs := ccg + ccp + crg + crp + cpg + cpp + 1 with hcs
  set J := jcg + jcp + jrg + jrp + jpg + jpp with hJ
  set S := tailSmall C₀ n p i
  set tw := tailWork C₀ n p i cs J with htw
  set base := H.base + H.front.length with hbase
  set E := payArgs H aC aπ with hE
  set colG := (SubcubicFile.colPart H).gates base
  set g1 := colG.length
  set rowG := (p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).gates (base + g1)
  set g2 := rowG.length
  set permG := (p1 (final C₀ n p) (exponent C₀ n p) i).gates (base + g1 + g2)
  set c := 12 * cs + 9 with hc
  set BT := (base + tailWork C₀ n p i c J).size + c * (S + 1) with hBT
  -- work bounds of the parts
  have mw (c' j' : ℕ) (h1 : c' ≤ cs) (h2 : j' ≤ J) : tailWork C₀ n p i c' j' ≤ tw := tailWork_mono h1 h2
  have tw_big : 11 * tw + 9 ≤ tailWork C₀ n p i c J := by
    have a := const_le_tailWork C₀ n p i 9 J
    have b := tailWork_add C₀ n p i (11 * cs) 9 J
    rw [htw, tailWork_eq, tailWork_eq] at *
    rw [hc]; nlinarith
  -- static gate counts
  have hg1 : 3 * g1 ≤ tw := by
    have h := out_le_work' (hcg C₀ n p i H base 0 (encAP H.chosen).length hi) (xs := colArgs C₀ n p i base 0 (encAP H.chosen).length)
      (m := colMem H) (colArgs_length _ _ _ _ _ _ _) ⟨rfl, colMem_heap H⟩
    rw [encGtL_length] at h
    exact h.trans (mw _ _ (by omega) (by omega))
  have hg2 : 3 * g2 ≤ tw := by
    have h := out_le_work' (hrg C₀ n p i (base + g1) hi) (xs := partArgs C₀ n p i (base + g1)) (m := ⟨[], []⟩)
      (partArgs_length _ _ _ _ _) rfl
    rw [encGtL_length] at h
    exact h.trans (mw _ _ (by omega) (by omega))
  have hBTZ {Z : ℕ} (h : BT ≤ Z) : 3 ≤ Z ∧ base + tailWork C₀ n p i c J < 2 ^ Z := by
    have h1 : 9 ≤ c * (S + 1) := by rw [hc]; nlinarith
    exact ⟨by omega, lt_two_pow_of_size_le (by omega)⟩
  -- a part's fit at `b ≤ base + 2 tw`
  have fitB {Z b c' j' : ℕ} (hZ : BT ≤ Z) (hb : b ≤ base + 2 * tw) (h1 : c' ≤ cs) (h2 : j' ≤ J) :
      (b + tailWork C₀ n p i c' j').size + c' * (S + 1) ≤ Z := by
    have e1 : b + tailWork C₀ n p i c' j' ≤ base + tailWork C₀ n p i c J := by
      have := mw c' j' h1 h2; omega
    have e2 : c' * (S + 1) ≤ c * (S + 1) := Nat.mul_le_mul_right _ (by omega)
    have := size_mono_le e1
    omega
  -- the environments
  let e1 : ℕ → List ℤ := fun L => E ++ [(L : ℤ)]
  let e2 : ℕ → List ℤ := fun L =>
    e1 L ++ [((L + 3 * g1 : ℕ) : ℤ), ((3 * g1 : ℕ) : ℤ), (g1 : ℤ), ((base + g1 : ℕ) : ℤ)]
  let e3 : ℕ → List ℤ := fun L =>
    e2 L ++ [((L + 3 * g1 + 3 * g2 : ℕ) : ℤ), ((3 * g2 : ℕ) : ℤ), (g2 : ℤ), ((base + g1 + g2 : ℕ) : ℤ)]
  have lE : E.length = 29 := payArgs_length H aC aπ
  have l1 (L : ℕ) : (e1 L).length = 30 := by show (E ++ _).length = 30; rw [List.length_append, lE]; rfl
  have l2 (L : ℕ) : (e2 L).length = 34 := by show (e1 L ++ _).length = 34; rw [List.length_append, l1]; rfl
  have l3 (L : ℕ) : (e3 L).length = 38 := by show (e2 L ++ _).length = 38; rw [List.length_append, l2]; rfl
  have s3 (L : ℕ) : ∃ s, e3 L = E ++ s := ⟨_, by simp only [e3, e2, e1, List.append_assoc]; rfl⟩
  have s2 (L : ℕ) : ∃ s, e2 L = E ++ s := ⟨_, by simp only [e2, e1, List.append_assoc]; rfl⟩
  have s1 (L : ℕ) : ∃ s, e1 L = E ++ s := ⟨_, rfl⟩
  have d1_29 (L : ℕ) : (e1 L).getD 29 0 = (L : ℤ) := by
    simp only [e1]; rw [getD_append_at (by omega), lE]; rfl
  have d1_26 (L : ℕ) : (e1 L).getD 26 0 = (base : ℤ) := by
    simp only [e1]; rw [getD_append_lt (by omega)]; exact getD_payArgs26 H aC aπ
  have d2_30 (L : ℕ) : (e2 L).getD 30 0 = ((L + 3 * g1 : ℕ) : ℤ) := by
    simp only [e2]; rw [getD_append_at (by rw [l1]), l1]; rfl
  have d2_33 (L : ℕ) : (e2 L).getD 33 0 = ((base + g1 : ℕ) : ℤ) := by
    simp only [e2]; rw [getD_append_at (by rw [l1]; omega), l1]; rfl
  have d3_33 (L : ℕ) : (e3 L).getD 33 0 = ((base + g1 : ℕ) : ℤ) := by
    simp only [e3]; rw [getD_append_lt (by rw [l2]; omega)]; exact d2_33 L
  have d3_37 (L : ℕ) : (e3 L).getD 37 0 = ((base + g1 + g2 : ℕ) : ℤ) := by
    simp only [e3]; rw [getD_append_at (by rw [l2]; omega), l2]; rfl
  have a29 (ys : List ℤ) (hs : ∃ s, ys = E ++ s) : argVals ys (idArgs 29) = E := by
    obtain ⟨s, rfl⟩ := hs; exact argVals_id29 H aC aπ s
  have a26 (ys : List ℤ) (hs : ∃ s, ys = E ++ s) : argVals ys (idArgs 26) = pubArgs C₀ n p i := by
    obtain ⟨s, rfl⟩ := hs; exact argVals_id26 H aC aπ s
  -- the pins, level 38
  let pre38 : List ℤ → Mem → Prop := fun ys m => (∃ L, ys = e3 L) ∧ ColHeap H aC aπ m
  have keep38 : ∀ (P : LProg) ys m, ys.length = 38 → pre38 ys m → pre38 ys (P.run ys m) :=
    fun P ys m _ ⟨h1, h2⟩ => ⟨h1, colHeap_run h2 P ys⟩
  have CP (k : Fin 8) : IsTwin (cpC Tcp k) 38 pre38 (fun _ _ => encL ((SubcubicFile.colPart H).pins base k))
      (fun _ => tw) (fun _ => BT) := by
    refine callK (hcp C₀ n p i H base aC aπ k hi) (by simp [idArgs]) (ws_id_lit (by omega)) pre38 ?_ tw BT
      (mw _ _ (by omega) (by omega)) ?_
    · rintro ys m - ⟨⟨L, rfl⟩, hh⟩
      refine ⟨?_, hh⟩
      simp only [argVals, List.map_append]
      rw [show List.map (Atom.ev (e3 L)) (idArgs 29) = E from a29 _ (s3 L), hE, payArgs_eq]
      rfl
    · intro Z hZ
      obtain ⟨h3, -⟩ := hBTZ hZ
      exact ⟨fitB hZ (by omega) (by omega) (by omega), lits_ok (fun x hx => by
        simp at hx; subst hx; exact lit_ok k.isLt h3)⟩
  have RP (k : Fin 8) : IsTwin (rpC Trp k) 38 pre38 (fun _ _ => encL ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).pins (base + g1) k))
      (fun _ => tw) (fun _ => BT) := by
    refine callK (hrp C₀ n p i (base + g1) k hi) (by simp [idArgs])
      (ws_id_var (by omega) (by omega) _ (fun x hx => by simp at hx; subst hx; trivial)) pre38 ?_ tw BT
      (mw _ _ (by omega) (by omega)) ?_
    · rintro ys m - ⟨⟨L, rfl⟩, -⟩
      simp only [argVals, List.map_append, List.map_cons, List.map_nil]
      rw [show List.map (Atom.ev (e3 L)) (idArgs 26) = pubArgs C₀ n p i from a26 _ (s3 L)]
      simp only [Atom.ev, d3_33]
      rfl
    · intro Z hZ
      obtain ⟨h3, -⟩ := hBTZ hZ
      refine ⟨fitB hZ (by omega) (by omega) (by omega), lits_ok (fun x hx => ?_)⟩
      simp at hx; rcases hx with rfl | rfl
      · trivial
      · exact lit_ok k.isLt h3
  have PP (k : Fin 8) : IsTwin (ppC Tpp k) 38 pre38 (fun _ _ => encL ((p1 (final C₀ n p) (exponent C₀ n p) i).pins (base + g1 + g2) k))
      (fun _ => tw) (fun _ => BT) := by
    refine callK (hpp C₀ n p i (base + g1 + g2) k hi) (by simp [idArgs])
      (ws_id_var (by omega) (by omega) _ (fun x hx => by simp at hx; subst hx; trivial)) pre38 ?_ tw BT
      (mw _ _ (by omega) (by omega)) ?_
    · rintro ys m - ⟨⟨L, rfl⟩, -⟩
      simp only [argVals, List.map_append, List.map_cons, List.map_nil]
      rw [show List.map (Atom.ev (e3 L)) (idArgs 26) = pubArgs C₀ n p i from a26 _ (s3 L)]
      simp only [Atom.ev, d3_37]
      rfl
    · intro Z hZ
      obtain ⟨h3, -⟩ := hBTZ hZ
      refine ⟨fitB hZ (by omega) (by omega) (by omega), lits_ok (fun x hx => ?_)⟩
      simp at hx; rcases hx with rfl | rfl
      · trivial
      · exact lit_ok k.isLt h3
  set cp := fun k : Fin 8 => encL ((SubcubicFile.colPart H).pins base k)
  set rp := fun k : Fin 8 => encL ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).pins (base + g1) k)
  set pp := fun k : Fin 8 => encL ((p1 (final C₀ n p) (exponent C₀ n p) i).pins (base + g1 + g2) k)
  have PINS : IsTwin (pinsP Tcp Trp Tpp) 38 pre38
      (fun _ _ => cp 0 ++ (cp 1 ++ (rp 2 ++ (rp 3 ++ (cp 4 ++ (cp 5 ++ (pp 6 ++ pp 7)))))))
      (fun _ => tw + (tw + (tw + (tw + (tw + (tw + (tw + tw))))))) (fun _ => BT) :=
    (CP 0).seq ((CP 1).seq ((RP 2).seq ((RP 3).seq ((CP 4).seq ((CP 5).seq ((PP 6).seq (PP 7)
      (keep38 _)) (keep38 _)) (keep38 _)) (keep38 _)) (keep38 _)) (keep38 _)) (keep38 _)
  -- level 38: the permutation gates, then the pins
  have PG : IsTwin (Tpg.call 27 38 (idArgs 26 ++ [.var 37])) 38 pre38
      (fun _ _ => encGtL ((p1 (final C₀ n p) (exponent C₀ n p) i).gates (base + g1 + g2)))
      (fun _ => tw) (fun _ => BT) := by
    refine callK (hpg C₀ n p i (base + g1 + g2) hi) (by simp [idArgs])
      (ws_id_var (by omega) (by omega) [] (by simp)) pre38 ?_ tw BT (mw _ _ (by omega) (by omega)) ?_
    · rintro ys m - ⟨⟨L, rfl⟩, -⟩
      simp only [argVals, List.map_append, List.map_cons, List.map_nil]
      rw [show List.map (Atom.ev (e3 L)) (idArgs 26) = pubArgs C₀ n p i from a26 _ (s3 L)]
      simp only [Atom.ev, d3_37]
      rfl
    · intro Z hZ
      exact ⟨fitB hZ (by omega) (by omega) (by omega),
        lits_ok (fun x hx => by simp at hx; subst hx; trivial)⟩
  have L38 : IsTwin (.seq (Tpg.call 27 38 (idArgs 26 ++ [.var 37])) (pinsP Tcp Trp Tpp)) 38
      (fun ys m => ∃ L, ys = e3 L ∧ m.buf.length = L + 3 * g1 + 3 * g2 ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL ((p1 (final C₀ n p) (exponent C₀ n p) i).gates (base + g1 + g2)) ++
        (cp 0 ++ (cp 1 ++ (rp 2 ++ (rp 3 ++ (cp 4 ++ (cp 5 ++ (pp 6 ++ pp 7))))))))
      (fun _ => tw + (tw + (tw + (tw + (tw + (tw + (tw + (tw + tw)))))))) (fun _ => BT) :=
    (TW5.seq PG PINS (fun ys m hk ⟨L, h1, _, h3⟩ => ⟨⟨⟨L, h1⟩, h3⟩, keep38 _ ys m hk ⟨⟨L, h1⟩, h3⟩⟩)
      (fun _ _ _ _ => rfl)).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => by simp)
  have ST2 := stepBase (k := 34) (iL := 30) (ib := 33) (g := g2) (bv := base + g1) (e := e2)
    (lv := fun L => L + 3 * g1) (Q := fun _ m => ColHeap H aC aπ m) l2 d2_30 d2_33 (by omega) (by omega)
    L38 (fun Z hZ => by have := (hBTZ hZ).2; omega)
  -- level 34: the row gates
  have RG : IsTwin (Trg.call 27 34 (idArgs 26 ++ [.var 33])) 34
      (fun ys m => ∃ L, ys = e2 L ∧ m.buf.length = L + 3 * g1 ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).gates (base + g1)))
      (fun _ => tw) (fun _ => BT) := by
    refine callK (hrg C₀ n p i (base + g1) hi) (by simp [idArgs])
      (ws_id_var (by omega) (by omega) [] (by simp)) _ ?_ tw BT (mw _ _ (by omega) (by omega)) ?_
    · rintro ys m - ⟨L, rfl, -, -⟩
      simp only [argVals, List.map_append, List.map_cons, List.map_nil]
      rw [show List.map (Atom.ev (e2 L)) (idArgs 26) = pubArgs C₀ n p i from a26 _ (s2 L)]
      simp only [Atom.ev, d2_33]
      rfl
    · intro Z hZ
      exact ⟨fitB hZ (by omega) (by omega) (by omega),
        lits_ok (fun x hx => by simp at hx; subst hx; trivial)⟩
  have L34 := (TW5.seq RG ST2 (fun ys m hk hp => ⟨hp, by
      obtain ⟨L, h1, h2, h3⟩ := hp
      refine ⟨L, h1, ?_, colHeap_run h3 _ _⟩
      rw [RG.run ys m hk ⟨L, h1, h2, h3⟩, List.length_append, h2, encGtL_length]⟩)
      (fun _ _ _ _ => rfl)).mono (B' := fun _ => BT) (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
      (fun _ => le_rfl) (fun _ => by simp)
  have ST1 := stepBase (k := 30) (iL := 29) (ib := 26) (g := g1) (bv := base) (e := e1)
    (lv := fun L => L) (Q := fun _ m => ColHeap H aC aπ m) l1 d1_29 d1_26 (by omega) (by omega)
    L34 (fun Z hZ => by have := (hBTZ hZ).2; omega)
  -- level 30: the column gates
  have CG : IsTwin (Tcg.call 29 30 (idArgs 29)) 30
      (fun ys m => ∃ L, ys = e1 L ∧ m.buf.length = L ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL ((SubcubicFile.colPart H).gates base)) (fun _ => tw) (fun _ => BT) := by
    refine callK (hcg C₀ n p i H base aC aπ hi) (by simp [idArgs])
      (fun x hx => by
        have := idArgs_ws (k := 29) (e := 1) x hx
        exact this) _ ?_ tw BT (mw _ _ (by omega) (by omega)) ?_
    · rintro ys m - ⟨L, rfl, -, hh⟩
      refine ⟨?_, hh⟩
      rw [a29 _ (s1 L), hE, payArgs_eq]
    · intro Z hZ
      exact ⟨fitB hZ (by omega) (by omega) (by omega), fun a ha => by
        simp only [idArgs, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; trivial⟩
  have L30 := (TW5.seq CG ST1 (fun ys m hk hp => ⟨hp, by
      obtain ⟨L, h1, h2, h3⟩ := hp
      refine ⟨L, h1, ?_, colHeap_run h3 _ _⟩
      rw [CG.run ys m hk ⟨L, h1, h2, h3⟩, List.length_append, h2, encGtL_length]⟩)
      (fun _ _ _ _ => rfl)).mono (B' := fun _ => BT) (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
      (fun _ => le_rfl) (fun _ => by simp)
  -- level 29: `blen`
  have PAY := IsTwin.blen (k := 29) (pre := fun xs m => xs = E ∧ ColHeap H aC aπ m) L30
    (fun xs m _ ⟨hx, hh⟩ => ⟨m.buf.length, (by rw [hx]), rfl, hh⟩) (fun _ => tailWork C₀ n p i c J) (fun _ => BT)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ _ hBZ _ _ _ _ => hBZ)
  -- the output
  have hG := payGates_split H
  have hP : SubcubicFile.payPins H 0 = (SubcubicFile.colPart H).pins base 0 ∧
      SubcubicFile.payPins H 1 = (SubcubicFile.colPart H).pins base 1 ∧
      SubcubicFile.payPins H 2 = (p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).pins (base + g1) 2 ∧
      SubcubicFile.payPins H 3 = (p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).pins (base + g1) 3 ∧
      SubcubicFile.payPins H 4 = (SubcubicFile.colPart H).pins base 4 ∧
      SubcubicFile.payPins H 5 = (SubcubicFile.colPart H).pins base 5 ∧
      SubcubicFile.payPins H 6 = (p1 (final C₀ n p) (exponent C₀ n p) i).pins (base + g1 + g2) 6 ∧
      SubcubicFile.payPins H 7 = (p1 (final C₀ n p) (exponent C₀ n p) i).pins (base + g1 + g2) 7 :=
    ⟨payPins_col H 0 (by decide), payPins_col H 1 (by decide), payPins_row H 2 (by decide),
      payPins_row H 3 (by decide), payPins_col H 4 (by decide), payPins_col H 5 (by decide),
      payPins_perm H 6 (by decide), payPins_perm H 7 (by decide)⟩
  refine PAY.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hP
  rw [hG, encGtL_append, encGtL_append, encPay8_eq, h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [List.append_assoc]
  rfl

abbrev pay_twin_lt_proved_stmt : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = payArgs H aC aπ ∧ HeapAt m aC (encAP H.chosen) ∧
        HeapAt m aπ (encPerm (H.F.bank.perm i)))
      (fun _ _ => encGtL (SubcubicFile.payGates H) ++ encPay8 (SubcubicFile.payPins H))
      (fun _ => tailWork C₀ n p i c j)
      (fun _ => (H.base + H.front.length + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis

