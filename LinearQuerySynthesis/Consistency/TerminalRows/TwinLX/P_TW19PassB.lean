import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircS
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassA
set_option autoImplicit false

/-!
`passB_twin`: `passB` writes, for every closing token, the register of its entry (`rgB`), a variable
`o ≥ nIn` read back from its own output: the register table `regL` (`lletsReg` of every variable
`nIn + u`). The output so far is the prefix of the table of the entries closed so far
(`prefB_getD`), and every token reads only those (`TokOK`, from `prog_spec`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V isTwin_of natAbs_lt')

/-- **A table lookup** of `rr`: `o` for `o < nn`, else the cell `ba + (o - nn)` of `l`. -/
def Rlk (nn : ℤ) (l : List ℤ) (ba : ℤ) : ℤ → ℤ := fun o =>
  if o < nn then o else l.getD (ba + (o - nn)).toNat 0

theorem tokOK_f1 {B : ℤ} {t : Tok} (h : TokOK B t) (h1 : t.1 ≠ 1) : t.2.1 < B := by
  rcases h with h | h | h | h
  · exact absurd h h1
  · exact h.2.1
  · exact h.2
  · exact h.2.1


theorem rvF_eq (b : Bool) (o c nn ba : ℤ) (m : Mem) :
    rvF b o c nn ba m = rr (Rlk nn (if b then m.buf else m.heap) ba) c o := rfl

theorem prefix_getD (f : ℕ → List ℤ) {p T : ℕ} (hp : p ≤ T) {i : ℕ}
    (hi : i < ((List.range p).flatMap f).length) :
    ((List.range p).flatMap f).getD i 0 = ((List.range T).flatMap f).getD i 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, T = p + k := ⟨T - p, by omega⟩
  rw [List.range_add, List.flatMap_append, List.getD_append _ _ _ _ hi]

theorem length_prefB (R : ℤ → ℤ) (c : ℕ → ℤ) (ts : List Tok) :
    ∀ p, p ≤ ts.length → ((List.range p).flatMap fun q => rgB R (c q) (ts.getD q dT)).length = scls (ts.take p)
  | 0, _ => by simp [scls_nil]
  | p + 1, hp => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_prefB R c ts p (by omega),
      List.flatMap_singleton, length_rgB, List.take_add_one, List.getElem?_eq_getElem (by omega), scls_append]
    simp [scls, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p < ts.length by omega)]

theorem rvB_run (E : List ℤ) (hE : E.length = 17) (m : Mem) :
    (rvAt true 17 13 15 0 7).run E m =
      ⟨m.buf ++ [rvF true (E.getD 13 0) (E.getD 15 0) (E.getD 0 0) (E.getD 7 0) m], m.heap⟩ :=
  rvAt_run true hE (by norm_num) (by norm_num) (by norm_num) (by norm_num) m

theorem rvB_fits (E : List ℤ) (hE : E.length = 17) (m : Mem) (Z : ℕ) (hZ : 1 ≤ Z)
    (hB : m.buf.length + 1 < 2 ^ Z) (ho : (E.getD 13 0).natAbs < 2 ^ Z) (hc0 : 0 ≤ E.getD 15 0)
    (hc : (E.getD 15 0).natAbs < 2 ^ Z) (hb0 : 0 ≤ E.getD 7 0)
    (hr : 0 ≤ E.getD 13 0 → E.getD 0 0 ≤ E.getD 13 0 → E.getD 7 0 + (E.getD 13 0 - E.getD 0 0) < (m.buf.length : ℤ)) :
    (rvAt true 17 13 15 0 7).Fits Z E m :=
  rvAt_fits true hE (by norm_num) (by norm_num) (by norm_num) (by norm_num) m Z hZ hB (by simp; omega) ho hc0 hc
    hb0 (by simpa using hr)

section PassB

variable (nIn : ℕ) (xs : List LE) (a : ℕ)

/-- **The register table** `lletsReg nIn xs (nIn + u)`, `u < |xs|`. -/
def regL : List ℕ := (List.range xs.length).map fun u => lletsReg nIn xs (nIn + u)

/-- The register of token `p` (closing tokens only). -/
def fB (p : ℕ) : List ℤ := rgB (Rt nIn xs) (curA (toks xs) nIn p : ℤ) ((toks xs).getD p dT)

theorem fB_full (hok : LLetsOK xs nIn) :
    (List.range (toks xs).length).flatMap (fB nIn xs) = encL (regL nIn xs) := by
  have h := (prog_spec nIn xs hok).2.1
  rw [foldT_eq] at h
  rw [regL, ← h]
  rfl

theorem tokOK_at (hok : LLetsOK xs nIn) {p : ℕ} (hp : p < (toks xs).length) :
    TokOK ((nIn + clsA (toks xs) 0 p : ℕ) : ℤ) ((toks xs).getD p dT) :=
  (allT_iff (Pv nIn) (toks xs) nIn 0).1 (prog_spec nIn xs hok).2.2 p hp

theorem clsA_le {p : ℕ} : clsA (toks xs) 0 p ≤ xs.length := by
  have := scls_take_le (toks xs) p; rw [scls_toks] at this; unfold clsA; omega

/-- **The lookup of pass B agrees with the final environment** on the variables defined so far. -/
theorem rlkB_eq {p : ℕ} {b : ℕ} {l : List ℤ}
    (hl : ∀ i, i < clsA (toks xs) 0 p → l.getD (b + i) 0 = ((lletsReg nIn xs (nIn + i) : ℕ) : ℤ))
    (o : ℤ) (h0 : 0 ≤ o) (h1 : o < ((nIn + clsA (toks xs) 0 p : ℕ) : ℤ)) :
    Rlk (nIn : ℤ) l (b : ℤ) o = Rt nIn xs o := by
  unfold Rlk Rt
  split_ifs with h
  · rw [lletsReg_lt nIn xs (show o.toNat < nIn by omega)]; omega
  · have e : ((b : ℤ) + (o - (nIn : ℤ))).toNat = b + (o.toNat - nIn) := by omega
    rw [e, hl _ (by omega)]
    congr 2; omega

theorem prefB_getD (hok : LLetsOK xs nIn) {p : ℕ} (hp : p ≤ (toks xs).length) {i : ℕ}
    (hi : i < clsA (toks xs) 0 p) :
    ((List.range p).flatMap (fB nIn xs)).getD i 0 = ((lletsReg nIn xs (nIn + i) : ℕ) : ℤ) := by
  have hlen := length_prefB (Rt nIn xs) (fun q => (curA (toks xs) nIn q : ℤ)) (toks xs) p hp
  have hlen' : ((List.range p).flatMap (fB nIn xs)).length = clsA (toks xs) 0 p := by
    rw [clsA, Nat.zero_add, ← hlen]; rfl
  rw [prefix_getD _ hp (by omega), fB_full nIn xs hok]
  have hc := clsA_le xs (p := p)
  simp [regL, encL, List.getD_eq_getElem?_getD, show i < xs.length by omega]

/-- The parameters of pass B (`hC` the address of the counts). -/
def psB0 (hC : ℕ) : List ℤ :=
  [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), ((encL (curL nIn xs)).length : ℤ),
    ((hC + (encL (curL nIn xs)).length : ℕ) : ℤ), (hC : ℤ)]

/-- The parameters of the loop of pass B (`b` the output length before it). -/
def psB (hC b : ℕ) : List ℤ := psB0 nIn xs a hC ++ [((toks xs).length : ℤ), (b : ℤ)]

/-- The heap of pass B. -/
def HeapB (hC : ℕ) (m : Mem) : Prop :=
  HeapAt m a (encLEs xs) ∧ HeapAt m hC (encL (curL nIn xs)) ∧ LLetsOK xs nIn

theorem cur_read {m : Mem} {hC : ℕ} (h : HeapAt m hC (encL (curL nIn xs))) {p : ℕ}
    (hp : p ≤ (toks xs).length) :
    hC + p < m.heap.length ∧ m.heap.getD (hC + p) 0 = ((curA (toks xs) nIn p : ℕ) : ℤ) := by
  have hl : (curL nIn xs).length = (toks xs).length + 1 := by simp [curL]
  have := TW9.HeapAt.read h (j := p) (by rw [TW9.length_encL]; omega)
  rw [TW9.getD_encL _ (by omega)] at this
  refine ⟨this.1, ?_⟩
  rw [this.2]
  simp [curL, List.getD_eq_getElem?_getD, show p < (toks xs).length + 1 by omega]

/-- The memory before step `p` of the loop of pass B. -/
def InvB (hC b : ℕ) (m0 : Mem) (p : ℕ) (m : Mem) : Prop :=
  m.buf = m0.buf ++ (List.range p).flatMap (fB nIn xs) ∧ HeapB nIn xs a hC m ∧ m0.buf.length = b

set_option maxHeartbeats 1000000 in
theorem bodyB_spec {hC b p : ℕ} (hp : p < (toks xs).length) {m0 m : Mem} (hI : InvB nIn xs a hC b m0 p m) :
    (bodyB.run (psB nIn xs a hC b ++ [(p : ℤ)]) m).buf = m.buf ++ fB nIn xs p ∧
      bodyB.work (psB nIn xs a hC b ++ [(p : ℤ)]) m ≤ 24 ∧
      ∀ Z, 1 ≤ Z → (encLEs xs).length < 2 ^ Z → m.buf.length + 1 < 2 ^ Z → m.heap.length < 2 ^ Z →
        MemB Z m → bodyB.Fits Z (psB nIn xs a hC b ++ [(p : ℤ)]) m := by
  obtain ⟨hbuf, ⟨hH, hCH, hok⟩, hb0⟩ := hI
  have hL := length_encLEs xs
  obtain ⟨hr0, hv0⟩ := tok_read hH hp (f := 0) (by omega)
  obtain ⟨hr1, hv1⟩ := tok_read hH hp (f := 1) (by omega)
  obtain ⟨hc1, hc2⟩ := cur_read nIn xs hCH hp.le
  simp only [Nat.add_zero] at hr0 hv0
  have hok' := tokOK_at nIn xs hok hp
  have hlen : ((List.range p).flatMap (fB nIn xs)).length = clsA (toks xs) 0 p := by
    have := length_prefB (Rt nIn xs) (fun q => (curA (toks xs) nIn q : ℤ)) (toks xs) p hp.le
    rw [clsA, Nat.zero_add, ← this]; rfl
  have hbl : m.buf.length = b + clsA (toks xs) 0 p := by rw [hbuf, List.length_append, hlen, hb0]
  have hagree : ∀ o, 0 ≤ o → o < ((nIn + clsA (toks xs) 0 p : ℕ) : ℤ) →
      Rlk (nIn : ℤ) m.buf (b : ℤ) o = Rt nIn xs o := by
    refine rlkB_eq nIn xs (fun i hi => ?_)
    rw [hbuf, List.getD_append_right _ _ _ _ (by omega), hb0, Nat.add_sub_cancel_left]
    exact prefB_getD nIn xs hok hp.le hi
  have hcg := (tok_congr hagree (curA (toks xs) nIn p : ℤ) hok').2
  have hcle := curA_le (toks xs) nIn p
  generalize ht : (toks xs).getD p dT = t at hv0 hv1 hok' hcg
  simp only [tokE, List.getD_cons_zero, List.getD_cons_succ] at hv0 hv1
  have hfB : fB nIn xs p = rgB (Rt nIn xs) (curA (toks xs) nIn p : ℤ) t := by rw [fB, ht]
  refine ⟨?_, ?_, fun Z hZ hLZ hB hH' hM => ?_⟩
  · rw [hfB, ← hcg]
    simp only [bodyB, psB, psB0, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_a4, toNat_a41, toNat_ab, hv0, hv1, hc2]
    by_cases h6 : t.1 = 6
    · simp only [h6, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      rw [rvB_run]
      · simp only [List.getD_cons_succ, List.getD_cons_zero, rgB, h6, ↓reduceIte, rvF_eq]
      · rfl
    · by_cases h7 : 6 < t.1
      · simp [h6, h7, rgB]
      · simp [h6, h7, rgB]
  · simp only [bodyB, psB, psB0, LProg.work, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_a4, toNat_a41, toNat_ab, hv0, hv1, hc2]
    by_cases h6 : t.1 = 6
    · simp only [h6, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      exact le_trans (Nat.add_le_add_left (rvAt_work' true 17 13 15 0 7 _ m) _) (by norm_num)
    · by_cases h7 : 6 < t.1
      · simp [h6, h7]
      · simp [h6, h7]
  · have hcur0 : (((curA (toks xs) nIn p : ℕ) : ℤ)).natAbs < 2 ^ Z := by
      rw [← hc2]; exact getD_lt_of hM.2.1 _
    have hf1 : t.2.1.natAbs < 2 ^ Z := by rw [← hv1]; exact getD_lt_of hM.2.1 _
    simp only [bodyB, psB, psB0, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_a4, toNat_a41, toNat_ab, hv0, hv1, hc2]
    refine ⟨natAbs_le_lt (n := (encLEs xs).length) (by omega) (by omega) hLZ,
      natAbs_le_lt (n := m.heap.length) (by omega) (by omega) hH', by omega,
      natAbs_le_lt (n := m.heap.length) (by omega) (by omega) hH', by omega,
      natAbs_le_lt (n := m.heap.length) (by omega) (by omega) hH', by omega,
      natAbs01_lt hZ (by split_ifs <;> simp), ?_⟩
    by_cases h6 : t.1 = 6
    · simp only [h6, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      have hB1 := tokOK_f1 hok' (by omega)
      refine rvB_fits _ rfl m Z hZ hB ?_ ?_ ?_ ?_ ?_ <;>
        simp only [List.getD_cons_succ, List.getD_cons_zero]
      · exact hf1
      · omega
      · exact hcur0
      · omega
      · intro h0 h1
        push_cast at hB1
        omega
    · by_cases h7 : 6 < t.1
      · simp only [h6, h7, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
        exact ⟨natAbs01_lt hZ (by simp), hB⟩
      · simp only [h6, h7, ↓reduceIte, ne_eq, not_true_eq_false]
        exact ⟨natAbs01_lt hZ (by simp), trivial⟩

/-- The memory before the loop of pass B. -/
def PreB (hC b : ℕ) (m : Mem) : Prop := HeapB nIn xs a hC m ∧ m.buf.length = b

theorem HeapB.run {hC : ℕ} {m : Mem} (h : HeapB nIn xs a hC m) (P : LProg) (env : List ℤ) :
    HeapB nIn xs a hC (P.run env m) :=
  ⟨TW9.HeapAt.run' h.1 _ _, TW9.HeapAt.run' h.2.1 _ _, h.2.2⟩

theorem loopB_twin (hC b : ℕ) :
    IsTwin (.loop (V 6) bodyB) 8 (fun ys m => ys = psB nIn xs a hC b ∧ PreB nIn xs a hC b m)
      (fun _ _ => (List.range (toks xs).length).flatMap (fB nIn xs))
      (fun _ => 2 + (toks xs).length * 26) (fun _ => 8) := by
  refine sloopT (k := 8) (psB nIn xs a hC b) (by simp [psB, psB0]) (PreB nIn xs a hC b) (toks xs).length
    (fB nIn xs) (InvB nIn xs a hC b) 24 8 (by simp [bodyB, rvAt, LProg.WS, Atom.WS])
    (by simp [bodyB, rvAt, LProg.lmax, Atom.lmax])
    (fun m hm => ⟨by simp, hm.1, hm.2⟩) ?_ ?_ ?_ (V 6) (by simp [Atom.WS]) (by simp [psB, psB0, Atom.ev])
    (by simp [Atom.lmax])
  · intro m0 m p hp hI
    refine ⟨(bodyB_spec nIn xs a hp hI).1, ?_, HeapB.run nIn xs a hI.2.1 _ _, hI.2.2⟩
    rw [(bodyB_spec nIn xs a hp hI).1, hI.1, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]
  · intro m0 m p hp hI
    exact (bodyB_spec nIn xs a hp hI).2.1
  · intro Z m0 m p hp hI hZ hE hM h1 h2
    refine (bodyB_spec nIn xs a hp hI).2.2 Z (by omega) ?_ (by omega) (by omega) hM
    have := hE ((encLEs xs).length : ℤ) (by simp [psB, psB0])
    simpa using this

/-- The work bound of pass B. -/
def WBw : ℕ := 26 * (toks xs).length + 4

/-- **The register table**, for the counts at `hC`. -/
theorem passB_twin (hC : ℕ) :
    IsTwin passB 6 (fun ys m => ys = psB0 nIn xs a hC ∧ HeapB nIn xs a hC m)
      (fun _ _ => encL (regL nIn xs)) (fun _ => WBw xs) (fun _ => 8) := by
  have hL := length_encLEs xs
  have hdiv := div4_L xs
  have hrun : ∀ m : Mem, passB.run (psB0 nIn xs a hC) m =
      (LProg.loop (V 6) bodyB).run (psB nIn xs a hC m.buf.length) m := by
    intro m
    simp only [passB, psB0, psB, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hdiv]
  have hwork : ∀ m : Mem, passB.work (psB0 nIn xs a hC) m =
      2 + (LProg.loop (V 6) bodyB).work (psB nIn xs a hC m.buf.length) m := by
    intro m
    simp only [passB, psB0, psB, LProg.work, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hdiv]
    omega
  refine isTwin_of (by simp [passB, bodyB, rvAt, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp [passB, bodyB, rvAt, LProg.lmax, Atom.lmax])
  · rintro ys m - ⟨rfl, hH⟩
    rw [hrun, (loopB_twin nIn xs a hC m.buf.length).run _ _ (by simp [psB, psB0]) ⟨rfl, hH, rfl⟩,
      fB_full nIn xs hH.2.2]
  · rintro ys m - ⟨rfl, hH⟩
    have := (loopB_twin nIn xs a hC m.buf.length).work _ _ (by simp [psB, psB0]) ⟨rfl, hH, rfl⟩
    rw [hwork]; unfold WBw; omega
  · rintro Z ys m - ⟨rfl, hH⟩ hZ hE hM h1 h2
    have hZ0 : 1 ≤ Z := by omega
    have e2 := hE ((encLEs xs).length : ℤ) (by simp [psB0])
    simp only [Int.natAbs_natCast] at e2
    have hEk : EnvB Z (psB nIn xs a hC m.buf.length) := by
      intro x hx
      simp only [psB, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | rfl | rfl
      · exact hE x hx
      · simp only [Int.natAbs_natCast]; omega
      · simp only [Int.natAbs_natCast]; exact hM.2.2.1
    have hF := ((loopB_twin nIn xs a hC m.buf.length).fits Z _ _ (by simp [psB, psB0]) ⟨rfl, hH, rfl⟩ hZ hEk hM
      (by unfold WBw at h1; omega) (by unfold WBw at h2; omega)).1
    simp only [passB, psB0, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hdiv]
    exact ⟨by rw [Int.natAbs_natCast]; omega, hF⟩

/--  **A twin for every value of a parameter of the precondition** (`isTwin_exists`). -/
theorem isTwin_ex {T : LProg} {k : ℕ} {α : Type} [Nonempty α] {P : α → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ x, IsTwin T k (P x) out W B) :
    IsTwin T k (fun xs m => ∃ x, P x xs m) out W B := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW9.isTwin_exists, *]

end PassB

end TW19

end TwinLX

end LinearQuerySynthesis
