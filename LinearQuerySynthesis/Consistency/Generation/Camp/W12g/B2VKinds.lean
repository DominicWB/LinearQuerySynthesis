import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase

set_option autoImplicit false

/-!
# Chaining the twins at the small width

Generic simulation lemmas for the four shapes of the instruction layer, each stated for twins called at
the base register `b + 16` at the bit bound `Z + 6`:

* `call1`: operand block, one twin with gates and a word (product, division), restore the gate counter;
* `callAS`: operand block, a gate twin, save the counter, operand block, a word twin, restore (addition,
  subtraction, and the constant after its residue);
* `callS`: operand block, one word twin without gates (arithmetic shift);
* `callQ`: the square root: root twin, the length arithmetic, the padding twin.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B2V

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- The post-condition of a twin at gate list `g` and word `w` (the body of the target `Twin`). -/
def PostT (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) (b a o : ℕ) (g : List Gt) (w : List ℕ) (s s' : St) :
    Prop :=
  s'.out = s.out ++ tapeOf e v kr B tab g ∧ Word s' o w ∧ s'.reg b = s.reg b + g.length ∧
    Keeps b a o w.length s s'

/-- A counted computation whose result is discarded costs nothing extra in a simulation. -/
theorem Sim.bind_left {α β : Type} {pre : St → Prop} {P : Prog} {c : Cnt α} {f : α → Cnt β}
    {post : β → St → St → Prop} {X : St → ℕ} (h : Sim pre P (f c.val) post X) :
    Sim pre P (c >>= f) post X := by
  intro s hs
  obtain ⟨h1, h2⟩ := h s hs
  refine ⟨by rw [val_bind]; exact h1, ?_⟩
  rw [cost_bind]
  omega

/-- A simulation of a cheaper computation with the same value. -/
theorem Sim.of_le {α : Type} {pre : St → Prop} {P : Prog} {c c' : Cnt α} {post : α → St → St → Prop}
    {X : St → ℕ} (hv : c'.val = c.val) (hc : c'.cost ≤ c.cost) (h : Sim pre P c' post X) :
    Sim pre P c post X := by
  intro s hs
  obtain ⟨h1, h2⟩ := h s hs
  exact ⟨hv ▸ h1, by omega⟩

theorem Twin.mono {α : Type} {Z b a v : ℕ} {pre : St → Prop} {P : Prog} {c : Cnt α} {gs : α → List Gt}
    {o : ℕ} {ws : α → List ℕ} {X Y : ℕ} (h : Twin Z b a v pre P c gs o ws X) (hXY : X ≤ Y) :
    Twin Z b a v pre P c gs o ws Y :=
  fun e kr B tab => Sim.mono (h e kr B tab) fun _ _ => hXY

theorem natAbs_add_lt {k g Z : ℕ} (h : k + g < 2 ^ Z) : ((k : ℤ) + (g : ℤ)).natAbs < 2 ^ (Z + 6) := by
  rw [← Nat.cast_add, Int.natAbs_natCast, pow6]
  omega

/-! ### One twin with gates and a word -/

theorem call1 {Z v b a k W z0 z1 m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {S T : Prog}
    {cc : Cnt (List Gt × List ℕ)} {X CS : ℕ} {e : Bool} {kr B : ℕ} {tab : ℕ → ℕ} {pt : St → Prop}
    (H : Hyp Z b W z0 z1 k m i j c) (sg : k + cc.val.1.length < 2 ^ Z)
    (hS : ∀ s, PreB2 b k W z0 z1 m i j c R s → Same b s (S.run s).val ∧
      (S.run s).val.reg (b + 16) = k ∧ pt (S.run s).val ∧ (S.run s).cost ≤ CS)
    (hT : Sim (fun s => ECtx (Z + 6) s v kr B tab e ∧ pt s) T cc
      (fun r s s' => PostT e v kr B tab (b + 16) a (m * W) r.1 r.2 s s') (fun _ => X)) :
    Sim (fun s => ECtx Z s v kr B tab e ∧ PreB2 b k W z0 z1 m i j c R s)
      (.seq S (.seq T (rblock [.mv b (b + 16)]))) cc
      (fun r s s' => PostT e v kr B tab b a (m * W) r.1 r.2 s s') (fun _ => CS + X + 4 * cB (Z + 6)) := by
  rintro s ⟨hE, hP⟩
  obtain ⟨f4, fb, -⟩ := H.facts
  simp only [run_seq_val, run_seq_cost]
  obtain ⟨hA1, hk1, hp1, c1⟩ := hS s hP
  set s1 := (S.run s).val with hs1
  have hE1 : ECtx (Z + 6) s1 v kr B tab e := Same.ectx hA1 (ECtx.mono hE (by omega))
  obtain ⟨⟨o2, w2, r2, K2⟩, c2⟩ := hT s1 ⟨hE1, hp1⟩
  set s2 := (T.run s1).val with hs2
  have hv2 : (s2.reg (b + 16)).natAbs < 2 ^ (Z + 6) := by rw [r2, hk1]; exact natAbs_add_lt sg
  obtain ⟨v3, c3⟩ := mv1_spec (Z := Z + 6) s2 (d := b) (x := b + 16) (by omega) (by omega) hv2
  rw [v3]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, o2, hA1.2.1]
  · exact w2
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, r2, hk1, hP.1]
  · exact Keeps.trans (Keeps.trans (Same.keeps hA1) (Keeps.mono K2 (by omega)) (fun x _ => Or.inr (by omega))
      (fun x h => h)) (keeps_setReg _ _ le_rfl) (fun x h => h) (fun x _ => Or.inr (by omega))
  · beta_reduce at c2
    omega

/-! ### A gate twin, then a word twin -/

theorem callAS {Z v b a k W z0 z1 m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {S1 S2 T1 T2 : Prog}
    {gc : Cnt (List Gt)} {oc : Cnt (List ℕ)} {X1 X2 CS : ℕ} {e : Bool} {kr B : ℕ} {tab : ℕ → ℕ}
    {pt1 pt2 : St → Prop}
    (H : Hyp Z b W z0 z1 k m i j c) (ha : 2 ≤ a) (sg : k + gc.val.length < 2 ^ Z)
    (hS1 : ∀ s, PreB2 b k W z0 z1 m i j c R s → Same b s (S1.run s).val ∧
      (S1.run s).val.reg (b + 16) = k ∧ pt1 (S1.run s).val ∧ (S1.run s).cost ≤ CS)
    (hS2 : ∀ s, PreB2 b k W z0 z1 m i j c R s → Same b s (S2.run s).val ∧
      pt2 (S2.run s).val ∧ (S2.run s).cost ≤ CS)
    (hT1 : Sim (fun s => ECtx (Z + 6) s v kr B tab e ∧ pt1 s) T1 gc
      (fun r s s' => PostT e v kr B tab (b + 16) a 0 r [] s s') (fun _ => X1))
    (hT2 : Sim (fun s => ECtx (Z + 6) s v kr B tab e ∧ pt2 s) T2 oc
      (fun r s s' => PostT e v kr B tab (b + 16) a (m * W) [] r s s') (fun _ => X2)) :
    Sim (fun s => ECtx Z s v kr B tab e ∧ PreB2 b k W z0 z1 m i j c R s)
      (.seq S1 (.seq T1 (.seq (rblock [.mv (b + 9) (b + 16)]) (.seq S2 (.seq T2 (rblock [.mv b (b + 9)]))))))
      (gc >>= fun g => oc >>= fun w => pure (g, w))
      (fun r s s' => PostT e v kr B tab b a (m * W) r.1 r.2 s s')
      (fun _ => 2 * CS + X1 + X2 + 8 * cB (Z + 6)) := by
  rintro s ⟨hE, hP⟩
  obtain ⟨f4, fb, -⟩ := H.facts
  simp only [run_seq_val, run_seq_cost, val_bind, val_pure, cost_bind, cost_pure]
  obtain ⟨hA1, hk1, hp1, c1⟩ := hS1 s hP
  set s1 := (S1.run s).val with hs1
  have hE1 : ECtx (Z + 6) s1 v kr B tab e := Same.ectx hA1 (ECtx.mono hE (by omega))
  obtain ⟨⟨o2, -, r2, K2⟩, c2⟩ := hT1 s1 ⟨hE1, hp1⟩
  set s2 := (T1.run s1).val with hs2
  have hv2 : (s2.reg (b + 16)).natAbs < 2 ^ (Z + 6) := by rw [r2, hk1]; exact natAbs_add_lt sg
  obtain ⟨v3, c3⟩ := mv1_spec (Z := Z + 6) s2 (d := b + 9) (x := b + 16) (by omega) (by omega) hv2
  rw [v3] at *
  set s3 := s2.setReg (b + 9) (s2.reg (b + 16)) with hs3
  have hP2 : PreB2 b k W z0 z1 m i j c R s2 :=
    Keeps.preB2 K2 (fun x _ => Or.inr (by simp)) (Same.preB2 hA1 hP)
  have hP3 : PreB2 b k W z0 z1 m i j c R s3 :=
    hP2.frame (fun r hr => _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)) (fun _ _ => rfl)
  have hE3 : ECtx (Z + 6) s3 v kr B tab e :=
    ECtx.frame (Keeps.ectx K2 (by omega) ha hE1) (fun r hr => _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)) rfl
  obtain ⟨hA4, hp4, c4⟩ := hS2 s3 hP3
  set s4 := (S2.run s3).val with hs4
  have hE4 := Same.ectx hA4 hE3
  obtain ⟨⟨o5, w5, -, K5⟩, c5⟩ := hT2 s4 ⟨hE4, hp4⟩
  set s5 := (T2.run s4).val with hs5
  have h9 : s5.reg (b + 9) = ((k : ℤ) + (gc.val.length : ℤ)) := by
    rw [K5.1 (b + 9) (by omega), hA4.2.2 (b + 9) (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, r2, hk1]
  have hv5 : (s5.reg (b + 9)).natAbs < 2 ^ (Z + 6) := by rw [h9]; exact natAbs_add_lt sg
  obtain ⟨v6, c6⟩ := mv1_spec (Z := Z + 6) s5 (d := b) (x := b + 9) (by omega) (by omega) hv5
  rw [v6]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, o5, hA4.2.1, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, o2, hA1.2.1, tapeOf_nil, List.append_nil]
  · exact w5
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, h9, hP.1]
  · have K01 : Keeps b a 0 0 s s1 := Same.keeps hA1
    have K12 : Keeps b a 0 0 s1 s2 := Keeps.mono K2 (by omega)
    have K23 : Keeps b a 0 0 s2 s3 := keeps_setReg _ _ (by omega)
    have K34 : Keeps b a 0 0 s3 s4 := Same.keeps hA4
    have K45 : Keeps b a (m * W) oc.val.length s4 s5 := Keeps.mono K5 (by omega)
    have K56 : Keeps b a 0 0 s5 (s5.setReg b (s5.reg (b + 9))) := keeps_setReg _ _ le_rfl
    have w0 : ∀ x, (x < m * W ∨ m * W + oc.val.length ≤ x) → (x < 0 ∨ 0 + 0 ≤ x) :=
      fun x _ => Or.inr (by omega)
    exact Keeps.trans (Keeps.trans (Keeps.trans (Keeps.trans (Keeps.trans K01 K12 w0 w0) K23 (fun x h => h)
      w0) K34 (fun x h => h) w0) K45 (fun x h => h) (fun x h => h)) K56 (fun x h => h) w0
  · beta_reduce at c2 c5
    omega

/-! ### One word twin without gates -/

theorem callS {Z v b a k W z0 z1 m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {S T : Prog}
    {oc : Cnt (List ℕ)} {X CS : ℕ} {e : Bool} {kr B : ℕ} {tab : ℕ → ℕ} {pt : St → Prop}
    (H : Hyp Z b W z0 z1 k m i j c)
    (hS : ∀ s, PreB2 b k W z0 z1 m i j c R s → Same b s (S.run s).val ∧ pt (S.run s).val ∧
      (S.run s).cost ≤ CS)
    (hT : Sim (fun s => ECtx (Z + 6) s v kr B tab e ∧ pt s) T oc
      (fun r s s' => PostT e v kr B tab (b + 16) a (m * W) [] r s s') (fun _ => X)) :
    Sim (fun s => ECtx Z s v kr B tab e ∧ PreB2 b k W z0 z1 m i j c R s)
      (.seq S T) (oc >>= fun w => pure (([] : List Gt), w))
      (fun r s s' => PostT e v kr B tab b a (m * W) r.1 r.2 s s') (fun _ => CS + X) := by
  rintro s ⟨hE, hP⟩
  obtain ⟨f4, fb, -⟩ := H.facts
  simp only [run_seq_val, run_seq_cost, val_bind, val_pure, cost_bind, cost_pure]
  obtain ⟨hA1, hp1, c1⟩ := hS s hP
  set s1 := (S.run s).val with hs1
  have hE1 : ECtx (Z + 6) s1 v kr B tab e := Same.ectx hA1 (ECtx.mono hE (by omega))
  obtain ⟨⟨o2, w2, -, K2⟩, c2⟩ := hT s1 ⟨hE1, hp1⟩
  set s2 := (T.run s1).val with hs2
  refine ⟨⟨?_, w2, ?_, ?_⟩, ?_⟩
  · rw [o2, hA1.2.1]
  · rw [K2.1 b (by omega), hA1.2.2 b (by omega)]
    simp
  · exact Keeps.trans (Same.keeps hA1) (Keeps.mono K2 (by omega)) (fun x _ => Or.inr (by omega)) (fun x h => h)
  · beta_reduce at c2
    omega

/-! ### The square root -/

theorem callQ {Z v b a k W z0 z1 m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {Tq Tr : Prog}
    {qc : Cnt (List Gt × List ℕ)} {Xq Xr : ℕ} {e : Bool} {kr B : ℕ} {tab : ℕ → ℕ} {pq pr : St → Prop}
    (H : Hyp Z b W z0 z1 k m i j c) (ha : 2 ≤ a) (hi : i < m) (sg : k + qc.val.1.length < 2 ^ Z)
    (hlen : qc.val.2.length = (W + 1) / 2)
    (hpq : ∀ s, PreB2 b k W z0 z1 m i j c R s → pq ((setQ b).run s).val)
    (hpr : ∀ t : St, t.reg (b + 16 + 1) = ((W - (W + 1) / 2 : ℕ) : ℤ) → t.reg (b + 16 + 2) = z0 →
      t.reg (b + 16 + 3) = ((m * W + (W + 1) / 2 : ℕ) : ℤ) → pr t)
    (hTq : Sim (fun s => ECtx (Z + 6) s v kr B tab e ∧ pq s) Tq qc
      (fun r s s' => PostT e v kr B tab (b + 16) a (m * W) r.1 r.2 s s') (fun _ => Xq))
    (hTr : Sim (fun s => ECtx (Z + 6) s v kr B tab e ∧ pr s) Tr (repC (W - (W + 1) / 2) z0)
      (fun r s s' => PostT e v kr B tab (b + 16) a (m * W + (W + 1) / 2) [] r s s') (fun _ => Xr)) :
    Sim (fun s => ECtx Z s v kr B tab e ∧ PreB2 b k W z0 z1 m i j c R s)
      (.seq (setQ b) (.seq Tq (.seq (midQ b) (.seq Tr (rblock [.mv b (b + 9)])))))
      (⟨(qc.val.1, qc.val.2 ++ List.replicate (W - (W + 1) / 2) z0),
        qc.cost + (repC (W - (W + 1) / 2) z0).cost⟩ : Cnt (List Gt × List ℕ))
      (fun r s s' => PostT e v kr B tab b a (m * W) r.1 r.2 s s')
      (fun _ => 56 * cB (Z + 6) + Xq + Xr) := by
  rintro s ⟨hE, hP⟩
  obtain ⟨f4, fb, fW, fm, fmW, f32⟩ := H.facts
  simp only [run_seq_val, run_seq_cost]
  obtain ⟨hA1, hk1, -, -, -, c1⟩ := setQ_spec (R := R) H hi hP
  have hp1 := hpq s hP
  set s1 := ((setQ b).run s).val with hs1
  have hE1 : ECtx (Z + 6) s1 v kr B tab e := Same.ectx hA1 (ECtx.mono hE (by omega))
  obtain ⟨⟨o2, w2, r2, K2⟩, c2⟩ := hTq s1 ⟨hE1, hp1⟩
  set s2 := (Tq.run s1).val with hs2
  have hP2 : PreB2 b k W z0 z1 m i j c R s2 := Keeps.preB2 K2 (fun x h => Or.inl h) (Same.preB2 hA1 hP)
  have hE2 := Keeps.ectx K2 (by omega) ha hE1
  have hg2 : s2.reg (b + 16) = ((k + qc.val.1.length : ℕ) : ℤ) := by rw [r2, hk1, Nat.cast_add]
  obtain ⟨m3a, m3o, m3r, -, m39, m31, m32, m33, c3⟩ := midQ_spec H hP2 hg2 (by rw [pow6]; omega)
  set s3 := ((midQ b).run s2).val with hs3
  have hE3 : ECtx (Z + 6) s3 v kr B tab e := ECtx.frame hE2 (fun r hr => m3r r (by omega)) (by rw [m3a])
  obtain ⟨⟨o4, w4, -, K4⟩, c4⟩ := hTr s3 ⟨hE3, hpr s3 m31 m32 m33⟩
  set s4 := (Tr.run s3).val with hs4
  have h9 : s4.reg (b + 9) = ((k + qc.val.1.length : ℕ) : ℤ) := by rw [K4.1 (b + 9) (by omega), m39]
  have hv4 : (s4.reg (b + 9)).natAbs < 2 ^ (Z + 6) := by rw [h9, Int.natAbs_natCast, pow6]; omega
  obtain ⟨v5, c5⟩ := mv1_spec (Z := Z + 6) s4 (d := b) (x := b + 9) (by omega) (by omega) hv4
  rw [v5]
  have hrl : (List.replicate (W - (W + 1) / 2) z0).length = W - (W + 1) / 2 := List.length_replicate
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, o4, m3o, o2, hA1.2.1, tapeOf_nil, List.append_nil]
  · show Word s4 (m * W) (qc.val.2 ++ List.replicate (W - (W + 1) / 2) z0)
    refine Word.append ?_ ?_
    · exact Keeps.word K4 (Word.frame w2 fun x _ _ => by rw [m3a]) (Or.inl (by rw [hlen]))
    · rw [hlen]
      exact w4
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, h9, hP.1, Nat.cast_add]
  · have K01 : Keeps b a 0 0 s s1 := Same.keeps hA1
    have K12 : Keeps b a (m * W) qc.val.2.length s1 s2 := Keeps.mono K2 (by omega)
    have K23 : Keeps b a 0 0 s2 s3 :=
      ⟨fun r hr => m3r r (by omega), fun A _ _ => by rw [m3a], fun x _ => by rw [m3a]⟩
    have K34 : Keeps b a (m * W + (W + 1) / 2) (W - (W + 1) / 2) s3 s4 := by
      have := Keeps.mono (b := b) K4 (by omega)
      rwa [repC_val, List.length_replicate] at this
    have K45 : Keeps b a 0 0 s4 (s4.setReg b (s4.reg (b + 9))) := keeps_setReg _ _ le_rfl
    rw [List.length_append, hrl, hlen]
    have w0 : ∀ x, (x < m * W ∨ m * W + ((W + 1) / 2 + (W - (W + 1) / 2)) ≤ x) → (x < 0 ∨ 0 + 0 ≤ x) :=
      fun x _ => Or.inr (by omega)
    rw [hlen] at K12
    exact Keeps.trans (Keeps.trans (Keeps.trans (Keeps.trans K01 K12 w0 (fun x h => by omega)) K23
      (fun x h => by omega) w0) K34 (fun x h => by omega) (fun x h => by omega)) K45 (fun x h => by omega) w0
  · beta_reduce at c2 c4
    omega

end B2V

end IBC

end LinearQuerySynthesis
