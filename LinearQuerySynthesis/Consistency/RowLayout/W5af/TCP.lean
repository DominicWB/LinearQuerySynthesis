import LinearQuerySynthesis.Consistency.TerminalRows.W5af.TCP
import LinearQuerySynthesis.Consistency.RowLayout.W5af.TCS
set_option autoImplicit false

/-!
# The compiled templates are correct (`cT_spec`, `cP_spec`)

* `cT_spec`: `cT Y lvs t` writes `encWE (t.eval E ctx)`, works at most `wbT E bctx t` and fits at every
  width at which the template's numbers do (`TE.Lt`).
* `cP_spec`: `cP Y lvs q` writes `encLEs ((q.eval E ctx).map LE.e)`, works at most `wbP E bctx q`.
* `wbT_le`, `wbP_le`: the work bound is at most a static constant of the template (`AT`, `AP`) times
  the package's operation count plus one (`TE.ob`, `PE.ob`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen SLC TwinLX

/-! ### Used parameters and tables, work bounds -/


/-- The work bound of an expression template, the loop counts bounded through `vb`. -/
def wbT (E : Env) : List ℕ → TE → ℕ
  | _, .var a => 12 * ndN a + 2
  | _, .cst z => 12 * ndZ z + 10
  | b, .add x y => wbT E b x + wbT E b y + 30
  | b, .sub x y => wbT E b x + wbT E b y + 30
  | b, .mul x y => wbT E b x + wbT E b y + 30
  | b, .sar x c => wbT E b x + 12 * ndN c + 20
  | b, .sum m t => 12 * ndN m + 20 + m.vb E b * (2 * wbT E (b ++ [m.vb E b]) t + 40)
  | b, .ite _ x y a c => 12 * ndN x + 12 * ndN y + wbT E b a + wbT E b c + 2
  | b, .letN a t => 12 * ndN a + wbT E (b ++ [a.vb E b]) t

/-- The work bound of a program template. -/
def wbP (E : Env) : List ℕ → PE → ℕ
  | _, .nil => 0
  | b, .one t => wbT E b t + 14
  | b, .app p q => wbP E b p + wbP E b q
  | b, .ofFn m t => 12 * ndN m + 2 + m.vb E b * (wbT E (b ++ [m.vb E b]) t + 16)
  | b, .letN a q => 12 * ndN a + wbP E (b ++ [a.vb E b]) q

/-- The static factor of an expression template. -/
def AT : TE → ℕ
  | .var a => 12 * ndN a + 2
  | .cst z => 12 * ndZ z + 10
  | .add x y => AT x + AT y + 30
  | .sub x y => AT x + AT y + 30
  | .mul x y => AT x + AT y + 30
  | .sar x c => AT x + 12 * ndN c + 20
  | .sum m t => 12 * ndN m + 60 + 2 * AT t
  | .ite _ x y a c => 12 * ndN x + 12 * ndN y + AT a + AT c + 2
  | .letN a t => 12 * ndN a + AT t

/-- The static factor of a program template. -/
def AP : PE → ℕ
  | .nil => 0
  | .one t => AT t + 14
  | .app p q => AP p + AP q
  | .ofFn m t => 12 * ndN m + 18 + AT t
  | .letN a q => 12 * ndN a + AP q

theorem wbT_le (E : Env) : ∀ (t : TE) (b : List ℕ), wbT E b t ≤ AT t * (t.ob E b + 1)
  | .var a, b => by simp only [wbT, AT, TE.ob]; nlinarith
  | .cst z, b => by simp only [wbT, AT, TE.ob]; nlinarith
  | .add x y, b => by
    have h1 := wbT_le E x b; have h2 := wbT_le E y b
    simp only [wbT, AT, TE.ob]; nlinarith
  | .sub x y, b => by
    have h1 := wbT_le E x b; have h2 := wbT_le E y b
    simp only [wbT, AT, TE.ob]; nlinarith
  | .mul x y, b => by
    have h1 := wbT_le E x b; have h2 := wbT_le E y b
    simp only [wbT, AT, TE.ob]; nlinarith
  | .sar x c, b => by
    have h1 := wbT_le E x b
    simp only [wbT, AT, TE.ob]; nlinarith
  | .sum m t, b => by
    have h1 := wbT_le E t (b ++ [m.vb E b])
    simp only [wbT, AT, TE.ob]
    set V := m.vb E b
    set O := t.ob E (b ++ [V])
    set A := AT t
    set W := wbT E (b ++ [V]) t
    have e1 : V * (2 * W + 40) ≤ 2 * (A * (V * (O + 1))) + 40 * V :=
      calc V * (2 * W + 40) ≤ V * (2 * (A * (O + 1)) + 40) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (A * (V * (O + 1))) + 40 * V := by ring
    have e2 : (12 * ndN m + 60 + 2 * A) * (V * (O + 1) + 1) ≤
        (12 * ndN m + 60 + 2 * A) * (m.ob + V * (O + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
    have e3 : (12 * ndN m + 60 + 2 * A) * (V * (O + 1) + 1) = 12 * ndN m * (V * (O + 1)) +
        60 * (V * (O + 1)) + 2 * (A * (V * (O + 1))) + 12 * ndN m + 60 + 2 * A := by ring
    have hVP : V ≤ V * (O + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | .ite _ x y a c, b => by
    have h1 := wbT_le E a b; have h2 := wbT_le E c b
    simp only [wbT, AT, TE.ob]; nlinarith
  | .letN a t, b => by
    have h1 := wbT_le E t (b ++ [a.vb E b])
    simp only [wbT, AT, TE.ob]; nlinarith

theorem wbP_le (E : Env) : ∀ (q : PE) (b : List ℕ), wbP E b q ≤ AP q * (q.ob E b + 1)
  | .nil, b => by simp [wbP, AP]
  | .one t, b => by
    have h1 := wbT_le E t b
    simp only [wbP, AP, PE.ob]; nlinarith
  | .app p q, b => by
    have h1 := wbP_le E p b; have h2 := wbP_le E q b
    simp only [wbP, AP, PE.ob]; nlinarith
  | .ofFn m t, b => by
    have h1 := wbT_le E t (b ++ [m.vb E b])
    simp only [wbP, AP, PE.ob]
    set V := m.vb E b
    set O := t.ob E (b ++ [V])
    set A := AT t
    set W := wbT E (b ++ [V]) t
    have e1 : V * (W + 16) ≤ A * (V * (O + 1)) + 16 * V :=
      calc V * (W + 16) ≤ V * (A * (O + 1) + 16) := Nat.mul_le_mul_left _ (by omega)
        _ = A * (V * (O + 1)) + 16 * V := by ring
    have e2 : (12 * ndN m + 18 + A) * (V * (O + 1) + 1) ≤
        (12 * ndN m + 18 + A) * (m.ob + V * (O + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
    have e3 : (12 * ndN m + 18 + A) * (V * (O + 1) + 1) = 12 * ndN m * (V * (O + 1)) +
        18 * (V * (O + 1)) + A * (V * (O + 1)) + 12 * ndN m + 18 + A := by ring
    have hVP : V ≤ V * (O + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | .letN a q, b => by
    have h1 := wbP_le E q (b ++ [a.vb E b])
    simp only [wbP, AP, PE.ob]; nlinarith

/-! ### Expression templates -/

/-- **The compiled expression template writes the encoding of its expression.** -/
theorem cT_spec (E : Env) (Y : Lay) (hTab : E.TabOK) (U : List ℕ) :
    ∀ (t : TE) (lvs ctx bctx : List ℕ), Bnd ctx bctx → usT t ⊆ U →
      TSpec E Y lvs ctx U (cT Y lvs t) (t.eval E ctx) (wbT E bctx t) (fun Z => TE.Lt E Z ctx t)
  | .var a, lvs, ctx, bctx, _, hU =>
    (TSpec.var (cN_spec E Y lvs ctx U a hU)).mono le_rfl (fun Z h => h)
  | .cst z, lvs, ctx, bctx, _, hU =>
    (TSpec.cst (cZ_spec E Y lvs ctx U z hU)).mono le_rfl (fun Z h => h)
  | .add x y, lvs, ctx, bctx, hB, hU =>
    TSpec.bin 2 (cT_spec E Y hTab U x lvs ctx bctx hB (fun z hz => hU (by simp [usT, hz])))
      (cT_spec E Y hTab U y lvs ctx bctx hB (fun z hz => hU (by simp [usT, hz]))) rfl rfl
  | .sub x y, lvs, ctx, bctx, hB, hU =>
    TSpec.bin 3 (cT_spec E Y hTab U x lvs ctx bctx hB (fun z hz => hU (by simp [usT, hz])))
      (cT_spec E Y hTab U y lvs ctx bctx hB (fun z hz => hU (by simp [usT, hz]))) rfl rfl
  | .mul x y, lvs, ctx, bctx, hB, hU =>
    TSpec.bin 4 (cT_spec E Y hTab U x lvs ctx bctx hB (fun z hz => hU (by simp [usT, hz])))
      (cT_spec E Y hTab U y lvs ctx bctx hB (fun z hz => hU (by simp [usT, hz]))) rfl rfl
  | .sar x c, lvs, ctx, bctx, hB, hU =>
    (TSpec.sar (cT_spec E Y hTab U x lvs ctx bctx hB (fun z hz => hU (by simp [usT, hz])))
      (cN_spec E Y lvs ctx U c (fun z hz => hU (by simp [usT, hz])))).mono (by simp [wbT]) (fun Z h => h)
  | .sum m t, lvs, ctx, bctx, hB, hU => by
    have hM := cN_spec E Y lvs ctx U m (fun z hz => hU (by simp [usT, hz]))
    have hv := NE.eval_le_vb hTab hB m
    have hT : ∀ r < m.eval E ctx, ∀ lev, TSpec E Y (lvs ++ [lev]) (ctx ++ [r]) U (cT Y (lvs ++ [lev]) t)
        (t.eval E (ctx ++ [r])) (wbT E (bctx ++ [m.vb E bctx]) t) (fun Z => TE.Lt E Z (ctx ++ [r]) t) :=
      fun r hr lev => cT_spec E Y hTab U t (lvs ++ [lev]) (ctx ++ [r]) (bctx ++ [m.vb E bctx])
        (hB.snoc (by omega)) (fun z hz => hU (by simp [usT, hz]))
    refine (TSpec.sum (Pt := fun lev e => cT Y (lvs ++ [lev]) t e) hM hT).mono ?_ ?_
    · simp only [wbT]
      have := Nat.mul_le_mul_right (2 * wbT E (bctx ++ [m.vb E bctx]) t + 40) hv
      omega
    · intro Z h
      exact ⟨h.1, NE.lt_root h.1, h.2⟩
  | .ite c x y a b, lvs, ctx, bctx, hB, hU => by
    have hX := cN_spec E Y lvs ctx U x (fun z hz => hU (by simp [usT, hz]))
    have hY := cN_spec E Y lvs ctx U y (fun z hz => hU (by simp [usT, hz]))
    have hA := cT_spec E Y hTab U a lvs ctx bctx hB (fun z hz => hU (by simp [usT, hz]))
    have hB' := cT_spec E Y hTab U b lvs ctx bctx hB (fun z hz => hU (by simp [usT, hz]))
    have h := (TSpec.ite (cmpOp c) hX hY hA hB' (cmpOp_abs c _ _)).congr (cmpOp_sel c _ _ _ _)
    exact h.mono (by simp only [wbT]; omega) (fun Z h => h)
  | .letN a t, lvs, ctx, bctx, hB, hU => by
    have hA := cN_spec E Y lvs ctx U a (fun z hz => hU (by simp [usT, hz]))
    have hv := NE.eval_le_vb hTab hB a
    have hT : ∀ lev, TSpec E Y (lvs ++ [lev]) (ctx ++ [a.eval E ctx]) U (cT Y (lvs ++ [lev]) t)
        (t.eval E (ctx ++ [a.eval E ctx])) (wbT E (bctx ++ [a.vb E bctx]) t)
        (fun Z => TE.Lt E Z (ctx ++ [a.eval E ctx]) t) :=
      fun lev => cT_spec E Y hTab U t (lvs ++ [lev]) (ctx ++ [a.eval E ctx]) (bctx ++ [a.vb E bctx])
        (hB.snoc hv) (fun z hz => hU (by simp [usT, hz]))
    exact (TSpec.letN (Pt := fun lev e => cT Y (lvs ++ [lev]) t e) hA hT).mono (by simp [wbT])
      (fun Z h => h)

/-! ### Program templates -/

variable (E : Env) (Y : Lay)

/-- **`P` writes the encoding of the let-program `xs`.** -/
def PSpec (lvs ctx U : List ℕ) (P : ℕ → LProg) (xs : List WExp) (w : ℕ) (L : ℕ → Prop) : Prop :=
  ∀ (d : ℕ) (env : List ℤ) (m : Mem), env.length = d → LvOK Y lvs ctx env → HOK E Y U env m →
    ∃ J : List ℤ, (P d).run env m = ⟨m.buf ++ encLEs (xs.map Refined.LX.LE.e), m.heap ++ J⟩ ∧
      (encLEs (xs.map Refined.LX.LE.e)).length + J.length ≤ w ∧ (P d).work env m ≤ w ∧
      ∀ Z, L Z → 1 ≤ Z → m.buf.length + w < 2 ^ Z → m.heap.length + w < 2 ^ Z → (P d).Fits Z env m

variable {E Y}

/-- The end token of an entry (code at level `d + 2`). -/
def entryTail (d : ℕ) : LProg :=
  .bind .lt (.var (d + 2)) (.lit 0) (.seq (.out (.lit 6))
    (.seq (.ite (.var (d + 3)) (.out (.lit (-1))) (.out (.var (d + 2)))) (.seq (.out (.lit 0)) (.out (.lit 0)))))

theorem entryTail_spec (env : List ℤ) (p q cx : ℤ) (m : Mem) :
    (entryTail env.length).run (env ++ [p, q, cx]) m = ⟨m.buf ++ [6, if cx < 0 then -1 else cx, 0, 0], m.heap⟩ ∧
    (entryTail env.length).work (env ++ [p, q, cx]) m = 10 ∧
    ∀ Z, 1 ≤ Z → m.buf.length + 4 < 2 ^ Z → (entryTail env.length).Fits Z (env ++ [p, q, cx]) m := by
  have g2 : ∀ X : List ℤ, (env ++ [p, q, cx] ++ X).getD (env.length + 2) 0 = cx := fun X => by
    rw [List.append_assoc, gD_len]; rfl
  have g3 : ∀ f : ℤ, (env ++ [p, q, cx] ++ [f]).getD (env.length + 3) 0 = f := fun f => by
    rw [List.append_assoc, gD_len]; rfl
  have g2' : (env ++ [p, q, cx]).getD (env.length + 2) 0 = cx := by
    have := g2 []; rwa [List.append_nil] at this
  have g4 : ∀ f : ℤ, (env ++ [p, q, cx, f]).getD (env.length + 3) 0 = f := fun f => by rw [gD_len]; rfl
  have g5 : ∀ f : ℤ, (env ++ [p, q, cx, f]).getD (env.length + 2) 0 = cx := fun f => by rw [gD_len]; rfl
  by_cases h : cx < 0
  · refine ⟨?_, ?_, ?_⟩
    · simp only [entryTail, LProg.run, Atom.ev, Op.app, g2', h, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true, List.append_assoc, List.cons_append, List.nil_append, g4]
    · simp only [entryTail, LProg.work, Atom.ev, Op.app, g2', g3, h, ↓reduceIte, ne_eq,
        one_ne_zero, not_false_eq_true]
    · intro Z hZ hb
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [entryTail, LProg.Fits, LProg.run, Atom.ev, Op.app, g2', g3, h, ↓reduceIte, ne_eq,
        one_ne_zero, not_false_eq_true, List.length_append, List.length_cons, List.length_nil]
      omega
  · refine ⟨?_, ?_, ?_⟩
    · simp only [entryTail, LProg.run, Atom.ev, Op.app, g2', h, ↓reduceIte, ne_eq,
        not_true_eq_false, List.append_assoc, List.cons_append, List.nil_append, g4, g5]
    · simp only [entryTail, LProg.work, Atom.ev, Op.app, g2', g3, h, ↓reduceIte, ne_eq,
        not_true_eq_false]
    · intro Z hZ hb
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [entryTail, LProg.Fits, LProg.run, Atom.ev, Op.app, g2', g3, h, ↓reduceIte, ne_eq,
        not_true_eq_false, List.length_append, List.length_cons, List.length_nil]
      omega

section PComb

variable {lvs ctx U : List ℕ}

theorem PSpec.mono {P : ℕ → LProg} {xs : List WExp} {w w' : ℕ} {L L' : ℕ → Prop}
    (h : PSpec E Y lvs ctx U P xs w L) (hw : w ≤ w') (hL : ∀ Z, L' Z → L Z) :
    PSpec E Y lvs ctx U P xs w' L' := by
  intro d env m hd hl hh
  obtain ⟨J, h1, h2, h3, h4⟩ := h d env m hd hl hh
  exact ⟨J, h1, by omega, by omega, fun Z hZL hZ hb hp => h4 Z (hL Z hZL) hZ (by omega) (by omega)⟩

/-- **One entry.** -/
theorem PSpec.entry {Pt : ℕ → LProg} {x : WExp} {wt : ℕ} {Lt : ℕ → Prop}
    (hT : TSpec E Y lvs ctx U Pt x wt Lt) :
    PSpec E Y lvs ctx U (fun d => .seq (Pt d) (rt1 d (entryTail d))) [x] (wt + 14) Lt := by
  intro d env m hd hl hh
  subst hd
  obtain ⟨J, t1, t2, t3, t4⟩ := hT env.length env m rfl hl hh
  obtain ⟨e1, e2, e3⟩ := entryTail_spec env (((m.heap ++ J).length + 1 : ℕ) : ℤ) ((m.heap ++ J).length : ℤ)
    (code x) ⟨m.buf ++ encWE x, m.heap ++ J ++ [code x]⟩
  have hop : (if code x < 0 then (-1 : ℤ) else code x) = opd 1 x := by rw [← opd_code]; simp
  refine ⟨J ++ [code x], ?_, ?_, ?_, ?_⟩
  · simp only [LProg.run]
    rw [t1, rt1_run _ _ _ _ (m.heap ++ J) (code x) rfl rfl, e1, hop]
    simp [encLEs, encLE, List.append_assoc]
  · simp [encLEs, encLE] at t2 ⊢; omega
  · simp only [LProg.work]
    rw [t1, rt1_work _ _ _ _ (m.heap ++ J) (code x) rfl rfl, e2]; omega
  · intro Z hL hZ hb hp
    simp only [LProg.Fits]
    refine ⟨t4 Z hL hZ (by omega) (by omega), ?_⟩
    rw [t1]
    refine rt1_fits _ _ _ _ (m.heap ++ J) (code x) Z rfl rfl (by simp at t2 ⊢; omega) ?_
    exact e3 Z hZ (by simp at t2 ⊢; omega)

theorem PSpec.nil : PSpec E Y lvs ctx U (fun _ => .skip) [] 0 (fun _ => True) := by
  intro d env m _ _ _
  exact ⟨[], by simp [LProg.run, encLEs], by simp [encLEs], by simp [LProg.work], fun _ _ _ _ _ => trivial⟩

theorem PSpec.app {Pp Pq : ℕ → LProg} {xs ys : List WExp} {wp wq : ℕ} {Lp Lq : ℕ → Prop}
    (hP : PSpec E Y lvs ctx U Pp xs wp Lp) (hQ : PSpec E Y lvs ctx U Pq ys wq Lq) :
    PSpec E Y lvs ctx U (fun d => .seq (Pp d) (Pq d)) (xs ++ ys) (wp + wq) (fun Z => Lp Z ∧ Lq Z) := by
  intro d env m hd hl hh
  obtain ⟨J1, p1, p2, p3, p4⟩ := hP d env m hd hl hh
  obtain ⟨J2, q1, q2, q3, q4⟩ := hQ d env ⟨m.buf ++ encLEs (xs.map Refined.LX.LE.e), m.heap ++ J1⟩ hd hl
    (hh.heap _ _)
  refine ⟨J1 ++ J2, ?_, ?_, ?_, ?_⟩
  · simp only [LProg.run]; rw [p1, q1]; simp [encLEs, List.append_assoc]
  · simp only [List.map_append, encLEs, List.flatMap_append, List.length_append] at p2 q2 ⊢; omega
  · simp only [LProg.work]; rw [p1]; omega
  · intro Z hL hZ hb hp
    simp only [LProg.Fits]
    refine ⟨p4 Z hL.1 hZ (by omega) (by omega), ?_⟩
    rw [p1]; exact q4 Z hL.2 hZ (by simp; omega) (by simp; omega)

theorem PSpec.letN {Pa : ℕ → (ℕ → LProg) → LProg} {Pq : ℕ → ℕ → LProg} {v : ℕ} {xs : List WExp}
    {wa wq : ℕ} {La Lq : ℕ → Prop} (hA : NSpec E Y lvs ctx U Pa (v : ℤ) wa La)
    (hQ : ∀ lev, PSpec E Y (lvs ++ [lev]) (ctx ++ [v]) U (Pq lev) xs wq Lq) :
    PSpec E Y lvs ctx U (fun d => Pa d (fun d1 => Pq (d1 - 1) d1)) xs (wa + wq) (fun Z => La Z ∧ Lq Z) := by
  intro d env m hd hl hh
  subst hd
  beta_reduce
  obtain ⟨pre, h1, h2, h3⟩ := hA env.length (fun d1 => Pq (d1 - 1) d1) env m rfl hl hh
  have hd1 : (env ++ pre ++ [(v : ℤ)]).length = env.length + pre.length + 1 := by simp; omega
  have hlv : LvOK Y (lvs ++ [env.length + pre.length + 1 - 1]) (ctx ++ [v]) (env ++ pre ++ [(v : ℤ)]) := by
    refine (by rw [List.append_assoc]; exact hl.ext _ : LvOK Y lvs ctx (env ++ pre ++ [(v : ℤ)])).snoc
      (by rw [hd1]; omega) ?_
    rw [Nat.add_sub_cancel, List.append_assoc, gD_len, gD_len0]; rfl
  obtain ⟨J, t1, t2, t3, t4⟩ := hQ (env.length + pre.length + 1 - 1) (env.length + pre.length + 1)
    (env ++ pre ++ [(v : ℤ)]) m hd1 hlv (by rw [List.append_assoc]; exact hh.ext _)
  refine ⟨J, ?_, by omega, ?_, ?_⟩
  · rw [h1]; exact t1
  · exact h2.trans (by omega)
  · intro Z hL hZ hb hp
    exact h3 Z hL.1 hZ (by omega) (t4 Z hL.2 hZ (by omega) (by omega))

/-- **`List.ofFn` over a range.** -/
theorem PSpec.ofFn {Pm : ℕ → (ℕ → LProg) → LProg} {Pe : ℕ → ℕ → LProg} {n : ℕ} {es : ℕ → WExp}
    {wm we : ℕ} {Lm : ℕ → Prop} {Le : ℕ → ℕ → Prop} (hM : NSpec E Y lvs ctx U Pm (n : ℤ) wm Lm)
    (hE : ∀ r < n, ∀ lev, PSpec E Y (lvs ++ [lev]) (ctx ++ [r]) U (Pe lev) [es r] we (Le r)) :
    PSpec E Y lvs ctx U (fun d => Pm d (fun d1 => .loop (.var (d1 - 1)) (Pe d1 (d1 + 1))))
      ((List.range n).map es) (wm + 2 + n * (we + 2)) (fun Z => Lm Z ∧ ∀ r < n, Le r Z) := by
  intro d env m hd hl hh
  subst hd
  beta_reduce
  obtain ⟨pre, h1, h2, h3⟩ := hM env.length (fun d1 => .loop (.var (d1 - 1)) (Pe d1 (d1 + 1))) env m rfl hl hh
  set env1 := env ++ pre ++ [(n : ℤ)] with he1
  have hd1 : env1.length = env.length + pre.length + 1 := by simp [he1]; omega
  have hl1 : LvOK Y lvs ctx env1 := by rw [he1, List.append_assoc]; exact hl.ext _
  have hh1 : HOK E Y U env1 m := by rw [he1, List.append_assoc]; exact hh.ext _
  have hc : ((Atom.var (env.length + pre.length + 1 - 1)).ev env1).toNat = n := by
    simp only [Atom.ev, Nat.add_sub_cancel, he1, List.append_assoc, gD_len, gD_len0, List.getD_cons_zero,
      Int.toNat_natCast]
  obtain ⟨J, f1, f2, f3, f4⟩ := loop_gen (body := Pe (env.length + pre.length + 1) (env.length + pre.length + 1 + 1))
    (env := env1) (Q := fun m' => HOK E Y U env1 m') (g := fun r => encLE (Refined.LX.LE.e (es r))) (wI := we)
    (P := fun Z => (∀ r < n, Le r Z) ∧ 1 ≤ Z) (.var (env.length + pre.length + 1 - 1)) n hc
    (fun m' X J h => h.heap _ _) (fun r hr m' hm' => by
      have hlr : LvOK Y (lvs ++ [env.length + pre.length + 1]) (ctx ++ [r]) (env1 ++ [(r : ℤ)]) :=
        (hl1.ext _).snoc (by simp [hd1]) (by rw [← hd1, gD_len0]; rfl)
      obtain ⟨J, t1, t2, t3, t4⟩ := hE r hr (env.length + pre.length + 1) (env.length + pre.length + 1 + 1)
        (env1 ++ [(r : ℤ)]) m' (by simp [hd1]) hlr (hm'.ext _)
      simp only [List.map_cons, List.map_nil, encLEs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at t1 t2
      exact ⟨J, t1, t2, t3, fun Z hP hb hp => t4 Z (hP.1 r hr) hP.2 hb hp⟩) m hh1
  have hF : (List.range n).flatMap (fun r => encLE (Refined.LX.LE.e (es r))) =
      encLEs (((List.range n).map es).map Refined.LX.LE.e) := by
    simp [encLEs, List.flatMap_map]
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · rw [h1, f1, hF]
  · rw [← hF]; have : n * we ≤ n * (we + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  · exact h2.trans (by omega)
  · intro Z hL hZ hb hp
    exact h3 Z hL.1 hZ (by omega) (f4 Z ⟨hL.2, hZ⟩ (by nlinarith) (by nlinarith))

end PComb

/-- **The compiled program template writes the encoding of its let-program.** -/
theorem cP_spec (E : Env) (Y : Lay) (hTab : E.TabOK) (U : List ℕ) :
    ∀ (q : PE) (lvs ctx bctx : List ℕ), Bnd ctx bctx → usP q ⊆ U →
      PSpec E Y lvs ctx U (cP Y lvs q) (q.eval E ctx) (wbP E bctx q) (fun Z => PE.Lt E Z ctx q)
  | .nil, lvs, ctx, bctx, _, _ => PSpec.nil.mono (by simp [wbP]) (fun _ _ => trivial)
  | .one t, lvs, ctx, bctx, hB, hU =>
    (PSpec.entry (cT_spec E Y hTab U t lvs ctx bctx hB hU)).mono le_rfl (fun Z h => h)
  | .app p q, lvs, ctx, bctx, hB, hU =>
    (PSpec.app (cP_spec E Y hTab U p lvs ctx bctx hB (fun z hz => hU (by simp [usP, hz])))
      (cP_spec E Y hTab U q lvs ctx bctx hB (fun z hz => hU (by simp [usP, hz])))).mono le_rfl (fun Z h => h)
  | .ofFn m t, lvs, ctx, bctx, hB, hU => by
    have hM := cN_spec E Y lvs ctx U m (fun z hz => hU (by simp [usP, hz]))
    have hv := NE.eval_le_vb hTab hB m
    have hE : ∀ r < m.eval E ctx, ∀ lev, PSpec E Y (lvs ++ [lev]) (ctx ++ [r]) U
        (fun e => cE Y (lvs ++ [lev]) t e) [t.eval E (ctx ++ [r])] (wbT E (bctx ++ [m.vb E bctx]) t + 14)
        (fun Z => TE.Lt E Z (ctx ++ [r]) t) :=
      fun r hr lev => PSpec.entry (cT_spec E Y hTab U t (lvs ++ [lev]) (ctx ++ [r]) (bctx ++ [m.vb E bctx])
        (hB.snoc (by omega)) (fun z hz => hU (by simp [usP, hz])))
    refine (PSpec.ofFn (Pe := fun lev e => cE Y (lvs ++ [lev]) t e) hM hE).mono ?_ (fun Z h => h)
    simp only [wbP]
    have := Nat.mul_le_mul_right (wbT E (bctx ++ [m.vb E bctx]) t + 16) hv
    rw [show wbT E (bctx ++ [m.vb E bctx]) t + 14 + 2 = wbT E (bctx ++ [m.vb E bctx]) t + 16 by omega]
    omega
  | .letN a q, lvs, ctx, bctx, hB, hU => by
    have hA := cN_spec E Y lvs ctx U a (fun z hz => hU (by simp [usP, hz]))
    have hv := NE.eval_le_vb hTab hB a
    have hQ : ∀ lev, PSpec E Y (lvs ++ [lev]) (ctx ++ [a.eval E ctx]) U (cP Y (lvs ++ [lev]) q)
        (q.eval E (ctx ++ [a.eval E ctx])) (wbP E (bctx ++ [a.vb E bctx]) q)
        (fun Z => PE.Lt E Z (ctx ++ [a.eval E ctx]) q) :=
      fun lev => cP_spec E Y hTab U q (lvs ++ [lev]) (ctx ++ [a.eval E ctx]) (bctx ++ [a.vb E bctx])
        (hB.snoc hv) (fun z hz => hU (by simp [usP, hz]))
    exact (PSpec.letN (Pq := fun lev e => cP Y (lvs ++ [lev]) q e) hA hQ).mono (by simp [wbP])
      (fun Z h => h)

end TC

end LP

end IBC

end LinearQuerySynthesis
