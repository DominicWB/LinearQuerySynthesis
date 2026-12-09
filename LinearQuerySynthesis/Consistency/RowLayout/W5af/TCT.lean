import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.RowLayout.W5af.TCN
set_option autoImplicit false

/-!
# The compiled expression templates write the TwinLX encoding

`TSpec P x w L`: the program `P` appends `TwinLX.encWE x` to the output and pushes junk and then the
operand code `code x` (the variable, or `-1`) on the heap, works at most `w`, and fits at every width
`Z` with `L Z` at which the output and heap have room for `w` more entries. Combinators for the
shapes of `cT` except the sum.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen SLC TwinLX

/-- The operand code of an expression: the variable, or `-1`. -/
def code : WExp → ℤ
  | .var t => t
  | _ => -1

theorem encWE_length : type_of% @_root_.LinearQuerySynthesis.TwinLX.TW9.length_encWE := @_root_.LinearQuerySynthesis.TwinLX.TW9.length_encWE

theorem opd_code (k : ℕ) (e : WExp) :
    (if code e < 0 then -(k : ℤ) else code e) = opd k e := by
  cases e <;> simp only [code, opd] <;> split_ifs <;> omega


/-! ### Reading the heap top, the output length -/

theorem rt1_run (d : ℕ) (body : LProg) (env : List ℤ) (m : Mem) (H : List ℤ) (v : ℤ)
    (hd : env.length = d) (hm : m.heap = H ++ [v]) :
    (rt1 d body).run env m = body.run (env ++ [((H.length + 1 : ℕ) : ℤ), (H.length : ℤ), v]) m := by
  subst hd
  have h1 : (((H.length + 1 : ℕ) : ℤ) - 1).toNat = H.length := by omega
  simp only [rt1, LProg.run, Atom.ev, Op.app, hm, List.length_append, List.length_singleton, gD_len0,
    gD_len, List.getD_cons_zero, List.getD_cons_succ, List.append_assoc, List.cons_append, List.nil_append]
  rw [show ((H.length + 1 : ℕ) : ℤ) - 1 = (H.length : ℤ) by omega]
  simp only [Int.toNat_natCast, gD_len0, List.getD_cons_zero]

theorem rt1_work (d : ℕ) (body : LProg) (env : List ℤ) (m : Mem) (H : List ℤ) (v : ℤ)
    (hd : env.length = d) (hm : m.heap = H ++ [v]) :
    (rt1 d body).work env m = 4 + body.work (env ++ [((H.length + 1 : ℕ) : ℤ), (H.length : ℤ), v]) m := by
  subst hd
  simp only [rt1, LProg.work, Atom.ev, Op.app, hm, List.length_append, List.length_singleton, gD_len0,
    gD_len, List.getD_cons_zero, List.getD_cons_succ, List.append_assoc, List.cons_append, List.nil_append]
  rw [show ((H.length + 1 : ℕ) : ℤ) - 1 = (H.length : ℤ) by omega]
  simp only [Int.toNat_natCast, gD_len0, List.getD_cons_zero]
  omega

theorem rt1_fits (d : ℕ) (body : LProg) (env : List ℤ) (m : Mem) (H : List ℤ) (v : ℤ) (Z : ℕ)
    (hd : env.length = d) (hm : m.heap = H ++ [v]) (hZ : H.length + 1 < 2 ^ Z)
    (hb : body.Fits Z (env ++ [((H.length + 1 : ℕ) : ℤ), (H.length : ℤ), v]) m) :
    (rt1 d body).Fits Z env m := by
  subst hd
  simp only [rt1, LProg.Fits, Atom.ev, Op.app, hm, List.length_append, List.length_singleton, gD_len0,
    gD_len, List.getD_cons_zero, List.getD_cons_succ, List.append_assoc, List.cons_append, List.nil_append]
  rw [show ((H.length + 1 : ℕ) : ℤ) - 1 = (H.length : ℤ) by omega]
  simp only [Int.toNat_natCast, gD_len0, List.getD_cons_zero, Int.natAbs_natCast]
  exact ⟨by omega, by omega, hb⟩

/-! ### The instruction of a binary node -/

theorem emitBin_run (op : ℤ) (env : List ℤ) (m : Mem) (p q cx l1 r t cy l2 : ℤ) :
    (emitBin op (env.length + 2) (env.length + 3) (env.length + 6) (env.length + 7) (env.length + 8)).run
      (env ++ [p, q, cx, l1, r, t, cy, l2]) m =
      ⟨m.buf ++ [op, if cx < 0 then -((l2 - l1) / 4 + 1) else cx, if cy < 0 then -1 else cy, 0],
        m.heap ++ [-1]⟩ := by
  by_cases h1 : cx < 0 <;> by_cases h2 : cy < 0 <;>
  simp only [emitBin, LProg.run, Atom.ev, Op.app, zero_sub, List.append_assoc, List.cons_append, List.nil_append, gD_len, List.getD_cons_succ, List.getD_cons_zero, Nat.add_assoc, Nat.reduceAdd, h1, h2, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, one_ne_zero]

theorem emitBin_work (op : ℤ) (env : List ℤ) (m : Mem) (p q cx l1 r t cy l2 : ℤ) :
    (emitBin op (env.length + 2) (env.length + 3) (env.length + 6) (env.length + 7) (env.length + 8)).work
      (env ++ [p, q, cx, l1, r, t, cy, l2]) m = 18 := by
  by_cases h1 : cx < 0 <;> by_cases h2 : cy < 0 <;>
  simp only [emitBin, LProg.work, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, gD_len, List.getD_cons_succ, List.getD_cons_zero, Nat.add_assoc, Nat.reduceAdd, h1, h2, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, one_ne_zero]

theorem emitBin_fits (op : ℤ) (env : List ℤ) (m : Mem) (p q cx l1 r t cy l2 : ℤ) (Z : ℕ) (hZ : 1 ≤ Z)
    (hl : 0 ≤ l2 - l1) (hv : (l2 - l1).natAbs + 1 < 2 ^ Z) (hb : m.buf.length + 4 < 2 ^ Z)
    (hh : m.heap.length + 1 < 2 ^ Z) :
    (emitBin op (env.length + 2) (env.length + 3) (env.length + 6) (env.length + 7) (env.length + 8)).Fits Z
      (env ++ [p, q, cx, l1, r, t, cy, l2]) m := by
  have h2 : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  by_cases h1 : cx < 0 <;> by_cases h2 : cy < 0 <;>
  simp only [emitBin, LProg.Fits, LProg.run, Atom.ev, Op.app, List.length_append, List.length_cons,
    List.length_nil, List.append_assoc, List.cons_append, List.nil_append, gD_len, List.getD_cons_succ, List.getD_cons_zero, Nat.add_assoc, Nat.reduceAdd, h1, h2, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, one_ne_zero] <;> omega

variable (E : Env) (Y : Lay)

/-- Auxiliary specification `TSpec`. -/
def TSpec (lvs ctx U : List ℕ) (P : ℕ → LProg) (x : WExp) (w : ℕ) (L : ℕ → Prop) : Prop :=
  ∀ (d : ℕ) (env : List ℤ) (m : Mem), env.length = d → LvOK Y lvs ctx env → HOK E Y U env m →
    ∃ J : List ℤ, (P d).run env m = ⟨m.buf ++ encWE x, m.heap ++ J ++ [code x]⟩ ∧
      (encWE x).length + J.length + 1 ≤ w ∧ (P d).work env m ≤ w ∧
      ∀ Z, L Z → 1 ≤ Z → m.buf.length + w < 2 ^ Z → m.heap.length + w < 2 ^ Z → (P d).Fits Z env m

variable {E Y}

section Comb

variable {lvs ctx U : List ℕ}

theorem TSpec.mono {P : ℕ → LProg} {x : WExp} {w w' : ℕ} {L L' : ℕ → Prop}
    (h : TSpec E Y lvs ctx U P x w L) (hw : w ≤ w') (hL : ∀ Z, L' Z → L Z) :
    TSpec E Y lvs ctx U P x w' L' := by
  intro d env m hd hl hh
  obtain ⟨J, h1, h2, h3, h4⟩ := h d env m hd hl hh
  exact ⟨J, h1, by omega, by omega, fun Z hZL hZ hb hp => h4 Z (hL Z hZL) hZ (by omega) (by omega)⟩

theorem TSpec.congr {P : ℕ → LProg} {x x' : WExp} {w : ℕ} {L : ℕ → Prop}
    (h : TSpec E Y lvs ctx U P x w L) (hx : x = x') : TSpec E Y lvs ctx U P x' w L := hx ▸ h

/-- **A variable.** -/
theorem TSpec.var {Pa : ℕ → (ℕ → LProg) → LProg} {n : ℕ} {wa : ℕ} {La : ℕ → Prop}
    (hA : NSpec E Y lvs ctx U Pa (n : ℤ) wa La) :
    TSpec E Y lvs ctx U (fun d => Pa d (fun d1 => .push (.var (d1 - 1)))) (.var n) (wa + 2) La := by
  intro d env m hd hl hh
  subst hd
  beta_reduce
  obtain ⟨pre, h1, h2, h3⟩ := hA env.length (fun d1 => .push (.var (d1 - 1))) env m rfl hl hh
  have g : (env ++ pre ++ [(n : ℤ)]).getD (env.length + pre.length + 1 - 1) 0 = n := by
    rw [Nat.add_sub_cancel, List.append_assoc, gD_len, gD_len0]; rfl
  refine ⟨[], ?_, ?_, ?_, ?_⟩
  · rw [h1]; simp only [LProg.run, Atom.ev, g, encWE, code, List.append_nil]
  · simp [encWE]
  · refine h2.trans ?_; simp [LProg.work]
  · intro Z hL hZ hb hp
    refine h3 Z hL hZ (by omega) ?_
    simp only [LProg.Fits]; omega

/-- **A constant.** -/
theorem TSpec.cst {Pz : ℕ → (ℕ → LProg) → LProg} {c : ℤ} {wz : ℕ} {Lz : ℕ → Prop}
    (hZ : NSpec E Y lvs ctx U Pz c wz Lz) :
    TSpec E Y lvs ctx U (fun d => Pz d (fun d1 => .seq (.out (.lit 1)) (.seq (.out (.var (d1 - 1)))
      (.seq (.out (.lit 0)) (.seq (.out (.lit 0)) (.push (.lit (-1)))))))) (.cst c) (wz + 10) Lz := by
  intro d env m hd hl hh
  subst hd
  beta_reduce
  obtain ⟨pre, h1, h2, h3⟩ := hZ env.length _ env m rfl hl hh
  have g : (env ++ pre ++ [c]).getD (env.length + pre.length + 1 - 1) 0 = c := by
    rw [Nat.add_sub_cancel, List.append_assoc, gD_len, gD_len0]; rfl
  refine ⟨[], ?_, ?_, ?_, ?_⟩
  · rw [h1]; simp only [LProg.run, Atom.ev]; rw [g]
    simp only [encWE, code, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  · simp [encWE]
  · refine h2.trans ?_; simp [LProg.work]
  · intro Z hL hZ1 hb hp
    refine h3 Z hL hZ1 (by omega) ?_
    simp only [LProg.Fits, LProg.run, List.length_append, List.length_singleton]; omega

/-- **A binary node** `X` of `x` and `y` (`add`, `sub`, `mul`: the instruction `op`). -/
theorem TSpec.bin (op : ℤ) {Px Py : ℕ → LProg} {x y X : WExp} {wx wy : ℕ} {Lx Ly : ℕ → Prop}
    (hX : TSpec E Y lvs ctx U Px x wx Lx) (hY : TSpec E Y lvs ctx U Py y wy Ly)
    (henc : encWE X = encWE x ++ encWE y ++ [op, opd (1 + y.size) x, opd 1 y, 0]) (hc : code X = -1) :
    TSpec E Y lvs ctx U (TC.bin op Px Py) X (wx + wy + 30) (fun Z => Lx Z ∧ Ly Z) := by
  intro d env m hd hl hh
  subst hd
  obtain ⟨Jx, rx, gx, wkx, fx⟩ := hX env.length env m rfl hl hh
  set m1 : Mem := ⟨m.buf ++ encWE x, m.heap ++ Jx ++ [code x]⟩ with hm1
  set e2 : List ℤ := env ++ [(((m.heap ++ Jx).length + 1 : ℕ) : ℤ), ((m.heap ++ Jx).length : ℤ), code x,
    (m1.buf.length : ℤ)] with he2
  have hd2 : e2.length = env.length + 4 := by simp [he2]
  have hl2 : LvOK Y lvs ctx e2 := hl.ext _
  have hh2 : HOK E Y U e2 m1 := by
    have := (hh.heap (m.buf ++ encWE x) (Jx ++ [code x])).ext
      [(((m.heap ++ Jx).length + 1 : ℕ) : ℤ), ((m.heap ++ Jx).length : ℤ), code x, (m1.buf.length : ℤ)]
    have hm1' : m1 = ⟨m.buf ++ encWE x, m.heap ++ (Jx ++ [code x])⟩ := by rw [hm1, List.append_assoc]
    rw [hm1']; exact this
  obtain ⟨Jy, ry, gy, wky, fy⟩ := hY (env.length + 4) e2 m1 hd2 hl2 hh2
  set m2 : Mem := ⟨m1.buf ++ encWE y, m1.heap ++ Jy ++ [code y]⟩ with hm2
  have e3 : env ++ [(((m.heap ++ Jx).length + 1 : ℕ) : ℤ), ((m.heap ++ Jx).length : ℤ), code x] ++
      [(m1.buf.length : ℤ)] = e2 := by simp [he2]
  have e4 : e2 ++ [(((m1.heap ++ Jy).length + 1 : ℕ) : ℤ), ((m1.heap ++ Jy).length : ℤ), code y] ++
      [(m2.buf.length : ℤ)] = env ++ [(((m.heap ++ Jx).length + 1 : ℕ) : ℤ), ((m.heap ++ Jx).length : ℤ),
        code x, (m1.buf.length : ℤ), (((m1.heap ++ Jy).length + 1 : ℕ) : ℤ), ((m1.heap ++ Jy).length : ℤ),
        code y, (m2.buf.length : ℤ)] := by simp [he2]
  have hlen : (encWE y).length = 4 * y.size := encWE_length y
  have hsz : ((m2.buf.length : ℤ) - (m1.buf.length : ℤ)) / 4 = y.size := by
    simp only [hm2, hm1, List.length_append, hlen]; push_cast; omega
  have h1 : (if code x < 0 then -(((m2.buf.length : ℤ) - (m1.buf.length : ℤ)) / 4 + 1) else code x) =
      opd (1 + y.size) x := by
    rw [hsz, ← opd_code]; split_ifs <;> push_cast <;> ring
  have h2 : (if code y < 0 then (-1 : ℤ) else code y) = opd 1 y := by rw [← opd_code]; simp
  refine ⟨Jx ++ [code x] ++ Jy ++ [code y], ?_, ?_, ?_, ?_⟩
  · simp only [TC.bin, LProg.run]
    rw [rx, rt1_run _ _ _ _ (m.heap ++ Jx) (code x) rfl rfl]
    simp only [LProg.run]
    rw [e3, ry, rt1_run _ _ _ _ (m1.heap ++ Jy) (code y) hd2 rfl]
    simp only [LProg.run]
    rw [e4, emitBin_run, h1, h2, henc, hc]
    simp only [hm2, hm1, List.append_assoc, List.cons_append, List.nil_append]
  · rw [henc]; simp only [List.length_append, List.length_cons, List.length_nil] at gx gy ⊢; omega
  · simp only [TC.bin, LProg.work]
    rw [rx, rt1_work _ _ _ _ (m.heap ++ Jx) (code x) rfl rfl]
    simp only [LProg.work]
    rw [e3, ry, rt1_work _ _ _ _ (m1.heap ++ Jy) (code y) hd2 rfl]
    simp only [LProg.work]
    rw [e4, emitBin_work]
    omega
  · intro Z hL hZ hb hp
    simp only [TC.bin, LProg.Fits]
    refine ⟨fx Z hL.1 hZ (by omega) (by omega), ?_⟩
    rw [rx]
    refine rt1_fits _ _ _ _ (m.heap ++ Jx) (code x) Z rfl rfl (by simp at gx ⊢; omega) ?_
    simp only [LProg.Fits]
    rw [e3]
    refine ⟨fy Z hL.2 hZ (by simp [hm1] at gx ⊢; omega) (by simp [hm1] at gx ⊢; omega), ?_⟩
    rw [ry]
    refine rt1_fits _ _ _ _ (m1.heap ++ Jy) (code y) Z hd2 rfl (by simp [hm1] at gx gy ⊢; omega) ?_
    simp only [LProg.Fits]
    rw [e4]
    refine emitBin_fits op env m2 _ _ _ _ _ _ _ _ Z hZ (by simp [hm2, hm1]) ?_ ?_ ?_
    · simp [hm2, hm1] at gx gy ⊢; omega
    · simp [hm2, hm1] at gx gy ⊢; omega
    · simp [hm2, hm1] at gx gy ⊢; omega

/-- The instruction of a shift after its operand (`cx` at level `d + 2`, the shift at the last level). -/
def sarTail (d d1 : ℕ) : LProg :=
  .bind .lt (.var (d + 2)) (.lit 0) (.seq (.out (.lit 5))
    (.seq (.ite (.var d1) (.out (.lit (-1))) (.out (.var (d + 2))))
    (.seq (.out (.var (d1 - 1))) (.seq (.out (.lit 0)) (.push (.lit (-1)))))))

theorem sarTail_spec (d : ℕ) (env' : List ℤ) (cx k : ℤ) (m : Mem) (h1 : d + 2 < env'.length)
    (hc : env'.getD (d + 2) 0 = cx) (hk : env'.getD (env'.length - 1) 0 = k) :
    (sarTail d env'.length).run env' m = ⟨m.buf ++ [5, if cx < 0 then -1 else cx, k, 0], m.heap ++ [-1]⟩ ∧
    (sarTail d env'.length).work env' m = 12 ∧
    ∀ Z, 1 ≤ Z → m.buf.length + 4 < 2 ^ Z → m.heap.length + 1 < 2 ^ Z →
      (sarTail d env'.length).Fits Z env' m := by
  have a1 : ∀ f : ℤ, (env' ++ [f]).getD (d + 2) 0 = cx := fun f => by rw [gD_lt h1, hc]
  have a2 : ∀ f : ℤ, (env' ++ [f]).getD env'.length 0 = f := fun f => by rw [gD_len0]; rfl
  have a3 : ∀ f : ℤ, (env' ++ [f]).getD (env'.length - 1) 0 = k := fun f => by rw [gD_lt (by omega), hk]
  by_cases h : cx < 0
  · refine ⟨?_, ?_, ?_⟩
    · simp only [sarTail, LProg.run, Atom.ev, Op.app, hc, a2, a3, h, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [sarTail, LProg.work, Atom.ev, Op.app, hc, a2, h, ↓reduceIte, ne_eq,
        one_ne_zero, not_false_eq_true]
    · intro Z hZ hb hh
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [sarTail, LProg.Fits, LProg.run, Atom.ev, Op.app, hc, a2, h, ↓reduceIte, ne_eq,
        one_ne_zero, not_false_eq_true, List.length_append, List.length_cons, List.length_nil]
      omega
  · refine ⟨?_, ?_, ?_⟩
    · simp only [sarTail, LProg.run, Atom.ev, Op.app, hc, a1, a2, a3, h, ↓reduceIte, ne_eq,
        not_true_eq_false, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [sarTail, LProg.work, Atom.ev, Op.app, hc, a2, h, ↓reduceIte, ne_eq,
        not_true_eq_false]
    · intro Z hZ hb hh
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [sarTail, LProg.Fits, LProg.run, Atom.ev, Op.app, hc, a2, h, ↓reduceIte, ne_eq,
        not_true_eq_false, List.length_append, List.length_cons, List.length_nil]
      omega

/-- **A shift** `sar x k`. -/
theorem TSpec.sar {Px : ℕ → LProg} {Pc : ℕ → (ℕ → LProg) → LProg} {x : WExp} {k : ℕ} {wx wc : ℕ}
    {Lx Lc : ℕ → Prop} (hX : TSpec E Y lvs ctx U Px x wx Lx) (hC : NSpec E Y lvs ctx U Pc (k : ℤ) wc Lc) :
    TSpec E Y lvs ctx U (fun d => .seq (Px d) (rt1 d (Pc (d + 3) (fun d1 => sarTail d d1)))) (.sar x k)
      (wx + wc + 20) (fun Z => Lx Z ∧ Lc Z) := by
  intro d env m hd hl hh
  subst hd
  beta_reduce
  obtain ⟨Jx, rx, gx, wkx, fx⟩ := hX env.length env m rfl hl hh
  set m1 : Mem := ⟨m.buf ++ encWE x, m.heap ++ Jx ++ [code x]⟩ with hm1
  set e2 : List ℤ := env ++ [(((m.heap ++ Jx).length + 1 : ℕ) : ℤ), ((m.heap ++ Jx).length : ℤ), code x]
    with he2
  have hd2 : e2.length = env.length + 3 := by simp [he2]
  have hh2 : HOK E Y U e2 m1 := by
    have := (hh.heap (m.buf ++ encWE x) (Jx ++ [code x])).ext
      [(((m.heap ++ Jx).length + 1 : ℕ) : ℤ), ((m.heap ++ Jx).length : ℤ), code x]
    have hm1' : m1 = ⟨m.buf ++ encWE x, m.heap ++ (Jx ++ [code x])⟩ := by rw [hm1, List.append_assoc]
    rw [hm1']; exact this
  obtain ⟨pre, c1, c2, c3⟩ := hC (env.length + 3) (fun d1 => sarTail env.length d1) e2 m1 hd2 (hl.ext _) hh2
  have hdl : env.length + 3 + pre.length + 1 = (e2 ++ pre ++ [(k : ℤ)]).length := by simp [he2]; omega
  have gc : (e2 ++ pre ++ [(k : ℤ)]).getD (env.length + 2) 0 = code x := by
    rw [List.append_assoc, he2, List.append_assoc, gD_len]; rfl
  have gk : (e2 ++ pre ++ [(k : ℤ)]).getD ((e2 ++ pre ++ [(k : ℤ)]).length - 1) 0 = k := by
    rw [show (e2 ++ pre ++ [(k : ℤ)]).length - 1 = (e2 ++ pre).length by simp, gD_len0]; rfl
  obtain ⟨t1, t2, t3⟩ := sarTail_spec env.length (e2 ++ pre ++ [(k : ℤ)]) (code x) k m1
    (by rw [← hdl]; omega) gc gk
  rw [← hdl] at t1 t2 t3
  have h2 : (if code x < 0 then (-1 : ℤ) else code x) = opd 1 x := by rw [← opd_code]; simp
  refine ⟨Jx ++ [code x], ?_, ?_, ?_, ?_⟩
  · simp only [LProg.run]
    rw [rx, rt1_run _ _ _ _ (m.heap ++ Jx) (code x) rfl rfl, ← he2, c1]
    rw [t1, h2]
    simp only [encWE, hm1, List.append_assoc, List.cons_append, List.nil_append, code]
  · simp only [encWE, List.length_append, List.length_cons, List.length_nil] at gx ⊢; omega
  · simp only [LProg.work]
    rw [rx, rt1_work _ _ _ _ (m.heap ++ Jx) (code x) rfl rfl, ← he2]
    have := c2; beta_reduce at this; rw [t2] at this; omega
  · intro Z hL hZ hb hp
    simp only [LProg.Fits]
    refine ⟨fx Z hL.1 hZ (by omega) (by omega), ?_⟩
    rw [rx]
    refine rt1_fits _ _ _ _ (m.heap ++ Jx) (code x) Z rfl rfl (by simp at gx ⊢; omega) ?_
    rw [← he2]
    refine c3 Z hL.2 hZ (by simp [hm1] at gx ⊢; omega) ?_
    exact t3 Z hZ (by simp [hm1] at gx ⊢; omega) (by simp [hm1] at gx ⊢; omega)

/-- **A conditional** between two expressions. -/
theorem TSpec.ite (o : Op) {Px Py : ℕ → (ℕ → LProg) → LProg} {Pa Pb : ℕ → LProg} {vx vy : ℤ}
    {A B : WExp} {wx wy wa wb : ℕ} {Lx Ly La Lb : ℕ → Prop} (hX : NSpec E Y lvs ctx U Px vx wx Lx)
    (hY : NSpec E Y lvs ctx U Py vy wy Ly) (hA : TSpec E Y lvs ctx U Pa A wa La)
    (hB : TSpec E Y lvs ctx U Pb B wb Lb) (ho : (o.app vx vy).natAbs ≤ 1) :
    TSpec E Y lvs ctx U (fun d => Px d (fun d1 => Py d1 (fun d2 => .bind o (.var (d1 - 1)) (.var (d2 - 1))
      (.ite (.var d2) (Pa (d2 + 1)) (Pb (d2 + 1))))))
      (if o.app vx vy ≠ 0 then A else B) (wx + wy + wa + wb + 2) (fun Z => Lx Z ∧ Ly Z ∧ La Z ∧ Lb Z) := by
  intro d env m hd hl hh
  subst hd
  beta_reduce
  obtain ⟨px, hx1, hx2, hx3⟩ := hX env.length
    (fun d1 => Py d1 (fun d2 => .bind o (.var (d1 - 1)) (.var (d2 - 1))
      (.ite (.var d2) (Pa (d2 + 1)) (Pb (d2 + 1))))) env m rfl hl hh
  have hd1 : (env ++ px ++ [vx]).length = env.length + px.length + 1 := by simp; omega
  obtain ⟨py, hy1, hy2, hy3⟩ := hY (env.length + px.length + 1)
    (fun d2 => .bind o (.var (env.length + px.length + 1 - 1)) (.var (d2 - 1))
      (.ite (.var d2) (Pa (d2 + 1)) (Pb (d2 + 1))))
    (env ++ px ++ [vx]) m hd1 (by rw [List.append_assoc]; exact hl.ext _)
    (by rw [List.append_assoc]; exact hh.ext _)
  set env3 := env ++ px ++ [vx] ++ py ++ [vy] ++ [o.app vx vy] with henv3
  have hl3 : LvOK Y lvs ctx env3 := by
    rw [henv3]; simp only [List.append_assoc]; exact hl.ext _
  have hh3 : HOK E Y U env3 m := by
    rw [henv3]; simp only [List.append_assoc]; exact hh.ext _
  have hd3 : env3.length = env.length + px.length + 1 + py.length + 1 + 1 := by
    rw [henv3]; simp; omega
  have g3 : env3.getD (env.length + px.length + 1 + py.length + 1) 0 = o.app vx vy := by
    rw [henv3, ← len5 env px py vx vy, gD_len0]; rfl
  set Ki : LProg := .ite (.var (env.length + px.length + 1 + py.length + 1))
    (Pa (env.length + px.length + 1 + py.length + 1 + 1)) (Pb (env.length + px.length + 1 + py.length + 1 + 1))
    with hKi
  have hb1 : (LProg.bind o (.var (env.length + px.length + 1 - 1))
      (.var (env.length + px.length + 1 + py.length + 1 - 1)) Ki).run
        (env ++ px ++ [vx] ++ py ++ [vy]) m = Ki.run env3 m := by
    simp only [LProg.run, Atom.ev]; rw [gv_a, gv_b]
  have hb2 : (LProg.bind o (.var (env.length + px.length + 1 - 1))
      (.var (env.length + px.length + 1 + py.length + 1 - 1)) Ki).work
        (env ++ px ++ [vx] ++ py ++ [vy]) m = 1 + Ki.work env3 m := by
    simp only [LProg.work, Atom.ev]; rw [gv_a, gv_b]
  have hb3 : ∀ Z, (o.app vx vy).natAbs < 2 ^ Z → Ki.Fits Z env3 m →
      (LProg.bind o (.var (env.length + px.length + 1 - 1))
        (.var (env.length + px.length + 1 + py.length + 1 - 1)) Ki).Fits Z
          (env ++ px ++ [vx] ++ py ++ [vy]) m := by
    intro Z h1 h2; simp only [LProg.Fits, Atom.ev]; rw [gv_a, gv_b]; exact ⟨h1, h2⟩
  by_cases hc : o.app vx vy ≠ 0
  · obtain ⟨J, a1, a2, a3, a4⟩ := hA (env.length + px.length + 1 + py.length + 1 + 1) env3 m hd3 hl3 hh3
    rw [ite_eq_left hc]
    refine ⟨J, ?_, by omega, ?_, ?_⟩
    · rw [hx1, hy1, hb1, hKi]; simp only [LProg.run, Atom.ev, g3, ne_eq, hc, not_false_eq_true, ↓reduceIte]
      exact a1
    · refine hx2.trans ?_
      have := hy2; rw [hb2, hKi] at this
      simp only [LProg.work, Atom.ev, g3, ne_eq, hc, not_false_eq_true, ↓reduceIte] at this
      omega
    · intro Z hL hZ hb hp
      refine hx3 Z hL.1 hZ (by omega) (hy3 Z hL.2.1 hZ (by omega) (hb3 Z
        (lt_of_le_of_lt ho (Nat.one_lt_two_pow (by omega))) ?_))
      rw [hKi]; simp only [LProg.Fits, Atom.ev, g3, ne_eq, hc, not_false_eq_true, ↓reduceIte]
      exact a4 Z hL.2.2.1 hZ (by omega) (by omega)
  · obtain ⟨J, a1, a2, a3, a4⟩ := hB (env.length + px.length + 1 + py.length + 1 + 1) env3 m hd3 hl3 hh3
    rw [ite_eq_right hc]
    refine ⟨J, ?_, by omega, ?_, ?_⟩
    · rw [hx1, hy1, hb1, hKi]; simp only [LProg.run, Atom.ev, g3, hc, ↓reduceIte]
      exact a1
    · refine hx2.trans ?_
      have := hy2; rw [hb2, hKi] at this
      simp only [LProg.work, Atom.ev, g3, hc, ↓reduceIte] at this
      omega
    · intro Z hL hZ hb hp
      refine hx3 Z hL.1 hZ (by omega) (hy3 Z hL.2.1 hZ (by omega) (hb3 Z
        (lt_of_le_of_lt ho (Nat.one_lt_two_pow (by omega))) ?_))
      rw [hKi]; simp only [LProg.Fits, Atom.ev, g3, hc, ↓reduceIte]
      exact a4 Z hL.2.2.2 hZ (by omega) (by omega)

/-- **A `let`**: the body at the extended context. -/
theorem TSpec.letN {Pa : ℕ → (ℕ → LProg) → LProg} {Pt : ℕ → ℕ → LProg} {v : ℕ} {X : WExp} {wa wt : ℕ}
    {La Lt : ℕ → Prop} (hA : NSpec E Y lvs ctx U Pa (v : ℤ) wa La)
    (hT : ∀ lev, TSpec E Y (lvs ++ [lev]) (ctx ++ [v]) U (Pt lev) X wt Lt) :
    TSpec E Y lvs ctx U (fun d => Pa d (fun d1 => Pt (d1 - 1) d1)) X (wa + wt) (fun Z => La Z ∧ Lt Z) := by
  intro d env m hd hl hh
  subst hd
  beta_reduce
  obtain ⟨pre, h1, h2, h3⟩ := hA env.length (fun d1 => Pt (d1 - 1) d1) env m rfl hl hh
  have hd1 : (env ++ pre ++ [(v : ℤ)]).length = env.length + pre.length + 1 := by simp; omega
  have hlv : LvOK Y (lvs ++ [env.length + pre.length + 1 - 1]) (ctx ++ [v]) (env ++ pre ++ [(v : ℤ)]) := by
    refine (by rw [List.append_assoc]; exact hl.ext _ : LvOK Y lvs ctx (env ++ pre ++ [(v : ℤ)])).snoc
      (by rw [hd1]; omega) ?_
    rw [Nat.add_sub_cancel, List.append_assoc, gD_len, gD_len0]; rfl
  obtain ⟨J, t1, t2, t3, t4⟩ := hT (env.length + pre.length + 1 - 1) (env.length + pre.length + 1)
    (env ++ pre ++ [(v : ℤ)]) m hd1 hlv (by rw [List.append_assoc]; exact hh.ext _)
  refine ⟨J, ?_, by omega, ?_, ?_⟩
  · rw [h1]; exact t1
  · exact h2.trans (by omega)
  · intro Z hL hZ hb hp
    exact h3 Z hL.1 hZ (by omega) (t4 Z hL.2 hZ (by omega) (by omega))

end Comb

end TC

end LP

end IBC

end LinearQuerySynthesis
