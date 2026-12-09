import LinearQuerySynthesis.Consistency.TerminalRows.W5af.TCN
import LinearQuerySynthesis.Consistency.RowLayout.W5af.TC
set_option autoImplicit false

/-!
# The compiled natural and integer expressions are correct

`NSpec P v w L`: the continuation-passing program `P` binds the value `v` at the last of the levels it
adds and continues, with work at most `w` before the continuation and fitting at every width `Z` with
`L Z`. Combinators for the shapes of `cN`, `cZ` (`binP`, `minP`, `iteP`, `cTab`, leaves), then
`cN_spec`, `cZ_spec` by induction.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen

/-! ### Used parameters and tables, node counts -/


/-- Node counts. -/
def ndN : NE → ℕ
  | .lit _ => 1
  | .prm _ => 1
  | .lv _ => 1
  | .tab _ i => ndN i + 1
  | .add a b => ndN a + ndN b + 1
  | .sub a b => ndN a + ndN b + 1
  | .mul a b => ndN a + ndN b + 1
  | .div a b => ndN a + ndN b + 1
  | .mod a b => ndN a + ndN b + 1
  | .min a b => ndN a + ndN b + 1
  | .ite _ x y a b => ndN x + ndN y + ndN a + ndN b + 1

def ndZ : ZE → ℕ
  | .ofN a => ndN a
  | .prm _ => 1
  | .tab _ i => ndN i + 1
  | .add a b => ndZ a + ndZ b + 1
  | .sub a b => ndZ a + ndZ b + 1
  | .mul a b => ndZ a + ndZ b + 1
  | .ite _ x y a b => ndN x + ndN y + ndZ a + ndZ b + 1

/-! ### Environment facts -/

theorem gD_lt {l r : List ℤ} {i : ℕ} (h : i < l.length) : (l ++ r).getD i 0 = l.getD i 0 :=
  List.getD_append _ _ _ _ h

theorem gD_len (l r : List ℤ) (j : ℕ) : (l ++ r).getD (l.length + j) 0 = r.getD j 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

theorem gD_len0 (l r : List ℤ) : (l ++ r).getD l.length 0 = r.getD 0 0 := by
  simpa using gD_len l r 0

variable (E : Env) (Y : Lay)

/-- **The loop-variable levels** hold the context. -/
structure LvOK (lvs ctx : List ℕ) (env : List ℤ) : Prop where
  len : lvs.length = ctx.length
  lt : ∀ i < lvs.length, lvs.getD i Y.l0 < env.length
  z : Y.l0 < env.length
  z0 : env.getD Y.l0 0 = 0
  val : ∀ i < ctx.length, env.getD (lvs.getD i Y.l0) 0 = (ctx.getD i 0 : ℤ)

/-- **Table `t` of the directory at `aD`** holds `f` (and `f` vanishes beyond it). -/
def TabAt (aD : ℤ) (t : ℕ) (m : Mem) (f : ℕ → ℤ) : Prop :=
  ∃ a b len : ℕ, aD = a ∧ a + 2 * t + 1 < m.heap.length ∧ m.heap.getD (a + 2 * t) 0 = b ∧
    m.heap.getD (a + 2 * t + 1) 0 = len ∧ b + len ≤ m.heap.length ∧
    (∀ j < len, m.heap.getD (b + j) 0 = f j) ∧ ∀ j, len ≤ j → f j = 0

/-- **The heap holds the used parameters and tables.** -/
structure HOK (U : List ℕ) (env : List ℤ) (m : Mem) : Prop where
  lP : Y.lP < env.length
  lZ : Y.lZ < env.length
  lN : Y.lN < env.length
  ez : ∀ i, E.ez i = 0
  prm : ∀ i, 3 * i ∈ U → ∃ a : ℕ, env.getD Y.lP 0 = a ∧ a + i < m.heap.length ∧
    m.heap.getD (a + i) 0 = E.en i
  tz : ∀ t, 3 * t + 1 ∈ U → TabAt (env.getD Y.lZ 0) t m (E.tz t)
  tn : ∀ t, 3 * t + 2 ∈ U → TabAt (env.getD Y.lN 0) t m (fun i => (E.tn t i : ℤ))

variable {E Y}

theorem LvOK.get {lvs ctx : List ℕ} {env : List ℤ} (h : LvOK Y lvs ctx env) (i : ℕ) :
    env.getD (lvs.getD i Y.l0) 0 = (ctx.getD i 0 : ℤ) := by
  by_cases hi : i < ctx.length
  · exact h.val i hi
  · have h1 : lvs.getD i Y.l0 = Y.l0 := List.getD_eq_default _ _ (by rw [h.len]; omega)
    have h2 : ctx.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
    rw [h1, h2, h.z0]; rfl

theorem LvOK.ext {lvs ctx : List ℕ} {env : List ℤ} (h : LvOK Y lvs ctx env) (X : List ℤ) :
    LvOK Y lvs ctx (env ++ X) where
  len := h.len
  lt i hi := by have := h.lt i hi; simp only [List.length_append]; omega
  z := by have := h.z; simp only [List.length_append]; omega
  z0 := by rw [gD_lt h.z, h.z0]
  val i hi := by rw [gD_lt (h.lt i (by rw [h.len]; exact hi)), h.val i hi]

theorem LvOK.snoc {lvs ctx : List ℕ} {env : List ℤ} (h : LvOK Y lvs ctx env) {lev r : ℕ}
    (hl : lev < env.length) (hv : env.getD lev 0 = (r : ℤ)) : LvOK Y (lvs ++ [lev]) (ctx ++ [r]) env where
  len := by simp [h.len]
  lt i hi := by
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · rw [List.getD_append _ _ _ _ hi]; exact h.lt i hi
    · subst hi; rw [List.getD_append_right _ _ _ _ le_rfl]; simpa using hl
  z := h.z
  z0 := h.z0
  val i hi := by
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · rw [List.getD_append _ _ _ _ (by rw [h.len]; exact hi), List.getD_append _ _ _ _ hi]
      exact h.val i hi
    · subst hi
      rw [List.getD_append_right _ _ _ _ (by rw [h.len]), List.getD_append_right _ _ _ _ le_rfl]
      simpa [h.len] using hv

theorem TabAt.ext {aD : ℤ} {t : ℕ} {m : Mem} {f : ℕ → ℤ} (h : TabAt aD t m f) (b : List ℤ) (X : List ℤ) :
    TabAt aD t ⟨b, m.heap ++ X⟩ f := by
  obtain ⟨a, bb, len, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨a, bb, len, h1, ?_, ?_, ?_, ?_, ?_, h7⟩
  · simp only [List.length_append]; omega
  · rw [gD_lt (by omega), h3]
  · rw [gD_lt (by omega), h4]
  · simp only [List.length_append]; omega
  · intro j hj; rw [gD_lt (by omega), h6 j hj]

theorem HOK.heap {U : List ℕ} {env : List ℤ} {m : Mem} (h : HOK E Y U env m) (b : List ℤ) (X : List ℤ) :
    HOK E Y U env ⟨b, m.heap ++ X⟩ where
  lP := h.lP
  lZ := h.lZ
  lN := h.lN
  ez := h.ez
  prm i hi := by
    obtain ⟨a, h1, h2, h3⟩ := h.prm i hi
    exact ⟨a, h1, by simp only [List.length_append]; omega, by rw [gD_lt h2, h3]⟩
  tz t ht := (h.tz t ht).ext b X
  tn t ht := (h.tn t ht).ext b X


theorem HOK.ext {U : List ℕ} {env : List ℤ} {m : Mem} (h : HOK E Y U env m) (X : List ℤ) :
    HOK E Y U (env ++ X) m where
  lP := by have := h.lP; simp only [List.length_append]; omega
  lZ := by have := h.lZ; simp only [List.length_append]; omega
  lN := by have := h.lN; simp only [List.length_append]; omega
  ez := h.ez
  prm i hi := by rw [gD_lt h.lP]; exact h.prm i hi
  tz t ht := by rw [gD_lt h.lZ]; exact h.tz t ht
  tn t ht := by rw [gD_lt h.lN]; exact h.tn t ht


/-! ### The specification of a continuation-passing value program -/

variable (E Y)

/-- **`P` binds `v`**: it runs the continuation on the environment extended by some values ending
with `v`, works at most `w` before it, and fits whenever `L Z` and the continuation fits. -/
def NSpec (lvs ctx U : List ℕ) (P : ℕ → (ℕ → LProg) → LProg) (v : ℤ) (w : ℕ) (L : ℕ → Prop) : Prop :=
  ∀ (d : ℕ) (K : ℕ → LProg) (env : List ℤ) (m : Mem), env.length = d → LvOK Y lvs ctx env →
    HOK E Y U env m →
    ∃ pre : List ℤ, (P d K).run env m = (K (d + pre.length + 1)).run (env ++ pre ++ [v]) m ∧
      (P d K).work env m ≤ w + (K (d + pre.length + 1)).work (env ++ pre ++ [v]) m ∧
      ∀ Z, L Z → 1 ≤ Z → m.heap.length < 2 ^ Z →
        (K (d + pre.length + 1)).Fits Z (env ++ pre ++ [v]) m → (P d K).Fits Z env m

variable {E Y}

section Comb

variable {lvs ctx U : List ℕ}

theorem NSpec.mono {P : ℕ → (ℕ → LProg) → LProg} {v : ℤ} {w w' : ℕ} {L L' : ℕ → Prop}
    (h : NSpec E Y lvs ctx U P v w L) (hw : w ≤ w') (hL : ∀ Z, L' Z → L Z) :
    NSpec E Y lvs ctx U P v w' L' := by
  intro d K env m hd hl hh
  obtain ⟨pre, h1, h2, h3⟩ := h d K env m hd hl hh
  exact ⟨pre, h1, by omega, fun Z hZ => h3 Z (hL Z hZ)⟩

/-- A leaf: one operation of two atoms. -/
theorem NSpec.leaf (a b : ℕ → Atom) (o : Op) (v : ℤ)
    (hv : ∀ env m, LvOK Y lvs ctx env → HOK E Y U env m → o.app ((a env.length).ev env) ((b env.length).ev env) = v) :
    NSpec E Y lvs ctx U (fun d K => .bind o (a d) (b d) (K (d + 1))) v 1 (fun Z => v.natAbs < 2 ^ Z) := by
  intro d K env m hd hl hh
  subst hd
  refine ⟨[], ?_, ?_, ?_⟩
  · simp only [LProg.run, List.append_nil, List.length_nil, Nat.add_zero, hv env m hl hh]
  · simp only [LProg.work, List.append_nil, List.length_nil, Nat.add_zero, hv env m hl hh]; omega
  · intro Z hZ _ _ hK
    simp only [LProg.Fits, hv env m hl hh]
    exact ⟨hZ, by simpa using hK⟩

theorem NSpec.congr {P : ℕ → (ℕ → LProg) → LProg} {v v' : ℤ} {w : ℕ} {L : ℕ → Prop}
    (h : NSpec E Y lvs ctx U P v w L) (hv : v = v') : NSpec E Y lvs ctx U P v' w L := hv ▸ h

theorem gv_a (env pa pb : List ℤ) (va vb : ℤ) :
    (env ++ pa ++ [va] ++ pb ++ [vb]).getD (env.length + pa.length + 1 - 1) 0 = va := by
  rw [Nat.add_sub_cancel, List.append_assoc, List.append_assoc, List.append_assoc, gD_len,
    gD_len0]; rfl

theorem gv_b (env pa pb : List ℤ) (va vb : ℤ) :
    (env ++ pa ++ [va] ++ pb ++ [vb]).getD (env.length + pa.length + 1 + pb.length + 1 - 1) 0 = vb := by
  have e : env.length + pa.length + 1 + pb.length + 1 - 1 = (env ++ pa ++ [va] ++ pb).length := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [e, gD_len0]; rfl

/-- **A binary operation.** -/
theorem NSpec.bin (o : Op) {Pa Pb : ℕ → (ℕ → LProg) → LProg} {va vb : ℤ} {wa wb : ℕ}
    {La Lb : ℕ → Prop} (hA : NSpec E Y lvs ctx U Pa va wa La) (hB : NSpec E Y lvs ctx U Pb vb wb Lb) :
    NSpec E Y lvs ctx U (binP o Pa Pb) (o.app va vb) (wa + wb + 1)
      (fun Z => La Z ∧ Lb Z ∧ (o.app va vb).natAbs < 2 ^ Z) := by
  intro d K env m hd hl hh
  subst hd
  obtain ⟨pa, ha1, ha2, ha3⟩ := hA env.length
    (fun d1 => Pb d1 (fun d2 => .bind o (.var (d1 - 1)) (.var (d2 - 1)) (K (d2 + 1)))) env m rfl hl hh
  have hd1 : (env ++ pa ++ [va]).length = env.length + pa.length + 1 := by simp; omega
  obtain ⟨pb, hb1, hb2, hb3⟩ := hB (env.length + pa.length + 1)
    (fun d2 => .bind o (.var (env.length + pa.length + 1 - 1)) (.var (d2 - 1)) (K (d2 + 1)))
    (env ++ pa ++ [va]) m hd1 (by rw [List.append_assoc]; exact hl.ext _)
    (by rw [List.append_assoc]; exact hh.ext _)
  have e1 : env.length + (pa ++ [va] ++ pb ++ [vb]).length + 1 =
      env.length + pa.length + 1 + pb.length + 1 + 1 := by simp; omega
  have e2 : env ++ (pa ++ [va] ++ pb ++ [vb]) ++ [o.app va vb] =
      env ++ pa ++ [va] ++ pb ++ [vb] ++ [o.app va vb] := by simp
  refine ⟨pa ++ [va] ++ pb ++ [vb], ?_, ?_, ?_⟩
  · rw [binP, ha1, hb1, e1, e2]
    simp only [LProg.run, Atom.ev]
    rw [gv_a, gv_b]
  · rw [binP, e1, e2]
    refine ha2.trans ?_
    have h3 := hb2
    simp only [LProg.work, Atom.ev] at h3
    rw [gv_a, gv_b] at h3
    omega
  · intro Z hL hZ hm hK
    rw [binP]
    refine ha3 Z hL.1 hZ hm (hb3 Z hL.2.1 hZ hm ?_)
    rw [e1, e2] at hK
    simp only [LProg.Fits, Atom.ev]
    rw [gv_a, gv_b]
    exact ⟨hL.2.2, hK⟩

theorem gv_a' (env pa pb : List ℤ) (va vb : ℤ) (R : List ℤ) :
    (env ++ pa ++ [va] ++ pb ++ [vb] ++ R).getD (env.length + pa.length + 1 - 1) 0 = va := by
  rw [gD_lt (by simp only [List.length_append, List.length_singleton]; omega), gv_a]

theorem len5 (env pa pb : List ℤ) (va vb : ℤ) :
    (env ++ pa ++ [va] ++ pb ++ [vb]).length = env.length + pa.length + 1 + pb.length + 1 := by
  simp; omega

/-- **The minimum.** -/
theorem NSpec.min {Pa Pb : ℕ → (ℕ → LProg) → LProg} {va vb : ℤ} {wa wb : ℕ}
    {La Lb : ℕ → Prop} (hA : NSpec E Y lvs ctx U Pa va wa La) (hB : NSpec E Y lvs ctx U Pb vb wb Lb) :
    NSpec E Y lvs ctx U (minP Pa Pb) (va - max (va - vb) 0) (wa + wb + 2)
      (fun Z => La Z ∧ Lb Z ∧ (max (va - vb) 0).natAbs < 2 ^ Z ∧ (va - max (va - vb) 0).natAbs < 2 ^ Z) := by
  intro d K env m hd hl hh
  subst hd
  obtain ⟨pa, ha1, ha2, ha3⟩ := hA env.length
    (fun d1 => Pb d1 (fun d2 => .bind .monus (.var (d1 - 1)) (.var (d2 - 1))
      (.bind .sub (.var (d1 - 1)) (.var d2) (K (d2 + 2))))) env m rfl hl hh
  have hd1 : (env ++ pa ++ [va]).length = env.length + pa.length + 1 := by simp; omega
  obtain ⟨pb, hb1, hb2, hb3⟩ := hB (env.length + pa.length + 1)
    (fun d2 => .bind .monus (.var (env.length + pa.length + 1 - 1)) (.var (d2 - 1))
      (.bind .sub (.var (env.length + pa.length + 1 - 1)) (.var d2) (K (d2 + 2))))
    (env ++ pa ++ [va]) m hd1 (by rw [List.append_assoc]; exact hl.ext _)
    (by rw [List.append_assoc]; exact hh.ext _)
  have e1 : env.length + (pa ++ [va] ++ pb ++ [vb] ++ [max (va - vb) 0]).length + 1 =
      env.length + pa.length + 1 + pb.length + 1 + 2 := by simp; omega
  have e2 : env ++ (pa ++ [va] ++ pb ++ [vb] ++ [max (va - vb) 0]) ++ [va - max (va - vb) 0] =
      env ++ pa ++ [va] ++ pb ++ [vb] ++ [max (va - vb) 0] ++ [va - max (va - vb) 0] := by simp
  have g3 : (env ++ pa ++ [va] ++ pb ++ [vb] ++ [max (va - vb) 0]).getD
      (env.length + pa.length + 1 + pb.length + 1) 0 = max (va - vb) 0 := by
    rw [← len5 env pa pb va vb, gD_len0]; rfl
  refine ⟨pa ++ [va] ++ pb ++ [vb] ++ [max (va - vb) 0], ?_, ?_, ?_⟩
  · rw [minP, ha1, hb1, e1, e2]
    simp only [LProg.run, Atom.ev, Op.app]
    rw [gv_a, gv_b, gv_a', g3]
  · rw [minP, e1, e2]
    refine ha2.trans ?_
    have h3 := hb2
    simp only [LProg.work, Atom.ev, Op.app] at h3
    rw [gv_a, gv_b, gv_a', g3] at h3
    omega
  · intro Z hL hZ hm hK
    rw [minP]
    refine ha3 Z hL.1 hZ hm (hb3 Z hL.2.1 hZ hm ?_)
    rw [e1, e2] at hK
    simp only [LProg.Fits, Atom.ev, Op.app]
    rw [gv_a, gv_b, gv_a', g3]
    exact ⟨hL.2.2.1, hL.2.2.2, hK⟩

/-- **A conditional.** -/
theorem NSpec.ite (o : Op) {Px Py Pa Pb : ℕ → (ℕ → LProg) → LProg} {vx vy va vb : ℤ}
    {wx wy wa wb : ℕ} {Lx Ly La Lb : ℕ → Prop} (hX : NSpec E Y lvs ctx U Px vx wx Lx)
    (hY : NSpec E Y lvs ctx U Py vy wy Ly) (hA : NSpec E Y lvs ctx U Pa va wa La)
    (hB : NSpec E Y lvs ctx U Pb vb wb Lb) (ho : (o.app vx vy).natAbs ≤ 1) :
    NSpec E Y lvs ctx U (iteP o Px Py Pa Pb) (if o.app vx vy ≠ 0 then va else vb) (wx + wy + wa + wb + 2)
      (fun Z => Lx Z ∧ Ly Z ∧ La Z ∧ Lb Z) := by
  intro d K env m hd hl hh
  subst hd
  obtain ⟨px, hx1, hx2, hx3⟩ := hX env.length
    (fun d1 => Py d1 (fun d2 => .bind o (.var (d1 - 1)) (.var (d2 - 1))
      (.ite (.var d2) (Pa (d2 + 1) K) (Pb (d2 + 1) K)))) env m rfl hl hh
  have hd1 : (env ++ px ++ [vx]).length = env.length + px.length + 1 := by simp; omega
  obtain ⟨py, hy1, hy2, hy3⟩ := hY (env.length + px.length + 1)
    (fun d2 => .bind o (.var (env.length + px.length + 1 - 1)) (.var (d2 - 1))
      (.ite (.var d2) (Pa (d2 + 1) K) (Pb (d2 + 1) K)))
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
  have runI : ∀ K' : LProg, ((LProg.bind o (.var (env.length + px.length + 1 - 1))
      (.var (env.length + px.length + 1 + py.length + 1 - 1)) K').run
        (env ++ px ++ [vx] ++ py ++ [vy]) m) = K'.run env3 m := by
    intro K'; simp only [LProg.run, Atom.ev]; rw [gv_a, gv_b]
  have workI : ∀ K' : LProg, ((LProg.bind o (.var (env.length + px.length + 1 - 1))
      (.var (env.length + px.length + 1 + py.length + 1 - 1)) K').work
        (env ++ px ++ [vx] ++ py ++ [vy]) m) = 1 + K'.work env3 m := by
    intro K'; simp only [LProg.work, Atom.ev]; rw [gv_a, gv_b]
  have fitsI : ∀ (K' : LProg) (Z : ℕ), (o.app vx vy).natAbs < 2 ^ Z → K'.Fits Z env3 m →
      ((LProg.bind o (.var (env.length + px.length + 1 - 1))
        (.var (env.length + px.length + 1 + py.length + 1 - 1)) K').Fits Z
          (env ++ px ++ [vx] ++ py ++ [vy]) m) := by
    intro K' Z h1 h2; simp only [LProg.Fits, Atom.ev]; rw [gv_a, gv_b]; exact ⟨h1, h2⟩
  by_cases hc : o.app vx vy ≠ 0
  · obtain ⟨pa, ha1, ha2, ha3⟩ := hA (env.length + px.length + 1 + py.length + 1 + 1) K env3 m hd3 hl3 hh3
    have e1 : env.length + (px ++ [vx] ++ py ++ [vy] ++ [o.app vx vy] ++ pa).length + 1 =
        env.length + px.length + 1 + py.length + 1 + 1 + pa.length + 1 := by simp; omega
    have e2 : env ++ (px ++ [vx] ++ py ++ [vy] ++ [o.app vx vy] ++ pa) ++ [if o.app vx vy ≠ 0 then va else vb] =
        env3 ++ pa ++ [va] := by rw [ite_eq_left hc, henv3]; simp
    refine ⟨px ++ [vx] ++ py ++ [vy] ++ [o.app vx vy] ++ pa, ?_, ?_, ?_⟩
    · rw [iteP, hx1, hy1, runI, e1, e2, ← ha1]
      simp only [LProg.run, Atom.ev, g3, ite_eq_left hc]
    · rw [iteP, e1, e2]
      refine hx2.trans ?_
      have h3 := hy2
      rw [workI] at h3
      simp only [LProg.work, Atom.ev, g3, ite_eq_left hc] at h3
      omega
    · intro Z hL hZ hm hK
      rw [iteP]
      refine hx3 Z hL.1 hZ hm (hy3 Z hL.2.1 hZ hm (fitsI _ Z
        (lt_of_le_of_lt ho (Nat.one_lt_two_pow (by omega))) ?_))
      rw [e1, e2] at hK
      simp only [LProg.Fits, Atom.ev, g3, ite_eq_left hc]
      exact ha3 Z hL.2.2.1 hZ hm hK
  · obtain ⟨pb, hb1, hb2, hb3⟩ := hB (env.length + px.length + 1 + py.length + 1 + 1) K env3 m hd3 hl3 hh3
    have e1 : env.length + (px ++ [vx] ++ py ++ [vy] ++ [o.app vx vy] ++ pb).length + 1 =
        env.length + px.length + 1 + py.length + 1 + 1 + pb.length + 1 := by simp; omega
    have e2 : env ++ (px ++ [vx] ++ py ++ [vy] ++ [o.app vx vy] ++ pb) ++ [if o.app vx vy ≠ 0 then va else vb] =
        env3 ++ pb ++ [vb] := by rw [ite_eq_right hc, henv3]; simp
    refine ⟨px ++ [vx] ++ py ++ [vy] ++ [o.app vx vy] ++ pb, ?_, ?_, ?_⟩
    · rw [iteP, hx1, hy1, runI, e1, e2, ← hb1]
      simp only [LProg.run, Atom.ev, g3, ite_eq_right hc]
    · rw [iteP, e1, e2]
      refine hx2.trans ?_
      have h3 := hy2
      rw [workI] at h3
      simp only [LProg.work, Atom.ev, g3, ite_eq_right hc] at h3
      omega
    · intro Z hL hZ hm hK
      rw [iteP]
      refine hx3 Z hL.1 hZ hm (hy3 Z hL.2.1 hZ hm (fitsI _ Z
        (lt_of_le_of_lt ho (Nat.one_lt_two_pow (by omega))) ?_))
      rw [e1, e2] at hK
      simp only [LProg.Fits, Atom.ev, g3, ite_eq_right hc]
      exact hb3 Z hL.2.2.2 hZ hm hK

theorem toNat_add (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

/-- **A table read** (`cTab`), the index `n` at the last level. -/
theorem cTab_spec (lD t : ℕ) (K : ℕ → LProg) (env1 : List ℤ) (m : Mem) (n : ℕ) (f : ℕ → ℤ)
    (h1 : 1 ≤ env1.length) (hn : env1.getD (env1.length - 1) 0 = n) (hlD : lD < env1.length)
    (hT : TabAt (env1.getD lD 0) t m f) :
    ∃ ext : List ℤ, (cTab lD t env1.length K).run env1 m =
        (K (env1.length + ext.length + 1)).run (env1 ++ ext ++ [f n]) m ∧
      (cTab lD t env1.length K).work env1 m ≤
        11 + (K (env1.length + ext.length + 1)).work (env1 ++ ext ++ [f n]) m ∧
      ∀ Z, 1 ≤ Z → m.heap.length < 2 ^ Z →
        (K (env1.length + ext.length + 1)).Fits Z (env1 ++ ext ++ [f n]) m →
          (cTab lD t env1.length K).Fits Z env1 m := by
  obtain ⟨a, b, len, ha, hal, hb, hlen, hbl, hv, h0⟩ := hT
  have hn' : ∀ R : List ℤ, (env1 ++ R).getD (env1.length - 1) 0 = n := fun R => by
    rw [gD_lt (by omega), hn]
  have hlD' : ∀ R : List ℤ, (env1 ++ R).getD lD 0 = a := fun R => by rw [gD_lt hlD, ha]
  have hA1 : ((a : ℤ) + ((2 * t : ℕ) : ℤ)).toNat = a + 2 * t := toNat_add _ _
  have hA2 : ((a : ℤ) + ((2 * t + 1 : ℕ) : ℤ)).toNat = a + 2 * t + 1 := toNat_add _ _
  have hab : ∀ x y : ℕ, ((x : ℤ) + (y : ℤ)).natAbs = x + y := fun x y => by omega
  have hlen' : m.heap.getD (a + (2 * t + 1)) 0 = len := by rw [← Nat.add_assoc]; exact hlen
  by_cases hc : n < len
  · have hc' : (n : ℤ) < (len : ℤ) := by exact_mod_cast hc
    have hB : ((b : ℤ) + (n : ℤ)).toNat = b + n := toNat_add _ _
    refine ⟨[(a : ℤ) + ((2 * t : ℕ) : ℤ), (b : ℤ), (a : ℤ) + ((2 * t + 1 : ℕ) : ℤ), (len : ℤ), 1,
      (b : ℤ) + (n : ℤ)], ?_, ?_, ?_⟩
    · simp only [cTab, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append,
        List.nil_append, gD_len, gD_len0, hn', hlD', ha, List.getD_cons_succ,
        List.getD_cons_zero, hA1, hA2, hb, hlen', hc', ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
        hB, hv n hc, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd]
    · simp only [cTab, LProg.work, Atom.ev, Op.app, List.append_assoc, List.cons_append,
        List.nil_append, gD_len, gD_len0, hn', hlD', ha, List.getD_cons_succ,
        List.getD_cons_zero, hA1, hA2, hb, hlen', hc', ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
        hB, hv n hc, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd]
      omega
    · intro Z hZ hm hK
      simp only [cTab, LProg.Fits, Atom.ev, Op.app, List.append_assoc, List.cons_append,
        List.nil_append, gD_len, gD_len0, hn', hlD', ha, List.getD_cons_succ,
        List.getD_cons_zero, hA1, hA2, hb, hlen', hc', ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
        hB, hv n hc, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd, hab] at hK ⊢
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      refine ⟨by omega, by omega, by omega, by omega, by simp; omega, by omega, by omega, hK⟩
  · have hc' : ¬ (n : ℤ) < (len : ℤ) := by exact_mod_cast hc
    have hf : f n = 0 := h0 n (by omega)
    refine ⟨[(a : ℤ) + ((2 * t : ℕ) : ℤ), (b : ℤ), (a : ℤ) + ((2 * t + 1 : ℕ) : ℤ), (len : ℤ), 0],
      ?_, ?_, ?_⟩
    · simp only [cTab, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append,
        List.nil_append, gD_len, gD_len0, hn', hlD', ha, List.getD_cons_succ,
        List.getD_cons_zero, hA1, hA2, hb, hlen', hc', ↓reduceIte, ne_eq, not_true_eq_false,
        List.length_cons, List.length_nil, hf, add_zero, Nat.add_assoc, Nat.reduceAdd]
    · simp only [cTab, LProg.work, Atom.ev, Op.app, List.append_assoc, List.cons_append,
        List.nil_append, gD_len, gD_len0, hn', hlD', ha, List.getD_cons_succ,
        List.getD_cons_zero, hA1, hA2, hb, hlen', hc', ↓reduceIte, ne_eq, not_true_eq_false,
        List.length_cons, List.length_nil, hf, add_zero, Nat.add_assoc, Nat.reduceAdd]
      omega
    · intro Z hZ hm hK
      simp only [cTab, LProg.Fits, Atom.ev, Op.app, List.append_assoc, List.cons_append,
        List.nil_append, gD_len, gD_len0, hn', hlD', ha, List.getD_cons_succ,
        List.getD_cons_zero, hA1, hA2, hb, hlen', hc', ↓reduceIte, ne_eq, not_true_eq_false,
        List.length_cons, List.length_nil, hf, add_zero, Nat.add_assoc, Nat.reduceAdd, hab] at hK ⊢
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      refine ⟨by omega, by omega, by omega, by omega, by simp, by simp, hK⟩

/-- **A table read** after the index. -/
theorem NSpec.tab (lD t : ℕ) (f : ℕ → ℤ) {Pi : ℕ → (ℕ → LProg) → LProg} {n : ℕ} {wi : ℕ}
    {Li : ℕ → Prop} (hI : NSpec E Y lvs ctx U Pi (n : ℤ) wi Li)
    (hT : ∀ env m, HOK E Y U env m → lD < env.length ∧ TabAt (env.getD lD 0) t m f) :
    NSpec E Y lvs ctx U (fun d K => Pi d (fun d1 => cTab lD t d1 K)) (f n) (wi + 11) Li := by
  intro d K env m hd hl hh
  subst hd
  obtain ⟨pi, h1, h2, h3⟩ := hI env.length (fun d1 => cTab lD t d1 K) env m rfl hl hh
  obtain ⟨hlD, hT'⟩ := hT env m hh
  have hd1 : (env ++ pi ++ [(n : ℤ)]).length = env.length + pi.length + 1 := by simp; omega
  have hn : (env ++ pi ++ [(n : ℤ)]).getD ((env ++ pi ++ [(n : ℤ)]).length - 1) 0 = n := by
    rw [hd1, Nat.add_sub_cancel, List.append_assoc, gD_len, gD_len0]; rfl
  have hT1 : TabAt ((env ++ pi ++ [(n : ℤ)]).getD lD 0) t m f := by
    rw [List.append_assoc, gD_lt hlD]; exact hT'
  obtain ⟨ext, c1, c2, c3⟩ := cTab_spec lD t K (env ++ pi ++ [(n : ℤ)]) m n f (by rw [hd1]; omega) hn
    (by rw [hd1]; omega) hT1
  rw [hd1] at c1 c2 c3
  have e1 : env.length + (pi ++ [(n : ℤ)] ++ ext).length + 1 = env.length + pi.length + 1 + ext.length + 1 := by
    simp; omega
  have e2 : env ++ (pi ++ [(n : ℤ)] ++ ext) ++ [f n] = env ++ pi ++ [(n : ℤ)] ++ ext ++ [f n] := by simp
  refine ⟨pi ++ [(n : ℤ)] ++ ext, ?_, ?_, ?_⟩
  · rw [h1, c1, e1, e2]
  · rw [e1, e2]; exact h2.trans (by omega)
  · intro Z hL hZ hm hK
    rw [e1, e2] at hK
    exact h3 Z hL hZ hm (c3 Z hZ hm hK)

/-- **A parameter read.** -/
theorem NSpec.prm (i : ℕ) (hi : 3 * i ∈ U) :
    NSpec E Y lvs ctx U (fun d K => .bind .add (.var Y.lP) (.lit i) (.hget (.var d) (K (d + 2))))
      (E.en i) 3 (fun _ => True) := by
  intro d K env m hd hl hh
  subst hd
  obtain ⟨a, ha, hal, hv⟩ := hh.prm i hi
  have hA : ((a : ℤ) + (i : ℤ)).toNat = a + i := toNat_add _ _
  refine ⟨[(a : ℤ) + (i : ℤ)], ?_, ?_, ?_⟩
  · simp only [LProg.run, Atom.ev, Op.app, ha, gD_len0, List.getD_cons_zero, hA, hv,
      List.length_cons, List.length_nil, List.append_assoc, List.singleton_append]
  · simp only [LProg.work, Atom.ev, Op.app, ha, gD_len0, List.getD_cons_zero, hA, hv,
      List.length_cons, List.length_nil, List.append_assoc, List.singleton_append, Nat.zero_add,
      Nat.add_assoc, Nat.reduceAdd]
    omega
  · intro Z _ _ hm hK
    simp only [LProg.Fits, Atom.ev, Op.app, ha, gD_len0, List.getD_cons_zero, hA, hv,
      List.length_cons, List.length_nil, List.append_assoc, List.singleton_append] at hK ⊢
    exact ⟨by omega, by omega, hK⟩

end Comb

/-! ### Natural and integer expressions -/

theorem cmpOp_app (c : Cmp) (x y : ℕ) :
    (cmpOp c).app (x : ℤ) (y : ℤ) = if c.test x y then 1 else 0 := by
  cases c <;> simp [cmpOp, Op.app, Cmp.test]

theorem cmpOp_abs (c : Cmp) (x y : ℕ) : ((cmpOp c).app (x : ℤ) (y : ℤ)).natAbs ≤ 1 := by
  rw [cmpOp_app]; split_ifs <;> simp

theorem cmpOp_sel {α : Type} (c : Cmp) (x y : ℕ) (a b : α) :
    (if (cmpOp c).app (x : ℤ) (y : ℤ) ≠ 0 then a else b) = c.sel x y a b := by
  rw [cmpOp_app, Cmp.sel]; split_ifs <;> simp_all

variable (E Y) in
/-- **The compiled natural-number expression binds its value.** -/
theorem cN_spec (lvs ctx U : List ℕ) : ∀ e : NE, usN e ⊆ U →
    NSpec E Y lvs ctx U (cN Y lvs e) (e.eval E ctx : ℤ) (12 * ndN e) (fun Z => NE.Lt E ctx Z e)
  | .lit k, _ => by
    refine (NSpec.leaf (fun _ => .lit k) (fun _ => .lit 0) .add _ ?_).mono (by simp [ndN])
      (fun Z h => by simpa [NE.Lt, NE.eval] using h)
    intro _ _ _ _; simp [Atom.ev, Op.app, NE.eval]
  | .prm i, hU => by
    refine (NSpec.prm i (hU (by simp [usN]))).congr (by simp [NE.eval]) |>.mono (by simp [ndN])
      (fun _ _ => trivial)
  | .lv i, _ => by
    refine (NSpec.leaf (fun _ => .var (lvs.getD i Y.l0)) (fun _ => .lit 0) .add _ ?_).mono
      (by simp [ndN]) (fun Z h => by simpa [NE.Lt, NE.eval] using h)
    intro env _ hl _; simp only [Atom.ev, Op.app, NE.eval, add_zero]; exact hl.get i
  | .tab t i, hU => by
    have hI := cN_spec lvs ctx U i (fun x hx => hU (by simp [usN, hx]))
    have hT : ∀ env m, HOK E Y U env m → Y.lN < env.length ∧
        TabAt (env.getD Y.lN 0) t m (fun j => (E.tn t j : ℤ)) :=
      fun env m hh => ⟨hh.lN, hh.tn t (hU (by simp [usN]))⟩
    refine (NSpec.tab Y.lN t _ hI hT).mono (by simp [ndN]; omega) (fun Z h => h.1)
  | .add a b, hU => by
    have hA := cN_spec lvs ctx U a (fun x hx => hU (by simp [usN, hx]))
    have hB := cN_spec lvs ctx U b (fun x hx => hU (by simp [usN, hx]))
    have hv : Op.app .add ((a.eval E ctx : ℕ) : ℤ) ((b.eval E ctx : ℕ) : ℤ) =
        ((a.eval E ctx + b.eval E ctx : ℕ) : ℤ) := by simp [Op.app]
    refine ((NSpec.bin .add hA hB).congr hv).mono (by simp [ndN]; omega)
      (fun Z h => ⟨h.1, h.2.1, by rw [hv, Int.natAbs_natCast]; exact h.2.2⟩)
  | .sub a b, hU => by
    have hA := cN_spec lvs ctx U a (fun x hx => hU (by simp [usN, hx]))
    have hB := cN_spec lvs ctx U b (fun x hx => hU (by simp [usN, hx]))
    have hv : Op.app .monus ((a.eval E ctx : ℕ) : ℤ) ((b.eval E ctx : ℕ) : ℤ) =
        ((NE.eval E ctx (.sub a b) : ℕ) : ℤ) := by simp only [Op.app, NE.eval]; omega
    refine ((NSpec.bin .monus hA hB).congr hv).mono (by simp [ndN]; omega)
      (fun Z h => ⟨h.1, h.2.1, by rw [hv, Int.natAbs_natCast]; exact h.2.2⟩)
  | .mul a b, hU => by
    have hA := cN_spec lvs ctx U a (fun x hx => hU (by simp [usN, hx]))
    have hB := cN_spec lvs ctx U b (fun x hx => hU (by simp [usN, hx]))
    have hv : Op.app .mul ((a.eval E ctx : ℕ) : ℤ) ((b.eval E ctx : ℕ) : ℤ) =
        ((a.eval E ctx * b.eval E ctx : ℕ) : ℤ) := by simp [Op.app]
    refine ((NSpec.bin .mul hA hB).congr hv).mono (by simp [ndN]; omega)
      (fun Z h => ⟨h.1, h.2.1, by rw [hv, Int.natAbs_natCast]; exact h.2.2⟩)
  | .div a b, hU => by
    have hA := cN_spec lvs ctx U a (fun x hx => hU (by simp [usN, hx]))
    have hB := cN_spec lvs ctx U b (fun x hx => hU (by simp [usN, hx]))
    have hv : Op.app .div ((a.eval E ctx : ℕ) : ℤ) ((b.eval E ctx : ℕ) : ℤ) =
        ((NE.eval E ctx (.div a b) : ℕ) : ℤ) := by simp [Op.app, NE.eval]
    refine ((NSpec.bin .div hA hB).congr hv).mono (by simp [ndN]; omega)
      (fun Z h => ⟨h.1, h.2.1, by rw [hv, Int.natAbs_natCast]; exact h.2.2⟩)
  | .mod a b, hU => by
    have hA := cN_spec lvs ctx U a (fun x hx => hU (by simp [usN, hx]))
    have hB := cN_spec lvs ctx U b (fun x hx => hU (by simp [usN, hx]))
    have hv : Op.app .mod ((a.eval E ctx : ℕ) : ℤ) ((b.eval E ctx : ℕ) : ℤ) =
        ((NE.eval E ctx (.mod a b) : ℕ) : ℤ) := by simp [Op.app, NE.eval]
    refine ((NSpec.bin .mod hA hB).congr hv).mono (by simp [ndN]; omega)
      (fun Z h => ⟨h.1, h.2.1, by rw [hv, Int.natAbs_natCast]; exact h.2.2⟩)
  | .min a b, hU => by
    have hA := cN_spec lvs ctx U a (fun x hx => hU (by simp [usN, hx]))
    have hB := cN_spec lvs ctx U b (fun x hx => hU (by simp [usN, hx]))
    have hv : ((a.eval E ctx : ℕ) : ℤ) - max (((a.eval E ctx : ℕ) : ℤ) - ((b.eval E ctx : ℕ) : ℤ)) 0 =
        ((NE.eval E ctx (.min a b) : ℕ) : ℤ) := by simp only [NE.eval]; omega
    refine ((NSpec.min hA hB).congr hv).mono (by simp [ndN]; omega)
      (fun Z h => ⟨h.1, h.2.1, ?_, by rw [hv, Int.natAbs_natCast]; exact h.2.2⟩)
    have h1 := NE.lt_root h.1
    have h2 : (max (((a.eval E ctx : ℕ) : ℤ) - ((b.eval E ctx : ℕ) : ℤ)) 0).natAbs ≤ a.eval E ctx := by
      omega
    omega
  | .ite c x y a b, hU => by
    have hX := cN_spec lvs ctx U x (fun z hz => hU (by simp [usN, hz]))
    have hY := cN_spec lvs ctx U y (fun z hz => hU (by simp [usN, hz]))
    have hA := cN_spec lvs ctx U a (fun z hz => hU (by simp [usN, hz]))
    have hB := cN_spec lvs ctx U b (fun z hz => hU (by simp [usN, hz]))
    have hv : (if (cmpOp c).app ((x.eval E ctx : ℕ) : ℤ) ((y.eval E ctx : ℕ) : ℤ) ≠ 0 then
        ((a.eval E ctx : ℕ) : ℤ) else ((b.eval E ctx : ℕ) : ℤ)) = ((NE.eval E ctx (.ite c x y a b) : ℕ) : ℤ) := by
      rw [cmpOp_sel, NE.eval, Cmp.sel, Cmp.sel]; split_ifs <;> rfl
    exact ((NSpec.ite (cmpOp c) hX hY hA hB (cmpOp_abs c _ _)).congr hv).mono (by simp [ndN]; omega)
      (fun Z h => h)

variable (E Y) in
/-- **The compiled integer expression binds its value.** -/
theorem cZ_spec (lvs ctx U : List ℕ) : ∀ z : ZE, usZ z ⊆ U →
    NSpec E Y lvs ctx U (cZ Y lvs z) (z.eval E ctx) (12 * ndZ z) (fun Z => ZE.Lt E ctx Z z)
  | .ofN a, hU => (cN_spec E Y lvs ctx U a hU).mono (by simp [ndZ]) (fun Z h => h)
  | .prm i, _ => by
    refine (NSpec.leaf (fun _ => .lit 0) (fun _ => .lit 0) .add (ZE.eval E ctx (.prm i)) ?_).mono
      (by simp [ndZ]) (fun Z h => h)
    intro _ _ _ hh; simp [Atom.ev, Op.app, ZE.eval, hh.ez i]
  | .tab t i, hU => by
    have hI := cN_spec E Y lvs ctx U i (fun x hx => hU (by simp [usZ, hx]))
    have hT : ∀ env m, HOK E Y U env m → Y.lZ < env.length ∧ TabAt (env.getD Y.lZ 0) t m (E.tz t) :=
      fun env m hh => ⟨hh.lZ, hh.tz t (hU (by simp [usZ]))⟩
    exact (NSpec.tab Y.lZ t _ hI hT).mono (by simp [ndZ]; omega) (fun Z h => h.1)
  | .add a b, hU => by
    have hA := cZ_spec lvs ctx U a (fun x hx => hU (by simp [usZ, hx]))
    have hB := cZ_spec lvs ctx U b (fun x hx => hU (by simp [usZ, hx]))
    exact ((NSpec.bin .add hA hB).congr (by simp [Op.app, ZE.eval])).mono (by simp [ndZ]; omega)
      (fun Z h => ⟨h.1, h.2.1, by simpa [Op.app] using h.2.2⟩)
  | .sub a b, hU => by
    have hA := cZ_spec lvs ctx U a (fun x hx => hU (by simp [usZ, hx]))
    have hB := cZ_spec lvs ctx U b (fun x hx => hU (by simp [usZ, hx]))
    exact ((NSpec.bin .sub hA hB).congr (by simp [Op.app, ZE.eval])).mono (by simp [ndZ]; omega)
      (fun Z h => ⟨h.1, h.2.1, by simpa [Op.app] using h.2.2⟩)
  | .mul a b, hU => by
    have hA := cZ_spec lvs ctx U a (fun x hx => hU (by simp [usZ, hx]))
    have hB := cZ_spec lvs ctx U b (fun x hx => hU (by simp [usZ, hx]))
    exact ((NSpec.bin .mul hA hB).congr (by simp [Op.app, ZE.eval])).mono (by simp [ndZ]; omega)
      (fun Z h => ⟨h.1, h.2.1, by simpa [Op.app] using h.2.2⟩)
  | .ite c x y a b, hU => by
    have hX := cN_spec E Y lvs ctx U x (fun z hz => hU (by simp [usZ, hz]))
    have hY := cN_spec E Y lvs ctx U y (fun z hz => hU (by simp [usZ, hz]))
    have hA := cZ_spec lvs ctx U a (fun z hz => hU (by simp [usZ, hz]))
    have hB := cZ_spec lvs ctx U b (fun z hz => hU (by simp [usZ, hz]))
    have hv : (if (cmpOp c).app ((x.eval E ctx : ℕ) : ℤ) ((y.eval E ctx : ℕ) : ℤ) ≠ 0 then
        a.eval E ctx else b.eval E ctx) = ZE.eval E ctx (.ite c x y a b) := by
      rw [cmpOp_sel, ZE.eval]
    exact ((NSpec.ite (cmpOp c) hX hY hA hB (cmpOp_abs c _ _)).congr hv).mono (by simp [ndZ]; omega)
      (fun Z h => h)


end TC

end LP

end IBC

end LinearQuerySynthesis
