import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Arith1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenV2L
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Top

set_option autoImplicit false

/-! # The composition at the index width, machinery -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-! ### Width monotonicity -/

theorem pow_mono' {Z Z' : ℕ} (h : Z ≤ Z') : 2 ^ Z ≤ 2 ^ Z'  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1y.two_pow_le, *]



theorem reLtV_mono {E : Env} {Zs Zb Zs' Zb' : ℕ} (hs : Zs ≤ Zs') (hb : Zb ≤ Zb') :
    ∀ (ctx : List ℕ) (t : RT.RE), reLtV E Zs Zb ctx t → reLtV E Zs' Zb' ctx t
  | _, .var _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | _, .cst _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' hb) h
  | ctx, .add x y, h => ⟨reLtV_mono hs hb ctx x h.1, reLtV_mono hs hb ctx y h.2⟩
  | ctx, .sub x y, h => ⟨reLtV_mono hs hb ctx x h.1, reLtV_mono hs hb ctx y h.2⟩
  | ctx, .mul x y, h => ⟨reLtV_mono hs hb ctx x h.1, reLtV_mono hs hb ctx y h.2⟩
  | ctx, .sar x _, h => ⟨reLtV_mono hs hb ctx x h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2⟩
  | _, .sumE _ t, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, fun r hr => reLtV_mono hs hb _ t (h.2 r hr)⟩
  | _, .sumF _ t, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, fun r hr => reLtV_mono hs hb _ t (h.2 r hr)⟩
  | ctx, .ite _ _ _ a b, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.1,
      reLtV_mono hs hb ctx a h.2.2.1, reLtV_mono hs hb ctx b h.2.2.2⟩
  | _, .letN _ t, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, reLtV_mono hs hb _ t h.2⟩

theorem xtLtV_mono {E : Env} {Zs Zb Zs' Zb' : ℕ} (hs : Zs ≤ Zs') (hb : Zb ≤ Zb') :
    ∀ (ctx : List ℕ) (t : RT.XT), xtLtV E Zs Zb ctx t → xtLtV E Zs' Zb' ctx t
  | ctx, .e t, h => reLtV_mono hs hb ctx t h
  | _, .div _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2⟩
  | _, .sqrt _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | ctx, .ite _ _ _ a b, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.1,
      xtLtV_mono hs hb ctx a h.2.2.1, xtLtV_mono hs hb ctx b h.2.2.2⟩

theorem xpLtV_mono {E : Env} {Zs Zb Zs' Zb' : ℕ} (hs : Zs ≤ Zs') (hb : Zb ≤ Zb') :
    ∀ (ctx : List ℕ) (q : RT.XP), xpLtV E Zs Zb ctx q → xpLtV E Zs' Zb' ctx q
  | _, .nil, _ => trivial
  | ctx, .one t, h => xtLtV_mono hs hb ctx t h
  | ctx, .app p q, h => ⟨xpLtV_mono hs hb ctx p h.1, xpLtV_mono hs hb ctx q h.2⟩
  | _, .ofFn _ t, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, fun u hu => xtLtV_mono hs hb _ t (h.2 u hu)⟩
  | _, .loop _ q, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, fun u hu => xpLtV_mono hs hb _ q (h.2 u hu)⟩
  | _, .letN _ q, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, xpLtV_mono hs hb _ q h.2⟩

/-! ### The wide-constant count -/




theorem reBg_zero {E : Env} {Zs Zb : ℕ} (h : Zb ≤ Zs) :
    ∀ (ctx : List ℕ) (t : RT.RE), reLtV E Zs Zb ctx t → reBg E Zs ctx t = 0
  | _, .var _, _ => by simp only [reBg]
  | ctx, .cst z, hz => by
    have hz' := _root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' h) hz
    simp only [reBg, hz', ↓reduceIte]
  | ctx, .add x y, hh => by simp only [reBg, reBg_zero h ctx x hh.1, reBg_zero h ctx y hh.2]
  | ctx, .sub x y, hh => by simp only [reBg, reBg_zero h ctx x hh.1, reBg_zero h ctx y hh.2]
  | ctx, .mul x y, hh => by simp only [reBg, reBg_zero h ctx x hh.1, reBg_zero h ctx y hh.2]
  | ctx, .sar x _, hh => by simp only [reBg]; exact reBg_zero h ctx x hh.1
  | ctx, .sumE _ t, hh => by
    simp only [reBg]
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact reBg_zero h _ t (hh.2 r (List.mem_range.1 hr))
  | ctx, .sumF _ t, hh => by
    simp only [reBg]
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact reBg_zero h _ t (hh.2 r (List.mem_range.1 hr))
  | ctx, .ite c x y a b, hh => by
    simp only [reBg]
    split
    · exact reBg_zero h ctx a hh.2.2.1
    · exact reBg_zero h ctx b hh.2.2.2
  | _, .letN _ t, hh => by simp only [reBg]; exact reBg_zero h _ t hh.2

theorem xtBg_zero {E : Env} {Zs Zb : ℕ} (h : Zb ≤ Zs) :
    ∀ (ctx : List ℕ) (t : RT.XT), xtLtV E Zs Zb ctx t → xtBg E Zs ctx t = 0
  | ctx, .e t, hh => by simp only [xtBg]; exact reBg_zero h ctx t hh
  | _, .div _ _, _ => by simp only [xtBg]
  | _, .sqrt _, _ => by simp only [xtBg]
  | ctx, .ite c x y a b, hh => by
    simp only [xtBg]
    split
    · exact xtBg_zero h ctx a hh.2.2.1
    · exact xtBg_zero h ctx b hh.2.2.2

/-- **No wide constant once the wide width is at most the index width.** -/
theorem xpBg_zero {E : Env} {Zs Zb : ℕ} (h : Zb ≤ Zs) :
    ∀ (ctx : List ℕ) (q : RT.XP), xpLtV E Zs Zb ctx q → xpBg E Zs ctx q = 0
  | _, .nil, _ => by simp only [xpBg]
  | ctx, .one t, hh => by simp only [xpBg]; exact xtBg_zero h ctx t hh
  | ctx, .app p q, hh => by simp only [xpBg, xpBg_zero h ctx p hh.1, xpBg_zero h ctx q hh.2]
  | _, .ofFn _ t, hh => by
    simp only [xpBg]
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    exact xtBg_zero h _ t (hh.2 u (List.mem_range.1 hu))
  | _, .loop _ q, hh => by
    simp only [xpBg]
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    exact xpBg_zero h _ q (hh.2 u (List.mem_range.1 hu))
  | _, .letN _ q, hh => by simp only [xpBg]; exact xpBg_zero h _ q hh.2

/-! ### The compile state without `2^W`, and the cost of steps -/

/--
 **The compile state `σ = (k, R, vm, t, nv)` at base `b`** without the register `b + 4`: `Enc`
less its conjunct `s.reg (b + 4) = 2 ^ W` (`F1bV` has no such register).
-/
def EncV (b W z0 z1 : ℕ) (σ : CSt) (s : St) : Prop :=
  s.reg b = σ.1 ∧ s.reg (b + 1) = W ∧ s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧
    s.reg (b + 5) = σ.2.2.2.1 ∧ s.reg (b + 6) = σ.2.2.2.2 ∧ Rows s W σ.2.2.2.2 σ.2.1 ∧
    ∀ i, s.arr 2 i = (σ.2.2.1 i : ℤ) - i

/-- **The counted cost and traffic of two-width steps at multipliers**: per step the counted cost of `stepV`,
`(szXP q (ob + 1) + W + 1) m` and the wide constants `szXP q · xpBg E Zs [] q · mb`. -/
noncomputable def stepsCostMV (W z0 z1 m Zs mb : ℕ) : List Step → CSt → ℕ
  | [], _ => 0
  | st :: l, σ =>
    (stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
      (szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) * m + szXP st.1 * xpBg st.2.1 Zs [] st.1 * mb +
      stepsCostMV W z0 z1 m Zs mb l (foldS W z0 z1 [st] σ).2

theorem stepsCostV_eq (W z0 z1 Zs Zb : ℕ) : ∀ (l : List Step) (σ : CSt),
    stepsCostV W z0 z1 Zs Zb l σ = stepsCostMV W z0 z1 (cB Zs) Zs (cB Zb) l σ
  | [], _ => rfl
  | st :: l, σ => by
    simp only [stepsCostV, stepsCostMV]
    rw [stepsCostV_eq W z0 z1 Zs Zb l]

theorem stepsCostMV_mono (W z0 z1 : ℕ) {m m' Zs mb mb' : ℕ} (h : m ≤ m') (hb : mb ≤ mb') :
    ∀ (l : List Step) (σ : CSt), stepsCostMV W z0 z1 m Zs mb l σ ≤ stepsCostMV W z0 z1 m' Zs mb' l σ
  | [], _ => le_rfl
  | st :: l, σ => by
    simp only [stepsCostMV]
    have := stepsCostMV_mono W z0 z1 (Zs := Zs) h hb l (foldS W z0 z1 [st] σ).2
    have := Nat.mul_le_mul_left (szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) h
    have := Nat.mul_le_mul_left (szXP st.1 * xpBg st.2.1 Zs [] st.1) hb
    omega

/-- **Comparison of step costs**: with the traffic multiplier within `a` times, the wide charge per step within
`a` times, and a larger index width, the steps cost at most `a` times. -/
theorem stepsCostMV_le (W z0 z1 : ℕ) {m Zs mb m' Zs' mb' a : ℕ} (ha : 1 ≤ a) (hm : m ≤ a * m') :
    ∀ (l : List Step) (σ : CSt),
      (∀ st ∈ l, szXP st.1 * xpBg st.2.1 Zs [] st.1 * mb ≤ a * (szXP st.1 * xpBg st.2.1 Zs' [] st.1 * mb')) →
      stepsCostMV W z0 z1 m Zs mb l σ ≤ a * stepsCostMV W z0 z1 m' Zs' mb' l σ
  | [], _, _ => by simp [stepsCostMV]
  | st :: l, σ, hw => by
    simp only [stepsCostMV]
    have ih := stepsCostMV_le W z0 z1 ha hm l (foldS W z0 z1 [st] σ).2
      (fun st' h => hw st' (List.mem_cons_of_mem _ h))
    have h1 : (szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) * m ≤
        a * ((szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) * m') := by
      calc (szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) * m ≤
            (szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) * (a * m') := Nat.mul_le_mul_left _ hm
        _ = a * ((szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) * m') := by ring
    have h2 := hw st (List.mem_cons_self ..)
    have h3 : (stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost ≤
        a * (stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost :=
      Nat.le_mul_of_pos_left _ ha
    linarith

/-! ### One step from `F1bV` -/

/-- The body of the target `F1bV`. -/
def F1bVFor (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (K : ℕ) : Prop :=
    ∀ (g T : ℕ) (q : RT.XP) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Zs Zb v sh W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → Zs ≤ Zb → b + a + 8 * (szXP q + 1) < 2 ^ Zs → sh < 2 ^ Zs → xpLtV E Zs Zb [] q →
      E.TabOK → XLetsOK ((q.eval E []).map (XE.shift sh)) t → (∀ u < t, vm u < nv) →
      t + (q.eval E []).length < 2 ^ Zs →
      z0 < k → z1 < k → (∀ l < nv, ∀ x ∈ R l, x < k) →
      k + ((stepV E sh q W z0 z1 k R vm t nv).val.1.1.length +
        (nv + (stepV E sh q W z0 z1 k R vm t nv).val.2.1.length + 2) * (W + 1)) < 2 ^ Zs →
      ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ),
        Sim (fun s => ECtx Zs s v kr B tab e ∧ EnvAt s g T E ∧ s.reg b = k ∧ s.reg (b + 1) = W ∧
            s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 5) = t ∧
            s.reg (b + 6) = nv ∧ s.reg (b + 7) = sh ∧ Rows s W nv R ∧
            ∀ i, s.arr 2 i = (vm i : ℤ) - i)
          (P g T q b a) (stepV E sh q W z0 z1 k R vm t nv)
          (fun r s s' => s'.out = s.out ++ tapeOf e v kr B tab r.1.1 ∧
            s'.reg b = k + r.1.1.length ∧ s'.reg (b + 5) = t + (q.eval E []).length ∧
            s'.reg (b + 6) = nv + r.2.1.length ∧ Rows s' W (nv + r.2.1.length) r.1.2 ∧
            (∀ i, s'.arr 2 i = (r.2.2 i : ℤ) - i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
            (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
            (∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x) ∧
            s'.reg (b + 1) = W ∧ s'.reg (b + 2) = z0 ∧ s'.reg (b + 3) = z1 ∧ s'.reg (b + 7) = sh)
          (fun _ => K * (szXP q * (RT.XP.ob E [] q + 1) +
            (stepV E sh q W z0 z1 k R vm t nv).val.1.1.length +
            ((stepV E sh q W z0 z1 k R vm t nv).val.2.1.length + 1) * (W + 1)) * (v + cB Zs) +
            K * szXP q * xpBg E Zs [] q * cB Zb)

theorem F1bV_iff : F1bV ↔ ∃ (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (K : ℕ), F1bVFor P K := Iff.rfl

/-- `stepV`'s value is the incremental compile `cmpX`. -/
theorem stepV_val' (E : Env) (sh : ℕ) (q : RT.XP) (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    (stepV E sh q W z0 z1 k R vm t nv).val = cmpX W z0 z1 ((q.eval E []).map (XE.shift sh)) k R vm t nv :=
  (stepV_val E sh q W z0 z1 k R vm t nv).trans (stepC_val E sh q W z0 z1 k R vm t nv)

/--
 **One step of `foldS` in the machine from `F1bV`** (the two-width twin of `IBC.W1k.step_triple`): the state of
`foldS [(q, E, sh)]` in `EncV`, its gates on the tape, registers below `b`, register `b + 7` and the arrays
below `a` other than `1`, `2` kept; cost the counted `stepV` plus `F1bV`'s traffic and wide charge.
-/
theorem step_tripleV {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {K : ℕ} (hP : F1bVFor P K) {q : RT.XP}
    {g T b a Z Zb v sh W z0 z1 : ℕ} {E : Env} {σ : CSt} (hb : 64 ≤ b) (ha : g + 2 + 2 * T ≤ a) (hg : 3 ≤ g)
    (hW : 1 ≤ W) (hZb : Z ≤ Zb) (hbaZ : b + a + 8 * (szXP q + 1) < 2 ^ Z) (hsh : sh < 2 ^ Z)
    (hLt : xpLtV E Z Zb [] q) (hTab : E.TabOK) (hok : XLetsOK ((q.eval E []).map (XE.shift sh)) σ.2.2.2.1)
    (hvm : ∀ u < σ.2.2.2.1, σ.2.2.1 u < σ.2.2.2.2) (ht : σ.2.2.2.1 + (q.eval E []).length < 2 ^ Z)
    (hz0 : z0 < σ.1) (hz1 : z1 < σ.1) (hR : ∀ l < σ.2.2.2.2, ∀ x ∈ σ.2.1 l, x < σ.1)
    (hk : σ.1 + ((stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
        (σ.2.2.2.2 + (stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length + 2) *
          (W + 1)) < 2 ^ Z)
    (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ) :
    Triple (fun s => ECtx Z s v kr B tab e ∧ EnvAt s g T E ∧ EncV b W z0 z1 σ s ∧ s.reg (b + 7) = sh)
      (P g T q b a)
      (fun s s' => EncV b W z0 z1 (foldS W z0 z1 [(q, E, sh)] σ).2 s' ∧
        s'.out = s.out ++ tapeOf e v kr B tab (foldS W z0 z1 [(q, E, sh)] σ).1 ∧
        (∀ j < b, s'.reg j = s.reg j) ∧ (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
        s'.reg (b + 7) = sh)
      ((stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
        K * (szXP q * (RT.XP.ob E [] q + 1) +
          (stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
          ((stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length + 1) * (W + 1)) *
          (v + cB Z) + K * szXP q * xpBg E Z [] q * cB Zb) := by
  obtain ⟨k, R, vm, t, nv⟩ := σ
  have hS := hP g T q b a hb ha hg Z Zb v sh W z0 z1 k t nv E R vm hW hZb hbaZ hsh hLt hTab hok hvm ht hz0 hz1
    hR hk e kr B tab
  refine Triple.weaken (Triple.ofSim hS (fun _ _ => le_rfl)) ?_ ?_ (le_of_eq (by ring))
  · rintro s ⟨hE, hEnv, ⟨h0, h1, h2, h3, h5, h6, hRows, harr⟩, h7⟩
    exact ⟨hE, hEnv, h0, h1, h2, h3, h5, h6, h7, hRows, harr⟩
  · rintro s s' - ⟨hout, r0, r5, r6, rows, arr2, rlt, alt, -, r1, r2, r3, r7⟩
    have hv := stepV_val' E sh q W z0 z1 k R vm t nv
    have hxs : (Step.xs (q, E, sh)).length = (q.eval E []).length := by
      simp only [Step.xs, List.length_map]
    rw [foldS_one]
    simp only [hv] at hout r0 r6 rows arr2
    refine ⟨⟨?_, r1, r2, r3, ?_, ?_, rows, arr2⟩, hout, rlt, alt, r7⟩
    · rw [r0]; push_cast; rfl
    · rw [r5, hxs]; push_cast; rfl
    · rw [r6]; push_cast; rfl

end W12l

end IBC

end LinearQuerySynthesis

