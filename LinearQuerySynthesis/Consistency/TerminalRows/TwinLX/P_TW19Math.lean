import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.Iface
set_option autoImplicit false

/-!
The encoding `encLEs xs` is a list of tokens, four numbers each (`toks`, `encLEs_eq`): the postorder
tokens `1 … 5` of every expression, closed by an end token `6`, and the selection and shift tokens
`7`, `8`. Before token `p` the compiler has emitted `curA p - nIn` instructions (every token but an
end token emits one) and closed `clsA p` entries (tokens `6, 7, 8` close one).

* `emC R cur t`: the instruction of token `t` (`[]` for an end token), its operands resolved by `rr`:
  a variable `o ≥ 0` through `R`, an earlier instruction `-d` as the register `cur - d`.
* `rgB R cur t`: the register of the entry a closing token closes.
* `toks_spec`: folding `emC` over the tokens of a let-program gives `encLIs` of its compiled program,
  folding `rgB` gives the registers of its variables, and every token reads only variables already
  defined (`TokOK`), provided `R` is the final environment of `lletsComp`.
* `foldT_eq`, `allT_iff`: the folds as maps over the token index.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX

/-! ### Tokens -/

/-- A token: four numbers. -/
abbrev Tok := ℤ × ℤ × ℤ × ℤ

/-- The four numbers of a token. -/
def tokE (t : Tok) : List ℤ := [t.1, t.2.1, t.2.2.1, t.2.2.2]

/-- The tokens of an expression, in postorder. -/
def wtoks : WExp → List Tok
  | .var _ => []
  | .cst c => [(1, c, 0, 0)]
  | .add a b => wtoks a ++ wtoks b ++ [(2, opd (1 + b.size) a, opd 1 b, 0)]
  | .sub a b => wtoks a ++ wtoks b ++ [(3, opd (1 + b.size) a, opd 1 b, 0)]
  | .mul a b => wtoks a ++ wtoks b ++ [(4, opd (1 + b.size) a, opd 1 b, 0)]
  | .sar a c => wtoks a ++ [(5, opd 1 a, (c : ℤ), 0)]

/-- The tokens of an entry. -/
def ltoks : LE → List Tok
  | .e x => wtoks x ++ [(6, opd 1 x, 0, 0)]
  | .sel c i j => [(7, (c : ℤ), (i : ℤ), (j : ℤ))]
  | .shl i s => [(8, (i : ℤ), (s : ℤ), 0)]

/-- The tokens of a let-program. -/
def toks (xs : List LE) : List Tok := xs.flatMap ltoks

theorem length_tokE (t : Tok) : (tokE t).length = 4 := rfl

theorem encWE_eq : ∀ w : WExp, encWE w = (wtoks w).flatMap tokE
  | .var _ => rfl
  | .cst _ => rfl
  | .add a b => by simp [encWE, wtoks, encWE_eq a, encWE_eq b, tokE]
  | .sub a b => by simp [encWE, wtoks, encWE_eq a, encWE_eq b, tokE]
  | .mul a b => by simp [encWE, wtoks, encWE_eq a, encWE_eq b, tokE]
  | .sar a c => by simp [encWE, wtoks, encWE_eq a, tokE]

theorem encLE_eq (x : LE) : encLE x = (ltoks x).flatMap tokE := by
  cases x with
  | e w => simp [encLE, ltoks, encWE_eq, tokE]
  | sel c i j => rfl
  | shl i s => rfl

theorem encLEs_eq (xs : List LE) : encLEs xs = (toks xs).flatMap tokE := by
  rw [encLEs, toks, List.flatMap_assoc]
  exact List.flatMap_congr fun x _ => encLE_eq x

theorem length_flatMap_tokE : ∀ ts : List Tok, (ts.flatMap tokE).length = 4 * ts.length
  | [] => rfl
  | t :: ts => by
    rw [List.flatMap_cons, List.length_append, length_tokE, length_flatMap_tokE ts, List.length_cons]
    ring

theorem length_encLEs (xs : List LE) : (encLEs xs).length = 4 * (toks xs).length := by
  rw [encLEs_eq, length_flatMap_tokE]

/-! ### Steps and folds -/

/-- Every token but an end token emits one instruction. -/
def stp (t : Tok) : ℕ := if t.1 = 6 then 0 else 1

/-- The tokens `6, 7, 8` close an entry. -/
def cls (t : Tok) : ℕ := if 6 ≤ t.1 then 1 else 0

/-- The instructions emitted by a list of tokens. -/
def sstp (ts : List Tok) : ℕ := (ts.map stp).sum

/-- The entries closed by a list of tokens. -/
def scls (ts : List Tok) : ℕ := (ts.map cls).sum

theorem sstp_append (ts us : List Tok) : sstp (ts ++ us) = sstp ts + sstp us := by
  simp [sstp]

theorem scls_append (ts us : List Tok) : scls (ts ++ us) = scls ts + scls us := by
  simp [scls]

theorem sstp_cons (t : Tok) (ts : List Tok) : sstp (t :: ts) = stp t + sstp ts := by simp [sstp]

theorem scls_cons (t : Tok) (ts : List Tok) : scls (t :: ts) = cls t + scls ts := by simp [scls]

theorem sstp_nil : sstp [] = 0 := rfl

theorem scls_nil : scls [] = 0 := rfl

theorem sstp_single (t : Tok) : sstp [t] = stp t := by simp [sstp]

theorem scls_single (t : Tok) : scls [t] = cls t := by simp [scls]

theorem stp_le (t : Tok) : stp t ≤ 1 := by unfold stp; split_ifs <;> omega

theorem sstp_le : ∀ ts : List Tok, sstp ts ≤ ts.length
  | [] => le_refl _
  | t :: ts => by rw [sstp_cons, List.length_cons]; have := stp_le t; have := sstp_le ts; omega

theorem scls_take_le (ts : List Tok) (p : ℕ) : scls (ts.take p) ≤ scls ts := by
  conv_rhs => rw [← List.take_append_drop p ts]
  rw [scls_append]; omega

/-- **A fold over tokens** with the instruction count `n` and the closed-entry count `j`. -/
def foldT (g : ℕ → ℕ → Tok → List ℤ) : ℕ → ℕ → List Tok → List ℤ
  | _, _, [] => []
  | n, j, t :: ts => g n j t ++ foldT g (n + stp t) (j + cls t) ts

/-- **A property of every token**, with the counts. -/
def allT (P : ℕ → ℕ → Tok → Prop) : ℕ → ℕ → List Tok → Prop
  | _, _, [] => True
  | n, j, t :: ts => P n j t ∧ allT P (n + stp t) (j + cls t) ts

theorem foldT_append (g : ℕ → ℕ → Tok → List ℤ) : ∀ (ts us : List Tok) (n j : ℕ),
    foldT g n j (ts ++ us) = foldT g n j ts ++ foldT g (n + sstp ts) (j + scls ts) us
  | [], us, n, j => by simp [foldT, sstp, scls]
  | t :: ts, us, n, j => by
    rw [List.cons_append, foldT, foldT, foldT_append g ts us, List.append_assoc, sstp_cons, scls_cons,
      Nat.add_assoc, Nat.add_assoc]

theorem allT_append (P : ℕ → ℕ → Tok → Prop) : ∀ (ts us : List Tok) (n j : ℕ),
    allT P n j (ts ++ us) ↔ allT P n j ts ∧ allT P (n + sstp ts) (j + scls ts) us
  | [], us, n, j => by simp [allT, sstp, scls]
  | t :: ts, us, n, j => by
    rw [List.cons_append, allT, allT, allT_append P ts us, sstp_cons, scls_cons, Nat.add_assoc,
      Nat.add_assoc, and_assoc]

/-- The instruction count before token `p`. -/
def curA (ts : List Tok) (n₀ p : ℕ) : ℕ := n₀ + sstp (ts.take p)

/-- The closed-entry count before token `p`. -/
def clsA (ts : List Tok) (j₀ p : ℕ) : ℕ := j₀ + scls (ts.take p)

/-- A default token. -/
def dT : Tok := (0, 0, 0, 0)

theorem curA_succ (ts : List Tok) (n₀ : ℕ) {p : ℕ} (hp : p < ts.length) :
    curA ts n₀ (p + 1) = curA ts n₀ p + stp (ts.getD p dT) := by
  rw [curA, curA, List.take_add_one, List.getElem?_eq_getElem hp, sstp_append]
  simp [sstp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  omega


/-- **The fold as a map over the token index.** -/
theorem foldT_eq (g : ℕ → ℕ → Tok → List ℤ) : ∀ (ts : List Tok) (n₀ j₀ : ℕ),
    foldT g n₀ j₀ ts = (List.range ts.length).flatMap fun p =>
      g (curA ts n₀ p) (clsA ts j₀ p) (ts.getD p dT)
  | [], _, _ => rfl
  | t :: ts, n₀, j₀ => by
    rw [foldT, foldT_eq g ts, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun p _ => ?_
    simp [curA, clsA, sstp_cons, scls_cons, Nat.add_assoc]

/-- **The property of every token as a property of every index.** -/
theorem allT_iff (P : ℕ → ℕ → Tok → Prop) : ∀ (ts : List Tok) (n₀ j₀ : ℕ),
    allT P n₀ j₀ ts ↔ ∀ p < ts.length, P (curA ts n₀ p) (clsA ts j₀ p) (ts.getD p dT)
  | [], _, _ => by simp [allT]
  | t :: ts, n₀, j₀ => by
    rw [allT, allT_iff P ts]
    constructor
    · rintro ⟨h0, h⟩ p hp
      rcases p with _ | p
      · simpa [curA, clsA, sstp, scls] using h0
      · have := h p (by simpa using hp)
        simpa [curA, clsA, sstp_cons, scls_cons, Nat.add_assoc] using this
    · intro h
      refine ⟨by simpa [curA, clsA, sstp, scls] using h 0 (by simp), fun p hp => ?_⟩
      have := h (p + 1) (by simpa using hp)
      simpa [curA, clsA, sstp_cons, scls_cons, Nat.add_assoc] using this

/-! ### The instruction and the register of a token -/

/-- **An operand**: a variable `o ≥ 0` through `R`, an earlier instruction `o = -d` as `cur - d`. -/
def rr (R : ℤ → ℤ) (cur o : ℤ) : ℤ := if o < 0 then cur + o else R o

/-- **The instruction of a token** (`encLI`), nothing for an end token. -/
def emC (R : ℤ → ℤ) (cur : ℤ) (t : Tok) : List ℤ :=
  if t.1 = 1 then [0, t.2.1, 0, 0]
  else if t.1 = 2 then [1, rr R cur t.2.1, rr R cur t.2.2.1, 0]
  else if t.1 = 3 then [2, rr R cur t.2.1, rr R cur t.2.2.1, 0]
  else if t.1 = 4 then [3, rr R cur t.2.1, rr R cur t.2.2.1, 0]
  else if t.1 = 5 then [4, rr R cur t.2.1, t.2.2.1, 0]
  else if t.1 = 7 then [5, rr R cur t.2.1, rr R cur t.2.2.1, rr R cur t.2.2.2]
  else if t.1 = 8 then [6, rr R cur t.2.1, t.2.2.1, 0]
  else []

/-- **The register of the entry a closing token closes.** -/
def rgB (R : ℤ → ℤ) (cur : ℤ) (t : Tok) : List ℤ :=
  if t.1 = 6 then [rr R cur t.2.1] else if 6 < t.1 then [cur] else []

theorem length_rgB (R : ℤ → ℤ) (cur : ℤ) (t : Tok) : (rgB R cur t).length = cls t := by
  unfold rgB cls; split_ifs <;> first | rfl | omega

/-- **A token reads only the variables below `B`.** -/
def TokOK (B : ℤ) (t : Tok) : Prop :=
  t.1 = 1 ∨ ((t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4) ∧ t.2.1 < B ∧ t.2.2.1 < B) ∨
    ((t.1 = 5 ∨ t.1 = 6 ∨ t.1 = 8) ∧ t.2.1 < B) ∨ (t.1 = 7 ∧ t.2.1 < B ∧ t.2.2.1 < B ∧ t.2.2.2 < B)

theorem rr_congr {R R' : ℤ → ℤ} {B : ℤ} (h : ∀ o, 0 ≤ o → o < B → R o = R' o) (cur : ℤ) {o : ℤ}
    (ho : o < B) : rr R cur o = rr R' cur o := by
  unfold rr; split_ifs with h0
  · rfl
  · exact h o (by omega) ho

/-- **Only the variables below `B` matter.** -/
theorem tok_congr {R R' : ℤ → ℤ} {B : ℤ} (h : ∀ o, 0 ≤ o → o < B → R o = R' o) (cur : ℤ) {t : Tok}
    (ht : TokOK B t) : emC R cur t = emC R' cur t ∧ rgB R cur t = rgB R' cur t := by
  obtain ⟨ty, f1, f2, f3⟩ := t
  simp only [TokOK] at ht
  rcases ht with h1 | ⟨h1, ha, hb⟩ | ⟨h1, ha⟩ | ⟨h1, ha, hb, hc⟩
  · subst h1; simp [emC, rgB]
  · rcases h1 with rfl | rfl | rfl <;>
      simp [emC, rgB, rr_congr h cur ha, rr_congr h cur hb]
  · rcases h1 with rfl | rfl | rfl <;> simp [emC, rgB, rr_congr h cur ha]
  · subst h1; simp [emC, rgB, rr_congr h cur ha, rr_congr h cur hb, rr_congr h cur hc]

/-! ### The tokens at their types -/

section Lit

variable (R : ℤ → ℤ) (cur f1 f2 f3 : ℤ)

theorem emC_t1 : emC R cur (1, f1, f2, f3) = [0, f1, 0, 0] := by simp [emC]
theorem emC_t2 : emC R cur (2, f1, f2, f3) = [1, rr R cur f1, rr R cur f2, 0] := by simp [emC]
theorem emC_t3 : emC R cur (3, f1, f2, f3) = [2, rr R cur f1, rr R cur f2, 0] := by simp [emC]
theorem emC_t4 : emC R cur (4, f1, f2, f3) = [3, rr R cur f1, rr R cur f2, 0] := by simp [emC]
theorem emC_t5 : emC R cur (5, f1, f2, f3) = [4, rr R cur f1, f2, 0] := by simp [emC]
theorem emC_t6 : emC R cur (6, f1, f2, f3) = [] := by simp [emC]
theorem emC_t7 : emC R cur (7, f1, f2, f3) = [5, rr R cur f1, rr R cur f2, rr R cur f3] := by simp [emC]
theorem emC_t8 : emC R cur (8, f1, f2, f3) = [6, rr R cur f1, f2, 0] := by simp [emC]
theorem rgB_t6 : rgB R cur (6, f1, f2, f3) = [rr R cur f1] := by simp [rgB]
theorem rgB_t7 : rgB R cur (7, f1, f2, f3) = [cur] := by simp [rgB]
theorem rgB_t8 : rgB R cur (8, f1, f2, f3) = [cur] := by simp [rgB]
theorem rgB_lt (ty : ℤ) (h : ty < 6) : rgB R cur (ty, f1, f2, f3) = [] := by
  simp [rgB, show ty ≠ 6 by omega, show ¬ (6 < ty) by omega]

end Lit

theorem rr_nat (R : ℤ → ℤ) (cur : ℤ) (u : ℕ) : rr R cur (u : ℤ) = R u := by
  unfold rr; split_ifs with h
  · omega
  · rfl

theorem tokOK_one {B : ℤ} (f1 f2 f3 : ℤ) : TokOK B (1, f1, f2, f3) := Or.inl rfl

theorem tokOK_bin {B ty f1 f2 f3 : ℤ} (h : ty = 2 ∨ ty = 3 ∨ ty = 4) (h1 : f1 < B) (h2 : f2 < B) :
    TokOK B (ty, f1, f2, f3) := Or.inr (Or.inl ⟨h, h1, h2⟩)

theorem tokOK_un {B ty f1 f2 f3 : ℤ} (h : ty = 5 ∨ ty = 6 ∨ ty = 8) (h1 : f1 < B) :
    TokOK B (ty, f1, f2, f3) := Or.inr (Or.inr (Or.inl ⟨h, h1⟩))

theorem tokOK_sel {B f1 f2 f3 : ℤ} (h1 : f1 < B) (h2 : f2 < B) (h3 : f3 < B) :
    TokOK B (7, f1, f2, f3) := Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2, h3⟩))

theorem allT_single (P : ℕ → ℕ → Tok → Prop) (n j : ℕ) (t : Tok) : allT P n j [t] ↔ P n j t := by
  simp [allT]

theorem foldT_single (g : ℕ → ℕ → Tok → List ℤ) (n j : ℕ) (t : Tok) : foldT g n j [t] = g n j t := by
  simp [foldT]

/-! ### The compiler, token by token -/

theorem comp_snd (env : ℕ → ℕ) : ∀ (w : WExp) (n : ℕ), (∀ u, w ≠ .var u) →
    (w.comp env n).2 + 1 = n + w.size
  | .var u, _, h => absurd rfl (h u)
  | .cst _, _, _ => rfl
  | .add a b, n, _ => by simp [WExp.comp, WExp.size, WExp.comp_length]; omega
  | .sub a b, n, _ => by simp [WExp.comp, WExp.size, WExp.comp_length]; omega
  | .mul a b, n, _ => by simp [WExp.comp, WExp.size, WExp.comp_length]; omega
  | .sar a c, n, _ => by simp [WExp.comp, WExp.size, WExp.comp_length]; omega

theorem opd_lt {t : ℕ} (d : ℕ) (hd : 1 ≤ d) : ∀ (w : WExp), w.VarsLt t → opd d w < (t : ℤ)
  | .var u, h => by simp only [opd, WExp.VarsLt] at h ⊢; omega
  | .cst _, _ => by simp only [opd]; omega
  | .add _ _, _ => by simp only [opd]; omega
  | .sub _ _, _ => by simp only [opd]; omega
  | .mul _ _, _ => by simp only [opd]; omega
  | .sar _ _, _ => by simp only [opd]; omega

theorem encLIs_map_w (l : List WIns) : encLIs (l.map LIns.w) = l.flatMap encWI := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.flatMap_cons, encLIs] at ih ⊢; rw [ih]; rfl

section Spec

variable (nIn : ℕ) (R : ℤ → ℤ)

/-- The fold of the instructions. -/
def gC : ℕ → ℕ → Tok → List ℤ := fun n _ t => emC R (n : ℤ) t

/-- The fold of the registers. -/
def gB : ℕ → ℕ → Tok → List ℤ := fun n _ t => rgB R (n : ℤ) t

/-- The variables read by a token are defined before it. -/
def Pv : ℕ → ℕ → Tok → Prop := fun _ j t => TokOK ((nIn + j : ℕ) : ℤ) t

/-- **An operand resolved**: a variable through `R = env`, an earlier instruction `d` places back as
its register. -/
theorem rr_opd (env : ℕ → ℕ) {t : ℕ} (henv : ∀ u < t, R u = env u) (w : WExp) (hw : w.VarsLt t)
    (n d cur : ℕ) (hd : 1 ≤ d) (hc : cur + 1 = n + w.size + d) :
    rr R (cur : ℤ) (opd d w) = ((w.comp env n).2 : ℤ) := by
  by_cases hv : ∃ u, w = .var u
  · obtain ⟨u, rfl⟩ := hv
    have e : opd d (WExp.var u) = (u : ℤ) := rfl
    rw [e, rr_nat]
    exact henv u hw
  · have hv' : ∀ u, w ≠ .var u := fun u h => hv ⟨u, h⟩
    have h1 := comp_snd env w n hv'
    have h2 : opd d w = -(d : ℤ) := by
      cases w with
      | var u => exact absurd rfl (hv' u)
      | _ => rfl
    rw [h2]
    unfold rr
    split_ifs with h0
    · omega
    · omega

/-- **The tokens of an expression.** -/
theorem wtoks_spec (env : ℕ → ℕ) {t : ℕ} (henv : ∀ u < t, R u = env u) (j : ℕ) (htj : t = nIn + j) :
    ∀ (w : WExp) (n : ℕ), w.VarsLt t →
      sstp (wtoks w) = w.size ∧ scls (wtoks w) = 0 ∧
      foldT (gC R) n j (wtoks w) = (w.comp env n).1.flatMap encWI ∧
      foldT (gB R) n j (wtoks w) = [] ∧ allT (Pv nIn) n j (wtoks w)
  | .var u, n, _ => by simp [wtoks, sstp_nil, scls_nil, foldT, allT, WExp.size, WExp.comp]
  | .cst c, n, _ => by
    simp only [wtoks, sstp_single, scls_single, foldT_single, allT_single, gC, gB, emC_t1]
    refine ⟨by simp [stp, WExp.size], by simp [cls], by simp [WExp.comp, encWI], by simp [rgB],
      tokOK_one _ _ _⟩
  | .add a b, n, hw => by
    obtain ⟨sa, ca, ea, ba, oa⟩ := wtoks_spec env henv j htj a n hw.1
    obtain ⟨sb, cb, eb, bb, ob⟩ := wtoks_spec env henv j htj b (n + a.size) hw.2
    have r1 := rr_opd R env henv a hw.1 n (1 + b.size) (n + (a.size + b.size)) (by omega) (by omega)
    have r2 := rr_opd R env henv b hw.2 (n + a.size) 1 (n + (a.size + b.size)) le_rfl (by omega)
    have o1 := opd_lt (1 + b.size) (by omega) a hw.1
    have o2 := opd_lt 1 le_rfl b hw.2
    simp only [wtoks]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sstp_append, sstp_append, sa, sb, sstp_single]; simp [stp, WExp.size]
    · rw [scls_append, scls_append, ca, cb, scls_single]; simp [cls]
    · rw [foldT_append, foldT_append, sstp_append, scls_append, sa, ca, sb, cb]
      simp only [Nat.add_zero]
      rw [ea, eb, foldT_single]
      simp only [gC, emC_t2]
      rw [r1, r2]
      simp [WExp.comp, WExp.comp_length, encWI]
    · rw [foldT_append, foldT_append, sstp_append, scls_append, sa, ca, sb, cb]
      simp only [Nat.add_zero]
      rw [ba, bb, foldT_single]
      simp only [gB, rgB_lt R _ _ _ _ 2 (by norm_num), List.append_nil]
    · rw [allT_append, allT_append, sstp_append, scls_append, sa, ca, sb, cb]
      simp only [Nat.add_zero]
      refine ⟨⟨oa, ob⟩, ?_⟩
      rw [allT_single]
      exact tokOK_bin (Or.inl rfl) (by push_cast; omega) (by push_cast; omega)
  | .sub a b, n, hw => by
    obtain ⟨sa, ca, ea, ba, oa⟩ := wtoks_spec env henv j htj a n hw.1
    obtain ⟨sb, cb, eb, bb, ob⟩ := wtoks_spec env henv j htj b (n + a.size) hw.2
    have r1 := rr_opd R env henv a hw.1 n (1 + b.size) (n + (a.size + b.size)) (by omega) (by omega)
    have r2 := rr_opd R env henv b hw.2 (n + a.size) 1 (n + (a.size + b.size)) le_rfl (by omega)
    have o1 := opd_lt (1 + b.size) (by omega) a hw.1
    have o2 := opd_lt 1 le_rfl b hw.2
    simp only [wtoks]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sstp_append, sstp_append, sa, sb, sstp_single]; simp [stp, WExp.size]
    · rw [scls_append, scls_append, ca, cb, scls_single]; simp [cls]
    · rw [foldT_append, foldT_append, sstp_append, scls_append, sa, ca, sb, cb]
      simp only [Nat.add_zero]
      rw [ea, eb, foldT_single]
      simp only [gC, emC_t3]
      rw [r1, r2]
      simp [WExp.comp, WExp.comp_length, encWI]
    · rw [foldT_append, foldT_append, sstp_append, scls_append, sa, ca, sb, cb]
      simp only [Nat.add_zero]
      rw [ba, bb, foldT_single]
      simp only [gB, rgB_lt R _ _ _ _ 3 (by norm_num), List.append_nil]
    · rw [allT_append, allT_append, sstp_append, scls_append, sa, ca, sb, cb]
      simp only [Nat.add_zero]
      refine ⟨⟨oa, ob⟩, ?_⟩
      rw [allT_single]
      exact tokOK_bin (Or.inr (Or.inl rfl)) (by push_cast; omega) (by push_cast; omega)
  | .mul a b, n, hw => by
    obtain ⟨sa, ca, ea, ba, oa⟩ := wtoks_spec env henv j htj a n hw.1
    obtain ⟨sb, cb, eb, bb, ob⟩ := wtoks_spec env henv j htj b (n + a.size) hw.2
    have r1 := rr_opd R env henv a hw.1 n (1 + b.size) (n + (a.size + b.size)) (by omega) (by omega)
    have r2 := rr_opd R env henv b hw.2 (n + a.size) 1 (n + (a.size + b.size)) le_rfl (by omega)
    have o1 := opd_lt (1 + b.size) (by omega) a hw.1
    have o2 := opd_lt 1 le_rfl b hw.2
    simp only [wtoks]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sstp_append, sstp_append, sa, sb, sstp_single]; simp [stp, WExp.size]
    · rw [scls_append, scls_append, ca, cb, scls_single]; simp [cls]
    · rw [foldT_append, foldT_append, sstp_append, scls_append, sa, ca, sb, cb]
      simp only [Nat.add_zero]
      rw [ea, eb, foldT_single]
      simp only [gC, emC_t4]
      rw [r1, r2]
      simp [WExp.comp, WExp.comp_length, encWI]
    · rw [foldT_append, foldT_append, sstp_append, scls_append, sa, ca, sb, cb]
      simp only [Nat.add_zero]
      rw [ba, bb, foldT_single]
      simp only [gB, rgB_lt R _ _ _ _ 4 (by norm_num), List.append_nil]
    · rw [allT_append, allT_append, sstp_append, scls_append, sa, ca, sb, cb]
      simp only [Nat.add_zero]
      refine ⟨⟨oa, ob⟩, ?_⟩
      rw [allT_single]
      exact tokOK_bin (Or.inr (Or.inr rfl)) (by push_cast; omega) (by push_cast; omega)
  | .sar a c, n, hw => by
    obtain ⟨sa, ca, ea, ba, oa⟩ := wtoks_spec env henv j htj a n hw
    have r1 := rr_opd R env henv a hw n 1 (n + a.size) le_rfl (by omega)
    have o1 := opd_lt (t := t) 1 le_rfl a hw
    simp only [wtoks]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sstp_append, sa, sstp_single]; simp [stp, WExp.size]
    · rw [scls_append, ca, scls_single]; simp [cls]
    · rw [foldT_append, sa, ca]
      simp only [Nat.add_zero]
      rw [ea, foldT_single]
      simp only [gC, emC_t5]
      rw [r1]
      simp [WExp.comp, WExp.comp_length, encWI]
    · rw [foldT_append, sa, ca]
      simp only [Nat.add_zero]
      rw [ba, foldT_single]
      simp only [gB, rgB_lt R _ _ _ _ 5 (by norm_num), List.append_nil]
    · rw [allT_append, sa, ca]
      simp only [Nat.add_zero]
      refine ⟨oa, ?_⟩
      rw [allT_single]
      exact tokOK_un (Or.inl rfl) (by push_cast; omega)

/-- **The tokens of an entry.** -/
theorem ltoks_spec (env : ℕ → ℕ) {t : ℕ} (henv : ∀ u < t, R u = env u) (j : ℕ) (htj : t = nIn + j)
    (x : LE) (n : ℕ) (hx : x.VarsLt t) (hR : R t = (x.comp env n).2) :
    sstp (ltoks x) = (x.comp env n).1.length ∧ scls (ltoks x) = 1 ∧
      foldT (gC R) n j (ltoks x) = encLIs (x.comp env n).1 ∧
      foldT (gB R) n j (ltoks x) = [R t] ∧ allT (Pv nIn) n j (ltoks x) := by
  rw [LE.comp_length]
  cases x with
  | e w =>
    obtain ⟨sw, cw, ew, bw, ow⟩ := wtoks_spec nIn R env henv j htj w n hx
    have r1 := rr_opd R env henv w hx n 1 (n + w.size) le_rfl (by omega)
    have o1 := opd_lt (t := t) 1 le_rfl w hx
    simp only [ltoks]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sstp_append, sw, sstp_single]; simp [stp, LE.size]
    · rw [scls_append, cw, scls_single]; simp [cls]
    · rw [foldT_append, sw, cw]
      simp only [Nat.add_zero]
      rw [ew, foldT_single]
      simp only [gC, emC_t6, List.append_nil, LE.comp]
      rw [encLIs_map_w]
    · rw [foldT_append, sw, cw]
      simp only [Nat.add_zero]
      rw [bw, foldT_single]
      simp only [gB, rgB_t6, List.nil_append]
      rw [r1, hR]
      rfl
    · rw [allT_append, sw, cw]
      simp only [Nat.add_zero]
      refine ⟨ow, ?_⟩
      rw [allT_single]
      exact tokOK_un (Or.inr (Or.inl rfl)) (by push_cast; omega)
  | sel c i k =>
    obtain ⟨hc, hi, hk⟩ := hx
    simp only [LE.comp] at hR
    simp only [ltoks, sstp_single, scls_single, foldT_single, allT_single, gC, gB, emC_t7, rgB_t7,
      rr_nat, henv c hc, henv i hi, henv k hk, hR]
    refine ⟨by simp [stp, LE.size], by simp [cls], by simp [LE.comp, encLIs, encLI], trivial,
      tokOK_sel (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)⟩
  | shl i s =>
    have hi : i < t := hx
    simp only [LE.comp] at hR
    simp only [ltoks, sstp_single, scls_single, foldT_single, allT_single, gC, gB, emC_t8, rgB_t8,
      rr_nat, henv i hi, hR]
    refine ⟨by simp [stp, LE.size], by simp [cls], by simp [LE.comp, encLIs, encLI], trivial,
      tokOK_un (Or.inr (Or.inr rfl)) (by push_cast; omega)⟩

/-- `lletsComp` keeps the registers of the variables below `t`. -/
theorem lletsComp_lt : ∀ (xs : List LE) (env : ℕ → ℕ) (t n u : ℕ), u < t →
    (lletsComp xs env t n).2 u = env u
  | [], _, _, _, _, _ => rfl
  | x :: xs, env, t, n, u, hu => by
    simp only [lletsComp]
    rw [lletsComp_lt xs _ (t + 1) _ u (by omega), Function.update_of_ne (by omega)]

/-- **The tokens of a let-program**: the instructions, the registers, the variables read. -/
theorem toks_spec : ∀ (xs : List LE) (env : ℕ → ℕ) (t n j : ℕ), LLetsOK xs t → t = nIn + j →
    (∀ u < t, R u = env u) →
    (∀ u, t ≤ u → u < t + xs.length → R u = (lletsComp xs env t n).2 u) →
    foldT (gC R) n j (toks xs) = encLIs (lletsComp xs env t n).1 ∧
      foldT (gB R) n j (toks xs) = (List.range xs.length).map (fun u => R ((t + u : ℕ) : ℤ)) ∧
      allT (Pv nIn) n j (toks xs)
  | [], _, _, _, _, _, _, _, _ => by simp [toks, foldT, allT, lletsComp, encLIs]
  | x :: xs, env, t, n, j, hok, htj, henv, hfin => by
    obtain ⟨hx, hxs⟩ := hok.cons
    have hRt : R t = (x.comp env n).2 := by
      have := hfin t le_rfl (by simp)
      rw [this]
      simp only [lletsComp]
      rw [lletsComp_lt xs _ (t + 1) _ t (by omega), Function.update_self]
    obtain ⟨s1, c1, e1, b1, o1⟩ := ltoks_spec nIn R env henv j htj x n hx hRt
    have henv' : ∀ u < t + 1, R u = (Function.update env t (x.comp env n).2 u : ℕ) := by
      intro u hu
      by_cases hut : u = t
      · subst hut; rw [Function.update_self, hRt]
      · rw [Function.update_of_ne hut]; exact henv u (by omega)
    have hfin' : ∀ u, t + 1 ≤ u → u < t + 1 + xs.length →
        R u = (lletsComp xs (Function.update env t (x.comp env n).2) (t + 1)
          (n + (x.comp env n).1.length)).2 u := by
      intro u h1 h2
      have := hfin u (by omega) (by simp; omega)
      rw [this]
      rfl
    obtain ⟨e2, b2, o2⟩ := toks_spec xs (Function.update env t (x.comp env n).2) (t + 1)
      (n + (x.comp env n).1.length) (j + 1) hxs (by omega) henv' hfin'
    have ht : toks (x :: xs) = ltoks x ++ toks xs := by simp [toks]
    refine ⟨?_, ?_, ?_⟩
    · rw [ht, foldT_append, s1, c1, e1, e2]
      simp [lletsComp, encLIs]
    · rw [ht, foldT_append, s1, c1, b1, b2, List.length_cons, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, List.singleton_append, Nat.add_zero]
      congr 1
      refine List.map_congr_left fun u _ => ?_
      simp only [Function.comp_apply]
      congr 2
      omega
    · rw [ht, allT_append, s1, c1]
      exact ⟨o1, o2⟩

end Spec

theorem scls_wtoks : ∀ w : WExp, scls (wtoks w) = 0
  | .var _ => rfl
  | .cst c => by simp only [wtoks, scls_single]; simp [cls]
  | .add a b => by
    simp only [wtoks]; rw [scls_append, scls_append, scls_wtoks a, scls_wtoks b, scls_single]; simp [cls]
  | .sub a b => by
    simp only [wtoks]; rw [scls_append, scls_append, scls_wtoks a, scls_wtoks b, scls_single]; simp [cls]
  | .mul a b => by
    simp only [wtoks]; rw [scls_append, scls_append, scls_wtoks a, scls_wtoks b, scls_single]; simp [cls]
  | .sar a c => by simp only [wtoks]; rw [scls_append, scls_wtoks a, scls_single]; simp [cls]

theorem scls_ltoks (x : LE) : scls (ltoks x) = 1 := by
  cases x with
  | e w => simp only [ltoks]; rw [scls_append, scls_wtoks, scls_single]; simp [cls]
  | sel c i j => simp only [ltoks, scls_single]; simp [cls]
  | shl i s => simp only [ltoks, scls_single]; simp [cls]

theorem scls_toks : ∀ xs : List LE, scls (toks xs) = xs.length
  | [] => rfl
  | x :: xs => by
    rw [show toks (x :: xs) = ltoks x ++ toks xs by simp [toks], scls_append, scls_ltoks, scls_toks xs,
      List.length_cons]
    omega

/-! ### The let-program `xs` with `nIn` inputs -/

section Prog

variable (nIn : ℕ) (xs : List LE)

/-- **The final environment** `lletsReg`, on integers. -/
def Rt : ℤ → ℤ := fun o => ((lletsReg nIn xs o.toNat : ℕ) : ℤ)

theorem lletsReg_lt {u : ℕ} (hu : u < nIn) : lletsReg nIn xs u = u :=
  lletsComp_lt xs id nIn nIn u hu

/-- **The compiled program, the registers and the variables read, token by token.** -/
theorem prog_spec (hok : LLetsOK xs nIn) :
    foldT (gC (Rt nIn xs)) nIn 0 (toks xs) = encLIs (lletsProg nIn xs) ∧
      foldT (gB (Rt nIn xs)) nIn 0 (toks xs) =
        encL ((List.range xs.length).map fun u => lletsReg nIn xs (nIn + u)) ∧
      allT (Pv nIn) nIn 0 (toks xs) := by
  obtain ⟨h1, h2, h3⟩ := toks_spec nIn (Rt nIn xs) xs id nIn nIn 0 hok (by omega)
    (fun u hu => by simp [Rt, lletsReg_lt nIn xs hu])
    (fun u _ _ => by simp [Rt, lletsReg])
  refine ⟨h1, ?_, h3⟩
  rw [h2]
  simp only [encL, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [Rt, Int.toNat_natCast]
  rfl

end Prog

end TW19

end TwinLX

end LinearQuerySynthesis
