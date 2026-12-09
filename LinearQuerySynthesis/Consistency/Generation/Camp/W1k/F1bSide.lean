import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1Skel

set_option autoImplicit false

/-!
* **`stage_side`** (one-template stages at their initial state `(n_in W + 2, inWords W, id, n_in, n_in)`):
 `XLetsOK`, the variable bound, `z0, z1 < k` and the row bound; instances `stageT_side`, `stageC_side`,
 `stageR_side`, `stageQ_side` from the package's `progT_ok`, `progC_ok`, `progR_ok`, `progQ_ok`;
* **`pw_side`** (every step of the first stage, at the state its prefix leaves, under the input promise):
 `XLetsOK`, the variable bound and `z0, z1 < k`.

`E.TabOK` is a property of the environment (F3: `EnvOKA`, `chFit_wire` for the chain). The row bound
of every step of the first stage is `pw_rows` (semantic: the package's `xcomp_spec` on the prefix, under
the input promise).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-- **The side conditions of a one-template stage at its initial state.** -/
theorem stage_side {prog : List XE} {q : RT.XP} {E : Env} (hq : q.eval E [] = prog) {W nIn : ℕ}
    (hok : XLetsOK prog nIn) :
    XLetsOK ((q.eval E []).map (XE.shift 0)) nIn ∧ (∀ u < nIn, (id u : ℕ) < nIn) ∧
      nIn * W < nIn * W + 2 ∧ nIn * W + 1 < nIn * W + 2 ∧ ∀ l < nIn, ∀ x ∈ inWords W l, x < nIn * W + 2 := by
  rw [GenS.map_xshift_zero, hq]
  exact ⟨hok, id_lt, by omega, by omega, inWords_lt⟩

theorem stageT_side (n p r : ℕ) {q : RT.XP} {E : Env} (hq : q.eval E [] = WireT.progT n p r) (W : ℕ) :
    XLetsOK ((q.eval E []).map (XE.shift 0)) (WireT.nT n p r) ∧
      (∀ u < WireT.nT n p r, (id u : ℕ) < WireT.nT n p r) ∧
      WireT.nT n p r * W < WireT.nT n p r * W + 2 ∧ WireT.nT n p r * W + 1 < WireT.nT n p r * W + 2 ∧
      ∀ l < WireT.nT n p r, ∀ x ∈ inWords W l, x < WireT.nT n p r * W + 2 :=
  stage_side hq (WireT.progT_ok n p r)

theorem stageC_side (n p r : ℕ) {q : RT.XP} {E : Env} (hq : q.eval E [] = WireC.progC n p r) (W : ℕ) :
    XLetsOK ((q.eval E []).map (XE.shift 0)) (WireC.nC n p r) ∧
      (∀ u < WireC.nC n p r, (id u : ℕ) < WireC.nC n p r) ∧
      WireC.nC n p r * W < WireC.nC n p r * W + 2 ∧ WireC.nC n p r * W + 1 < WireC.nC n p r * W + 2 ∧
      ∀ l < WireC.nC n p r, ∀ x ∈ inWords W l, x < WireC.nC n p r * W + 2 :=
  stage_side hq (WireC.progC_ok n p r)

theorem stageR_side (n p r : ℕ) {q : RT.XP} {E : Env} (hq : q.eval E [] = WireR.progR n p r) (W : ℕ) :
    XLetsOK ((q.eval E []).map (XE.shift 0)) (WireR.nIn n p r) ∧
      (∀ u < WireR.nIn n p r, (id u : ℕ) < WireR.nIn n p r) ∧
      WireR.nIn n p r * W < WireR.nIn n p r * W + 2 ∧ WireR.nIn n p r * W + 1 < WireR.nIn n p r * W + 2 ∧
      ∀ l < WireR.nIn n p r, ∀ x ∈ inWords W l, x < WireR.nIn n p r * W + 2 :=
  stage_side hq (WireR.progR_ok n p r)

theorem stageQ_side (n p : ℕ) {q : RT.XP} {E : Env} (hq : q.eval E [] = WireQ.progQ n p) (W : ℕ) :
    XLetsOK ((q.eval E []).map (XE.shift 0)) (WireQ.nInq n p) ∧
      (∀ u < WireQ.nInq n p, (id u : ℕ) < WireQ.nInq n p) ∧
      WireQ.nInq n p * W < WireQ.nInq n p * W + 2 ∧ WireQ.nInq n p * W + 1 < WireQ.nInq n p * W + 2 ∧
      ∀ l < WireQ.nInq n p, ∀ x ∈ inWords W l, x < WireQ.nInq n p * W + 2 :=
  stage_side hq (WireQ.progQ_ok n p)

/-- **The side conditions of every step of the first stage**, at the state its prefix leaves (`foldS`
from the initial state), under the input promise. -/
theorem pw_side {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.Adm n p Uin) {l₁ l₂ : List Step} {s : Step}
    (hl : pwSteps (FirstWT.pWEnvs n p r Uin) = l₁ ++ s :: l₂) :
    XLetsOK s.xs (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1) l₁
        (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r,
          WireP.nIn n p r)).2.2.2.2.1 ∧
    (∀ u < (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1) l₁
        (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r,
          WireP.nIn n p r)).2.2.2.2.1,
      (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1) l₁
        (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r,
          WireP.nIn n p r)).2.2.2.1 u <
      (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1) l₁
        (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r,
          WireP.nIn n p r)).2.2.2.2.2) ∧
    WireP.nIn n p r * PrmB.Wh n p + 1 <
      (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1) l₁
        (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r,
          WireP.nIn n p r)).2.1 := by
  have hall : XLetsOK (runSteps (l₁ ++ s :: l₂)) (WireP.nIn n p r) := by
    rw [← hl, pwSteps_at]; exact WireP.prog_ok' hA
  have h1 : XLetsOK (runSteps l₁) (WireP.nIn n p r) := by
    rw [runSteps_append] at hall; exact (XLetsOK_split hall).1
  rw [foldS_eq]
  refine ⟨pw_step_ok hA hl, ?_, by dsimp only; omega⟩
  exact vm_lt_of_prefix h1

/-! ### The row bound of a step of the first stage (semantic, from the package's `xcomp_spec`) -/

/-- **The rows of a let-program with a fixed point in range lie below the next gate**: the word table
after compiling `xs` from the initial state holds wires below its gate counter. -/
theorem rows_below_of_fix {W nIn : ℕ} (hW : 1 ≤ W) {xs : List XE} (hok : XLetsOK xs nIn) {F : ℕ → ℤ}
    (hin : ∀ u < nIn, InRange W (F u)) (hfix : XIsFix xs F nIn)
    (hall : ∀ (j : ℕ) (hj : j < xs.length), (xs[j]).AllIn W F ∧ (xs[j]).Pre F) :
    ∀ l < nIn + (cmpX W (nIn * W) (nIn * W + 1) xs (nIn * W + 2) (inWords W) id nIn nIn).2.1.length,
      ∀ x ∈ (cmpX W (nIn * W) (nIn * W + 1) xs (nIn * W + 2) (inWords W) id nIn nIn).1.2 l,
        x < nIn * W + 2 + (cmpX W (nIn * W) (nIn * W + 1) xs (nIn * W + 2) (inWords W) id nIn nIn).1.1.length := by
  have hlets := xletsIn_of_fix _ _ _ W hfix (fun j hj => (hall j hj).1)
  have hpre := xletsPre_of_fix _ _ _ hfix (fun j hj => (hall j hj).2)
  have henv : WExp.EnvOK id nIn nIn F F := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, -, -, h3p, h4⟩ := xletsComp_spec xs id nIn nIn F F hok henv hpre
  have hrange : ∀ m < nIn + (xletsComp xs id nIn nIn).1.length,
      InRange W (xwexec F nIn (xletsComp xs id nIn nIn).1 m) := by
    intro m hm
    by_cases hmn : m < nIn
    · rw [xwexec_lt _ _ _ hmn]; exact hin m hmn
    · exact h4 W hlets m (by omega) hm
  set w₂ := run (inBits W nIn F) (nIn * W) [Gt.const 0, Gt.const 1] with hw₂
  have hz0 : w₂ (nIn * W) = 0 := by
    rw [hw₂, run_cons, run_cons, run_nil, Function.update_of_ne (by omega), Function.update_self]
    rfl
  have hz1 : w₂ (nIn * W + 1) = 1 := by
    rw [hw₂, run_cons, run_cons, run_nil, Function.update_self]; rfl
  have hR : ∀ i < nIn, Holds w₂ (inWords W i) W (F i) ∧ Below (nIn * W + 2) (inWords W i) := by
    intro i hi
    have hb : Below (nIn * W) (inWords W i) := by
      intro t ht
      rw [inWords, List.mem_range'_1] at ht
      nlinarith
    exact ⟨(inBits_holds W nIn F hi hW).run hb _, hb.mono (by omega)⟩
  obtain ⟨-, hspec, -⟩ := xcomp_spec hW (xletsComp xs id nIn nIn).1 w₂ (nIn * W + 2) (inWords W) nIn F h1
    (by omega) (by omega) hz0 hz1 hR hrange h3p
  intro l hl x hx
  exact (hspec l hl).2 x hx

theorem XIsFix_prefix {xs ys : List XE} {F : ℕ → ℤ} {t : ℕ} (h : XIsFix (xs ++ ys) F t) : XIsFix xs F t  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.XC.XIsFix.left, *]

/-- **The row bound of every step of the first stage**, at the state its prefix leaves, under the input
promise. -/
theorem pw_rows {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.Adm n p Uin) {l₁ l₂ : List Step} {s : Step}
    (hl : pwSteps (FirstWT.pWEnvs n p r Uin) = l₁ ++ s :: l₂) :
    ∀ l < (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1) l₁
        (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r,
          WireP.nIn n p r)).2.2.2.2.2,
      ∀ x ∈ (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1) l₁
        (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r,
          WireP.nIn n p r)).2.2.1 l,
        x < (foldS (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p + 1) l₁
          (WireP.nIn n p r * PrmB.Wh n p + 2, inWords (PrmB.Wh n p), id, WireP.nIn n p r,
            WireP.nIn n p r)).2.1 := by
  obtain ⟨a⟩ : Nonempty (Fin (OW.width n p r) → ZMod 2) := ⟨fun _ => 0⟩
  have hW1 : 1 ≤ PrmB.Wh n p := WireM.Wh_pos
  have hwhole : runSteps (l₁ ++ s :: l₂) = WireP.prog n p r (AddrP.Mtop n p Uin) := by rw [← hl, pwSteps_at]
  have hsplit : WireP.prog n p r (AddrP.Mtop n p Uin) = runSteps l₁ ++ runSteps (s :: l₂) := by
    rw [← hwhole, runSteps_append]
  have hall := WireP.prog_ok' (r := r) hA
  rw [hsplit] at hall
  have hok : XLetsOK (runSteps l₁) (WireP.nIn n p r) := (XLetsOK_split hall).1
  have hfix := WireP.G_fix (r := r) a hA
  rw [hsplit] at hfix
  have hpa := WireP.prog_allIn (r := r) a hA
  rw [hsplit] at hpa
  rw [foldS_eq]
  exact rows_below_of_fix hW1 hok (fun u hu => by rw [WireP.G_inp a hu]; exact WireP.inp_range a u)
    (XIsFix_prefix hfix) (fun j hj => hpa _ (List.mem_append_left _ (List.getElem_mem hj)))

end W1k

end IBC

end LinearQuerySynthesis

