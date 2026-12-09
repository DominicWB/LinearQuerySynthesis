import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fold
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.FirstW
import LinearQuerySynthesis.Refined.WireFull

set_option autoImplicit false

/-!
The first stage `WireP.prog n p r M` is the counted composition `FirstWT.progWC`: the decoder `decWX`,
the inputs `adWX` and the chain `GenS.LvT.chC` at the offset `WireP.oA n p r`. Here it is a list of
compile steps `(q, E, sh)` over **ten constant templates**: per level of the chain, seven steps
(`SelT.selX`, `LvT.lvAdX`, `PhT.phX`, `LvT.stAdX`, `ChT.childAX`, `CholT.cholX`, `ChT.childBX`) and the
adapter `LvT.chAdX`; the shifts are sums of the offsets of the level environments.

* `lvSteps_run`, **`chSteps_run`**: the steps of a level and of the chain have the entries of `LvT.lvC`
 and `LvT.chC`;
* `lvSteps_tmpl`, `chSteps_length`: the templates of a level are the seven constants, `8 i` steps for
 `i` levels;
* **`pwSteps_at`**: the steps of the first stage at the environments have the entries
 `WireP.prog n p r (AddrP.Mtop n p U_in)`;
* **`wordCirc_steps`**: the word circuit of the first stage (`WireM.wordCirc`, the circuit `gates1`
 relocates) is the two constants and the gates of the steps folded from the initial state;
* `stage_steps`: a stage of one template (`WireT`, `WireC`, `WireR`, `WireQ`) is one step at shift `0`;
* `step_ok`: the `XLetsOK` hypothesis of `F1bStmtT'` for a step, from the stage's.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS

/-! ### A level and the chain -/

/-- **The steps of a level** at offset `c`. -/
def lvSteps (V : LvT.LvEnvs) (c : ℕ) : List Step :=
  [(SelT.selX, V.Esel, c + V.nZ), (LvT.lvAdX, V.Elad, c), (PhT.phX, V.st.Eph, c + V.oB + V.st.nW),
    (LvT.stAdX, V.st.Ead, c + V.oB), (ChT.childAX, V.st.Ech, c + V.oB + V.st.oA),
    (CholT.cholX, V.st.Ecl, c + V.oB + V.st.oA + V.st.oG), (ChT.childBX, V.st.Ech, c + V.oB + V.st.oA)]

theorem lvSteps_tmpl (V : LvT.LvEnvs) (c : ℕ) :
    (lvSteps V c).map Prod.fst =
      [SelT.selX, LvT.lvAdX, PhT.phX, LvT.stAdX, ChT.childAX, CholT.cholX, ChT.childBX] := rfl

theorem step_xs (q : RT.XP) (E : Env) (sh : ℕ) : Step.xs (q, E, sh) = (q.evalC E sh []).val := by
  rw [RT.XP.evalC_val]; rfl

theorem lvSteps_run (V : LvT.LvEnvs) (c : ℕ) : runSteps (lvSteps V c) = (LvT.lvC V c).val := by
  simp only [runSteps, lvSteps, List.flatMap_cons, List.flatMap_nil, List.append_nil, step_xs, LvT.lvC,
    LvT.stC, ChT.childC, val_bind, val_pure, addN_val]

/-- **The steps of the chain** of the levels `i, …, 1` at offset `c`. -/
def chSteps (C : LvT.ChEnvs) : ℕ → ℕ → List Step
  | 0, _ => []
  | i + 1, c => lvSteps (C.lv i) (c + C.sh i) ++
      ((LvT.chAdX, C.Ead i, c) :: chSteps C i (c + C.inC (i + 1) + C.len i))

theorem runSteps_append (l₁ l₂ : List Step) : runSteps (l₁ ++ l₂) = runSteps l₁ ++ runSteps l₂ := by
  simp [runSteps]

theorem runSteps_cons (s : Step) (l : List Step) : runSteps (s :: l) = s.xs ++ runSteps l := by
  simp [runSteps]

theorem chSteps_run (C : LvT.ChEnvs) : ∀ i c, runSteps (chSteps C i c) = (LvT.chC C i c).val
  | 0, c => by simp [chSteps, runSteps, LvT.chC]
  | i + 1, c => by
    rw [chSteps, runSteps_append, runSteps_cons, lvSteps_run, chSteps_run C i, step_xs]
    simp only [LvT.chC, val_bind, val_pure, addN_val]

theorem chSteps_length (C : LvT.ChEnvs) : ∀ i c, (chSteps C i c).length = 8 * i
  | 0, c => rfl
  | i + 1, c => by
    rw [chSteps, List.length_append, List.length_cons, chSteps_length C i]
    simp [lvSteps]; omega

/-! ### The first stage -/

/-- **The steps of the first stage**: the decoder, the inputs, the chain at `oA`. -/
def pwSteps (P : FirstWT.PWEnvs) : List Step :=
  (FirstWT.decWX, P.Edec, 0) :: (FirstWT.adWX, P.Ead, 0) :: chSteps P.ch P.J P.oA

theorem pwSteps_run (P : FirstWT.PWEnvs) : runSteps (pwSteps P) = (FirstWT.progWC P).val := by
  rw [pwSteps, runSteps_cons, runSteps_cons, chSteps_run, step_xs, step_xs]
  simp only [FirstWT.progWC, val_bind, val_pure]

/--  **The steps of the first stage at the environments have the entries of the first stage.** -/
theorem pwSteps_at (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    runSteps (pwSteps (FirstWT.pWEnvs n p r Uin)) = WireP.prog n p r (AddrP.Mtop n p Uin) := by
  rw [pwSteps_run, FirstWT.progWC_val_at]

theorem pwSteps_length (P : FirstWT.PWEnvs) : (pwSteps P).length = 8 * P.J + 2 := by
  simp only [pwSteps, List.length_cons, chSteps_length]

/-- **The word circuit of the first stage** is the two constants and the gates of its steps, folded from
the initial state. -/
theorem wordCirc_steps (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    WireM.wordCirc n p r Uin = Gt.const 0 :: Gt.const 1 ::
      (foldS (Bin.PrmB.Wh n p) (WireP.nIn n p r * Bin.PrmB.Wh n p) (WireP.nIn n p r * Bin.PrmB.Wh n p + 1)
        (pwSteps (FirstWT.pWEnvs n p r Uin))
        (WireP.nIn n p r * Bin.PrmB.Wh n p + 2, inWords (Bin.PrmB.Wh n p), id, WireP.nIn n p r,
          WireP.nIn n p r)).1 := by
  rw [foldS_stage, pwSteps_at]
  rfl

/-! ### A stage of one template -/

/-- **A stage of one template is one step at shift `0`.** -/
theorem stage_steps (W nIn : ℕ) (q : RT.XP) (E : Env) :
    xwcirc W nIn (xletsProg nIn (q.eval E [])) =
      Gt.const 0 :: Gt.const 1 :: (foldS W (nIn * W) (nIn * W + 1) [(q, E, 0)]
        (nIn * W + 2, inWords W, id, nIn, nIn)).1 := by
  rw [foldS_stage]
  congr 2
  simp [runSteps, Step.xs, GenS.map_xshift_zero]

/-! ### `XLetsOK` of a step -/

/-- **The `XLetsOK` hypothesis of a step** inside a list of steps, from the stage's. -/
theorem step_ok {l₁ l₂ : List Step} {s : Step} {t : ℕ} (h : XLetsOK (runSteps (l₁ ++ s :: l₂)) t) :
    XLetsOK s.xs (t + (runSteps l₁).length) := by
  rw [runSteps_append, runSteps_cons, ← List.append_assoc] at h
  exact XLetsOK_infix h

/-- The first stage satisfies `XLetsOK` at `n_in` under the input promise (`WireP.prog_ok'`), so every
step of it does. -/
theorem pw_step_ok {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.Adm n p Uin) {l₁ l₂ : List Step} {s : Step}
    (hl : pwSteps (FirstWT.pWEnvs n p r Uin) = l₁ ++ s :: l₂) :
    XLetsOK s.xs (WireP.nIn n p r + (runSteps l₁).length) := by
  apply step_ok
  rw [← hl, pwSteps_at]
  exact WireP.prog_ok' hA

end W1k

end IBC

end LinearQuerySynthesis

