import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.FirstW

/-!
# A stage is a sequence of compile steps

Pure Lean, no machine. The let-compiler and the gate compiler of the package split over appended entry
lists (`xletsCompC_append`, `xcompWC_append`), so compiling a concatenation is compiling the parts in
sequence, the compile state threaded through (`compC_append`). Hence a list of template pieces
`(E, sh, q)` compiled one `stepC` at a time (`stepsC`, which advances `t` by `(q.eval E []).length`, as
the postcondition of `F1bStmtT` in `W1i/Stmt.lean` does: advancing wire counter `k` by `|gates|`, variable counter `t` by `|q.eval E []|`, and register counter `nv` by `|instructions|`) gives the value and the counted cost of compiling all their entries
at once (`stepsC_eq`).
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC Refined.GenS RandomSubcubic

namespace F1bW1i

/-! ### Appended entry lists -/

theorem xletsCompC_append : ∀ (xs ys : List XE) (env : ℕ → ℕ) (t n : ℕ),
    (GenX.xletsCompC (xs ++ ys) env t n).val =
      ((GenX.xletsCompC xs env t n).val.1 ++
          (GenX.xletsCompC ys (GenX.xletsCompC xs env t n).val.2 (t + xs.length)
            (n + (GenX.xletsCompC xs env t n).val.1.length)).val.1,
        (GenX.xletsCompC ys (GenX.xletsCompC xs env t n).val.2 (t + xs.length)
            (n + (GenX.xletsCompC xs env t n).val.1.length)).val.2) ∧
    (GenX.xletsCompC (xs ++ ys) env t n).cost = (GenX.xletsCompC xs env t n).cost +
      (GenX.xletsCompC ys (GenX.xletsCompC xs env t n).val.2 (t + xs.length)
        (n + (GenX.xletsCompC xs env t n).val.1.length)).cost
  | [], ys, env, t, n => by simp [GenX.xletsCompC]
  | x :: xs, ys, env, t, n => by
    obtain ⟨c1, -, c3⟩ := GenX.xcompEC_val env x n
    have hlen : (GenX.xcompEC env x n).val.2.2 = n + (GenX.xcompEC env x n).val.1.length := by rw [c3, c1]
    obtain ⟨i1, i2⟩ := xletsCompC_append xs ys (Function.update env t (GenX.xcompEC env x n).val.2.1)
      (t + 1) (GenX.xcompEC env x n).val.2.2
    have ht : t + 1 + xs.length = t + (xs.length + 1) := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, GenX.xletsCompC, val_bind, addN_val, val_pure, i1, List.length_cons,
        List.length_append, List.append_assoc, ht]
      rw [hlen, Nat.add_assoc]
    · obtain ⟨-, j2⟩ := xletsCompC_append xs ys (Function.update env t (GenX.xcompEC env x n).val.2.1)
        (t + 1) (n + (GenX.xcompEC env x n).val.1.length)
      simp only [List.cons_append, GenX.xletsCompC, val_bind, cost_bind, addN_val, addN_cost, val_pure,
        cost_pure]
      rw [hlen, j2]
      simp only [List.length_cons, List.length_append, ht, Nat.add_assoc]
      omega

theorem xcompWC_append (W z0 z1 pW : ℕ) : ∀ (p q : List XIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (GenX.xcompWC W z0 z1 pW k R n (p ++ q)).val =
      ((GenX.xcompWC W z0 z1 pW k R n p).val.1 ++
          (GenX.xcompWC W z0 z1 pW (k + (GenX.xcompWC W z0 z1 pW k R n p).val.1.length)
            (GenX.xcompWC W z0 z1 pW k R n p).val.2 (n + p.length) q).val.1,
        (GenX.xcompWC W z0 z1 pW (k + (GenX.xcompWC W z0 z1 pW k R n p).val.1.length)
            (GenX.xcompWC W z0 z1 pW k R n p).val.2 (n + p.length) q).val.2) ∧
    (GenX.xcompWC W z0 z1 pW k R n (p ++ q)).cost = (GenX.xcompWC W z0 z1 pW k R n p).cost +
      (GenX.xcompWC W z0 z1 pW (k + (GenX.xcompWC W z0 z1 pW k R n p).val.1.length)
        (GenX.xcompWC W z0 z1 pW k R n p).val.2 (n + p.length) q).cost
  | [], q, k, R, n => by simp [GenX.xcompWC]
  | ins :: p, q, k, R, n => by
    obtain ⟨i1, i2⟩ := xcompWC_append W z0 z1 pW p q
      (k + (GenX.xcompInsC W z0 z1 pW k R ins).val.1.length)
      (Function.update R n (GenX.xcompInsC W z0 z1 pW k R ins).val.2) (n + 1)
    have hn : n + 1 + p.length = n + (p.length + 1) := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, GenX.xcompWC, val_bind, addN_val, lenC_val, val_pure, i1,
        List.length_cons, List.length_append, List.append_assoc, hn, Nat.add_assoc]
    · simp only [List.cons_append, GenX.xcompWC, val_bind, cost_bind, addN_val, addN_cost, lenC_val,
        val_pure, cost_pure, i1, i2, List.length_cons, List.length_append, hn, Nat.add_assoc]
      omega

/-! ### The compile of an entry list, and its split -/

/-- **The compile of an entry list**: let-compile from variable `t` and register `nv`, then gate-compile
from wire `k` on the word table `R` (the part of `stepC` after the evaluation). -/
def compC (xs : List XE) (W z0 z1 pW k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    Cnt ((List Gt × (ℕ → List ℕ)) × (List XIns × (ℕ → ℕ))) := do
  let r ← GenX.xletsCompC xs vm t nv
  let c ← GenX.xcompWC W z0 z1 pW k R nv r.1
  pure (c, r)

theorem stepC_eq_compC (E : Env) (sh : ℕ) (q : RT.XP) (W z0 z1 pW k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ)
    (t nv : ℕ) : stepC E sh q W z0 z1 pW k R vm t nv = (q.evalC E sh [] >>= fun xs => compC xs W z0 z1 pW k R vm t nv) :=
  rfl

theorem compC_append (xs ys : List XE) (W z0 z1 pW k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    (compC (xs ++ ys) W z0 z1 pW k R vm t nv).val =
      (((compC xs W z0 z1 pW k R vm t nv).val.1.1 ++
          (compC ys W z0 z1 pW (k + (compC xs W z0 z1 pW k R vm t nv).val.1.1.length)
            (compC xs W z0 z1 pW k R vm t nv).val.1.2 (compC xs W z0 z1 pW k R vm t nv).val.2.2
            (t + xs.length) (nv + (compC xs W z0 z1 pW k R vm t nv).val.2.1.length)).val.1.1,
        (compC ys W z0 z1 pW (k + (compC xs W z0 z1 pW k R vm t nv).val.1.1.length)
            (compC xs W z0 z1 pW k R vm t nv).val.1.2 (compC xs W z0 z1 pW k R vm t nv).val.2.2
            (t + xs.length) (nv + (compC xs W z0 z1 pW k R vm t nv).val.2.1.length)).val.1.2),
       ((compC xs W z0 z1 pW k R vm t nv).val.2.1 ++
          (compC ys W z0 z1 pW (k + (compC xs W z0 z1 pW k R vm t nv).val.1.1.length)
            (compC xs W z0 z1 pW k R vm t nv).val.1.2 (compC xs W z0 z1 pW k R vm t nv).val.2.2
            (t + xs.length) (nv + (compC xs W z0 z1 pW k R vm t nv).val.2.1.length)).val.2.1,
        (compC ys W z0 z1 pW (k + (compC xs W z0 z1 pW k R vm t nv).val.1.1.length)
            (compC xs W z0 z1 pW k R vm t nv).val.1.2 (compC xs W z0 z1 pW k R vm t nv).val.2.2
            (t + xs.length) (nv + (compC xs W z0 z1 pW k R vm t nv).val.2.1.length)).val.2.2)) ∧
    (compC (xs ++ ys) W z0 z1 pW k R vm t nv).cost = (compC xs W z0 z1 pW k R vm t nv).cost +
      (compC ys W z0 z1 pW (k + (compC xs W z0 z1 pW k R vm t nv).val.1.1.length)
        (compC xs W z0 z1 pW k R vm t nv).val.1.2 (compC xs W z0 z1 pW k R vm t nv).val.2.2
        (t + xs.length) (nv + (compC xs W z0 z1 pW k R vm t nv).val.2.1.length)).cost := by
  obtain ⟨l1, l2⟩ := xletsCompC_append xs ys vm t nv
  obtain ⟨c1, c2⟩ := xcompWC_append W z0 z1 pW (GenX.xletsCompC xs vm t nv).val.1
    (GenX.xletsCompC ys (GenX.xletsCompC xs vm t nv).val.2 (t + xs.length)
      (nv + (GenX.xletsCompC xs vm t nv).val.1.length)).val.1 k R nv
  refine ⟨?_, ?_⟩
  · simp only [compC, val_bind, val_pure, l1, c1]
  · simp only [compC, val_bind, cost_bind, val_pure, cost_pure, l1, l2, c1, c2]
    omega

/-! ### Sequences of steps -/

/-- A template piece: the environment, the variable shift and the program template. -/
abbrev Piece : Type := Env × ℕ × RT.XP

/-- The entries of a list of pieces. -/
def evalAll (ps : List Piece) : List XE := ps.flatMap fun p => (p.2.2.eval p.1 []).map (XE.shift p.2.1)

/-- The counted entries of a list of pieces. -/
def evalAllC : List Piece → Cnt (List XE)
  | [] => pure []
  | p :: ps => do
    let xs ← p.2.2.evalC p.1 p.2.1 []
    let ys ← evalAllC ps
    pure (xs ++ ys)

theorem evalAllC_val : ∀ ps : List Piece, (evalAllC ps).val = evalAll ps
  | [] => rfl
  | p :: ps => by
    simp only [evalAllC, val_bind, val_pure, RT.XP.evalC_val, evalAllC_val ps, evalAll, List.flatMap_cons]

/-- **A sequence of compile steps**, threading the compile state as in `F1bStmtT` (`W1i/Stmt.lean`): wire
`k + |gates|`, the new table and map, variable `t + |q.eval E []|`, register `nv + |instructions|`. -/
def stepsC (W z0 z1 pW : ℕ) : List Piece → ℕ → (ℕ → List ℕ) → (ℕ → ℕ) → ℕ → ℕ →
    Cnt ((List Gt × (ℕ → List ℕ)) × (List XIns × (ℕ → ℕ)))
  | [], _, R, vm, _, _ => pure (([], R), ([], vm))
  | p :: ps, k, R, vm, t, nv => do
    let a ← stepC p.1 p.2.1 p.2.2 W z0 z1 pW k R vm t nv
    let b ← stepsC W z0 z1 pW ps (k + a.1.1.length) a.1.2 a.2.2 (t + (p.2.2.eval p.1 []).length)
      (nv + a.2.1.length)
    pure ((a.1.1 ++ b.1.1, b.1.2), (a.2.1 ++ b.2.1, b.2.2))

/-- **A sequence of steps compiles all the entries at once**: the same value, and the counted cost of
evaluating the pieces plus the compile of their entries. -/
theorem stepsC_eq (W z0 z1 pW : ℕ) : ∀ (ps : List Piece) (k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ),
    (stepsC W z0 z1 pW ps k R vm t nv).val = (compC (evalAll ps) W z0 z1 pW k R vm t nv).val ∧
    (stepsC W z0 z1 pW ps k R vm t nv).cost =
      (evalAllC ps).cost + (compC (evalAll ps) W z0 z1 pW k R vm t nv).cost
  | [], k, R, vm, t, nv => by simp [stepsC, evalAll, evalAllC, compC, GenX.xletsCompC, GenX.xcompWC]
  | p :: ps, k, R, vm, t, nv => by
    have hl : ((p.2.2.eval p.1 []).map (XE.shift p.2.1)).length = (p.2.2.eval p.1 []).length :=
      List.length_map _
    obtain ⟨a1, a2⟩ := compC_append ((p.2.2.eval p.1 []).map (XE.shift p.2.1)) (evalAll ps) W z0 z1 pW k R
      vm t nv
    obtain ⟨i1, i2⟩ := stepsC_eq W z0 z1 pW ps
      (k + (compC ((p.2.2.eval p.1 []).map (XE.shift p.2.1)) W z0 z1 pW k R vm t nv).val.1.1.length)
      (compC ((p.2.2.eval p.1 []).map (XE.shift p.2.1)) W z0 z1 pW k R vm t nv).val.1.2
      (compC ((p.2.2.eval p.1 []).map (XE.shift p.2.1)) W z0 z1 pW k R vm t nv).val.2.2
      (t + (p.2.2.eval p.1 []).length)
      (nv + (compC ((p.2.2.eval p.1 []).map (XE.shift p.2.1)) W z0 z1 pW k R vm t nv).val.2.1.length)
    rw [hl] at a1 a2
    have ev : evalAll (p :: ps) = (p.2.2.eval p.1 []).map (XE.shift p.2.1) ++ evalAll ps := by
      simp [evalAll]
    refine ⟨?_, ?_⟩
    · simp only [stepsC, stepC_eq_compC, val_bind, val_pure, RT.XP.evalC_val, i1, ev, a1]
    · simp only [stepsC, stepC_eq_compC, val_bind, cost_bind, cost_pure, RT.XP.evalC_val, i1,
        i2, ev, a2, evalAllC]
      omega

/-! ### The first stage on wire addresses as a list of pieces -/

/-- The pieces of the feedback update `ChT.childC E Ec oG c`. -/
def childPieces (E Ec : Env) (oG c : ℕ) : List Piece :=
  [(E, c, ChT.childAX), (Ec, c + oG, CholT.cholX), (E, c, ChT.childBX)]

/-- The pieces of a stage `LvT.stC S c`. -/
def stPieces (S : LvT.StEnvs) (c : ℕ) : List Piece :=
  [(S.Eph, c + S.nW, PhT.phX), (S.Ead, c, LvT.stAdX)] ++ childPieces S.Ech S.Ecl S.oG (c + S.oA)

/-- The pieces of a level `LvT.lvC V c`. -/
def lvPieces (V : LvT.LvEnvs) (c : ℕ) : List Piece :=
  [(V.Esel, c + V.nZ, SelT.selX), (V.Elad, c, LvT.lvAdX)] ++ stPieces V.st (c + V.oB)

/-- The pieces of the chain `LvT.chC C i c` (levels `i - 1, …, 0`). -/
def chPieces (C : LvT.ChEnvs) : ℕ → ℕ → List Piece
  | 0, _ => []
  | i + 1, c => lvPieces (C.lv i) (c + C.sh i) ++ ((C.Ead i, c, LvT.chAdX) ::
      chPieces C i (c + C.inC (i + 1) + C.len i))

/-- **The pieces of the first stage** `FirstWT.progWC P`. -/
def fwPieces (P : FirstWT.PWEnvs) : List Piece :=
  (P.Edec, 0, FirstWT.decWX) :: (P.Ead, 0, FirstWT.adWX) :: chPieces P.ch P.J P.oA

theorem evalAll_append (ps qs : List Piece) : evalAll (ps ++ qs) = evalAll ps ++ evalAll qs := by
  simp [evalAll]

theorem evalAllC_append : ∀ (ps qs : List Piece),
    (evalAllC (ps ++ qs)).cost = (evalAllC ps).cost + (evalAllC qs).cost
  | [], qs => by simp [evalAllC]
  | p :: ps, qs => by
    simp only [List.cons_append, evalAllC, cost_bind, cost_pure, evalAllC_append ps qs]
    omega

theorem childC_pieces (E Ec : Env) (oG c : ℕ) :
    (ChT.childC E Ec oG c).val = evalAll (childPieces E Ec oG c) ∧
      (evalAllC (childPieces E Ec oG c)).cost ≤ (ChT.childC E Ec oG c).cost := by
  refine ⟨?_, ?_⟩
  · simp [ChT.childC, childPieces, evalAll, RT.XP.evalC_val]
  · simp only [ChT.childC, childPieces, evalAllC, cost_bind, val_bind, cost_pure, addN_val, addN_cost]
    omega

theorem stC_pieces (S : LvT.StEnvs) (c : ℕ) :
    (LvT.stC S c).val = evalAll (stPieces S c) ∧ (evalAllC (stPieces S c)).cost ≤ (LvT.stC S c).cost := by
  obtain ⟨h1, h2⟩ := childC_pieces S.Ech S.Ecl S.oG (c + S.oA)
  refine ⟨?_, ?_⟩
  · simp only [LvT.stC, stPieces, val_bind, val_pure, addN_val, evalAll_append, h1, RT.XP.evalC_val]
    simp [evalAll]
  · simp only [LvT.stC, stPieces, cost_bind, cost_pure, addN_val, addN_cost, evalAllC_append]
    simp only [evalAllC, cost_bind, val_bind, cost_pure] at h2 ⊢
    omega

theorem lvC_pieces (V : LvT.LvEnvs) (c : ℕ) :
    (LvT.lvC V c).val = evalAll (lvPieces V c) ∧ (evalAllC (lvPieces V c)).cost ≤ (LvT.lvC V c).cost := by
  obtain ⟨h1, h2⟩ := stC_pieces V.st (c + V.oB)
  refine ⟨?_, ?_⟩
  · simp only [LvT.lvC, lvPieces, val_bind, val_pure, addN_val, evalAll_append, h1, RT.XP.evalC_val]
    simp [evalAll]
  · simp only [LvT.lvC, lvPieces, cost_bind, cost_pure, addN_val, addN_cost, evalAllC_append]
    simp only [evalAllC, cost_bind, val_bind, cost_pure] at h2 ⊢
    omega

theorem chC_pieces (C : LvT.ChEnvs) : ∀ (i c : ℕ),
    (LvT.chC C i c).val = evalAll (chPieces C i c) ∧ (evalAllC (chPieces C i c)).cost ≤ (LvT.chC C i c).cost
  | 0, c => by simp [LvT.chC, chPieces, evalAll, evalAllC]
  | i + 1, c => by
    obtain ⟨l1, l2⟩ := lvC_pieces (C.lv i) (c + C.sh i)
    obtain ⟨r1, r2⟩ := chC_pieces C i (c + C.inC (i + 1) + C.len i)
    refine ⟨?_, ?_⟩
    · simp only [LvT.chC, chPieces, val_bind, val_pure, addN_val, evalAll_append, l1, r1, RT.XP.evalC_val]
      simp [evalAll]
    · simp only [LvT.chC, chPieces, cost_bind, cost_pure, addN_val, addN_cost, evalAllC_append]
      simp only [evalAllC, cost_bind, cost_pure] at l2 r2 ⊢
      omega

/-- **The first stage is its list of pieces**: the same entries, at least their counted cost. -/
theorem progWC_pieces (P : FirstWT.PWEnvs) :
    (FirstWT.progWC P).val = evalAll (fwPieces P) ∧
      (evalAllC (fwPieces P)).cost ≤ (FirstWT.progWC P).cost := by
  obtain ⟨h1, h2⟩ := chC_pieces P.ch P.J P.oA
  refine ⟨?_, ?_⟩
  · simp only [FirstWT.progWC, fwPieces, val_bind, val_pure, h1, RT.XP.evalC_val]
    simp [evalAll]
  · simp only [FirstWT.progWC, fwPieces, evalAllC, cost_bind, val_bind, cost_pure] at h2 ⊢
    omega

/-- **The first stage is compiled by F1b steps**: the steps over `fwPieces P`, the compile state threaded
as in `F1bStmtT` (`W1i/Stmt.lean`, advancing `(k, R, vm, t, nv)` step by step), give the compile of `FirstWT.progWC P` (its instructions, variable
map, gates and word table) at no more than the counted cost of `progWC P` plus its compile. -/
theorem firstStage_steps (P : FirstWT.PWEnvs) (W z0 z1 pW k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    (stepsC W z0 z1 pW (fwPieces P) k R vm t nv).val =
        (compC (FirstWT.progWC P).val W z0 z1 pW k R vm t nv).val ∧
      (stepsC W z0 z1 pW (fwPieces P) k R vm t nv).cost ≤
        (FirstWT.progWC P).cost + (compC (FirstWT.progWC P).val W z0 z1 pW k R vm t nv).cost := by
  obtain ⟨h1, h2⟩ := progWC_pieces P
  obtain ⟨s1, s2⟩ := stepsC_eq W z0 z1 pW (fwPieces P) k R vm t nv
  rw [h1]
  exact ⟨s1, by rw [s2]; omega⟩

end F1bW1i

end IBC

end LinearQuerySynthesis

