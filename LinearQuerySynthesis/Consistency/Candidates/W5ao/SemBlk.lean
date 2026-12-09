import LinearQuerySynthesis.Consistency.Candidates.W5ao.SemRow
set_option autoImplicit false

/-!
`encLEs_complete`: TwinLX's encoding of `(WiredRowsFinish.complete d b E rs).map zeroCst` is, gate after
gate, row after row, column after column, the template `tmpl` of the row (`rowP`), then the finishing
block `finSpec` (two records `recF` per entry pair).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open Elem WordNumerics SLC

/-! ## Templates -/

/-- An expression of one instruction, closed. -/
def rec8 (op p q : ℤ) : List ℤ := [op, p, q, 0, 6, -1, 0, 0]

/-- A doubled expression of one instruction, closed. -/
def rec16 (op p q : ℤ) : List ℤ := [op, p, q, 0, op, p, q, 0, 2, -2, -1, 0, 6, -1, 0, 0]

/-- The variable of row `x`, column `j`, coordinate `c` of a block at `o`. -/
def ps (o d4 x j c : ℕ) : ℤ := ((o + (c + 4 * j + d4 * x) : ℕ) : ℤ)

/-- **The four entries of row `r` at column `j`.** -/
def tmpl (r : ℕ × ℕ × ℕ × ℕ) (o d4 j : ℕ) : List ℤ :=
  if r.1 = 0 then
    rec8 2 (ps o d4 r.2.1 j 0) (ps o d4 r.2.1 j 0) ++ rec8 2 (ps o d4 r.2.1 j 1) (ps o d4 r.2.1 j 1) ++
      rec8 2 (ps o d4 r.2.1 j 2) (ps o d4 r.2.1 j 2) ++ rec8 2 (ps o d4 r.2.1 j 3) (ps o d4 r.2.1 j 3)
  else if r.1 = 1 then
    rec8 (3 - (r.2.2.2 : ℤ)) (ps o d4 r.2.1 j 2) (ps o d4 r.2.1 j 3) ++
      rec8 (2 + (r.2.2.2 : ℤ)) (ps o d4 r.2.1 j 3) (ps o d4 r.2.1 j 2) ++
      rec16 (3 - (r.2.2.2 : ℤ)) (ps o d4 r.2.1 j 0) (ps o d4 r.2.1 j 1) ++
      rec16 (2 + (r.2.2.2 : ℤ)) (ps o d4 r.2.1 j 1) (ps o d4 r.2.1 j 0)
  else
    rec8 (2 + (r.2.2.2 : ℤ)) (ps o d4 r.2.1 j 2) (ps o d4 r.2.2.1 j 2) ++
      rec8 (2 + (r.2.2.2 : ℤ)) (ps o d4 r.2.1 j 3) (ps o d4 r.2.2.1 j 3) ++
      rec16 (2 + (r.2.2.2 : ℤ)) (ps o d4 r.2.1 j 0) (ps o d4 r.2.2.1 j 0) ++
      rec16 (2 + (r.2.2.2 : ℤ)) (ps o d4 r.2.1 j 1) (ps o d4 r.2.2.1 j 1)

/-- One entry of the finishing block, constants zeroed. -/
def recF (u E : ℕ) : List ℤ :=
  [1, 0, 0, 0, 4, -1, (u : ℤ), 0, 1, 0, 0, 0, 4, -1, ((u + 2 : ℕ) : ℤ), 0, 2, -3, -1, 0, 5, -1, (E : ℤ), 0,
    6, -1, 0, 0]

/-- The encoding of an expression as an entry of a let-program. -/
def encE (x : WExp) : List ℤ := TwinLX.encLE (.e x)

/-- The row `i` of a row map, in numbers (`(0, 0, 0, 0)` past the end). -/
def rowPt {d : ℕ} (r : Fin d → Row d) (i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if h : i < d then rowP (r ⟨i, h⟩) else (0, 0, 0, 0)

/-- **The finishing block** at `o`, shift `E`, in numbers. -/
def finSpec (d o E : ℕ) : List ℤ :=
  (List.range d).flatMap fun x => (List.range d).flatMap fun y =>
    recF (o + (0 + 4 * y + d * 4 * x)) E ++ recF (o + (1 + 4 * y + d * 4 * x)) E

theorem dite_pos' {c : Prop} [Decidable c] (h : c) {α : Sort*} {t : c → α} {e : ¬c → α} :
    dite c t e = t h := by simp [h]

/-! ## Expressions -/

theorem zeroCst_expr {α : Type} (fm : WiredRows.Form α) (get : α → ℕ) :
    zeroCst (WiredRows.expr fm get) = WiredRows.expr fm get := by
  obtain ⟨b, m⟩ := fm
  cases b <;> cases m with
  | one => rfl
  | two s i j => cases s <;> rfl

theorem pos_val (d k : ℕ) (i : Fin d) (j : Fin k) (c : Fin 4) :
    ((WiredRows.pos d k (i, j, c) : Fin (WiredRows.cells d k)) : ℕ) = c + 4 * j + k * 4 * i := by
  simp [WiredRows.pos, finProdFinEquiv_apply_val]

theorem index_val (d k : ℕ) (i : Fin d) (j : Fin k) (c : Fin 2) :
    ((WiredRowsFinish.index d k (i, j, c) : Fin (d * (k * 2))) : ℕ) = c + 2 * j + k * 2 * i := by
  simp [WiredRowsFinish.index, finProdFinEquiv_apply_val]

/-- **The four entries of a row** (`WiredRows.node` at the coordinates `0, 1, 2, 3`). -/
theorem node_tmpl {d : ℕ} (rw : Row d) (o : ℕ) (j : Fin d) :
    (List.range 4).flatMap (fun c => if h : c < 4 then encE (WiredRows.expr (WiredRows.form rw ⟨c, h⟩)
      (fun x : Fin d × Fin 4 => o + (WiredRows.pos d d (x.1, j, x.2) : ℕ))) else []) =
      tmpl (rowP rw) o (d * 4) j := by
  cases rw with
  | copy x =>
    simp [List.range_succ, WiredRows.form, WiredRows.expr, encE, TwinLX.encLE, TwinLX.encWE, TwinLX.opd,
      tmpl, rowP, rec8, ps, pos_val]
  | phase x adj =>
    cases adj <;>
    simp [List.range_succ, WiredRows.form, WiredRows.expr, encE, TwinLX.encLE, TwinLX.encWE, TwinLX.opd,
      tmpl, rowP, rec8, rec16, ps, pos_val, WExp.size]
  | butterfly x y sub =>
    cases sub <;>
    simp [List.range_succ, WiredRows.form, WiredRows.expr, encE, TwinLX.encLE, TwinLX.encWE, TwinLX.opd,
      tmpl, rowP, rec8, rec16, ps, pos_val, WExp.size]


/-! ## Blocks -/

theorem flatMap_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.range n).flatMap fun a => if h : a < n then g (f ⟨a, h⟩) else [] := by
  rw [List.ofFn_eq_map, List.flatMap_map]
  exact finRange_flatMap n _ _ (fun j hj => by simp [hj])


theorem range2_flatMap {β : Type} (h : ℕ → List β) :
    (List.range 2).flatMap h = h 0 ++ h 1 := by
  simp [List.range_succ]

/-- **One block** (one row map at `o`). -/
theorem block_enc {d : ℕ} (r : Fin d → Row d) (o : ℕ) :
    ((WiredRows.block d r o).map zeroCst).flatMap encE =
      (List.range d).flatMap fun i => (List.range d).flatMap fun j => tmpl (rowPt r i) o (d * 4) j := by
  rw [WiredRows.block, List.map_ofFn, flatMap_ofFn]
  simp only [WiredRows.cells]
  rw [flatMap_range_mul]
  refine List.flatMap_congr (fun i hi => ?_)
  have hi' : i < d := List.mem_range.mp hi
  rw [flatMap_range_mul]
  refine List.flatMap_congr (fun j hj => ?_)
  have hj' : j < d := List.mem_range.mp hj
  rw [rowPt, dite_pos' hi', ← node_tmpl (r ⟨i, hi'⟩) o ⟨j, hj'⟩]
  refine List.flatMap_congr (fun c hc => ?_)
  have hc' : c < 4 := List.mem_range.mp hc
  have hlt : i * (d * 4) + (j * 4 + c) < d * (d * 4) := by
    have : i * (d * 4) + (j * 4 + c) < (i + 1) * (d * 4) := by nlinarith
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hi')
  rw [dite_pos' hlt, dite_pos' hc']
  have hpos : (⟨i * (d * 4) + (j * 4 + c), hlt⟩ : Fin (WiredRows.cells d d)) =
      WiredRows.pos d d (⟨i, hi'⟩, ⟨j, hj'⟩, ⟨c, hc'⟩) := by
    apply Fin.ext; rw [pos_val]; simp only; ring
  simp only [Function.comp, hpos, WiredRows.node, Equiv.symm_apply_apply, zeroCst_expr]

/-- **The chronological program**, block after block. -/
theorem program_enc {d : ℕ} : ∀ (rs : List (Fin d → Row d)) (o : ℕ),
    ((WiredRows.program d rs o).map zeroCst).flatMap encE =
      (List.range rs.length).flatMap fun t => (List.range d).flatMap fun i => (List.range d).flatMap fun j =>
        tmpl (rowPt (rs.getD t fun x => .copy x) i) (o + t * WiredRows.cells d d) (d * 4) j
  | [], _ => by simp [WiredRows.program]
  | r :: rs, o => by
    rw [WiredRows.program, List.map_append, List.flatMap_append, block_enc, program_enc rs,
      List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    · simp
    · refine List.flatMap_congr (fun t _ => ?_)
      simp only [List.getD_cons_succ]
      rw [show o + (t + 1) * WiredRows.cells d d = o + WiredRows.cells d d + t * WiredRows.cells d d by ring]

/-- **The finishing block.** -/
theorem finBlock_enc (d b E o : ℕ) :
    ((WiredRowsFinish.finBlock d d b E o).map zeroCst).flatMap encE = finSpec d o E := by
  rw [WiredRowsFinish.finBlock, List.map_ofFn, flatMap_ofFn, flatMap_range_mul, finSpec]
  refine List.flatMap_congr (fun x hx => ?_)
  have hx' : x < d := List.mem_range.mp hx
  rw [flatMap_range_mul]
  refine List.flatMap_congr (fun y hy => ?_)
  have hy' : y < d := List.mem_range.mp hy
  rw [range2_flatMap]
  have key : ∀ c (hc : c < 2), (if h : x * (d * 2) + (y * 2 + c) < d * (d * 2) then
      encE ((zeroCst ∘ WiredRowsFinish.term b E o) ⟨x * (d * 2) + (y * 2 + c), h⟩) else []) =
      recF (o + (c + 4 * y + d * 4 * x)) E := by
    intro c hc
    have hlt : x * (d * 2) + (y * 2 + c) < d * (d * 2) := by
      have : x * (d * 2) + (y * 2 + c) < (x + 1) * (d * 2) := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hx')
    rw [dite_pos' hlt]
    have hidx : (⟨x * (d * 2) + (y * 2 + c), hlt⟩ : Fin (d * (d * 2))) =
        WiredRowsFinish.index d d (⟨x, hx'⟩, ⟨y, hy'⟩, ⟨c, hc⟩) := by
      apply Fin.ext; rw [index_val]; simp only; ring
    rw [Function.comp, hidx]
    simp only [WiredRowsFinish.term, Equiv.symm_apply_apply, WiredRowsFinish.fExpr, zeroCst, encE,
      TwinLX.encLE, TwinLX.encWE, TwinLX.opd, WExp.size, pos_val, recF]
    rw [show o + (c + 2 + 4 * y + d * 4 * x) = o + (c + 4 * y + d * 4 * x) + 2 by ring]
    norm_num
  rw [key 0 (by norm_num), key 1 (by norm_num)]

theorem encLEs_map : ∀ xs : List WExp, TwinLX.encLEs (xs.map Refined.LX.LE.e) = xs.flatMap encE
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.flatMap_cons, ← encLEs_map xs]
    rfl

/-- **The zeroed let-program of `complete`**, in TwinLX's encoding. -/
theorem encLEs_complete {d : ℕ} (b E : ℕ) (rs : List (Fin d → Row d)) :
    TwinLX.encLEs (((WiredRowsFinish.complete d b E rs).map zeroCst).map Refined.LX.LE.e) =
      (List.range rs.length).flatMap (fun t => (List.range d).flatMap fun i => (List.range d).flatMap fun j =>
        tmpl (rowPt (rs.getD t fun x => .copy x) i) (t * WiredRows.cells d d) (d * 4) j) ++
      finSpec d (rs.length * WiredRows.cells d d) (E + rs.length) := by
  rw [encLEs_map, WiredRowsFinish.complete, List.map_append, List.flatMap_append, program_enc,
    finBlock_enc]
  simp

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
