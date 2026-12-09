import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinComb
set_option autoImplicit false

/-!
`matP d T body` (at depth `d`): run `T` at depth `d + 1` (the output length bound below it), copy what
`T` wrote to the heap, discard it from the output, and run `body` at depth `d + 3` with the length of
the copy (level `d`), the heap length after it (level `d + 1`) and its address (level `d + 2`) bound.
`run_matP`, `work_matP`, `fits_matP`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-- One step of the copy: heap ← output cell `L₀ + i` (levels: `d` = `L₀`, `d + 3` = `i`). -/
def copyBody (d : ℕ) : LProg :=
  .bind .add (.var d) (.var (d + 3)) (.bget (.var (d + 4)) (.push (.var (d + 5))))

/-- **Copy an output to the heap, then continue.** -/
def matP (d : ℕ) (T body : LProg) : LProg :=
  .count (.seq T (.blen (.bind .sub (.var (d + 1)) (.var d) (.loop (.var (d + 2)) (copyBody d)))))
    (.hlen (.bind .sub (.var (d + 1)) (.var d) body))

section Copy

variable {d L₀ : ℕ} {v buf : List ℤ}

theorem copy_step {env3 : List ℤ} (hl : env3.length = d + 3) (hL : env3.getD d 0 = (L₀ : ℤ)) (i : ℕ)
    (m : Mem) (hb : m.buf.getD (L₀ + i) 0 = v.getD i 0) :
    (copyBody d).run (env3 ++ [(i : ℤ)]) m = ⟨m.buf, m.heap ++ [v.getD i 0]⟩ := by
  have e0 : (env3 ++ [(i : ℤ)]).getD d 0 = (L₀ : ℤ) := by rw [getD_snoc_lt (by omega), hL]
  have e3 : (env3 ++ [(i : ℤ)]).getD (d + 3) 0 = (i : ℤ) := getD_snoc_len (by omega)
  simp only [copyBody, LProg.run, Atom.ev, e0, e3, Op.app]
  have e4 : (env3 ++ [(i : ℤ)] ++ [(L₀ : ℤ) + (i : ℤ)]).getD (d + 4) 0 = (L₀ : ℤ) + (i : ℤ) :=
    getD_snoc_len (by simp [hl])
  rw [e4]
  have e5 : ((L₀ : ℤ) + (i : ℤ)).toNat = L₀ + i := by omega
  rw [e5, hb]
  have e6 : (env3 ++ [(i : ℤ)] ++ [(L₀ : ℤ) + (i : ℤ)] ++ [v.getD i 0]).getD (d + 5) 0 = v.getD i 0 :=
    getD_snoc_len (by simp [hl])
  rw [e6]

theorem copy_iter {env3 : List ℤ} (hl : env3.length = d + 3) (hL : env3.getD d 0 = (L₀ : ℤ))
    (hb : ∀ j < v.length, buf.getD (L₀ + j) 0 = v.getD j 0) :
    ∀ (r i : ℕ) (m : Mem), m.buf = buf → i + r = v.length →
      iterM (fun i m' => (copyBody d).run (env3 ++ [(i : ℤ)]) m') i r m = ⟨buf, m.heap ++ v.drop i⟩
  | 0, i, m, hm, hir => by
    have : v.drop i = [] := List.drop_eq_nil_of_le (by omega)
    simp [iterM, this, ← hm]
  | r + 1, i, m, hm, hir => by
    have hi : i < v.length := by omega
    rw [iterM, copy_step hl hL i m (by rw [hm]; exact hb i hi),
      copy_iter hl hL hb r (i + 1) ⟨m.buf, m.heap ++ [v.getD i 0]⟩ hm (by omega),
      List.drop_eq_getElem_cons hi, List.append_assoc]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem copy_work {env3 : List ℤ} (hl : env3.length = d + 3) (hL : env3.getD d 0 = (L₀ : ℤ))
    (hb : ∀ j < v.length, buf.getD (L₀ + j) 0 = v.getD j 0) :
    ∀ (r i : ℕ) (m : Mem), m.buf = buf → i + r = v.length →
      iterW (fun i m' => (copyBody d).run (env3 ++ [(i : ℤ)]) m')
        (fun i m' => (copyBody d).work (env3 ++ [(i : ℤ)]) m') i r m = 7 * r
  | 0, _, _, _, _ => rfl
  | r + 1, i, m, hm, hir => by
    have hi : i < v.length := by omega
    simp only [iterW]
    rw [copy_step hl hL i m (by rw [hm]; exact hb i hi),
      copy_work hl hL hb r (i + 1) ⟨m.buf, m.heap ++ [v.getD i 0]⟩ hm (by omega)]
    simp only [copyBody, LProg.work]
    omega

theorem copy_fits {Z : ℕ} {env3 : List ℤ} (hl : env3.length = d + 3) (hL : env3.getD d 0 = (L₀ : ℤ))
    (hb : ∀ j < v.length, buf.getD (L₀ + j) 0 = v.getD j 0) (hbl : L₀ + v.length ≤ buf.length)
    (hZ : buf.length < 2 ^ Z) :
    ∀ (r i : ℕ) (m : Mem), m.buf = buf → i + r = v.length → m.heap.length + r < 2 ^ Z →
      iterF (fun i m' => (copyBody d).run (env3 ++ [(i : ℤ)]) m')
        (fun i m' => (copyBody d).Fits Z (env3 ++ [(i : ℤ)]) m') i r m
  | 0, _, _, _, _, _ => trivial
  | r + 1, i, m, hm, hir, hh => by
    have hi : i < v.length := by omega
    refine ⟨?_, ?_⟩
    · have e0 : (env3 ++ [(i : ℤ)]).getD d 0 = (L₀ : ℤ) := by rw [getD_snoc_lt (by omega), hL]
      have e3 : (env3 ++ [(i : ℤ)]).getD (d + 3) 0 = (i : ℤ) := getD_snoc_len (by omega)
      have e4 : (env3 ++ [(i : ℤ)] ++ [(L₀ : ℤ) + (i : ℤ)]).getD (d + 4) 0 = (L₀ : ℤ) + (i : ℤ) :=
        getD_snoc_len (by simp [hl])
      simp only [copyBody, LProg.Fits, Atom.ev, e0, e3, Op.app, e4]
      have hbuf : m.buf.length = buf.length := by rw [hm]
      refine ⟨by omega, by omega, by omega⟩
    · beta_reduce
      rw [copy_step hl hL i m (by rw [hm]; exact hb i hi)]
      exact copy_fits hl hL hb hbl hZ r (i + 1) ⟨m.buf, m.heap ++ [v.getD i 0]⟩ hm (by omega) (by simp; omega)

end Copy

section Mat

variable {d : ℕ} {T body : LProg} {env : List ℤ} {m : Mem} {v : List ℤ}

/-- The memory after `T` (run below the bound output length). -/
abbrev matM (T : LProg) (env : List ℤ) (m : Mem) : Mem := T.run (env ++ [(m.buf.length : ℤ)]) m

theorem matP_inner (hd : env.length = d) (hv : (matM T env m).buf = m.buf ++ v) :
    (LProg.seq T (.blen (.bind .sub (.var (d + 1)) (.var d) (.loop (.var (d + 2)) (copyBody d))))).run
      (env ++ [(m.buf.length : ℤ)]) m = ⟨m.buf ++ v, (matM T env m).heap ++ v⟩ := by
  set L₀ := m.buf.length
  set m₁ := matM T env m
  set env1 := env ++ [(L₀ : ℤ)]
  show (LProg.blen _).run env1 m₁ = _
  have hb1 : m₁.buf.length = L₀ + v.length := by rw [hv, List.length_append]
  simp only [LProg.run]
  have e1 : (env1 ++ [(m₁.buf.length : ℤ)]).getD (d + 1) 0 = ((L₀ + v.length : ℕ) : ℤ) := by
    rw [getD_snoc_len (by simp [env1, hd]), hb1]
  have e0 : (env1 ++ [(m₁.buf.length : ℤ)]).getD d 0 = (L₀ : ℤ) := by
    rw [getD_snoc_lt (by simp [env1, hd]), getD_snoc_len (by simp [hd])]
  simp only [Atom.ev, e1, e0, Op.app]
  have ev : ((L₀ + v.length : ℕ) : ℤ) - (L₀ : ℤ) = (v.length : ℤ) := by push_cast; ring
  rw [ev]
  have e2 : (env1 ++ [(m₁.buf.length : ℤ)] ++ [(v.length : ℤ)]).getD (d + 2) 0 = (v.length : ℤ) :=
    getD_snoc_len (by simp [env1, hd])
  rw [e2, Int.toNat_natCast]
  have hl3 : (env1 ++ [(m₁.buf.length : ℤ)] ++ [(v.length : ℤ)]).length = d + 3 := by simp [env1, hd]
  have hL3 : (env1 ++ [(m₁.buf.length : ℤ)] ++ [(v.length : ℤ)]).getD d 0 = (L₀ : ℤ) := by
    rw [getD_snoc_lt (by simp [env1, hd]), e0]
  have hb : ∀ j < v.length, (m.buf ++ v).getD (L₀ + j) 0 = v.getD j 0 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, L₀]
  have := copy_iter hl3 hL3 hb v.length 0 m₁ hv (by omega)
  simpa using this

/-- **What `matP` runs**: the body, with the length, the heap length and the address of the copy
bound, on the old output and the heap of `T` followed by the copy. -/
theorem run_matP (hd : env.length = d) (hv : (matM T env m).buf = m.buf ++ v) :
    (matP d T body).run env m =
      body.run (env ++ [(v.length : ℤ), (((matM T env m).heap.length + v.length : ℕ) : ℤ),
        ((matM T env m).heap.length : ℤ)]) ⟨m.buf, (matM T env m).heap ++ v⟩ := by
  have hp := matP_inner (T := T) hd hv
  generalize hP : (LProg.seq T (.blen (.bind .sub (.var (d + 1)) (.var d)
      (.loop (.var (d + 2)) (copyBody d))))) = P at hp
  have e : matP d T body = .count P (.hlen (.bind .sub (.var (d + 1)) (.var d) body)) := by
    rw [← hP]; rfl
  rw [e]
  simp only [LProg.run, hp, List.length_append, Nat.add_sub_cancel_left]
  set h₁ := (matM T env m).heap.length
  have e1 : (env ++ [(v.length : ℤ)] ++ [((h₁ + v.length : ℕ) : ℤ)]).getD (d + 1) 0 =
      ((h₁ + v.length : ℕ) : ℤ) := getD_snoc_len (by simp [hd])
  have e0 : (env ++ [(v.length : ℤ)] ++ [((h₁ + v.length : ℕ) : ℤ)]).getD d 0 = (v.length : ℤ) := by
    rw [getD_snoc_lt (by simp [hd]), getD_snoc_len (by simp [hd])]
  simp only [Atom.ev, e1, e0, Op.app]
  congr 1
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  congr 3
  simp only [List.cons.injEq, and_true]
  push_cast
  ring

end Mat

end LP

end IBC

end LinearQuerySynthesis

