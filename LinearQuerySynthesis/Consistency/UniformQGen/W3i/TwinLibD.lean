import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLibC
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibD

set_option autoImplicit false

/-!
Proof of `adjNLU_twin` of `TwinIface.lean`, under the same name. The program `adjNLUP` makes two
passes over `encNLU tg os` (on the heap at `a`, `n` cells): pass 1 pushes the start offsets of the
entries (`idxL`), stepping `⌊n / 3⌋` times (an entry has at least three cells); pass 2 reads the offsets
backwards and outputs each entry with its first cell by `adjTag`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem

/-! ### The program -/

/-- Pass 1, an entry (depth `9`: `a, n, h0, c, i, hl, hl - 1, p, p < n`): push `p + width`. -/
def idxProc : LProg :=
  .bind .add (.var 0) (.var 7) (.hget (.var 9) (.bind .eq (.var 10) (.lit 4) (.bind .add (.var 9) (.lit 2)
    (.hget (.var 12) (.bind .mul (.var 11) (.var 13) (.bind .add (.var 14) (.lit 3)
      (.bind .add (.var 7) (.var 15) (.push (.var 16)))))))))

/-- Pass 1, one step (depth `5`): read the last offset `p`; if `p < n`, push the next one. -/
def idxStep : LProg :=
  .hlen (.bind .sub (.var 5) (.lit 1) (.hget (.var 6) (.bind .lt (.var 7) (.var 1) (.ite (.var 8) idxProc .skip))))

/-- Pass 2, the copy loop (depth `23`). -/
def rowJInner : LProg := .bind .add (.var 22) (.var 23) (.hget (.var 24) (.out (.var 25)))

/-- Pass 2, entry `j` (depth `10`: `a, n, h0, c, h1, d, e, i, e - i, j`). -/
def rowJ : LProg :=
  .bind .add (.var 2) (.var 9) (.hget (.var 10) (.bind .add (.var 10) (.lit 1) (.hget (.var 12)
    (.bind .add (.var 0) (.var 11) (.hget (.var 14) (.bind .eq (.var 15) (.lit 1) (.bind .eq (.var 15) (.lit 2)
      (.bind .add (.var 15) (.var 16) (.bind .sub (.var 18) (.var 17) (.seq (.out (.var 19))
        (.bind .sub (.var 13) (.var 11) (.bind .sub (.var 20) (.lit 1) (.bind .add (.var 14) (.lit 1)
          (.loop (.var 21) rowJInner))))))))))))))

/-- Pass 2, step `i` (depth `8`): entry `e - i - 1`. -/
def body2 : LProg := .bind .sub (.var 6) (.var 7) (.bind .sub (.var 8) (.lit 1) rowJ)

/-- **The adjoint of `encNLU` entries** (parameters `[a, n]`). -/
def adjNLUP : LProg :=
  .hlen (.seq (.push (.lit 0)) (.bind .div (.var 1) (.lit 3) (.seq (.loop (.var 3) idxStep)
    (.hlen (.bind .sub (.var 4) (.var 2) (.bind .sub (.var 5) (.lit 1) (.loop (.var 6) body2)))))))

/-! ### Unfolded forms -/

theorem idxStep_run_eq (a n h0 c i p t cl : ℤ) (m : Mem)
    (hp : m.heap.getD ((m.heap.length : ℤ) - 1).toNat 0 = p) (ht : m.heap.getD (a + p).toNat 0 = t)
    (hcl : m.heap.getD (a + p + 2).toNat 0 = cl) :
    idxStep.run ([a, n, h0, c] ++ [i]) m =
      if (if p < n then (1 : ℤ) else 0) ≠ 0 then ⟨m.buf, m.heap ++ [p + ((if t = 4 then 1 else 0) * cl + 3)]⟩
      else m := by
  subst hp ht hcl; rfl

theorem idxStep_work_eq (a n h0 c i p : ℤ) (m : Mem) (hp : m.heap.getD ((m.heap.length : ℤ) - 1).toNat 0 = p) :
    idxStep.work ([a, n, h0, c] ++ [i]) m =
      1 + (1 + (2 + (1 + (1 + if (if p < n then (1 : ℤ) else 0) ≠ 0 then 12 else 0)))) := by
  subst hp; rfl

theorem idxStep_fits_iff (Z : ℕ) (a n h0 c i p t cl : ℤ) (m : Mem)
    (hp : m.heap.getD ((m.heap.length : ℤ) - 1).toNat 0 = p) (ht : m.heap.getD (a + p).toNat 0 = t)
    (hcl : m.heap.getD (a + p + 2).toNat 0 = cl) :
    idxStep.Fits Z ([a, n, h0, c] ++ [i]) m ↔
      ((m.heap.length : ℤ) - 1).natAbs < 2 ^ Z ∧ ((m.heap.length : ℤ) - 1).toNat < m.heap.length ∧
      (if p < n then (1 : ℤ) else 0).natAbs < 2 ^ Z ∧
      (if (if p < n then (1 : ℤ) else 0) ≠ 0 then
        ((a + p).natAbs < 2 ^ Z ∧ (a + p).toNat < m.heap.length ∧ (if t = 4 then (1 : ℤ) else 0).natAbs < 2 ^ Z ∧
          (a + p + 2).natAbs < 2 ^ Z ∧ (a + p + 2).toNat < m.heap.length ∧
          ((if t = 4 then (1 : ℤ) else 0) * cl).natAbs < 2 ^ Z ∧
          ((if t = 4 then (1 : ℤ) else 0) * cl + 3).natAbs < 2 ^ Z ∧
          (p + ((if t = 4 then (1 : ℤ) else 0) * cl + 3)).natAbs < 2 ^ Z ∧ m.heap.length + 1 < 2 ^ Z)
      else True) := by
  simp only [LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, idxStep, idxProc, hp, ht, hcl]

/-- The values pass 2 binds before its copy loop. -/
def rowJEnv (a n h0 c h1 d e i st en t : ℤ) : List ℤ :=
  [a, n, h0, c, h1, d, e, i, e - i, e - i - 1, h0 + (e - i - 1), st, h0 + (e - i - 1) + 1, en, a + st, t,
    if t = 1 then 1 else 0, if t = 2 then 1 else 0, t + (if t = 1 then 1 else 0), adjTag t, en - st,
    en - st - 1, a + st + 1]

theorem body2_run_eq (a n h0 c h1 d e i st en t : ℤ) (m : Mem)
    (hst : m.heap.getD (h0 + (e - i - 1)).toNat 0 = st) (hen : m.heap.getD (h0 + (e - i - 1) + 1).toNat 0 = en)
    (ht : m.heap.getD (a + st).toNat 0 = t) :
    body2.run ([a, n, h0, c, h1, d, e] ++ [i]) m =
      iterM (fun i' m' => rowJInner.run (rowJEnv a n h0 c h1 d e i st en t ++ [(i' : ℤ)]) m') 0
        (en - st - 1).toNat ⟨m.buf ++ [adjTag t], m.heap⟩ := by
  simp only [LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, body2, rowJ, rowJEnv, adjTag, hst, hen, ht]

theorem body2_work_eq (a n h0 c h1 d e i st en t : ℤ) (m : Mem)
    (hst : m.heap.getD (h0 + (e - i - 1)).toNat 0 = st) (hen : m.heap.getD (h0 + (e - i - 1) + 1).toNat 0 = en)
    (ht : m.heap.getD (a + st).toNat 0 = t) :
    body2.work ([a, n, h0, c, h1, d, e] ++ [i]) m =
      1 + (1 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + (2 + (1 + (1 + (1 + (2 + iterW
        (fun i' m' => rowJInner.run (rowJEnv a n h0 c h1 d e i st en t ++ [(i' : ℤ)]) m')
        (fun i' m' => rowJInner.work (rowJEnv a n h0 c h1 d e i st en t ++ [(i' : ℤ)]) m') 0
        (en - st - 1).toNat ⟨m.buf ++ [adjTag t], m.heap⟩)))))))))))))))) := by
  simp only [LProg.run, LProg.work, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, body2, rowJ, rowJEnv, adjTag, hst, hen, ht]

theorem body2_fits_iff (Z : ℕ) (a n h0 c h1 d e i st en t : ℤ) (m : Mem)
    (hst : m.heap.getD (h0 + (e - i - 1)).toNat 0 = st) (hen : m.heap.getD (h0 + (e - i - 1) + 1).toNat 0 = en)
    (ht : m.heap.getD (a + st).toNat 0 = t) :
    body2.Fits Z ([a, n, h0, c, h1, d, e] ++ [i]) m ↔
      (e - i).natAbs < 2 ^ Z ∧ (e - i - 1).natAbs < 2 ^ Z ∧ (h0 + (e - i - 1)).natAbs < 2 ^ Z ∧
      (h0 + (e - i - 1)).toNat < m.heap.length ∧ (h0 + (e - i - 1) + 1).natAbs < 2 ^ Z ∧
      (h0 + (e - i - 1) + 1).toNat < m.heap.length ∧ (a + st).natAbs < 2 ^ Z ∧ (a + st).toNat < m.heap.length ∧
      (if t = 1 then (1 : ℤ) else 0).natAbs < 2 ^ Z ∧ (if t = 2 then (1 : ℤ) else 0).natAbs < 2 ^ Z ∧
      (t + if t = 1 then 1 else 0).natAbs < 2 ^ Z ∧ (adjTag t).natAbs < 2 ^ Z ∧ m.buf.length + 1 < 2 ^ Z ∧
      (en - st).natAbs < 2 ^ Z ∧ (en - st - 1).natAbs < 2 ^ Z ∧ (a + st + 1).natAbs < 2 ^ Z ∧
      iterF (fun i' m' => rowJInner.run (rowJEnv a n h0 c h1 d e i st en t ++ [(i' : ℤ)]) m')
        (fun i' m' => rowJInner.Fits Z (rowJEnv a n h0 c h1 d e i st en t ++ [(i' : ℤ)]) m') 0
        (en - st - 1).toNat ⟨m.buf ++ [adjTag t], m.heap⟩ := by
  simp only [LProg.Fits, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, body2, rowJ, rowJEnv, adjTag, hst, hen, ht]

section InnerJ

variable {E : List ℤ} {b : ℤ}

theorem rowJInner_run (hl : E.length = 23) (hb : E.getD 22 0 = b) (i : ℕ) (buf H : List ℤ) :
    rowJInner.run (E ++ [(i : ℤ)]) ⟨buf, H⟩ = ⟨buf ++ [H.getD (b + i).toNat 0], H⟩ := by
  have e22 : (E ++ [(i : ℤ)]).getD 22 0 = b := by rw [getD_snoc_lt (by omega), hb]
  have e23 : (E ++ [(i : ℤ)]).getD 23 0 = (i : ℤ) := getD_snoc_len (by omega)
  have e24 : (E ++ [(i : ℤ)] ++ [b + i]).getD 24 0 = b + i := getD_snoc_len (by simp [hl])
  have e25 : (E ++ [(i : ℤ)] ++ [b + i] ++ [H.getD (b + i).toNat 0]).getD 25 0 = H.getD (b + i).toNat 0 :=
    getD_snoc_len (by simp [hl])
  simp only [rowJInner, LProg.run, Atom.ev, Op.app, e22, e23, e24, e25]

theorem rowJInner_fits (hl : E.length = 23) (hb : E.getD 22 0 = b) (i Z : ℕ) (buf H : List ℤ)
    (h1 : (b + i).natAbs < 2 ^ Z) (h2 : (b + i).toNat < H.length) (h3 : buf.length + 1 < 2 ^ Z) :
    rowJInner.Fits Z (E ++ [(i : ℤ)]) ⟨buf, H⟩ := by
  have e22 : (E ++ [(i : ℤ)]).getD 22 0 = b := by rw [getD_snoc_lt (by omega), hb]
  have e23 : (E ++ [(i : ℤ)]).getD 23 0 = (i : ℤ) := getD_snoc_len (by omega)
  have e24 : (E ++ [(i : ℤ)] ++ [b + i]).getD 24 0 = b + i := getD_snoc_len (by simp [hl])
  simp only [rowJInner, LProg.Fits, Atom.ev, Op.app, e22, e23, e24]
  exact ⟨h1, h2, h3⟩

theorem rowJInner_work (E : List ℤ) (m : Mem) : rowJInner.work E m = 5 := rfl

end InnerJ

/-- The memory after pass 1. -/
def p1Mem (a n : ℤ) (m : Mem) : Mem :=
  iterM (fun i m' => idxStep.run ([a, n, (m.heap.length : ℤ), n / 3] ++ [(i : ℤ)]) m') 0 (n / 3).toNat
    ⟨m.buf, m.heap ++ [0]⟩

/-- The parameters of pass 2. -/
def p2Env (a n : ℤ) (m : Mem) : List ℤ :=
  [a, n, (m.heap.length : ℤ), n / 3, ((p1Mem a n m).heap.length : ℤ),
    ((p1Mem a n m).heap.length : ℤ) - m.heap.length, ((p1Mem a n m).heap.length : ℤ) - m.heap.length - 1]

theorem top_run_eq (a n : ℤ) (m : Mem) :
    adjNLUP.run [a, n] m = iterM (fun i m' => body2.run (p2Env a n m ++ [(i : ℤ)]) m') 0
      (((p1Mem a n m).heap.length : ℤ) - m.heap.length - 1).toNat (p1Mem a n m) := rfl

theorem top_work_eq (a n : ℤ) (m : Mem) :
    adjNLUP.work [a, n] m = 1 + (2 + (1 + ((2 + iterW
      (fun i m' => idxStep.run ([a, n, (m.heap.length : ℤ), n / 3] ++ [(i : ℤ)]) m')
      (fun i m' => idxStep.work ([a, n, (m.heap.length : ℤ), n / 3] ++ [(i : ℤ)]) m') 0 (n / 3).toNat
      ⟨m.buf, m.heap ++ [0]⟩) + (1 + (1 + (1 + (2 + iterW (fun i m' => body2.run (p2Env a n m ++ [(i : ℤ)]) m')
        (fun i m' => body2.work (p2Env a n m ++ [(i : ℤ)]) m') 0
        (((p1Mem a n m).heap.length : ℤ) - m.heap.length - 1).toNat (p1Mem a n m)))))))) := rfl

theorem top_fits_iff (Z : ℕ) (a n : ℤ) (m : Mem) :
    adjNLUP.Fits Z [a, n] m ↔ m.heap.length + 1 < 2 ^ Z ∧ (n / 3).natAbs < 2 ^ Z ∧
      iterF (fun i m' => idxStep.run ([a, n, (m.heap.length : ℤ), n / 3] ++ [(i : ℤ)]) m')
        (fun i m' => idxStep.Fits Z ([a, n, (m.heap.length : ℤ), n / 3] ++ [(i : ℤ)]) m') 0 (n / 3).toNat
        ⟨m.buf, m.heap ++ [0]⟩ ∧
      (((p1Mem a n m).heap.length : ℤ) - m.heap.length).natAbs < 2 ^ Z ∧
      (((p1Mem a n m).heap.length : ℤ) - m.heap.length - 1).natAbs < 2 ^ Z ∧
      iterF (fun i m' => body2.run (p2Env a n m ++ [(i : ℤ)]) m')
        (fun i m' => body2.Fits Z (p2Env a n m ++ [(i : ℤ)]) m') 0
        (((p1Mem a n m).heap.length : ℤ) - m.heap.length - 1).toNat (p1Mem a n m) := Iff.rfl

/-! ### Loops that output a list per step and keep the heap -/

section OutIterL

variable {g : ℕ → Mem → Mem} {f : ℕ → List ℤ} {H : List ℤ} {K : ℕ}

theorem iterM_outL (hg : ∀ i buf, i < K → g i ⟨buf, H⟩ = ⟨buf ++ f i, H⟩) :
    ∀ (r i : ℕ) (buf : List ℤ), i + r ≤ K →
      iterM g i r ⟨buf, H⟩ = ⟨buf ++ (List.range' i r).flatMap f, H⟩
  | 0, i, buf, _ => by simp [iterM]
  | r + 1, i, buf, h => by
    rw [iterM, hg i buf (by omega), iterM_outL hg r (i + 1) _ (by omega), List.range'_succ]
    simp

theorem iterW_outL (hg : ∀ i buf, i < K → g i ⟨buf, H⟩ = ⟨buf ++ f i, H⟩) {w : ℕ → Mem → ℕ} {c d : ℕ}
    (hw : ∀ i buf, i < K → w i ⟨buf, H⟩ + 2 ≤ c * (f i).length + d) :
    ∀ (r i : ℕ) (buf : List ℤ), i + r ≤ K →
      iterW g w i r ⟨buf, H⟩ ≤ c * ((List.range' i r).flatMap f).length + d * r
  | 0, _, _, _ => by simp [iterW]
  | r + 1, i, buf, h => by
    simp only [iterW]
    rw [hg i buf (by omega)]
    have h1 := hw i buf (by omega)
    have h2 := iterW_outL hg hw r (i + 1) (buf ++ f i) (by omega)
    rw [List.range'_succ, List.flatMap_cons, List.length_append]
    nlinarith

theorem iterF_outL (hg : ∀ i buf, i < K → g i ⟨buf, H⟩ = ⟨buf ++ f i, H⟩) {F : ℕ → Mem → Prop} {Lt : ℕ}
    (hF : ∀ i buf, i < K → buf.length + (f i).length ≤ Lt → F i ⟨buf, H⟩) :
    ∀ (r i : ℕ) (buf : List ℤ), i + r ≤ K → buf.length + ((List.range' i r).flatMap f).length ≤ Lt →
      iterF g F i r ⟨buf, H⟩
  | 0, _, _, _, _ => trivial
  | r + 1, i, buf, h, hb => by
    rw [List.range'_succ, List.flatMap_cons, List.length_append] at hb
    refine ⟨hF i buf (by omega) (by omega), ?_⟩
    rw [hg i buf (by omega)]
    exact iterF_outL hg hF r (i + 1) _ (by omega) (by rw [List.length_append]; omega)

end OutIterL

/-! ### Offsets of the entries -/

section Sem

variable {T : Type} (tg : T → ℤ) (os : List (NOp T))

/-- The offset of entry `k` in `encNLU tg os`. -/
def offU (k : ℕ) : ℕ := (encNLU tg (os.take k)).length

/-- The offsets `0, …, k` (pass 1 pushes them). -/
def idxL (k : ℕ) : List ℤ := (List.range (k + 1)).map (fun t => (offU tg os t : ℤ))


theorem encNLU_split {k : ℕ} (hk : k < os.length) :
    encNLU tg os = encNLU tg (os.take k) ++ (encNU tg os[k] ++ encNLU tg (os.drop (k + 1))) := by
  have h := List.take_append_drop k os
  rw [List.drop_eq_getElem_cons hk] at h
  conv_lhs => rw [← h]
  rw [encNLU_append]
  rfl

theorem offU_succ {k : ℕ} (hk : k < os.length) : offU tg os (k + 1) = offU tg os k + (encNU tg os[k]).length := by
  unfold offU
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, encNLU_append, List.length_append]
  simp [encNLU]

theorem offU_add_drop (k : ℕ) : offU tg os k + (encNLU tg (os.drop k)).length = (encNLU tg os).length := by
  rw [offU, ← List.length_append, ← encNLU_append, List.take_append_drop]

theorem offU_le (k : ℕ) : offU tg os k ≤ (encNLU tg os).length := by
  have := offU_add_drop tg os k; omega

theorem offU_len : offU tg os os.length = (encNLU tg os).length := by simp [offU]

theorem three_le_encNU (o : NOp T) : 3 ≤ (encNU tg o).length := by
  cases o with
  | g e => cases e <;> simp [encNU, encG]
  | look t tgt => simp [encNU]

theorem offU_succ_le {k : ℕ} (hk : k < os.length) :
    offU tg os k + (encNU tg os[k]).length ≤ (encNLU tg os).length := by
  have h := offU_le tg os (k + 1); rwa [offU_succ tg os hk] at h

theorem three_mul_le : ∀ os : List (NOp T), 3 * os.length ≤ (encNLU tg os).length
  | [] => by simp [encNLU]
  | o :: os => by
    have h1 := three_le_encNU tg o
    have h2 := three_mul_le os
    have e : encNLU tg (o :: os) = encNU tg o ++ encNLU tg os := rfl
    rw [e, List.length_append, List.length_cons]
    omega

theorem width_encNU (o : NOp T) :
    (if (encNU tg o).getD 0 0 = 4 then (1 : ℤ) else 0) * (encNU tg o).getD 2 0 + 3 = ((encNU tg o).length : ℤ) := by
  cases o with
  | g e => cases e <;> simp [encNU, encG]
  | look t tgt =>
    simp only [encNU, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, List.length_cons,
      List.length_append, List.length_map, List.length_nil]
    push_cast
    simp
    omega

theorem length_adjRow (r : List ℤ) : (adjRow r).length = r.length := by
  cases r <;> rfl

theorem length_encNLU_adjL : ∀ os : List (NOp T), (encNLU tg (nopAdjL os)).length = (encNLU tg os).length
  | [] => rfl
  | o :: os => by
    have e1 : nopAdjL (o :: os) = nopAdjL os ++ [nopAdj o] := by simp [nopAdjL]
    have e2 : encNLU tg (o :: os) = encNU tg o ++ encNLU tg os := rfl
    have e3 : encNLU tg [nopAdj o] = encNU tg (nopAdj o) := by simp [encNLU]
    rw [e1, encNLU_append, e2, e3, List.length_append, List.length_append, length_encNLU_adjL os,
      encNU_adj, length_adjRow]
    omega

theorem encNLU_adjL : encNLU tg (nopAdjL os) = ((os.map (encNU tg)).reverse.map adjRow).flatten := by
  show ((nopAdjL os).map (encNU tg)).flatten = _
  rw [nopAdjL, List.map_reverse, List.map_map, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left (fun o _ => encNU_adj tg o)

theorem idxL_length (k : ℕ) : (idxL tg os k).length = k + 1 := by simp [idxL]

theorem idxL_succ (k : ℕ) : idxL tg os (k + 1) = idxL tg os k ++ [(offU tg os (k + 1) : ℤ)] := by
  simp [idxL, List.range_succ]

theorem idxL_zero : idxL tg os 0 = [0] := by simp [idxL, offU, encNLU]

theorem idxL_read (H0 : List ℤ) {k t : ℕ} (ht : t ≤ k) :
    (H0 ++ idxL tg os k).getD (H0.length + t) 0 = (offU tg os t : ℤ) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [idxL, show t < k + 1 by omega]

/-- A cell of entry `k`, on a heap that starts with `H0`. -/
theorem cell_read {b H0 : List ℤ} {a : ℕ} (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) {k : ℕ} (hk : k < os.length)
    {c : ℕ} (hc : c < (encNU tg os[k]).length) (t : List ℤ) :
    (H0 ++ t).getD (a + offU tg os k + c) 0 = (encNU tg os[k]).getD c 0 := by
  rw [encNLU_split tg os hk] at hH
  have hE : HeapAt ⟨b, H0⟩ (a + offU tg os k) (encNU tg os[k]) := TW5.heapAt_take (TW5.heapAt_drop hH)
  have hlt : a + offU tg os k + (encNU tg os[k]).length ≤ H0.length := hE.1
  rw [getD_append_lt (by omega)]
  exact hE.2 c hc

/-! ### Pass 1 -/

variable {b H0 : List ℤ} {a Z : ℕ}

theorem idx_hp (k : ℕ) :
    (H0 ++ idxL tg os k).getD (((H0 ++ idxL tg os k).length : ℤ) - 1).toNat 0 = (offU tg os k : ℤ) := by
  rw [show (((H0 ++ idxL tg os k).length : ℤ) - 1).toNat = H0.length + k by
    rw [List.length_append, idxL_length]; omega]
  exact idxL_read tg os H0 le_rfl

theorem idx_cell (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) {k : ℕ} (hk : k < os.length) {c : ℕ}
    (hc : c < (encNU tg os[k]).length) :
    (H0 ++ idxL tg os k).getD ((a : ℤ) + (offU tg os k : ℤ) + (c : ℤ)).toNat 0 = (encNU tg os[k]).getD c 0 := by
  rw [show ((a : ℤ) + (offU tg os k : ℤ) + (c : ℤ)).toNat = a + offU tg os k + c by omega]
  exact cell_read tg os hH hk hc _

theorem idx_stop {k : ℕ} (hk : k ≤ os.length) (hlt : ¬ k < os.length) :
    ¬ ((offU tg os k : ℕ) : ℤ) < ((encNLU tg os).length : ℤ) := by
  have hkE : k = os.length := by omega
  rw [hkE, offU_len]; omega

theorem idx_run (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (h0 c i : ℤ) (buf : List ℤ) {k : ℕ}
    (hk : k ≤ os.length) :
    idxStep.run ([(a : ℤ), ((encNLU tg os).length : ℤ), h0, c] ++ [i]) ⟨buf, H0 ++ idxL tg os k⟩ =
      ⟨buf, H0 ++ idxL tg os (min (k + 1) os.length)⟩ := by
  by_cases hlt : k < os.length
  · have h3 := three_le_encNU tg os[k]
    have hs := offU_succ_le tg os hlt
    have hc0 := idx_cell tg os hH hlt (c := 0) (by omega)
    have hc2 := idx_cell tg os hH hlt (c := 2) (by omega)
    rw [Nat.cast_zero, add_zero] at hc0
    rw [Nat.cast_ofNat] at hc2
    rw [idxStep_run_eq (a : ℤ) ((encNLU tg os).length : ℤ) h0 c i (offU tg os k : ℤ) ((encNU tg os[k]).getD 0 0)
      ((encNU tg os[k]).getD 2 0) ⟨buf, H0 ++ idxL tg os k⟩ (idx_hp tg os k) hc0 hc2,
      ite_eq_left (show ((offU tg os k : ℕ) : ℤ) < ((encNLU tg os).length : ℤ) by omega),
      ite_eq_left (show (1 : ℤ) ≠ 0 by decide), width_encNU, min_eq_left (show k + 1 ≤ os.length by omega),
      idxL_succ, offU_succ tg os hlt]
    simp only [List.append_assoc, Nat.cast_add]
  · rw [idxStep_run_eq (a : ℤ) ((encNLU tg os).length : ℤ) h0 c i (offU tg os k : ℤ) _ _ ⟨buf, H0 ++ idxL tg os k⟩
      (idx_hp tg os k) rfl rfl, ite_eq_right (idx_stop tg os hk hlt), ite_eq_right (show ¬ ((0 : ℤ) ≠ 0) by simp),
      min_eq_right (show os.length ≤ k + 1 by omega), show k = os.length by omega]

theorem idx_work (h0 c i : ℤ) (buf : List ℤ) {k : ℕ} (hk : k ≤ os.length) :
    idxStep.work ([(a : ℤ), ((encNLU tg os).length : ℤ), h0, c] ++ [i]) ⟨buf, H0 ++ idxL tg os k⟩ ≤
      if k < os.length then 18 else 6 := by
  rw [idxStep_work_eq (a : ℤ) ((encNLU tg os).length : ℤ) h0 c i (offU tg os k : ℤ) ⟨buf, H0 ++ idxL tg os k⟩
    (idx_hp tg os k)]
  by_cases hlt : k < os.length
  · have h3 := three_le_encNU tg os[k]
    have hs := offU_succ_le tg os hlt
    split_ifs <;> omega
  · have hn := idx_stop tg os hk hlt
    split_ifs <;> omega

theorem idx_fits (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (hroom : H0.length + os.length + 2 < 2 ^ Z) (h0 c i : ℤ)
    (buf : List ℤ) {k : ℕ} (hk : k ≤ os.length) :
    idxStep.Fits Z ([(a : ℤ), ((encNLU tg os).length : ℤ), h0, c] ++ [i]) ⟨buf, H0 ++ idxL tg os k⟩ := by
  have hlenH : (H0 ++ idxL tg os k).length = H0.length + k + 1 := by rw [List.length_append, idxL_length]; omega
  have hHl : a + (encNLU tg os).length ≤ H0.length := hH.1
  by_cases hlt : k < os.length
  · have h3 := three_le_encNU tg os[k]
    have hs := offU_succ_le tg os hlt
    have hw := width_encNU tg os[k]
    have hc0 := idx_cell tg os hH hlt (c := 0) (by omega)
    have hc2 := idx_cell tg os hH hlt (c := 2) (by omega)
    rw [Nat.cast_zero, add_zero] at hc0
    rw [Nat.cast_ofNat] at hc2
    rw [idxStep_fits_iff Z (a : ℤ) ((encNLU tg os).length : ℤ) h0 c i (offU tg os k : ℤ)
      ((encNU tg os[k]).getD 0 0) ((encNU tg os[k]).getD 2 0) ⟨buf, H0 ++ idxL tg os k⟩ (idx_hp tg os k) hc0 hc2,
      ite_eq_left (show ((offU tg os k : ℕ) : ℤ) < ((encNLU tg os).length : ℤ) by omega),
      ite_eq_left (show (1 : ℤ) ≠ 0 by decide)]
    simp only [hlenH]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by split_ifs <;> omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  · rw [idxStep_fits_iff Z (a : ℤ) ((encNLU tg os).length : ℤ) h0 c i (offU tg os k : ℤ) _ _
      ⟨buf, H0 ++ idxL tg os k⟩ (idx_hp tg os k) rfl rfl, ite_eq_right (idx_stop tg os hk hlt),
      ite_eq_right (show ¬ ((0 : ℤ) ≠ 0) by simp)]
    simp only [hlenH]
    exact ⟨by omega, by omega, by omega, trivial⟩

theorem idx_iter (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (h0 c : ℤ) :
    ∀ (r i k : ℕ) (buf : List ℤ), k ≤ os.length →
      iterM (fun i m' => idxStep.run ([(a : ℤ), ((encNLU tg os).length : ℤ), h0, c] ++ [(i : ℤ)]) m') i r
        ⟨buf, H0 ++ idxL tg os k⟩ = ⟨buf, H0 ++ idxL tg os (min (k + r) os.length)⟩
  | 0, i, k, buf, hk => by simp [iterM, min_eq_left hk]
  | r + 1, i, k, buf, hk => by
    simp only [iterM]
    rw [idx_run tg os hH h0 c i buf hk, idx_iter hH h0 c r (i + 1) _ buf (min_le_right _ _)]
    have e : min (min (k + 1) os.length + r) os.length = min (k + (r + 1)) os.length := by omega
    rw [e]

theorem idx_iterW (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (h0 c : ℤ) :
    ∀ (r i k : ℕ) (buf : List ℤ), k ≤ os.length →
      iterW (fun i m' => idxStep.run ([(a : ℤ), ((encNLU tg os).length : ℤ), h0, c] ++ [(i : ℤ)]) m')
        (fun i m' => idxStep.work ([(a : ℤ), ((encNLU tg os).length : ℤ), h0, c] ++ [(i : ℤ)]) m') i r
        ⟨buf, H0 ++ idxL tg os k⟩ ≤ 12 * (os.length - k) + 8 * r
  | 0, _, _, _, _ => by simp [iterW]
  | r + 1, i, k, buf, hk => by
    simp only [iterW]
    have hw := idx_work tg os (a := a) (H0 := H0) h0 c i buf hk
    rw [idx_run tg os hH h0 c i buf hk]
    have ih := idx_iterW hH h0 c r (i + 1) (min (k + 1) os.length) buf (min_le_right _ _)
    split_ifs at hw <;> omega

theorem idx_iterF (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (hroom : H0.length + os.length + 2 < 2 ^ Z) (h0 c : ℤ) :
    ∀ (r i k : ℕ) (buf : List ℤ), k ≤ os.length →
      iterF (fun i m' => idxStep.run ([(a : ℤ), ((encNLU tg os).length : ℤ), h0, c] ++ [(i : ℤ)]) m')
        (fun i m' => idxStep.Fits Z ([(a : ℤ), ((encNLU tg os).length : ℤ), h0, c] ++ [(i : ℤ)]) m') i r
        ⟨buf, H0 ++ idxL tg os k⟩
  | 0, _, _, _, _ => trivial
  | r + 1, i, k, buf, hk => by
    refine ⟨idx_fits tg os hH hroom h0 c i buf hk, ?_⟩
    beta_reduce
    rw [idx_run tg os hH h0 c i buf hk]
    exact idx_iterF hH hroom h0 c r (i + 1) _ buf (min_le_right _ _)

/-! ### Pass 2 -/

/-- The output of pass 2 at step `i`: entry `|os| - 1 - i`, adjoint. -/
def f2 (i : ℕ) : List ℤ := adjRow ((os.map (encNU tg)).getD ((os.map (encNU tg)).length - 1 - i) [])

theorem f2_eq {i j : ℕ} (hj : j < os.length) (hij : i + j + 1 = os.length) :
    f2 tg os i = adjRow (encNU tg os[j]) := by
  have e : os.length - 1 - i = j := by omega
  simp [f2, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem flatMap_f2 : (List.range' 0 os.length).flatMap (f2 tg os) = encNLU tg (nopAdjL os) := by
  rw [encNLU_adjL, ← flatMap_rev, ← List.range_eq_range']
  congr 1
  simp

theorem body2_keys (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) {i j : ℕ} (hj : j < os.length)
    (hij : i + j + 1 = os.length) :
    (H0 ++ idxL tg os os.length).getD ((H0.length : ℤ) + ((os.length : ℤ) - i - 1)).toNat 0 = (offU tg os j : ℤ) ∧
    (H0 ++ idxL tg os os.length).getD ((H0.length : ℤ) + ((os.length : ℤ) - i - 1) + 1).toNat 0 =
      (offU tg os (j + 1) : ℤ) ∧
    (H0 ++ idxL tg os os.length).getD ((a : ℤ) + (offU tg os j : ℤ)).toNat 0 = (encNU tg os[j]).getD 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((H0.length : ℤ) + ((os.length : ℤ) - i - 1)).toNat = H0.length + j by omega]
    exact idxL_read tg os H0 (by omega)
  · rw [show ((H0.length : ℤ) + ((os.length : ℤ) - i - 1) + 1).toNat = H0.length + (j + 1) by omega]
    exact idxL_read tg os H0 (by omega)
  · have h3 := three_le_encNU tg os[j]
    rw [show ((a : ℤ) + (offU tg os j : ℤ)).toNat = a + offU tg os j + 0 by omega]
    exact cell_read tg os hH hj (by omega) _

theorem body2_inner (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) {j : ℕ} (hj : j < os.length)
    (n' h0 c h1 d e i en t : ℤ) :
    ∀ i' buf, i' < (encNU tg os[j]).length - 1 →
      rowJInner.run (rowJEnv (a : ℤ) n' h0 c h1 d e i (offU tg os j : ℤ) en t ++ [(i' : ℤ)])
        ⟨buf, H0 ++ idxL tg os os.length⟩ =
        ⟨buf ++ [(encNU tg os[j]).getD (i' + 1) 0], H0 ++ idxL tg os os.length⟩ := by
  intro i' buf hi'
  rw [rowJInner_run (E := rowJEnv (a : ℤ) n' h0 c h1 d e i (offU tg os j : ℤ) en t)
    (b := (a : ℤ) + (offU tg os j : ℤ) + 1) rfl rfl i' buf,
    show ((a : ℤ) + (offU tg os j : ℤ) + 1 + (i' : ℤ)).toNat = a + offU tg os j + (i' + 1) by omega,
    cell_read tg os hH hj (by omega)]

theorem body2_run (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (c h1 d : ℤ) {i j : ℕ} (hj : j < os.length)
    (hij : i + j + 1 = os.length) (buf : List ℤ) :
    body2.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)])
      ⟨buf, H0 ++ idxL tg os os.length⟩ = ⟨buf ++ f2 tg os i, H0 ++ idxL tg os os.length⟩ := by
  obtain ⟨k1, k2, k3⟩ := body2_keys tg os hH hj hij
  have h3 := three_le_encNU tg os[j]
  have hs := offU_succ tg os hj
  have hI := iterM_out (g := (fun i' m' => rowJInner.run (rowJEnv (a : ℤ) ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d
      (os.length : ℤ) (i : ℤ) (offU tg os j : ℤ) (offU tg os (j + 1) : ℤ) ((encNU tg os[j]).getD 0 0) ++ [(i' : ℤ)]) m'))
    (body2_inner tg os hH hj ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d (os.length : ℤ) (i : ℤ)
      (offU tg os (j + 1) : ℤ) ((encNU tg os[j]).getD 0 0)) ((encNU tg os[j]).length - 1) 0
    (buf ++ [adjTag ((encNU tg os[j]).getD 0 0)]) (by omega)
  rw [body2_run_eq (a : ℤ) ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d (os.length : ℤ) (i : ℤ) _ _ _
      ⟨buf, H0 ++ idxL tg os os.length⟩ k1 k2 k3,
    show ((offU tg os (j + 1) : ℤ) - (offU tg os j : ℤ) - 1).toNat = (encNU tg os[j]).length - 1 by omega,
    hI, List.append_assoc, adjRow_eq (encNU tg os[j]) (by intro h; simp [h] at h3), f2_eq tg os hj hij]

theorem body2_work (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (c h1 d : ℤ) {i j : ℕ} (hj : j < os.length)
    (hij : i + j + 1 = os.length) (buf : List ℤ) :
    body2.work ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)])
      ⟨buf, H0 ++ idxL tg os os.length⟩ + 2 ≤ 7 * (f2 tg os i).length + 17 := by
  obtain ⟨k1, k2, k3⟩ := body2_keys tg os hH hj hij
  have h3 := three_le_encNU tg os[j]
  have hs := offU_succ tg os hj
  have hW := iterW_out (g := (fun i' m' => rowJInner.run (rowJEnv (a : ℤ) ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d
      (os.length : ℤ) (i : ℤ) (offU tg os j : ℤ) (offU tg os (j + 1) : ℤ) ((encNU tg os[j]).getD 0 0) ++ [(i' : ℤ)]) m'))
    (body2_inner tg os hH hj ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d (os.length : ℤ) (i : ℤ)
      (offU tg os (j + 1) : ℤ) ((encNU tg os[j]).getD 0 0)) (w := (fun i' m' => rowJInner.work (rowJEnv (a : ℤ) ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d
      (os.length : ℤ) (i : ℤ) (offU tg os j : ℤ) (offU tg os (j + 1) : ℤ) ((encNU tg os[j]).getD 0 0) ++ [(i' : ℤ)]) m')) (c := 5)
    (fun _ _ _ => rowJInner_work _ _)
    ((encNU tg os[j]).length - 1) 0 (buf ++ [adjTag ((encNU tg os[j]).getD 0 0)]) (by omega)
  rw [body2_work_eq (a : ℤ) ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d (os.length : ℤ) (i : ℤ) _ _ _
      ⟨buf, H0 ++ idxL tg os os.length⟩ k1 k2 k3,
    show ((offU tg os (j + 1) : ℤ) - (offU tg os j : ℤ) - 1).toNat = (encNU tg os[j]).length - 1 by omega,
    hW, f2_eq tg os hj hij, length_adjRow]
  clear hW k1 k2 k3
  simp only [← Nat.add_assoc, Nat.reduceAdd]
  omega

theorem body2_fits (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (hM : ∀ x ∈ H0, x.natAbs < 2 ^ Z)
    (hroom : H0.length + os.length + 2 < 2 ^ Z) (c h1 d : ℤ) {i j : ℕ} (hj : j < os.length)
    (hij : i + j + 1 = os.length) (buf : List ℤ) (hbuf : buf.length + (f2 tg os i).length < 2 ^ Z) :
    body2.Fits Z ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)])
      ⟨buf, H0 ++ idxL tg os os.length⟩ := by
  obtain ⟨k1, k2, k3⟩ := body2_keys tg os hH hj hij
  have h3 := three_le_encNU tg os[j]
  have hs := offU_succ tg os hj
  have hs2 := offU_succ_le tg os hj
  have hHl : a + (encNLU tg os).length ≤ H0.length := hH.1
  have hlenH : (H0 ++ idxL tg os os.length).length = H0.length + os.length + 1 := by
    rw [List.length_append, idxL_length]; omega
  have htZ : ((encNU tg os[j]).getD 0 0).natAbs < 2 ^ Z := by
    rw [← cell_read tg os hH hj (c := 0) (by omega) [], List.append_nil]
    exact hM _ (getD_mem_of_lt (by omega))
  rw [f2_eq tg os hj hij, length_adjRow] at hbuf
  rw [body2_fits_iff Z (a : ℤ) ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d (os.length : ℤ) (i : ℤ) _ _ _
      ⟨buf, H0 ++ idxL tg os os.length⟩ k1 k2 k3,
    show ((offU tg os (j + 1) : ℤ) - (offU tg os j : ℤ) - 1).toNat = (encNU tg os[j]).length - 1 by omega]
  simp only [hlenH]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by unfold adjTag; split_ifs <;> omega,
    by omega, by omega, by omega, by omega, ?_⟩
  refine iterF_out (g := (fun i' m' => rowJInner.run (rowJEnv (a : ℤ) ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d
      (os.length : ℤ) (i : ℤ) (offU tg os j : ℤ) (offU tg os (j + 1) : ℤ) ((encNU tg os[j]).getD 0 0) ++ [(i' : ℤ)]) m')) (L₀ := buf.length + 1)
    (body2_inner tg os hH hj ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d (os.length : ℤ) (i : ℤ)
      (offU tg os (j + 1) : ℤ) ((encNU tg os[j]).getD 0 0)) (fun i' buf' hi' hb' => ?_) ((encNU tg os[j]).length - 1) 0
    (buf ++ [adjTag ((encNU tg os[j]).getD 0 0)]) (by omega) (by simp)
  exact rowJInner_fits (E := (rowJEnv (a : ℤ) ((encNLU tg os).length : ℤ) (H0.length : ℤ) c h1 d
      (os.length : ℤ) (i : ℤ) (offU tg os j : ℤ) (offU tg os (j + 1) : ℤ) ((encNU tg os[j]).getD 0 0)))
    (b := (a : ℤ) + (offU tg os j : ℤ) + 1) rfl rfl i' Z buf' _ (by omega) (by rw [hlenH]; omega) (by omega)

/-! ### The two passes -/

theorem pass1 (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (buf : List ℤ) :
    iterM (fun i m' => idxStep.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ),
      ((encNLU tg os).length : ℤ) / 3] ++ [(i : ℤ)]) m') 0 ((encNLU tg os).length / 3) ⟨buf, H0 ++ [0]⟩ =
      ⟨buf, H0 ++ idxL tg os os.length⟩ := by
  have h := idx_iter tg os hH (H0.length : ℤ) (((encNLU tg os).length : ℤ) / 3)
    ((encNLU tg os).length / 3) 0 0 buf (Nat.zero_le _)
  have hE3 := three_mul_le tg os
  rwa [zero_add, min_eq_right (show os.length ≤ (encNLU tg os).length / 3 by omega), idxL_zero] at h

theorem pass1_work (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (buf : List ℤ) :
    iterW (fun i m' => idxStep.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ),
      ((encNLU tg os).length : ℤ) / 3] ++ [(i : ℤ)]) m')
      (fun i m' => idxStep.work ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ),
      ((encNLU tg os).length : ℤ) / 3] ++ [(i : ℤ)]) m') 0 ((encNLU tg os).length / 3) ⟨buf, H0 ++ [0]⟩ ≤
      12 * os.length + 8 * ((encNLU tg os).length / 3) := by
  have h := idx_iterW tg os hH (H0.length : ℤ) (((encNLU tg os).length : ℤ) / 3)
    ((encNLU tg os).length / 3) 0 0 buf (Nat.zero_le _)
  rwa [idxL_zero, Nat.sub_zero] at h

theorem pass1_fits (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (hroom : H0.length + os.length + 2 < 2 ^ Z)
    (buf : List ℤ) :
    iterF (fun i m' => idxStep.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ),
      ((encNLU tg os).length : ℤ) / 3] ++ [(i : ℤ)]) m')
      (fun i m' => idxStep.Fits Z ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ),
      ((encNLU tg os).length : ℤ) / 3] ++ [(i : ℤ)]) m') 0 ((encNLU tg os).length / 3) ⟨buf, H0 ++ [0]⟩ := by
  have h := idx_iterF tg os hH hroom (H0.length : ℤ) (((encNLU tg os).length : ℤ) / 3)
    ((encNLU tg os).length / 3) 0 0 buf (Nat.zero_le _)
  rwa [idxL_zero] at h

theorem pass2_run (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (c h1 d : ℤ) (buf : List ℤ) :
    iterM (fun i m' => body2.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)]) m') 0 os.length ⟨buf, H0 ++ idxL tg os os.length⟩ =
      ⟨buf ++ encNLU tg (nopAdjL os), H0 ++ idxL tg os os.length⟩ := by
  rw [iterM_outL (g := (fun i m' => body2.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)]) m')) (K := os.length) (f := f2 tg os)
    (fun i buf' hi => body2_run tg os hH c h1 d (i := i) (j := os.length - 1 - i) (by omega) (by omega) buf')
    os.length 0 buf (by omega), flatMap_f2]

theorem pass2_work (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (c h1 d : ℤ) (buf : List ℤ) :
    iterW (fun i m' => body2.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)]) m') (fun i m' => body2.work ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)]) m') 0 os.length ⟨buf, H0 ++ idxL tg os os.length⟩ ≤
      7 * (encNLU tg os).length + 17 * os.length := by
  have h := iterW_outL (g := (fun i m' => body2.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)]) m')) (w := (fun i m' => body2.work ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)]) m')) (K := os.length) (f := f2 tg os) (c := 7) (d := 17)
    (fun i buf' hi => body2_run tg os hH c h1 d (i := i) (j := os.length - 1 - i) (by omega) (by omega) buf')
    (fun i buf' hi => body2_work tg os hH c h1 d (i := i) (j := os.length - 1 - i) (by omega) (by omega) buf')
    os.length 0 buf (by omega)
  rwa [flatMap_f2, length_encNLU_adjL] at h

theorem pass2_fits (hH : HeapAt ⟨b, H0⟩ a (encNLU tg os)) (hM : ∀ x ∈ H0, x.natAbs < 2 ^ Z)
    (hroom : H0.length + os.length + 2 < 2 ^ Z) (c h1 d : ℤ) (buf : List ℤ)
    (hbuf : buf.length + (encNLU tg os).length < 2 ^ Z) :
    iterF (fun i m' => body2.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)]) m') (fun i m' => body2.Fits Z ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)]) m') 0 os.length ⟨buf, H0 ++ idxL tg os os.length⟩ := by
  refine iterF_outL (g := (fun i m' => body2.run ([(a : ℤ), ((encNLU tg os).length : ℤ), (H0.length : ℤ), c, h1, d, (os.length : ℤ)] ++ [(i : ℤ)]) m')) (K := os.length) (f := f2 tg os) (Lt := buf.length + (encNLU tg os).length)
    (fun i buf' hi => body2_run tg os hH c h1 d (i := i) (j := os.length - 1 - i) (by omega) (by omega) buf')
    (fun i buf' hi hb => ?_) os.length 0 buf (by omega)
    (le_of_eq (by rw [flatMap_f2, length_encNLU_adjL]))
  exact body2_fits tg os hH hM hroom c h1 d (i := i) (j := os.length - 1 - i) (by omega) (by omega) buf' (by omega)

end Sem

/-! ### The twin -/

theorem adjNLUP_lit {Z : ℕ} (hZ : 3 ≤ Z) : adjNLUP.Lit Z := by
  have h8 : 8 ≤ 2 ^ Z :=
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  simp only [adjNLUP, idxStep, idxProc, body2, rowJ, rowJInner, LProg.Lit, Atom.Lit, true_and, and_true]
  and_intros <;> omega

theorem adjNLUP_twin {T : Type} (tg : T → ℤ) (os : List (NOp T)) (a : ℕ) :
    IsTwin adjNLUP 2 (fun xs m => xs = [(a : ℤ), ((encNLU tg os).length : ℤ)] ∧ HeapAt m a (encNLU tg os))
      (fun _ _ => encNLU tg (nopAdjL os)) (fun _ => 12 * (encNLU tg os).length + 48 * os.length + 24)
      (fun _ => 3) := by
  have hE3 := three_mul_le tg os
  have hcnt : (((encNLU tg os).length : ℤ) / 3).toNat = (encNLU tg os).length / 3 := by omega
  have he : ∀ H0 : List ℤ, (((H0 ++ idxL tg os os.length).length : ℤ) - (H0.length : ℤ) - 1) = (os.length : ℤ) := by
    intro H0; simp only [List.length_append, idxL_length]; push_cast; ring
  have hp1 : ∀ (buf H0 : List ℤ), HeapAt ⟨buf, H0⟩ a (encNLU tg os) →
      p1Mem (a : ℤ) ((encNLU tg os).length : ℤ) ⟨buf, H0⟩ = ⟨buf, H0 ++ idxL tg os os.length⟩ := by
    intro buf H0 hH
    unfold p1Mem
    dsimp only
    rw [hcnt]
    exact pass1 tg os hH buf
  refine ⟨by simp [adjNLUP, idxStep, idxProc, body2, rowJ, rowJInner, LProg.WS, Atom.WS], ?_, ?_, ?_⟩
  · rintro xs ⟨buf, H0⟩ - ⟨rfl, hH⟩
    rw [top_run_eq]
    unfold p2Env
    rw [hp1 buf H0 hH]
    dsimp only
    rw [he H0, Int.toNat_natCast, pass2_run tg os hH]
  · rintro xs ⟨buf, H0⟩ - ⟨rfl, hH⟩
    rw [top_work_eq]
    unfold p2Env
    rw [hp1 buf H0 hH]
    dsimp only
    rw [he H0, Int.toNat_natCast, hcnt]
    have w1 := pass1_work tg os hH buf
    have w2 := pass2_work tg os hH (((encNLU tg os).length : ℤ) / 3) ((H0 ++ idxL tg os os.length).length : ℤ)
      (((H0 ++ idxL tg os os.length).length : ℤ) - H0.length) buf
    omega
  · rintro Z xs ⟨buf, H0⟩ - ⟨rfl, hH⟩ hBZ hEnv hM h1 h2
    have hHl : a + (encNLU tg os).length ≤ H0.length := hH.1
    have hb1 : buf.length + (12 * (encNLU tg os).length + 48 * os.length + 24) < 2 ^ Z := h1
    have hb2 : H0.length + (12 * (encNLU tg os).length + 48 * os.length + 24) < 2 ^ Z := h2
    have hroom : H0.length + os.length + 2 < 2 ^ Z := by omega
    have hM2 : ∀ x ∈ H0, x.natAbs < 2 ^ Z := hM.2.1
    have F : adjNLUP.Fits Z [(a : ℤ), ((encNLU tg os).length : ℤ)] ⟨buf, H0⟩ := by
      rw [top_fits_iff]
      unfold p2Env
      rw [hp1 buf H0 hH]
      dsimp only
      rw [he H0, Int.toNat_natCast, hcnt]
      refine ⟨by omega, by omega, pass1_fits tg os hH hroom buf,
        by simp only [List.length_append, idxL_length]; omega, by omega,
        pass2_fits tg os hH hM2 hroom _ _ _ buf (by omega)⟩
    exact ⟨F, memB_run adjNLUP _ _ (adjNLUP_lit hBZ) hEnv hM F⟩

/-- **The adjoint of heap-held numbered entries, unpadded** (`EOps.adj`, through `num_adj`). -/
theorem adjNLU_twin : ∃ P : LProg, ∀ {T : Type} (tg : T → ℤ) (os : List (NOp T)) (a : ℕ),
    IsTwin P 2 (fun xs m => xs = [(a : ℤ), ((encNLU tg os).length : ℤ)] ∧ HeapAt m a (encNLU tg os))
      (fun _ _ => encNLU tg (nopAdjL os)) (fun _ => 12 * (encNLU tg os).length + 48 * os.length + 24)
      (fun _ => 3) :=
  ⟨adjNLUP, fun tg os a => adjNLUP_twin tg os a⟩

end LP

end IBC

end LinearQuerySynthesis

