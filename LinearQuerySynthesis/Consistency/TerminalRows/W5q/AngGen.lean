import LinearQuerySynthesis.Refined.ChainWord
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinDefs
set_option autoImplicit false

/-!
* `withLast`, `iterP` (iteration with the state in the last heap cell), `iterP_spec`, `iterP_fits`,
 `iterP_tab`, `loopOut_spec`, `loopOut_fits`;
* `powTabP` (the powers `2^0, …, 2^K` on the heap), `PowTab`;
* `sqrtP` (`Nat.sqrt` bit by bit), `itS_sqrt`, `sqrt_spec`, `sqrt_fits`;
* `withLast_*_d`, `stage`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5q

open Exec Gen

/-- Read the last heap cell: binds the heap length (level `d`), that minus one (`d + 1`) and the cell
(`d + 2`), then runs `body` (at depth `d + 3`). -/
def withLast (d : ℕ) (body : LProg) : LProg :=
  .hlen (.bind .sub (.var d) (.lit 1) (.hget (.var (d + 1)) body))

/-- **Iteration with the state in the last heap cell**, at depth `d`: the counter at level `d`, the
state at level `d + 3`; `body` (at depth `d + 4`) pushes the new state. -/
def iterP (d : ℕ) (c : Atom) (body : LProg) : LProg := .loop c (withLast (d + 1) body)

/-- The table of powers: pushes `1, 2, 4, …, 2^K` (at depth `d`). -/
def powTabP (d : ℕ) (aK : Atom) : LProg :=
  .seq (.push (.lit 1)) <| iterP d aK <| .bind .mul (.var (d + 3)) (.lit 2) <| .push (.var (d + 4))

/-- **`Nat.sqrt N`** bit by bit (bits `B, …, 0`; `N < 4^{B+1}`); pushes the root. -/
def sqrtP (d : ℕ) (aN aB aT : Atom) : LProg :=
  .seq (.push (.lit 0)) <| .bind .add aB (.lit 1) <| iterP (d + 1) (.var d) <|
    .bind .sub aB (.var (d + 1)) <| .bind .add aT (.var (d + 5)) <| .hget (.var (d + 6)) <|
    .bind .add (.var (d + 4)) (.var (d + 7)) <| .bind .mul (.var (d + 8)) (.var (d + 8)) <|
    .bind .le (.var (d + 9)) aN <| .bind .mul (.var (d + 10)) (.var (d + 7)) <|
    .bind .add (.var (d + 4)) (.var (d + 11)) <| .push (.var (d + 12))

/-! ### Reading the environment -/

@[simp] theorem getD_append_len (env l : List ℤ) (j : ℕ) :
    (env ++ l).getD (env.length + j) 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp

@[simp] theorem getD_append_len0 (env l : List ℤ) : (env ++ l).getD env.length 0 = l.getD 0 0 := by
  simpa using getD_append_len env l 0

theorem atom_ev_app {env : List ℤ} {a : Atom} (ha : a.WS env.length) (news : List ℤ) :
    a.ev (env ++ news) = a.ev env := atom_ev_append rfl ha news

/-! ### The last heap cell -/

section WithLast

variable {env : List ℤ} {body : LProg} {m : Mem} {h : List ℤ} {x : ℤ}

theorem withLast_run (hm : m.heap = h ++ [x]) :
    (withLast env.length body).run env m =
      body.run (env ++ [(h.length : ℤ) + 1, (h.length : ℤ), x]) m := by
  simp [withLast, LProg.run, Atom.ev, Op.app, hm]

theorem withLast_work (hm : m.heap = h ++ [x]) :
    (withLast env.length body).work env m =
      4 + body.work (env ++ [(h.length : ℤ) + 1, (h.length : ℤ), x]) m := by
  simp [withLast, LProg.work, Atom.ev, Op.app, hm]
  omega

theorem withLast_fits {Z : ℕ} (hm : m.heap = h ++ [x]) (hZ : h.length < 2 ^ Z)
    (hb : body.Fits Z (env ++ [(h.length : ℤ) + 1, (h.length : ℤ), x]) m) :
    (withLast env.length body).Fits Z env m := by
  have e : ((h.length : ℤ) + 1 - 1).toNat = h.length := by omega
  simp only [withLast, LProg.Fits, Atom.ev, Op.app, hm]
  simp only [List.length_append, List.length_singleton, getD_append_len0, List.getD_cons_zero,
    List.append_assoc, List.singleton_append, Nat.cast_add, Nat.cast_one, getD_append_len,
    List.getD_cons_succ]
  refine ⟨by simpa using hZ, ?_, ?_⟩
  · rw [e]; omega
  · rw [e, getD_snoc_eq]; simpa using hb

end WithLast

/-! ### Iteration with the state in the last heap cell -/

/-- The state after `k` steps from the counter `i`. -/
def itS (G : ℕ → ℤ → ℤ) : ℕ → ℕ → ℤ → ℤ
  | _, 0, x => x
  | i, k + 1, x => itS G (i + 1) k (G i x)

theorem itS_succ (G : ℕ → ℤ → ℤ) : ∀ (k i : ℕ) (x : ℤ), itS G i (k + 1) x = G (i + k) (itS G i k x)
  | 0, i, x => by simp [itS]
  | k + 1, i, x => by
    show itS G (i + 1) (k + 1) (G i x) = _
    rw [itS_succ G k (i + 1) (G i x), show i + 1 + k = i + (k + 1) by omega]
    rfl

/-- A predicate on heaps kept when the heap grows. -/
def HMono (Q : List ℤ → Prop) : Prop := ∀ h t, Q h → Q (h ++ t)

/-- **The body of an iteration** (`iterP env.length c body`): for every counter `i < K` and every memory
whose heap ends in a state `x` with `I i x` and `Q`, it keeps the output, pushes cells ending in
`G i x`, works at most `Wb`, and `I (i + 1) (G i x)`. -/
def BodyOK (env : List ℤ) (body : LProg) (K : ℕ) (G : ℕ → ℤ → ℤ) (I : ℕ → ℤ → Prop)
    (Q : List ℤ → Prop) (Wb : ℕ) : Prop :=
  ∀ i < K, ∀ (x a1 a2 : ℤ) (m : Mem) (h : List ℤ), m.heap = h ++ [x] → Q m.heap → I i x →
    (body.run (env ++ [(i : ℤ), a1, a2, x]) m).buf = m.buf ∧
    (∃ h', (body.run (env ++ [(i : ℤ), a1, a2, x]) m).heap = h' ++ [G i x]) ∧
    body.work (env ++ [(i : ℤ), a1, a2, x]) m ≤ Wb ∧ I (i + 1) (G i x)

/-- **Every step fits** with room for `Wb` more heap cells. -/
def BodyFits (Z : ℕ) (env : List ℤ) (body : LProg) (K : ℕ) (I : ℕ → ℤ → Prop) (Q : List ℤ → Prop)
    (Wb : ℕ) : Prop :=
  ∀ i < K, ∀ (x a1 a2 : ℤ) (m : Mem) (h : List ℤ), m.heap = h ++ [x] → Q m.heap → I i x →
    m.heap.length + Wb < 2 ^ Z → body.Fits Z (env ++ [(i : ℤ), a1, a2, x]) m

/-- One step of the iteration. -/
abbrev stepF (env : List ℤ) (body : LProg) (i : ℕ) (m : Mem) : Mem :=
  (withLast (env.length + 1) body).run (env ++ [(i : ℤ)]) m

section Iter

variable {env : List ℤ} {body : LProg} {K : ℕ} {G : ℕ → ℤ → ℤ} {I : ℕ → ℤ → Prop}
  {Q : List ℤ → Prop} {Wb : ℕ}

theorem step_eq {i : ℕ} {m : Mem} {h : List ℤ} {x : ℤ} (hm : m.heap = h ++ [x]) :
    stepF env body i m = body.run (env ++ [(i : ℤ), (h.length : ℤ) + 1, (h.length : ℤ), x]) m := by
  have := withLast_run (env := env ++ [(i : ℤ)]) (body := body) hm
  simp only [List.length_append, List.length_singleton] at this
  rw [stepF, this, List.append_assoc]
  rfl

theorem step_work {i : ℕ} {m : Mem} {h : List ℤ} {x : ℤ} (hm : m.heap = h ++ [x]) :
    (withLast (env.length + 1) body).work (env ++ [(i : ℤ)]) m =
      4 + body.work (env ++ [(i : ℤ), (h.length : ℤ) + 1, (h.length : ℤ), x]) m := by
  have := withLast_work (env := env ++ [(i : ℤ)]) (body := body) hm
  simp only [List.length_append, List.length_singleton] at this
  rw [this, List.append_assoc]
  rfl

theorem step_fits {Z i : ℕ} {m : Mem} {h : List ℤ} {x : ℤ} (hm : m.heap = h ++ [x]) (hZ : h.length < 2 ^ Z)
    (hb : body.Fits Z (env ++ [(i : ℤ), (h.length : ℤ) + 1, (h.length : ℤ), x]) m) :
    (withLast (env.length + 1) body).Fits Z (env ++ [(i : ℤ)]) m := by
  have := withLast_fits (env := env ++ [(i : ℤ)]) (body := body) hm hZ (by
    rw [List.append_assoc]; exact hb)
  simpa only [List.length_append, List.length_singleton] using this

theorem iter_aux (hQ : HMono Q) (hb : BodyOK env body K G I Q Wb) :
    ∀ (r i : ℕ) (m : Mem) (h : List ℤ) (x : ℤ), i + r = K → m.heap = h ++ [x] → Q m.heap → I i x →
      (iterM (stepF env body) i r m).buf = m.buf ∧
      (∃ h', (iterM (stepF env body) i r m).heap = h' ++ [itS G i r x]) ∧
      Q (iterM (stepF env body) i r m).heap ∧ I K (itS G i r x) ∧
      iterW (stepF env body) (fun i m' => (withLast (env.length + 1) body).work (env ++ [(i : ℤ)]) m')
        i r m ≤ r * (Wb + 6)
  | 0, i, m, h, x, hir, hm, hq, hx => by
    refine ⟨rfl, ⟨h, by simpa [iterM, itS] using hm⟩, by simpa [iterM] using hq, ?_, by simp [iterW]⟩
    have : i = K := by omega
    subst this
    simpa [itS] using hx
  | r + 1, i, m, h, x, hir, hm, hq, hx => by
    have hi : i < K := by omega
    obtain ⟨b1, ⟨h', b2⟩, b3, b4⟩ := hb i hi x ((h.length : ℤ) + 1) (h.length : ℤ) m h hm hq hx
    have e := step_eq (env := env) (body := body) (i := i) hm
    have hq' : Q (stepF env body i m).heap := by
      obtain ⟨t, ht⟩ := run_hprefix body (env ++ [(i : ℤ), (h.length : ℤ) + 1, (h.length : ℤ), x]) m
      rw [e, ht]; exact hQ _ _ hq
    have hm2 : (stepF env body i m).heap = h' ++ [G i x] := by rw [e]; exact b2
    obtain ⟨c1, c2, c3, c4, c5⟩ := iter_aux hQ hb r (i + 1) _ h' (G i x) (by omega) hm2 hq' b4
    refine ⟨?_, c2, c3, c4, ?_⟩
    · show (iterM (stepF env body) (i + 1) r (stepF env body i m)).buf = m.buf
      rw [c1, e, b1]
    · show (withLast (env.length + 1) body).work (env ++ [(i : ℤ)]) m + 2 + iterW _ _ (i + 1) r _ ≤ _
      rw [step_work hm, Nat.succ_mul]
      omega

theorem iter_fits_aux {Z : ℕ} (hQ : HMono Q) (hb : BodyOK env body K G I Q Wb)
    (hf : BodyFits Z env body K I Q Wb) :
    ∀ (r i : ℕ) (m : Mem) (h : List ℤ) (x : ℤ), i + r = K → m.heap = h ++ [x] → Q m.heap → I i x →
      m.heap.length + r * (Wb + 6) < 2 ^ Z →
      iterF (stepF env body) (fun i m' => (withLast (env.length + 1) body).Fits Z (env ++ [(i : ℤ)]) m')
        i r m
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | r + 1, i, m, h, x, hir, hm, hq, hx, hZ => by
    have hi : i < K := by omega
    obtain ⟨b1, ⟨h', b2⟩, b3, b4⟩ := hb i hi x ((h.length : ℤ) + 1) (h.length : ℤ) m h hm hq hx
    have e := step_eq (env := env) (body := body) (i := i) hm
    have hlen : m.heap.length = h.length + 1 := by rw [hm]; simp
    rw [Nat.succ_mul] at hZ
    refine ⟨step_fits hm (by omega) (hf i hi x _ _ m h hm hq hx (by omega)), ?_⟩
    have hq' : Q (stepF env body i m).heap := by
      obtain ⟨t, ht⟩ := run_hprefix body (env ++ [(i : ℤ), (h.length : ℤ) + 1, (h.length : ℤ), x]) m
      rw [e, ht]; exact hQ _ _ hq
    have hm2 : (stepF env body i m).heap = h' ++ [G i x] := by rw [e]; exact b2
    have hl := run_hlen_work body (env ++ [(i : ℤ), (h.length : ℤ) + 1, (h.length : ℤ), x]) m
    rw [← e] at hl
    exact iter_fits_aux hQ hb hf r (i + 1) _ h' (G i x) (by omega) hm2 hq' b4 (by omega)

theorem iterP_spec {c : Atom} (hc : (c.ev env).toNat = K) (hQ : HMono Q) (hb : BodyOK env body K G I Q Wb)
    {m : Mem} {h : List ℤ} {x : ℤ} (hm : m.heap = h ++ [x]) (hq : Q m.heap) (hx : I 0 x) :
    ((iterP env.length c body).run env m).buf = m.buf ∧
    (∃ h', ((iterP env.length c body).run env m).heap = h' ++ [itS G 0 K x]) ∧
    Q ((iterP env.length c body).run env m).heap ∧ I K (itS G 0 K x) ∧
    (iterP env.length c body).work env m ≤ 2 + K * (Wb + 6) := by
  have e1 : (iterP env.length c body).run env m = iterM (stepF env body) 0 K m := by
    simp only [iterP, LProg.run, hc]
  have e2 : (iterP env.length c body).work env m = 2 + iterW (stepF env body)
      (fun i m' => (withLast (env.length + 1) body).work (env ++ [(i : ℤ)]) m') 0 K m := by
    simp only [iterP, LProg.work, hc]
  obtain ⟨c1, c2, c3, c4, c5⟩ := iter_aux hQ hb K 0 m h x (by omega) hm hq hx
  rw [e1, e2]
  exact ⟨c1, c2, c3, c4, by omega⟩

theorem iterP_fits {Z : ℕ} {c : Atom} (hc : (c.ev env).toNat = K) (hQ : HMono Q)
    (hb : BodyOK env body K G I Q Wb) (hf : BodyFits Z env body K I Q Wb)
    {m : Mem} {h : List ℤ} {x : ℤ} (hm : m.heap = h ++ [x]) (hq : Q m.heap) (hx : I 0 x)
    (hZ : m.heap.length + K * (Wb + 6) < 2 ^ Z) :
    (iterP env.length c body).Fits Z env m := by
  have e : (iterP env.length c body).Fits Z env m = iterF (stepF env body)
      (fun i m' => (withLast (env.length + 1) body).Fits Z (env ++ [(i : ℤ)]) m') 0 K m := by
    simp only [iterP, LProg.Fits, hc]
  rw [e]
  exact iter_fits_aux hQ hb hf K 0 m h x (by omega) hm hq hx hZ

/-! #### Tables -/

theorem iter_tab_aux (F : ℤ → ℤ)
    (hb : ∀ i < K, ∀ (x a1 a2 : ℤ) (m : Mem), body.run (env ++ [(i : ℤ), a1, a2, x]) m = ⟨m.buf, m.heap ++ [F x]⟩) :
    ∀ (r i : ℕ) (m : Mem) (h : List ℤ) (x : ℤ), i + r = K → m.heap = h ++ [x] →
      iterM (stepF env body) i r m = ⟨m.buf, m.heap ++ (List.range r).map (fun j => F^[j + 1] x)⟩
  | 0, _, m, _, _, _, _ => by simp [iterM]
  | r + 1, i, m, h, x, hir, hm => by
    have e := step_eq (env := env) (body := body) (i := i) hm
    show iterM (stepF env body) (i + 1) r (stepF env body i m) = _
    rw [e, hb i (by omega)]
    rw [iter_tab_aux F hb r (i + 1) _ m.heap (F x) (by omega) rfl]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc, List.singleton_append,
      Function.comp_def, Function.iterate_succ_apply, Function.iterate_zero, id]

/-- **A table**: a body pushing exactly `F x` writes `F x, F² x, …, F^K x` after `x`. -/
theorem iterP_tab {c : Atom} (hc : (c.ev env).toNat = K) (F : ℤ → ℤ)
    (hb : ∀ i < K, ∀ (x a1 a2 : ℤ) (m : Mem), body.run (env ++ [(i : ℤ), a1, a2, x]) m = ⟨m.buf, m.heap ++ [F x]⟩)
    {m : Mem} {h : List ℤ} {x : ℤ} (hm : m.heap = h ++ [x]) :
    (iterP env.length c body).run env m = ⟨m.buf, h ++ (List.range (K + 1)).map (fun j => F^[j] x)⟩ := by
  have e1 : (iterP env.length c body).run env m = iterM (stepF env body) 0 K m := by
    simp only [iterP, LProg.run, hc]
  rw [e1, iter_tab_aux F hb K 0 m h x (by omega) hm, hm]
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc, List.singleton_append,
    Function.comp_def, Function.iterate_succ_apply, Function.iterate_zero, id]

/-- A table read back. -/
theorem tab_getD (h : List ℤ) (F : ℤ → ℤ) (x : ℤ) (K j : ℕ) (hj : j ≤ K) (t : List ℤ) :
    (h ++ (List.range (K + 1)).map (fun j => F^[j] x) ++ t).getD (h.length + j) 0 = F^[j] x := by
  rw [List.append_assoc, getD_append_len, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega), List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

end Iter

/-! ### A loop whose body writes -/

section LoopOut

variable {env : List ℤ} {body : LProg} {K : ℕ} {Q : List ℤ → Prop} {F : ℕ → List ℤ} {Wo : ℕ}

theorem loopOut_aux (hQ : HMono Q)
    (hb : ∀ i < K, ∀ m : Mem, Q m.heap → (body.run (env ++ [(i : ℤ)]) m).buf = m.buf ++ F i ∧
      body.work (env ++ [(i : ℤ)]) m ≤ Wo) :
    ∀ (r i : ℕ) (m : Mem), i + r = K → Q m.heap →
      (iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') i r m).buf =
        m.buf ++ (List.range r).flatMap (fun j => F (i + j)) ∧
      iterW (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.work (env ++ [(i : ℤ)]) m') i r m ≤
        r * (Wo + 2)
  | 0, _, m, _, _ => by simp [iterM, iterW]
  | r + 1, i, m, hir, hq => by
    have hi : i < K := by omega
    obtain ⟨b1, b2⟩ := hb i hi m hq
    have hq' : Q (body.run (env ++ [(i : ℤ)]) m).heap := by
      obtain ⟨t, ht⟩ := run_hprefix body (env ++ [(i : ℤ)]) m
      rw [ht]; exact hQ _ _ hq
    obtain ⟨c1, c2⟩ := loopOut_aux hQ hb r (i + 1) _ (by omega) hq'
    refine ⟨?_, ?_⟩
    · show (iterM _ (i + 1) r (body.run (env ++ [(i : ℤ)]) m)).buf = _
      rw [c1, b1, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
      simp only [Nat.add_zero]
      congr 2
      apply List.flatMap_congr
      intro j _
      congr 1
      omega
    · show body.work (env ++ [(i : ℤ)]) m + 2 + iterW _ _ (i + 1) r (body.run (env ++ [(i : ℤ)]) m) ≤ _
      rw [Nat.succ_mul]
      omega

theorem loopOut_fits_aux {Z : ℕ} (hQ : HMono Q)
    (hb : ∀ i < K, ∀ m : Mem, Q m.heap → (body.run (env ++ [(i : ℤ)]) m).buf = m.buf ++ F i ∧
      body.work (env ++ [(i : ℤ)]) m ≤ Wo)
    (hf : ∀ i < K, ∀ m : Mem, Q m.heap → m.buf.length + Wo < 2 ^ Z → m.heap.length + Wo < 2 ^ Z →
      body.Fits Z (env ++ [(i : ℤ)]) m) :
    ∀ (r i : ℕ) (m : Mem), i + r = K → Q m.heap → m.buf.length + r * (Wo + 2) < 2 ^ Z →
      m.heap.length + r * (Wo + 2) < 2 ^ Z →
      iterF (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.Fits Z (env ++ [(i : ℤ)]) m') i r m
  | 0, _, _, _, _, _, _ => trivial
  | r + 1, i, m, hir, hq, h1, h2 => by
    have hi : i < K := by omega
    obtain ⟨b1, b2⟩ := hb i hi m hq
    rw [Nat.succ_mul] at h1 h2
    show body.Fits Z (env ++ [(i : ℤ)]) m ∧ iterF _ _ (i + 1) r (body.run (env ++ [(i : ℤ)]) m)
    refine ⟨hf i hi m hq (by omega) (by omega), ?_⟩
    have hq' : Q (body.run (env ++ [(i : ℤ)]) m).heap := by
      obtain ⟨t, ht⟩ := run_hprefix body (env ++ [(i : ℤ)]) m
      rw [ht]; exact hQ _ _ hq
    have l1 := run_len_work body (env ++ [(i : ℤ)]) m
    have l2 := run_hlen_work body (env ++ [(i : ℤ)]) m
    exact loopOut_fits_aux hQ hb hf r (i + 1) _ (by omega) hq' (by omega) (by omega)

theorem loopOut_spec {c : Atom} (hc : (c.ev env).toNat = K) (hQ : HMono Q)
    (hb : ∀ i < K, ∀ m : Mem, Q m.heap → (body.run (env ++ [(i : ℤ)]) m).buf = m.buf ++ F i ∧
      body.work (env ++ [(i : ℤ)]) m ≤ Wo) {m : Mem} (hq : Q m.heap) :
    ((LProg.loop c body).run env m).buf = m.buf ++ (List.range K).flatMap F ∧
      (LProg.loop c body).work env m ≤ 2 + K * (Wo + 2) := by
  obtain ⟨c1, c2⟩ := loopOut_aux hQ hb K 0 m (by omega) hq
  simp only [LProg.run, LProg.work, hc]
  refine ⟨by simpa using c1, by omega⟩

theorem loopOut_fits {Z : ℕ} {c : Atom} (hc : (c.ev env).toNat = K) (hQ : HMono Q)
    (hb : ∀ i < K, ∀ m : Mem, Q m.heap → (body.run (env ++ [(i : ℤ)]) m).buf = m.buf ++ F i ∧
      body.work (env ++ [(i : ℤ)]) m ≤ Wo)
    (hf : ∀ i < K, ∀ m : Mem, Q m.heap → m.buf.length + Wo < 2 ^ Z → m.heap.length + Wo < 2 ^ Z →
      body.Fits Z (env ++ [(i : ℤ)]) m) {m : Mem} (hq : Q m.heap)
    (h1 : m.buf.length + K * (Wo + 2) < 2 ^ Z) (h2 : m.heap.length + K * (Wo + 2) < 2 ^ Z) :
    (LProg.loop c body).Fits Z env m := by
  simp only [LProg.Fits, hc]
  exact loopOut_fits_aux hQ hb hf K 0 m (by omega) hq h1 h2

end LoopOut

/-! ### The square root, bit by bit -/

/-- One step of the root (bits `B, B - 1, …`). -/
def sqG (N : ℤ) (B : ℕ) (i : ℕ) (r : ℤ) : ℤ :=
  r + (if (r + 2 ^ (B - i)) * (r + 2 ^ (B - i)) ≤ N then 1 else 0) * 2 ^ (B - i)

/-- The invariant of the root. -/
def sqI (N : ℤ) (B : ℕ) (i : ℕ) (r : ℤ) : Prop :=
  0 ≤ r ∧ r * r ≤ N ∧ N < (r + 2 ^ (B + 1 - i)) * (r + 2 ^ (B + 1 - i))

theorem sqI_zero {N : ℤ} (h0 : 0 ≤ N) {B : ℕ} (hN : N < 4 ^ (B + 1)) : sqI N B 0 0 := by
  refine ⟨le_rfl, by simpa using h0, ?_⟩
  have : (4 : ℤ) ^ (B + 1) = 2 ^ (B + 1) * 2 ^ (B + 1) := by
    rw [← mul_pow]; norm_num
  simpa [this] using hN

theorem sqI_step {N : ℤ} {B i : ℕ} (hi : i < B + 1) {r : ℤ} (h : sqI N B i r) :
    sqI N B (i + 1) (sqG N B i r) := by
  obtain ⟨h0, h1, h2⟩ := h
  have e1 : (2 : ℤ) ^ (B + 1 - i) = 2 * 2 ^ (B - i) := by
    rw [show B + 1 - i = (B - i) + 1 by omega, pow_succ]; ring
  have e2 : B + 1 - (i + 1) = B - i := by omega
  rw [e1] at h2
  unfold sqG
  rw [sqI, e2]
  have hP : (0 : ℤ) < 2 ^ (B - i) := by positivity
  generalize (2 : ℤ) ^ (B - i) = P at hP h2 ⊢
  split_ifs with hc
  · refine ⟨?_, by linarith, ?_⟩
    · nlinarith
    · nlinarith
  · push Not at hc
    exact ⟨by linarith, by linarith, by linarith⟩


/-- The root is below `2^{B+1}` when `N < 4^{B+1}`. -/
theorem sqI_lt {N : ℤ} {B i : ℕ} {r : ℤ} (h : sqI N B i r) (hN : N < 4 ^ (B + 1)) : r < 2 ^ (B + 1) := by
  obtain ⟨h0, h1, -⟩ := h
  have : (4 : ℤ) ^ (B + 1) = 2 ^ (B + 1) * 2 ^ (B + 1) := by
    rw [← mul_pow]; norm_num
  rw [this] at hN
  have hQ : (0 : ℤ) < 2 ^ (B + 1) := by positivity
  generalize (2 : ℤ) ^ (B + 1) = Q at hQ hN ⊢
  nlinarith

theorem sqI_fin {Nn B : ℕ} {r : ℤ} (h : sqI (Nn : ℤ) B (B + 1) r) : r = (Nat.sqrt Nn : ℤ) := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [Nat.sub_self, pow_zero] at h2
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  congr 1
  apply Nat.eq_sqrt.2
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem itS_sqrt {Nn B : ℕ} (hN : (Nn : ℤ) < 4 ^ (B + 1)) :
    itS (sqG (Nn : ℤ) B) 0 (B + 1) 0 = (Nat.sqrt Nn : ℤ) := by
  have key : ∀ k, k ≤ B + 1 → sqI (Nn : ℤ) B k (itS (sqG (Nn : ℤ) B) 0 k 0) := by
    intro k
    induction k with
    | zero => intro _; exact sqI_zero (by positivity) hN
    | succ k ih =>
      intro hk
      rw [itS_succ, Nat.zero_add]
      exact sqI_step (by omega) (ih (by omega))
  exact sqI_fin (key (B + 1) le_rfl)

/-! ### Helpers -/

/-- The powers `2^0, …, 2^T` at the heap address `a`. -/
def PowTab (a T : ℕ) (h : List ℤ) : Prop := a + T < h.length ∧ ∀ k ≤ T, h.getD (a + k) 0 = 2 ^ k

theorem powTab_mono (a T : ℕ) : HMono (PowTab a T) := by
  intro h t ⟨h1, h2⟩
  refine ⟨by simp only [List.length_append]; omega, fun k hk => ?_⟩
  rw [getD_append_lt (by omega)]
  exact h2 k hk

theorem nab {v : ℤ} {Z : ℕ} (h0 : 0 ≤ v) (h1 : v < 2 ^ Z) : v.natAbs < 2 ^ Z := by
  have h2 : ((2 ^ Z : ℕ) : ℤ) = 2 ^ Z := by push_cast; ring
  rw [← h2] at h1
  omega

theorem nab' {v : ℤ} {Z : ℕ} (h0 : -(2 ^ Z) < v) (h1 : v < 2 ^ Z) : v.natAbs < 2 ^ Z := by
  have h2 : ((2 ^ Z : ℕ) : ℤ) = 2 ^ Z := by push_cast; ring
  rw [← h2] at h0 h1
  omega

theorem two_pow_le : type_of% @_root_.LinearQuerySynthesis.Refined.WordB.pw :=
  @_root_.LinearQuerySynthesis.Refined.WordB.pw

theorem two_pow_lt {a b : ℕ} (h : a < b) : (2 : ℤ) ^ a < 2 ^ b := pow_lt_pow_right₀ (by norm_num) h

theorem nat_lt_two_pow (k : ℕ) : (k : ℤ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self


theorem cast_lt_two_pow {k Z : ℕ} (h : k < 2 ^ Z) : (k : ℤ) < 2 ^ Z := by exact_mod_cast h

@[simp] theorem ev_var (env : List ℤ) (i : ℕ) : (Atom.var i).ev env = env.getD i 0 := rfl

@[simp] theorem ev_lit (env : List ℤ) (k : ℤ) : (Atom.lit k).ev env = k := rfl

theorem ite01_nab {c : Prop} [Decidable c] {Z : ℕ} (hZ : 1 < 2 ^ Z) : (if c then (1 : ℤ) else 0).natAbs < 2 ^ Z := by
  split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega

/-! ### The table of powers -/

/-- The body of `powTabP`. -/
def powBody (d : ℕ) : LProg := .bind .mul (.var (d + 3)) (.lit 2) (.push (.var (d + 4)))

theorem powTabP_eq (d : ℕ) (aK : Atom) : powTabP d aK = .seq (.push (.lit 1)) (iterP d aK (powBody d)) := rfl

theorem pow_iter (j : ℕ) : (fun x : ℤ => x * 2)^[j] 1 = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ]

section PowTab

variable {env : List ℤ} {aK : Atom} {K : ℕ}

theorem powBody_run (i : ℕ) (x a1 a2 : ℤ) (m : Mem) :
    (powBody env.length).run (env ++ [(i : ℤ), a1, a2, x]) m = ⟨m.buf, m.heap ++ [x * 2]⟩ := by
  simp only [powBody, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]

theorem powBody_work (i : ℕ) (x a1 a2 : ℤ) (m : Mem) :
    (powBody env.length).work (env ++ [(i : ℤ), a1, a2, x]) m = 3 := by
  simp [powBody, LProg.work]

theorem powBody_ok : BodyOK env (powBody env.length) K (fun _ x => x * 2) (fun i x => x = 2 ^ i)
    (fun _ => True) 3 := by
  intro i _ x a1 a2 m h _ _ hx
  rw [powBody_run, powBody_work]
  refine ⟨rfl, ⟨m.heap, rfl⟩, le_rfl, ?_⟩
  show x * 2 = 2 ^ (i + 1)
  rw [hx, pow_succ]

theorem powTab_run (hK : aK.ev env = (K : ℤ)) (m : Mem) :
    (powTabP env.length aK).run env m =
      ⟨m.buf, m.heap ++ (List.range (K + 1)).map (fun j => (2 : ℤ) ^ j)⟩ := by
  rw [powTabP_eq]
  show (iterP env.length aK (powBody env.length)).run env ⟨m.buf, m.heap ++ [1]⟩ = _
  rw [iterP_tab (K := K) (by rw [hK]; simp) (fun x => x * 2)
    (fun i _ x a1 a2 m' => powBody_run i x a1 a2 m') rfl]
  simp only [pow_iter]

theorem powTab_tab (hK : aK.ev env = (K : ℤ)) (m : Mem) :
    PowTab m.heap.length K ((powTabP env.length aK).run env m).heap := by
  rw [powTab_run hK]
  refine ⟨by simp, fun k hk => ?_⟩
  have := tab_getD m.heap (fun x => x * 2) 1 K k hk []
  simp only [List.append_nil, pow_iter] at this
  exact this

theorem powTab_buf (hK : aK.ev env = (K : ℤ)) (m : Mem) :
    ((powTabP env.length aK).run env m).buf = m.buf := by
  rw [powTab_run hK]

theorem powTab_work (hK : aK.ev env = (K : ℤ)) (m : Mem) : (powTabP env.length aK).work env m ≤ 4 + K * 9 := by
  obtain ⟨-, -, -, -, hw⟩ := iterP_spec (K := K) (by rw [hK]; simp) (fun _ _ _ => trivial) powBody_ok
    (m := ⟨m.buf, m.heap ++ [1]⟩) rfl trivial (by simp)
  rw [powTabP_eq]
  show 2 + (iterP env.length aK (powBody env.length)).work env ⟨m.buf, m.heap ++ [1]⟩ ≤ _
  omega

theorem powTab_fits {Z : ℕ} (hK : aK.ev env = (K : ℤ)) (hKZ : K < Z) (m : Mem)
    (hZ : m.heap.length + (4 + K * 9) < 2 ^ Z) : (powTabP env.length aK).Fits Z env m := by
  rw [powTabP_eq]
  refine ⟨show m.heap.length + 1 < 2 ^ Z by omega, ?_⟩
  refine iterP_fits (K := K) (by rw [hK]; simp) (fun _ _ _ => trivial) powBody_ok ?_
    (m := ⟨m.buf, m.heap ++ [1]⟩) rfl trivial (by simp) (by simp; omega)
  intro i hi x a1 a2 m' h _ _ hx hZ'
  simp only [powBody, LProg.Fits, ev_var, ev_lit, Op.app, getD_append_len, List.getD_cons_succ,
    List.getD_cons_zero]
  refine ⟨?_, by omega⟩
  rw [hx, ← pow_succ]
  exact nab (by positivity) (two_pow_lt (by omega))

end PowTab

/-! ### `Nat.sqrt N`, bit by bit -/

/-- The body of `sqrtP` (at depth `d + 5`; `B + 1` at `d`, the root at `d + 4`). -/
def sqrtBody (d : ℕ) (aN aB aT : Atom) : LProg :=
  .bind .sub aB (.var (d + 1)) <| .bind .add aT (.var (d + 5)) <| .hget (.var (d + 6)) <|
    .bind .add (.var (d + 4)) (.var (d + 7)) <| .bind .mul (.var (d + 8)) (.var (d + 8)) <|
    .bind .le (.var (d + 9)) aN <| .bind .mul (.var (d + 10)) (.var (d + 7)) <|
    .bind .add (.var (d + 4)) (.var (d + 11)) <| .push (.var (d + 12))

theorem sqrtP_eq (d : ℕ) (aN aB aT : Atom) :
    sqrtP d aN aB aT =
      .seq (.push (.lit 0)) (.bind .add aB (.lit 1) (iterP (d + 1) (.var d) (sqrtBody d aN aB aT))) :=
  rfl

section Sqrt

variable {env : List ℤ} {aN aB aT : Atom} {N B a T : ℕ}

theorem sqrtBody_run (haN : aN.WS env.length) (haB : aB.WS env.length) (haT : aT.WS env.length)
    (hN : aN.ev env = (N : ℤ)) (hB : aB.ev env = (B : ℤ)) (hT : aT.ev env = (a : ℤ)) (hBT : B ≤ T)
    (c : ℤ) {i : ℕ} (hi : i < B + 1) (r a1 a2 : ℤ) {m : Mem} (hq : PowTab a T m.heap) :
    (sqrtBody env.length aN aB aT).run (env ++ [c, (i : ℤ), a1, a2, r]) m =
      ⟨m.buf, m.heap ++ [sqG (N : ℤ) B i r]⟩ := by
  have e0 : (B : ℤ) - (i : ℤ) = ((B - i : ℕ) : ℤ) := by omega
  have e1 : ((a : ℤ) + ((B - i : ℕ) : ℤ)).toNat = a + (B - i) := by omega
  have e2 := hq.2 (B - i) (by omega)
  simp only [sqrtBody, LProg.run, ev_var, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero,
    atom_ev_app haN, atom_ev_app haB, atom_ev_app haT, hN, hB, hT, e0, e1, e2]
  rfl

theorem sqrtBody_work (c : ℤ) (i : ℕ) (r a1 a2 : ℤ) (m : Mem) :
    (sqrtBody env.length aN aB aT).work (env ++ [c, (i : ℤ), a1, a2, r]) m = 11 := by
  simp [sqrtBody, LProg.work]

theorem sqrtBody_ok (haN : aN.WS env.length) (haB : aB.WS env.length) (haT : aT.WS env.length)
    (hN : aN.ev env = (N : ℤ)) (hB : aB.ev env = (B : ℤ)) (hT : aT.ev env = (a : ℤ)) (hBT : B ≤ T) (c : ℤ) :
    BodyOK (env ++ [c]) (sqrtBody env.length aN aB aT) (B + 1) (sqG (N : ℤ) B) (sqI (N : ℤ) B)
      (PowTab a T) 11 := by
  intro i hi r a1 a2 m h _ hq hr
  have e : env ++ [c] ++ [(i : ℤ), a1, a2, r] = env ++ [c, (i : ℤ), a1, a2, r] := by simp
  rw [e, sqrtBody_run haN haB haT hN hB hT hBT c hi r a1 a2 hq, sqrtBody_work]
  exact ⟨rfl, ⟨m.heap, rfl⟩, le_rfl, sqI_step hi hr⟩

theorem sqrtP_run (hB : aB.ev env = (B : ℤ)) (m : Mem) :
    (sqrtP env.length aN aB aT).run env m =
      (iterP (env.length + 1) (.var env.length) (sqrtBody env.length aN aB aT)).run (env ++ [(B : ℤ) + 1])
        ⟨m.buf, m.heap ++ [0]⟩ := by
  simp only [sqrtP_eq, LProg.run, ev_lit, Op.app, hB]

theorem sqrtP_work (hB : aB.ev env = (B : ℤ)) (m : Mem) :
    (sqrtP env.length aN aB aT).work env m =
      3 + (iterP (env.length + 1) (.var env.length) (sqrtBody env.length aN aB aT)).work
        (env ++ [(B : ℤ) + 1]) ⟨m.buf, m.heap ++ [0]⟩ := by
  simp only [sqrtP_eq, LProg.work, LProg.run, ev_lit, Op.app, hB]
  omega

theorem sqrt_spec (haN : aN.WS env.length) (haB : aB.WS env.length) (haT : aT.WS env.length)
    (hN : aN.ev env = (N : ℤ)) (hB : aB.ev env = (B : ℤ)) (hT : aT.ev env = (a : ℤ)) (hBT : B ≤ T)
    (hN4 : (N : ℤ) < 4 ^ (B + 1)) {m : Mem} (hq : PowTab a T m.heap) :
    ((sqrtP env.length aN aB aT).run env m).buf = m.buf ∧
    (∃ h', ((sqrtP env.length aN aB aT).run env m).heap = h' ++ [(Nat.sqrt N : ℤ)]) ∧
    (sqrtP env.length aN aB aT).work env m ≤ 5 + (B + 1) * 17 := by
  obtain ⟨c1, c2, -, -, c5⟩ := iterP_spec (env := env ++ [(B : ℤ) + 1]) (K := B + 1)
    (c := .var env.length) (by simp only [ev_var, getD_append_len0, List.getD_cons_zero]; omega)
    (powTab_mono a T) (sqrtBody_ok haN haB haT hN hB hT hBT _)
    (m := ⟨m.buf, m.heap ++ [0]⟩) rfl (powTab_mono a T _ _ hq) (sqI_zero (by positivity) hN4)
  simp only [List.length_append, List.length_singleton] at c1 c2 c5
  rw [itS_sqrt hN4] at c2
  rw [sqrtP_run hB, sqrtP_work hB]
  exact ⟨c1, c2, by omega⟩

theorem sqrt_fits {Z : ℕ} (haN : aN.WS env.length) (haB : aB.WS env.length) (haT : aT.WS env.length)
    (hN : aN.ev env = (N : ℤ)) (hB : aB.ev env = (B : ℤ)) (hT : aT.ev env = (a : ℤ)) (hBT : B ≤ T)
    (hN4 : (N : ℤ) < 4 ^ (B + 1)) (hBZ : 2 * B + 4 ≤ Z) {m : Mem} (hq : PowTab a T m.heap)
    (hZ : m.heap.length + (5 + (B + 1) * 17) < 2 ^ Z) :
    (sqrtP env.length aN aB aT).Fits Z env m := by
  have hW : (2 : ℤ) ^ (2 * B + 4) ≤ 2 ^ Z := two_pow_le hBZ
  have hB2 : (B : ℤ) + 1 < 2 ^ (2 * B + 4) := by
    have := nat_lt_two_pow (2 * B + 4)
    push_cast at this
    omega
  have hf := iterP_fits (env := env ++ [(B : ℤ) + 1]) (K := B + 1) (Z := Z)
    (c := .var env.length) (by simp only [ev_var, getD_append_len0, List.getD_cons_zero]; omega)
    (powTab_mono a T) (sqrtBody_ok haN haB haT hN hB hT hBT _) ?_
    (m := ⟨m.buf, m.heap ++ [0]⟩) rfl (powTab_mono a T _ _ hq) (sqI_zero (by positivity) hN4)
    (by simp; omega)
  · simp only [List.length_append, List.length_singleton] at hf
    simp only [sqrtP_eq, LProg.Fits, ev_lit, Op.app, hB, LProg.run]
    exact ⟨by omega, nab (by positivity) (by omega), hf⟩
  · intro i hi r a1 a2 m' h _ hq' hr hZ'
    have e0 : (B : ℤ) - (i : ℤ) = ((B - i : ℕ) : ℤ) := by omega
    have e1 : ((a : ℤ) + ((B - i : ℕ) : ℤ)).toNat = a + (B - i) := by omega
    have e2 := hq'.2 (B - i) (by omega)
    have hlen := hq'.1
    have hY := cast_lt_two_pow (show m'.heap.length + 11 < 2 ^ Z by omega)
    have hr0 := hr.1
    have hrQ := sqI_lt hr hN4
    have hPQ : (2 : ℤ) ^ (B - i) ≤ 2 ^ (B + 1) := two_pow_le (by omega)
    have hQ4 : (2 : ℤ) ^ (2 * B + 4) = 4 * (2 ^ (B + 1) * 2 ^ (B + 1)) := by
      rw [← pow_add, show 2 * B + 4 = 2 + ((B + 1) + (B + 1)) by omega, pow_add]; norm_num
    have hP0 : (0 : ℤ) < 2 ^ (B - i) := by positivity
    have hBi : ((B - i : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.sub_le B i
    have e3 : env ++ [(B : ℤ) + 1] ++ [(i : ℤ), a1, a2, r] = env ++ [(B : ℤ) + 1, (i : ℤ), a1, a2, r] := by
      simp
    rw [e3]
    simp only [sqrtBody, LProg.Fits, ev_var, Op.app, List.append_assoc, List.cons_append,
      List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero,
      atom_ev_app haN, atom_ev_app haB, atom_ev_app haT, hN, hB, hT, e0, e1, e2]
    generalize (2 : ℤ) ^ (B - i) = P at hPQ hP0 ⊢
    generalize (2 : ℤ) ^ (B + 1) = Q at hrQ hPQ hQ4
    generalize (2 : ℤ) ^ (2 * B + 4) = V at hW hQ4 hB2
    have hc2 : (r + P) * (r + P) < V := by nlinarith
    have hQQ : Q ≤ Q * Q := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ Q by omega) (show (0 : ℤ) ≤ Q by omega)
      linarith
    have hc0 : 0 ≤ (r + P) * (r + P) := by positivity
    refine ⟨nab (by omega) (by omega), nab (by positivity) (by omega), by omega,
      nab (by omega) (by omega), nab hc0 (by omega), ?_, ?_, ?_, by omega⟩
    · exact ite01_nab (by omega)
    · split_ifs <;> exact nab (by omega) (by omega)
    · split_ifs <;> exact nab (by omega) (by omega)

end Sqrt


section Depth

variable {env : List ℤ} {d : ℕ}


end Depth


end W5q

end LP

end IBC

end LinearQuerySynthesis
