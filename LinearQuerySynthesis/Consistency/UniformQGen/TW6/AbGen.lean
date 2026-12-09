import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbProg

set_option autoImplicit false

/-!
* `withLast_run`, `withLast_work`, `withLast_fits`: reading the last heap cell.
* `iterP_spec`, `iterP_fits`: an iteration with the state in the last heap cell (`iterP`): for a body
  that keeps the output, pushes cells ending in `G i x`, works at most `Wb` and keeps an invariant
  `I`, the run ends in `itS G 0 K x` and works at most `2 + K (Wb + 6)` (`BodyOK`); it fits when every
  step fits with room for `Wb` more heap cells (`BodyFits`).
* `iterP_tab`: a body that pushes exactly one cell `G x` writes the table `x, G x, G² x, …`.
* `loopOut_spec`, `loopOut_fits`: a loop whose body writes `F i`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen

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

end TW6

end LP

end IBC

end LinearQuerySynthesis
