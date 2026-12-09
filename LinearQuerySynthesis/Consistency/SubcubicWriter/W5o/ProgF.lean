import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.Chain

set_option autoImplicit false

/-!
`formT k` over `[k², U, V, o, P, P₁, cb, k]`: one loop over the `k²` terms `c_{ij} · x_{ij}` of a form line
(`x_{ij} = o + (i P + U) P₁ + j P + V`, `c_{ij}` read at `cb + i k + j`), closing each row with
`[1, 0, 0, 0] ++ addsEnc k 3`, then the outer closing `[1, 0, 0, 0] ++ addsEnc k (3k + 2) ++ endEnc`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit

/-- The closing of a row of a form line. -/
def rowTail (k : ℕ) : List ℤ := [1, 0, 0, 0] ++ addsEnc k 3

/-- The closing of a form line. -/
def formTail (k : ℕ) : List ℤ := [1, 0, 0, 0] ++ addsEnc k (3 * k + 2) ++ endEnc

/-- One term of a form line at `[k², U, V, o, P, P₁, cb, k, u]`. -/
def formB (k : ℕ) : LProg :=
  chain [(.div, .var 8, .var 7), (.mod, .var 8, .var 7), (.mul, .var 9, .var 7), (.add, .var 6, .var 11),
      (.add, .var 12, .var 10)] <|
  .hget (.var 13) <|
  chain [(.mul, .var 9, .var 4), (.add, .var 15, .var 1), (.mul, .var 16, .var 5), (.mul, .var 10, .var 4),
      (.add, .var 3, .var 17), (.add, .var 19, .var 18), (.add, .var 20, .var 2), (.sub, .var 7, .lit 1),
      (.eq, .var 10, .var 22)] <|
  .seq (outsP [.lit 1, .var 14, .lit 0, .lit 0, .lit 4, .lit (-1), .var 21, .lit 0])
    (.ite (.var 23) (litT (rowTail k)) .skip)

/-- **A form line**, its coefficients at `cb`. -/
def formT (k : ℕ) : LProg := .seq (.loop (.var 0) (formB k)) (litT (formTail k))

theorem flat_last {α : Type} (k : ℕ) (hk : 0 < k) (f : ℕ → List α) (T : List α) :
    (List.range k).flatMap (fun j => f j ++ (if j = k - 1 then T else [])) = (List.range k).flatMap f ++ T := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton]
  have : (List.range n).flatMap (fun j => f j ++ (if j = n + 1 - 1 then T else [])) = (List.range n).flatMap f := by
    apply List.flatMap_congr; intro j hj
    have := List.mem_range.mp hj
    simp [show j ≠ n by omega]
  rw [this]
  simp

theorem outsP_run (env : List ℤ) : ∀ (as : List Atom) (m : Mem),
    (outsP as).run env m = ⟨m.buf ++ as.map (Atom.ev env), m.heap⟩
  | [], m => by simp [outsP, LProg.run]
  | a :: as, m => by
    simp only [outsP, LProg.run, outsP_run env as, List.map_cons, List.append_assoc, List.singleton_append]

theorem litT_run (l : List ℤ) (env : List ℤ) (m : Mem) : (litT l).run env m = ⟨m.buf ++ l, m.heap⟩ := by
  rw [litT, outsP_run, List.map_map]
  congr 2
  exact List.map_id'' (fun _ => rfl) l

theorem outsP_fits {Z : ℕ} (env : List ℤ) : ∀ (as : List Atom) (m : Mem),
    m.buf.length + as.length < 2 ^ Z → (outsP as).Fits Z env m
  | [], _, _ => trivial
  | a :: as, m, h => by
    simp only [List.length_cons] at h
    refine ⟨?_, ?_⟩
    · show m.buf.length + 1 < 2 ^ Z
      omega
    · apply outsP_fits env as
      simp only [LProg.run, List.length_append, List.length_singleton]
      omega

theorem litT_fits {Z : ℕ} (l env : List ℤ) (m : Mem) (h : m.buf.length + l.length < 2 ^ Z) :
    (litT l).Fits Z env m := outsP_fits env _ m (by simpa using h)

theorem formB_run {k r : ℕ} (q : Scheme k r) (U V o P P1 aC cbo u : ℕ) (m : Mem) (hk : 0 < k)
    (hT : HeapAt m aC (coefTab q)) (hc : cbo + k * k ≤ (coefTab q).length) (hu : u < k * k) :
    ((formB k).run [((k * k : ℕ) : ℤ), (U : ℤ), (V : ℤ), (o : ℤ), (P : ℤ), (P1 : ℤ), ((aC + cbo : ℕ) : ℤ),
      (k : ℤ), (u : ℤ)] m).buf =
      m.buf ++ (termEnc ((coefTab q).getD (cbo + (u / k * k + u % k)) 0)
        (o + (u / k * P + U) * P1 + u % k * P + V) ++ (if u % k = k - 1 then rowTail k else [])) := by
  have hj : u % k < k := Nat.mod_lt _ hk
  have hi : u / k < k := (Nat.div_lt_iff_lt_mul hk).2 hu
  have hrd := hT.2 (cbo + (u / k * k + u % k)) (by nlinarith)
  have hdiv : ((u : ℤ) / (k : ℤ)) = ((u / k : ℕ) : ℤ) := by push_cast; rfl
  have hmod : ((u : ℤ) % (k : ℤ)) = ((u % k : ℕ) : ℤ) := by push_cast; rfl
  simp only [formB, chain, LProg.run, Atom.ev, outsP_run, litT_run, List.getD_cons_succ, List.getD_cons_zero,
    app_div', app_mod', app_mul', app_add', app_sub', app_eq', List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_assoc]
  rw [hdiv, hmod]
  have hA' : (((aC + cbo : ℕ) : ℤ) + ((u / k : ℕ) : ℤ) * (k : ℤ) + ((u % k : ℕ) : ℤ)).toNat =
      aC + (cbo + (u / k * k + u % k)) := by omega
  rw [hA', hrd]
  by_cases hc : u % k = k - 1
  · have hcz : ((u % k : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have e1 : (if u % k = k - 1 then rowTail k else []) = rowTail k := by simp [hc]
    have e2 : (if ((u % k : ℕ) : ℤ) = (k : ℤ) - 1 then (1 : ℤ) else 0) = 1 := by simp [hcz]
    rw [e1, e2]
    simp [termEnc]
  · have hcz : ¬ ((u % k : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have e1 : (if u % k = k - 1 then rowTail k else []) = [] := by simp [hc]
    have e2 : (if ((u % k : ℕ) : ℤ) = (k : ℤ) - 1 then (1 : ℤ) else 0) = 0 := by
      simp only [hcz, ↓reduceIte]
    rw [e1, e2]
    simp [termEnc]

set_option maxHeartbeats 1000000 in
theorem formB_fits {k r : ℕ} (q : Scheme k r) (U V o P P1 aC cbo u X0 : ℕ) (m : Mem) (Z : ℕ) (hk : 0 < k)
    (hT : HeapAt m aC (coefTab q)) (hc : cbo + k * k ≤ (coefTab q).length) (hu : u < k * k) (hP1 : 1 ≤ P1)
    (hX : o + (k * P + U) * P1 + k * P + V ≤ X0) (hXZ : X0 + k * k < 2 ^ Z) (hHZ : m.heap.length < 2 ^ Z)
    (hBZ : m.buf.length + 8 + (rowTail k).length < 2 ^ Z) :
    (formB k).Fits Z [((k * k : ℕ) : ℤ), (U : ℤ), (V : ℤ), (o : ℤ), (P : ℤ), (P1 : ℤ), ((aC + cbo : ℕ) : ℤ),
      (k : ℤ), (u : ℤ)] m := by
  have hj : u % k < k := Nat.mod_lt _ hk
  have hi : u / k < k := (Nat.div_lt_iff_lt_mul hk).2 hu
  have hdiv : ((u : ℤ) / (k : ℤ)) = ((u / k : ℕ) : ℤ) := by push_cast; rfl
  have hmod : ((u : ℤ) % (k : ℤ)) = ((u % k : ℕ) : ℤ) := by push_cast; rfl
  have hTl := hT.1
  simp only [formB, chain, LProg.Fits, Atom.ev, outsP_run, List.getD_cons_succ,
    List.getD_cons_zero, app_div', app_mod', app_mul', app_add', app_sub', app_eq', List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, hdiv, hmod]
  have f1 : u / k * k ≤ k * k := Nat.mul_le_mul_right _ hi.le
  have f2 : u / k * P ≤ k * P := Nat.mul_le_mul_right _ hi.le
  have f3 : (u / k * P + U) * P1 ≤ (k * P + U) * P1 := Nat.mul_le_mul_right _ (by omega)
  have f4 : u % k * P ≤ k * P := Nat.mul_le_mul_right _ hj.le
  have f5 : u / k * k + u % k = u := Nat.div_add_mod' u k
  have h1Z : 1 < 2 ^ Z := by omega
  have F1 : ((u / k : ℕ) : ℤ) * (k : ℤ) ≤ (k : ℤ) * (k : ℤ) := by exact_mod_cast f1
  have F2 : ((u / k : ℕ) : ℤ) * (P : ℤ) ≤ (k : ℤ) * (P : ℤ) := by exact_mod_cast f2
  have F3 : (((u / k : ℕ) : ℤ) * (P : ℤ) + (U : ℤ)) * (P1 : ℤ) ≤ ((k : ℤ) * (P : ℤ) + (U : ℤ)) * (P1 : ℤ) := by
    exact_mod_cast f3
  have F4 : ((u % k : ℕ) : ℤ) * (P : ℤ) ≤ (k : ℤ) * (P : ℤ) := by exact_mod_cast f4
  have F5 : ((u / k : ℕ) : ℤ) * (k : ℤ) + ((u % k : ℕ) : ℤ) = (u : ℤ) := by exact_mod_cast f5
  have FX : (o : ℤ) + ((k : ℤ) * (P : ℤ) + (U : ℤ)) * (P1 : ℤ) + (k : ℤ) * (P : ℤ) + (V : ℤ) ≤ (X0 : ℤ) := by
    exact_mod_cast hX
  have hB0 : X0 + k * k < 2 ^ Z := hXZ
  have G : ∀ x : ℤ, 0 ≤ x → x ≤ (X0 : ℤ) + (k : ℤ) * (k : ℤ) → x.natAbs < 2 ^ Z := fun x h0 h1 =>
    nab (B := X0 + k * k) h0 (by push_cast; exact h1) hB0
  have p1 : (0 : ℤ) ≤ ((u / k : ℕ) : ℤ) * (P : ℤ) := by positivity
  have p2 : (0 : ℤ) ≤ (((u / k : ℕ) : ℤ) * (P : ℤ) + (U : ℤ)) * (P1 : ℤ) := by positivity
  have p3 : (0 : ℤ) ≤ ((u % k : ℕ) : ℤ) * (P : ℤ) := by positivity
  have p4 : (0 : ℤ) ≤ ((u / k : ℕ) : ℤ) * (k : ℤ) := by positivity
  have hcl : ((u : ℤ) : ℤ) < (k : ℤ) * (k : ℤ) := by exact_mod_cast hu
  have fk : k ≤ k * k := Nat.le_mul_self k
  have hX0 : (0 : ℤ) ≤ (X0 : ℤ) := by positivity
  have hP0 : (0 : ℤ) ≤ (k : ℤ) * (P : ℤ) := by positivity
  have hU0 : (0 : ℤ) ≤ (U : ℤ) := by positivity
  have hV0 : (0 : ℤ) ≤ (V : ℤ) := by positivity
  have ho0 : (0 : ℤ) ≤ (o : ℤ) := by positivity
  have hQ0 : (0 : ℤ) ≤ ((k : ℤ) * (P : ℤ) + (U : ℤ)) * (P1 : ℤ) := by positivity
  have hkk : (0 : ℤ) ≤ (k : ℤ) * (k : ℤ) := by positivity
  have hQ1 : (k : ℤ) * (P : ℤ) + (U : ℤ) ≤ ((k : ℤ) * (P : ℤ) + (U : ℤ)) * (P1 : ℤ) := by
    calc (k : ℤ) * (P : ℤ) + (U : ℤ) = ((k : ℤ) * (P : ℤ) + (U : ℤ)) * 1 := by ring
      _ ≤ ((k : ℤ) * (P : ℤ) + (U : ℤ)) * (P1 : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hP1) (by positivity)
  refine ⟨by rw [Int.natAbs_natCast]; omega, by rw [Int.natAbs_natCast]; omega, G _ p4 (by linarith),
    by omega, by omega, by omega, G _ p1 (by linarith), G _ (by linarith) (by linarith), G _ p2 (by linarith),
    G _ p3 (by linarith), G _ (by linarith) (by linarith), G _ (by linarith) (by linarith),
    G _ (by linarith) (by linarith), by omega,
    natAbs01 (by split_ifs <;> simp) h1Z, outsP_fits _ _ _ (by simp; omega), ?_⟩
  split_ifs
  · exact litT_fits _ _ _ (by simp; omega)
  · trivial

/-- A bound on the literals of the form and dot templates. -/
def litMax (k : ℕ) : ℕ := 3 * (k * k) + 2 * k + 8

theorem addsEnc_abs (n σ : ℕ) : ∀ v ∈ addsEnc n σ, v.natAbs ≤ 2 + σ * n := by
  intro v hv
  simp only [addsEnc, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hv
  obtain ⟨m, hm, h⟩ := hv
  have : σ * m ≤ σ * n := Nat.mul_le_mul_left _ hm.le
  rcases h with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem rowTail_abs (k : ℕ) : ∀ v ∈ rowTail k, v.natAbs ≤ litMax k := by
  intro v hv
  simp only [rowTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (rfl | rfl | rfl | rfl) | hv
  · simp [litMax]
  · simp
  · simp
  · simp
  · have := addsEnc_abs k 3 v hv; have := Nat.le_mul_self k; unfold litMax; omega

theorem formTail_abs (k : ℕ) : ∀ v ∈ formTail k, v.natAbs ≤ litMax k := by
  intro v hv
  simp only [formTail, endEnc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ((rfl | rfl | rfl | rfl) | hv) | (rfl | rfl | rfl | rfl)
  · simp [litMax]
  · simp
  · simp
  · simp
  · have := addsEnc_abs k (3 * k + 2) v hv
    have e : (3 * k + 2) * k = 3 * (k * k) + 2 * k := by ring
    unfold litMax; omega
  · simp [litMax]
  · simp [litMax]
  · simp
  · simp

theorem formT_out (k : ℕ) (hk : 0 < k) (c : ℕ → ℕ → ℤ) (X : ℕ → ℕ → ℕ) :
    (List.range (k * k)).flatMap (fun u => termEnc (c (u / k) (u % k)) (X (u / k) (u % k)) ++
        (if u % k = k - 1 then rowTail k else [])) ++ formTail k = formEnc k c X ++ endEnc := by
  rw [range_mul_fm]
  have e : ∀ i, (List.range k).flatMap (fun j => termEnc (c ((i * k + j) / k) ((i * k + j) % k))
      (X ((i * k + j) / k) ((i * k + j) % k)) ++ (if (i * k + j) % k = k - 1 then rowTail k else [])) =
      dotEnc k (c i) (X i) := by
    intro i
    rw [show dotEnc k (c i) (X i) = (List.range k).flatMap (fun j => termEnc (c i j) (X i j)) ++ rowTail k by
      simp [dotEnc, rowTail]]
    rw [← flat_last k hk]
    apply List.flatMap_congr; intro j hj
    obtain ⟨u1, u2⟩ := uv_idx i j k (List.mem_range.mp hj)
    rw [u1, u2]
  simp only [e, formEnc, formTail, endEnc, List.append_assoc]

theorem outsP_work (env : List ℤ) : ∀ (as : List Atom) (m : Mem), (outsP as).work env m = 2 * as.length
  | [], _ => rfl
  | a :: as, m => by
    simp only [outsP, LProg.work, outsP_work env as, List.length_cons]
    ring

theorem litT_ws (d : ℕ) : ∀ (l : List ℤ), (litT l).WS d
  | [] => trivial
  | _ :: l => ⟨trivial, litT_ws d l⟩

theorem litT_lmax : ∀ (l : List ℤ) (M : ℕ), (∀ v ∈ l, v.natAbs ≤ M) → (litT l).lmax ≤ M
  | [], _, _ => by simp [litT, outsP, LProg.lmax]
  | v :: l, M, h => by
    simp only [litT, List.map_cons, outsP, LProg.lmax, Atom.lmax] at *
    exact max_le (h v (by simp)) (litT_lmax l M (fun w hw => h w (by simp [hw])))

/-- The fit width of a form line. -/
def formTB (X0 k : ℕ) : ℕ := (X0 + k * k).size + litMax k

theorem formB_work (k : ℕ) (env : List ℤ) (m : Mem) : (formB k).work env m ≤ 60 + 8 * k := by
  simp only [formB, chain, LProg.work, outsP_work, litT, List.length_cons, List.length_nil]
  split_ifs
  · simp [rowTail, addsEnc, List.length_flatMap]; omega
  · rename_i h; clear h; omega

/-- **A form line.** -/
theorem formT_twin {k r : ℕ} (q : Scheme k r) (U V o P P1 aC cbo X0 : ℕ) (hk : 0 < k)
    (hc : cbo + k * k ≤ (coefTab q).length) (hP1 : 1 ≤ P1) (hX : o + (k * P + U) * P1 + k * P + V ≤ X0) :
    IsTwin (formT k) 8 (fun xs m => xs = [((k * k : ℕ) : ℤ), (U : ℤ), (V : ℤ), (o : ℤ), (P : ℤ), (P1 : ℤ),
        ((aC + cbo : ℕ) : ℤ), (k : ℤ)] ∧ HeapAt m aC (coefTab q))
      (fun _ _ => formEnc k (fun i j => (coefTab q).getD (cbo + (i * k + j)) 0)
        (fun i j => o + (i * P + U) * P1 + j * P + V) ++ endEnc)
      (fun _ => 2 + k * k * (60 + 8 * k + 2) + 2 * (formTail k).length) (fun _ => formTB X0 k) := by
  have hBZ : ∀ Z, formTB X0 k ≤ Z → X0 + k * k < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold formTB at hZ; omega))
  let f : ℕ → List ℤ := fun u => termEnc ((coefTab q).getD (cbo + (u / k * k + u % k)) 0)
    (o + (u / k * P + U) * P1 + u % k * P + V) ++ (if u % k = k - 1 then rowTail k else [])
  have hb : IsTwin (formB k) (8 + 1)
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 8 ∧ i < k * k ∧
        (xs = [((k * k : ℕ) : ℤ), (U : ℤ), (V : ℤ), (o : ℤ), (P : ℤ), (P1 : ℤ), ((aC + cbo : ℕ) : ℤ), (k : ℤ)] ∧
          HeapAt m aC (coefTab q)))
      (fun ys _ => f (ys.getD 8 0).toNat) (fun _ => 60 + 8 * k) (fun _ => formTB X0 k) := by
    refine TW5.ofFits (by simp [formB, chain, LProg.WS, Atom.WS, outsP, litT_ws]) ?_ ?_ ?_ ?_
    · rintro ys m - ⟨xs, i, rfl, -, hi, rfl, hT⟩
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, List.cons_append, List.cons_append, List.nil_append,
        formB_run q U V o P P1 aC cbo i m hk hT hc hi]
      simp [f]
    · rintro ys m - -; exact formB_work k _ _
    · rintro Z ys m - ⟨xs, i, rfl, -, hi, rfl, hT⟩ hB _ hM h1 _
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, List.cons_append, List.cons_append, List.nil_append]
      exact formB_fits q U V o P P1 aC cbo i X0 m Z hk hT hc hi hP1 hX (hBZ Z hB) hM.2.2.2
        (by simp [rowTail, addsEnc, List.length_flatMap]; omega)
    · intro _
      simp only [formB, chain, LProg.lmax, Atom.lmax, outsP]
      have := litT_lmax (rowTail k) (litMax k) (rowTail_abs k)
      simp [formTB, litMax] at this ⊢
      omega
  have hl := loopG (k := 8)
    (pre := fun xs m => xs = [((k * k : ℕ) : ℤ), (U : ℤ), (V : ℤ), (o : ℤ), (P : ℤ), (P1 : ℤ),
      ((aC + cbo : ℕ) : ℤ), (k : ℤ)] ∧ HeapAt m aC (coefTab q))
    (fun _ _ P' env ⟨h1, h2⟩ => ⟨h1, TW5.heapAt_run h2 P' env⟩) (k * k) (.var 0) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f (60 + 8 * k) (formTB X0 k) hb
  have ht := litT_twin (k := 8) (pre := fun xs m => xs = [((k * k : ℕ) : ℤ), (U : ℤ), (V : ℤ), (o : ℤ), (P : ℤ),
      (P1 : ℤ), ((aC + cbo : ℕ) : ℤ), (k : ℤ)] ∧ HeapAt m aC (coefTab q)) (B := fun _ => formTB X0 k)
    (formTail k) (fun _ v hv => (formTail_abs k v hv).trans (by unfold formTB; omega))
  have hs := TW5.seqS (fun _ _ P' env ⟨h1, h2⟩ => ⟨h1, TW5.heapAt_run h2 P' env⟩) hl ht
  exact hs.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => formT_out k hk (fun i j => (coefTab q).getD (cbo + (i * k + j)) 0)
    (fun i j => o + (i * P + U) * P1 + j * P + V)) (fun _ => by simp)
    (fun _ => by simp)

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
