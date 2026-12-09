import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.PureO

set_option autoImplicit false

/-!
* `encWE_sumExpr`: the postorder encoding of a sum of terms.
* `gen_enc`: the encoding of `generate q H base (contiguous oa) (contiguous ob)` is the concatenation of
  `encLine q H base oa ob x`, `x < count k r H`.
* `descent`: `encLine` is the line at the end of `H` descent steps (`dstep`, `emitT`).
* `progEnc_eq`: `progEnc K = TwinLX.encLEs ((prog0 K).map LE.e)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP SLC TwinRC Bilinear BilinearEmit BooleanLower ComplexWireChain HornerTwin

/-- The encoding of one let-entry. -/
def encE (e : WExp) : List ℤ := TwinLX.encWE e ++ [6, TwinLX.opd 1 e, 0, 0]

theorem encLEs_map (es : List WExp) : TwinLX.encLEs (es.map Refined.LX.LE.e) = es.flatMap encE := by
  simp [TwinLX.encLEs, TwinLX.encLE, List.flatMap_map]
  rfl

/-- Not a variable. -/
def NotVar : WExp → Prop
  | .var _ => False
  | _ => True

theorem opd_notVar {e : WExp} (h : NotVar e) (d : ℕ) : TwinLX.opd d e = -(d : ℤ) := by
  cases e <;> simp_all [NotVar, TwinLX.opd]

theorem sumExpr_notVar {α : Type} (l : List α) (f : α → WExp) : NotVar (sumExpr l f) := by
  cases l <;> simp [sumExpr, NotVar]

theorem sumExpr_size {α : Type} (f : α → WExp) (σ : ℕ) :
    ∀ (l : List α), (∀ i ∈ l, (f i).size = σ) → (sumExpr l f).size = 1 + l.length * (σ + 1)
  | [], _ => by simp [sumExpr, WExp.size]
  | i :: is, h => by
    simp only [sumExpr, WExp.size, h i (by simp), sumExpr_size f σ is (fun j hj => h j (by simp [hj])),
      List.length_cons]
    ring

theorem addsEnc_succ (n σ : ℕ) : addsEnc (n + 1) σ = addsEnc n σ ++ [2, -(((2 + σ * n : ℕ) : ℤ)), -1, 0] := by
  simp [addsEnc, List.range_succ]

theorem encWE_sumExpr {α : Type} (f : α → WExp) (σ : ℕ) :
    ∀ (l : List α), (∀ i ∈ l, (f i).size = σ ∧ NotVar (f i)) →
      TwinLX.encWE (sumExpr l f) = l.flatMap (fun i => TwinLX.encWE (f i)) ++ [1, 0, 0, 0] ++ addsEnc l.length (σ + 1)
  | [], _ => by simp [sumExpr, TwinLX.encWE, addsEnc]
  | i :: is, h => by
    have hi := h i (by simp)
    have hs := sumExpr_size f σ is (fun j hj => (h j (by simp [hj])).1)
    simp only [sumExpr, TwinLX.encWE]
    rw [encWE_sumExpr f σ is (fun j hj => h j (by simp [hj])), opd_notVar hi.2, opd_notVar (sumExpr_notVar is f),
      hs, List.length_cons, addsEnc_succ]
    simp only [List.flatMap_cons, List.append_assoc]
    congr 5
    push_cast; ring_nf

theorem encWE_term (c : ℤ) (x : ℕ) : TwinLX.encWE (term c x) = termEnc c x := by
  simp [term, TwinLX.encWE, TwinLX.opd, termEnc, WExp.size]

theorem term_ok (c : ℤ) (x : ℕ) : (term c x).size = 2 ∧ NotVar (term c x) := by
  simp [term, WExp.size, NotVar]

/-- **A dot line.** -/
theorem encE_dot (n : ℕ) (w : Fin n → ℤ) (x : Fin n → ℕ) (c : ℕ → ℤ) (y : ℕ → ℕ)
    (hc : ∀ t : Fin n, w t = c t.val) (hy : ∀ t : Fin n, x t = y t.val) :
    encE (expr (.dot n w x)) = dotEnc n c y ++ endEnc := by
  unfold encE expr
  rw [encWE_sumExpr _ 2 _ (fun t _ => term_ok _ _), opd_notVar (sumExpr_notVar _ _)]
  simp only [encWE_term, hc, hy, List.length_finRange]
  rw [flatMap_finRange n (fun t => termEnc (c t) (y t))]
  simp [dotEnc, endEnc]

/-- **A form line.** -/
theorem encE_form (n : ℕ) (w : Fin n → Fin n → ℤ) (x : Fin n → Fin n → ℕ) (c : ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ)
    (hc : ∀ i j : Fin n, w i j = c i.val j.val) (hy : ∀ i j : Fin n, x i j = y i.val j.val) :
    encE (expr (.form n w x)) = formEnc n c y ++ endEnc := by
  unfold encE expr
  have hin : ∀ i : Fin n, (sumExpr (List.finRange n) fun j => term (w i j) (x i j)).size = 3 * n + 1 ∧
      NotVar (sumExpr (List.finRange n) fun j => term (w i j) (x i j)) := fun i =>
    ⟨by rw [sumExpr_size _ 2 _ (fun j _ => (term_ok _ _).1), List.length_finRange]; ring, sumExpr_notVar _ _⟩
  rw [encWE_sumExpr _ (3 * n + 1) _ (fun i _ => hin i), opd_notVar (sumExpr_notVar _ _)]
  have hinner : ∀ i : Fin n, TwinLX.encWE (sumExpr (List.finRange n) fun j => term (w i j) (x i j)) =
      dotEnc n (c i.val) (y i.val) := by
    intro i
    rw [encWE_sumExpr _ 2 _ (fun t _ => term_ok _ _)]
    simp only [encWE_term, hc, hy, List.length_finRange]
    rw [flatMap_finRange n (fun t => termEnc (c i.val t) (y i.val t))]
    rfl
  simp only [hinner, List.length_finRange]
  rw [flatMap_finRange n (fun i => dotEnc n (c i) (y i))]
  simp [formEnc, endEnc, show 3 * n + 1 + 1 = 3 * n + 2 by ring]

/-! ## Lists over ranges -/

theorem range_add_fm {α : Type} (a b : ℕ) (g : ℕ → List α) :
    (List.range (a + b)).flatMap g = (List.range a).flatMap g ++ (List.range b).flatMap (fun y => g (a + y)) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map]

theorem range_mul_fm {α : Type} (a m : ℕ) (g : ℕ → List α) :
    (List.range (a * m)).flatMap g = (List.range a).flatMap (fun i => (List.range m).flatMap (fun j => g (i * m + j))) := by
  rw [List.range_eq_range', range'_mul 0 m a, List.flatMap_assoc]
  apply List.flatMap_congr; intro i _
  rw [List.range'_eq_map_range, List.flatMap_map]
  apply List.flatMap_congr; intro j _
  simp

theorem tuples_idx (k : ℕ) : ∀ h : ℕ, (tuples k h).map (idx k h) = List.range (k ^ h)
  | 0 => rfl
  | h + 1 => by
    show List.map (fun p : Fin k × Digits k h => p.1.val * k ^ h + idx k h p.2)
      ((List.finRange k).flatMap (fun i => (tuples k h).map (fun u => (i, u)))) = _
    have e : ∀ i : Fin k, ((tuples k h).map (fun u => (i, u))).map
        (fun p : Fin k × Digits k h => p.1.val * k ^ h + idx k h p.2) =
        (List.range (k ^ h)).map (fun j => i.val * k ^ h + j) := by
      intro i
      rw [List.map_map, ← tuples_idx k h, List.map_map]
      rfl
    rw [List.map_flatMap, show (fun i : Fin k => ((tuples k h).map (fun u => (i, u))).map
      (fun p : Fin k × Digits k h => p.1.val * k ^ h + idx k h p.2)) =
      fun i : Fin k => (List.range (k ^ h)).map (fun j => i.val * k ^ h + j) from funext e,
      flatMap_finRange k (fun i => (List.range (k ^ h)).map (fun j => i * k ^ h + j)), pow_succ,
      Nat.mul_comm (k ^ h) k, List.range_eq_range' (n := k * k ^ h), range'_mul 0 (k ^ h) k]
    apply List.flatMap_congr; intro i _
    rw [List.range'_eq_map_range]
    simp

theorem square_enc {k h : ℕ} (line : Digits k h → Digits k h → Line) (F : ℕ → ℕ → List ℤ)
    (hF : ∀ u v, encE (expr (line u v).op) = F (idx k h u) (idx k h v)) :
    (expressions (square (tuples k h) line)).flatMap encE =
      (List.range (k ^ h * k ^ h)).flatMap (fun z => F (z / k ^ h) (z % k ^ h)) := by
  simp only [expressions, square, List.map_flatMap, List.flatMap_assoc, List.map_map, List.flatMap_map]
  have e1 : (tuples k h).flatMap (fun u => (tuples k h).flatMap (fun v => encE (expr (line u v).op))) =
      ((tuples k h).map (idx k h)).flatMap (fun U => ((tuples k h).map (idx k h)).flatMap (fun V => F U V)) := by
    simp only [List.flatMap_map, hF]
  simp only [Function.comp_def]
  rw [e1, tuples_idx, range_mul_fm]
  apply List.flatMap_congr; intro U hU
  apply List.flatMap_congr; intro V hV
  have hV' := List.mem_range.mp hV
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hV', Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hV']

theorem idx_succ_div (k h : ℕ) (i : Fin k) (u : Digits k h) :
    idx k (h + 1) (i, u) / k ^ h = i.val ∧ idx k (h + 1) (i, u) % k ^ h = idx k h u := by
  have hu := idx_lt k h u
  simp only [idx]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  exact ⟨rfl, rfl⟩

/-! ## The bilinear recursion, line by line -/

section Gen

variable {k r : ℕ} (q : Scheme k r)

theorem fl_idx (t w c : ℕ) (hc : 0 < c) (hw : w < 2 * c) :
    (t * (2 * c) + w) / (2 * c) = t ∧ (t * (2 * c) + w) / c % 2 = w / c ∧ (t * (2 * c) + w) % c = w % c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hw, Nat.zero_add]
  · rw [show t * (2 * c) + w = w + (2 * t) * c by ring, Nat.add_mul_div_right _ _ hc, Nat.add_mul_mod_self_left]
    have : w / c < 2 := (Nat.div_lt_iff_lt_mul hc).2 (by omega)
    exact Nat.mod_eq_of_lt this
  · rw [show t * (2 * c) + w = w + (2 * t) * c by ring, Nat.add_mul_mod_self_right]

theorem uv_idx (U V P : ℕ) (hV : V < P) : (U * P + V) / P = U ∧ (U * P + V) % P = V := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hV, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hV]

theorem formLine_enc (hk : 0 < k) (H base oa ob : ℕ) (t : Fin r) :
    (expressions (formLines q H base (IndexCost.contiguous k (H + 1) oa) (IndexCost.contiguous k (H + 1) ob) t)).flatMap
        encE = (List.range (2 * cells k H)).flatMap (fun z => formLineEnc q H oa ob (t.val * (2 * cells k H) + z)) := by
  have hP : 0 < k ^ H := pow_pos hk H
  have hc : 0 < cells k H := Nat.mul_pos hP hP
  unfold formLines
  rw [expressions, List.map_append, List.flatMap_append, ← expressions, ← expressions]
  rw [square_enc _ (fun U V => formLineEnc q H oa ob (t.val * (2 * cells k H) + (U * k ^ H + V))) ?_,
    square_enc _ (fun U V => formLineEnc q H oa ob (t.val * (2 * cells k H) + (cells k H + (U * k ^ H + V)))) ?_,
    show 2 * cells k H = cells k H + cells k H by ring, range_add_fm]
  · congr 1
    · apply List.flatMap_congr; intro z hz
      have hz' := List.mem_range.mp hz
      rw [Nat.div_add_mod' z (k ^ H)]
    · apply List.flatMap_congr; intro z hz
      rw [Nat.div_add_mod' z (k ^ H)]
  · intro u v
    have hu := idx_lt k H u
    have hv := idx_lt k H v
    have hw : idx k H u * k ^ H + idx k H v < cells k H := by
      unfold cells; nlinarith
    obtain ⟨e1, e2, e3⟩ := fl_idx t.val (cells k H + (idx k H u * k ^ H + idx k H v)) (cells k H) hc (by omega)
    obtain ⟨u1, u2⟩ := uv_idx (idx k H u) (idx k H v) (k ^ H) hv
    have d1 : (cells k H + (idx k H u * k ^ H + idx k H v)) / cells k H = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ hc, Nat.div_eq_of_lt hw]
    have d2 : (cells k H + (idx k H u * k ^ H + idx k H v)) % cells k H = idx k H u * k ^ H + idx k H v := by
      rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
    refine (encE_form k (q.right t) (fun i j => IndexCost.contiguous k (H + 1) ob (i, u) (j, v))
      (fun i j => qR q t.val i j)
      (fun i j => ob + (i * k ^ H + idx k H u) * k ^ (H + 1) + j * k ^ H + idx k H v)
      (fun i j => by simp [qR]) (fun i j => by simp [IndexCost.contiguous, xy, idx]; ring)).trans ?_
    simp only [formLineEnc, e1, e2, e3, d1, d2, u1, u2]
    simp

  · intro u v
    have hu := idx_lt k H u
    have hv := idx_lt k H v
    have hw : idx k H u * k ^ H + idx k H v < cells k H := by
      unfold cells; nlinarith
    obtain ⟨e1, e2, e3⟩ := fl_idx t.val (idx k H u * k ^ H + idx k H v) (cells k H) hc (by omega)
    obtain ⟨u1, u2⟩ := uv_idx (idx k H u) (idx k H v) (k ^ H) hv
    refine (encE_form k (q.left t) (fun i j => IndexCost.contiguous k (H + 1) oa (i, u) (j, v))
      (fun i j => qL q t.val i j)
      (fun i j => oa + (i * k ^ H + idx k H u) * k ^ (H + 1) + j * k ^ H + idx k H v)
      (fun i j => by simp [qL]) (fun i j => by simp [IndexCost.contiguous, xy, idx]; ring)).trans ?_
    simp only [formLineEnc, e1, e2, e3, Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw, u1, u2]
    simp
theorem outLine_enc (H base : ℕ) :
    (expressions (square (tuples k (H + 1)) (outputLine q H base))).flatMap encE =
      (List.range (cells k (H + 1))).flatMap (fun y => outLineEnc q H base y) := by
  rw [square_enc _ (fun n n' => outLineEnc q H base (n * k ^ (H + 1) + n')) ?_]
  · apply List.flatMap_congr; intro z _
    rw [Nat.div_add_mod' z (k ^ (H + 1))]
  · intro I J
    obtain ⟨i, u⟩ := I
    obtain ⟨j, v⟩ := J
    have hJ := idx_lt k (H + 1) (j, v)
    obtain ⟨u1, u2⟩ := uv_idx (idx k (H + 1) (i, u)) (idx k (H + 1) (j, v)) (k ^ (H + 1)) hJ
    obtain ⟨a1, a2⟩ := idx_succ_div k H i u
    obtain ⟨b1, b2⟩ := idx_succ_div k H j v
    refine (encE_dot r (q.out i j) (fun t => outWire k r H (childBase k r H base t.val) u v)
      (fun t => qO q i.val j.val t) (fun t => outBase k r H (childBase k r H base t) + idx k H u * k ^ H + idx k H v)
      (fun t => by simp [qO]) (fun t => by simp [outWire, xy]; ring)).trans ?_
    simp only [outLineEnc, u1, u2, a1, a2, b1, b2]

theorem count_pos (hk : 0 < k) : ∀ H, 0 < count k r H
  | 0 => by simp [count]
  | H + 1 => by
    have : 0 < cells k (H + 1) := Nat.mul_pos (pow_pos hk _) (pow_pos hk _)
    simp only [count]; omega

theorem expressions_append (a b : List Line) : expressions (a ++ b) = expressions a ++ expressions b :=
  List.map_append ..

theorem expressions_flatMap {α : Type} (l : List α) (f : α → List Line) :
    expressions (l.flatMap f) = l.flatMap (fun x => expressions (f x)) := List.map_flatMap ..

theorem contig_eq (h o : ℕ) : (fun u v => o + xy k h u v) = IndexCost.contiguous k h o := rfl

/-- **The encoding of the bilinear recursion, line by line.** -/
theorem gen_enc (hk : 0 < k) : ∀ (H base oa ob : ℕ),
    (expressions (generate q H base (IndexCost.contiguous k H oa) (IndexCost.contiguous k H ob))).flatMap encE =
      (List.range (count k r H)).flatMap (encLine q H base oa ob)
  | 0, base, oa, ob => by
    simp [generate, expressions, encE, expr, TwinLX.encWE, TwinLX.opd, mulEnc, encLine, count,
      IndexCost.contiguous, xy, idx]
  | H + 1, base, oa, ob => by
    have hc : 0 < cells k H := Nat.mul_pos (pow_pos hk _) (pow_pos hk _)
    have hcnt := count_pos (r := r) hk H
    simp only [generate, expressions_append, List.flatMap_append, expressions_flatMap, List.flatMap_assoc,
      contig_eq, formLine_enc q hk, outLine_enc q, gen_enc hk H]
    rw [show count k r (H + 1) = r * (2 * cells k H) + r * count k r H + cells k (H + 1) by
      simp only [count]; ring, range_add_fm, range_add_fm]
    congr 1
    congr 1
    · rw [flatMap_finRange r (fun t => (List.range (2 * cells k H)).flatMap
        (fun z => formLineEnc q H oa ob (t * (2 * cells k H) + z))), ← range_mul_fm]
      apply List.flatMap_congr; intro x hx
      have hx' := List.mem_range.mp hx
      simp only [encLine, show x < 2 * r * cells k H by nlinarith, ↓reduceIte]
    · rw [flatMap_finRange r (fun t => (List.range (count k r H)).flatMap
        (encLine q H (childBase k r H base t) (leftBase k H base t) (rightBase k H base t))), range_mul_fm]
      apply List.flatMap_congr; intro t ht
      apply List.flatMap_congr; intro y hy
      have hy' := List.mem_range.mp hy
      have ht' := List.mem_range.mp ht
      obtain ⟨v1, v2⟩ := uv_idx t y (count k r H) hy'
      have n1 : ¬ r * (2 * cells k H) + (t * count k r H + y) < 2 * r * cells k H := by nlinarith
      have n2 : r * (2 * cells k H) + (t * count k r H + y) < 2 * r * cells k H + r * count k r H := by nlinarith
      simp only [encLine, n1, n2, ↓reduceIte]
      rw [show r * (2 * cells k H) + (t * count k r H + y) - 2 * r * cells k H = t * count k r H + y by
          rw [show 2 * r * cells k H = r * (2 * cells k H) by ring]; omega, v1, v2]
    · apply List.flatMap_congr; intro y hy
      have hy' := List.mem_range.mp hy
      have n1 : ¬ r * (2 * cells k H) + r * count k r H + y < 2 * r * cells k H := by nlinarith
      have n2 : ¬ r * (2 * cells k H) + r * count k r H + y < 2 * r * cells k H + r * count k r H := by nlinarith
      simp only [encLine, n1, n2, ↓reduceIte]
      congr 1
      rw [show 2 * r * cells k H = r * (2 * cells k H) by ring]
      omega

/-! ## The descent -/

theorem iterate_fix {α : Type} (f : α → α) (x : α) (hx : f x = x) : ∀ n, f^[n] x = x
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply, hx, iterate_fix f x hx n]

/-- **The descent**: `H` steps from level `lev = h - H` reach the line `encLine q H base oa ob x`. -/
theorem descent (h : ℕ) : ∀ (H lev : ℕ), lev + H = h → ∀ (n : ℕ), H ≤ n → ∀ (x oa ob base : ℕ),
    emitT q h ((dstep (k := k) (r := r) h)^[n] (lev, x, oa, ob, base)) = encLine q H base oa ob x
  | 0, lev, hl, n, _, x, oa, ob, base => by
    have hfix : dstep (k := k) (r := r) h (lev, x, oa, ob, base) = (lev, x, oa, ob, base) := by
      simp only [dstep]
      split_ifs with hc
      · exact absurd hc.1 (by omega)
      · rfl
    rw [iterate_fix _ _ hfix]
    simp [emitT, encLine, show h ≤ lev by omega]
  | H + 1, lev, hl, n, hn, x, oa, ob, base => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hH : h - lev - 1 = H := by omega
    rw [Function.iterate_succ_apply]
    by_cases hx : 2 * r * cells k H ≤ x ∧ x < 2 * r * cells k H + r * count k r H
    · have hs : dstep (k := k) (r := r) h (lev, x, oa, ob, base) =
          (lev + 1, (x - 2 * r * cells k H) % count k r H,
            leftBase k H base ((x - 2 * r * cells k H) / count k r H),
            rightBase k H base ((x - 2 * r * cells k H) / count k r H),
            childBase k r H base ((x - 2 * r * cells k H) / count k r H)) := by
        simp only [dstep, hH]
        split_ifs with hc
        · rfl
        · exact absurd ⟨by omega, hx⟩ hc
      rw [hs, descent h H (lev + 1) (by omega) n (by omega)]
      simp only [encLine, show ¬ x < 2 * r * cells k H by omega, hx.2, ↓reduceIte]
    · have hfix : dstep (k := k) (r := r) h (lev, x, oa, ob, base) = (lev, x, oa, ob, base) := by
        simp only [dstep, hH]
        split_ifs with hc
        · exact absurd hc.2 hx
        · rfl
      rw [hfix, iterate_fix _ _ hfix]
      simp only [emitT, encLine, hH, show ¬ h ≤ lev by omega, ↓reduceIte]
      by_cases h1 : x < 2 * r * cells k H
      · simp [h1]
      · have h2 : ¬ x < 2 * r * cells k H + r * count k r H := fun h => hx ⟨by omega, h⟩
        simp [h1, h2]

end Gen

/-! ## The encoding of `prog0` -/

theorem divEnc_eq (d D i : ℕ) : encE (zeroCst (SignedDivision.divExpr d D i)) = divEnc i (5 * d) := by
  simp [SignedDivision.divExpr, WExp.divE, zeroCst, encE, TwinLX.encWE, TwinLX.opd, WExp.size, divEnc]

/-- **The let-program by lines.** -/
theorem progEnc_eq (K : Kernel) : progEnc K = TwinLX.encLEs ((prog0 K).map Refined.LX.LE.e) := by
  rw [encLEs_map, prog0, List.flatMap_append, gen_enc K.q K.hk, progEnc]
  congr 1
  · apply List.flatMap_congr; intro x _
    rw [descent K.q K.h K.h 0 (by omega) K.h le_rfl]
    rfl
  · rw [ExactProduct.divs, List.ofFn_eq_map, List.map_map, List.flatMap_map]
    rw [← flatMap_finRange (cells K.k K.h) (fun l => divEnc (outBase K.k K.r K.h (kb K) + l) (5 * kd K))]
    apply List.flatMap_congr; intro j _
    simp only [Function.comp_apply, divEnc_eq]
    rfl

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
