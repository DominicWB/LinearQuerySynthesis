import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Progs
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`encLEs_append`, `mulSteps_succ`, `divSteps_succ`, `outsK`, `loopK`, `pw2_A`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

-- encLEs_append mulSteps_succ divSteps_succ
theorem encLEs_append (a b : List LE) : encLEs (a ++ b) = encLEs a ++ encLEs b := by
  simp [encLEs, List.flatMap_append]

/-- The multiplication steps in closed form: step `j` at base `t + 6 j`. -/
theorem mulSteps_succ (Z c : ℕ) : ∀ (s t xi acc i : ℕ),
    mulSteps Z c t xi acc i (s + 1) = LX.mulStep t xi acc Z c i ++
      (List.range s).flatMap fun j => LX.mulStep (t + 6 + 6 * j) (t + 6 * j) (t + 6 * j + 5) Z c (i + 1 + j)
  | 0, t, xi, acc, i => by simp [mulSteps]
  | s + 1, t, xi, acc, i => by
    rw [mulSteps, mulSteps_succ Z c s (t + 6) t (t + 5) (i + 1), List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [mul_zero, add_zero]
    congr 2
    apply List.flatMap_congr
    intro j _
    congr 1 <;> simp only [Nat.succ_eq_add_one] <;> omega

/-- The division steps in closed form: step `j` at base `t + 7 j`, quotient bit `i - j`. -/
theorem divSteps_succ (Z c S : ℕ) : ∀ (i t r qv : ℕ),
    divSteps Z c S t r qv (i + 1) = divStep t r qv Z c S i ++
      (List.range i).flatMap fun j => divStep (t + 7 + 7 * j) (t + 4 + 7 * j) (t + 6 + 7 * j) Z c S (i - 1 - j)
  | 0, t, r, qv => by simp [divSteps]
  | i + 1, t, r, qv => by
    rw [divSteps, divSteps_succ Z c S i (t + 7) (t + 4) (t + 6), List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [mul_zero, add_zero, Nat.add_sub_cancel]
    congr 2
    apply List.flatMap_congr
    intro j hj
    have := List.mem_range.1 hj
    congr 1 <;> simp only [Nat.succ_eq_add_one] <;> omega


/-! ### Generic: templates, loops, powers of two inside a chain -/

/-- **A constant template** under a fixed environment and a memory precondition. -/
theorem outsK {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} (as : List Atom) {v : List ℤ}
    (hv : as.map (Atom.ev xs₀) = v) (B : ℕ) (hB : 5 ≤ B)
    (hws : as.all (Atom.wsb k) = true) (hlit : as.all (Atom.litb 32) = true) :
    IsTwin (outsP as) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => 2 * as.length)
      (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) as (atoms_ws hws) (fun _ Z hZ => atoms_lit hlit Z (le_trans hB hZ))).mono
    (fun _ _ _ h => h) (fun _ _ _ hp => by rw [hp.1]; exact hv) (fun _ => le_rfl) (fun _ => le_rfl)

/-- **A loop of twins** under a fixed environment: the body at the counter `j < K` writes `f j`. -/
theorem loopK {body : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop}
    (hQ : StableH Q) {c : Atom} (hc : c.WS k) {K : ℕ} (hK : (c.ev xs₀).toNat = K) {f : ℕ → List ℤ}
    {Wb B : ℕ} (hws : body.WS (k + 1))
    (hb : ∀ j < K, IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [(j : ℤ)] ∧ Q m) (fun _ _ => f j)
      (fun _ => Wb) (fun _ => B)) :
    IsTwin (.loop c body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => (List.range K).flatMap f)
      (fun _ => 2 + K * (Wb + 2)) (fun _ => B) := by
  have hf : ∀ j : ℕ, ((xs₀ ++ [(j : ℤ)]).getD k 0).toNat = j := fun j => by
    rw [getD_snoc_len hk.symm]; simp
  have hB : IsTwin body (k + 1) (fun ys m => ∃ j, j < K ∧ ys = xs₀ ++ [(j : ℤ)] ∧ Q m)
      (fun ys _ => f (ys.getD k 0).toNat) (fun _ => Wb) (fun _ => B) :=
    { ws := hws
      run := fun ys m hl hp => by
        obtain ⟨j, hj, rfl, hq⟩ := hp
        rw [hf]; exact (hb j hj).run _ m hl ⟨rfl, hq⟩
      work := fun ys m hl hp => by
        obtain ⟨j, hj, rfl, hq⟩ := hp
        exact (hb j hj).work _ m hl ⟨rfl, hq⟩
      fits := fun Z ys m hl hp => by
        obtain ⟨j, hj, rfl, hq⟩ := hp
        exact (hb j hj).fits Z _ m hl ⟨rfl, hq⟩ }
  refine (hB.loop c hc (fun _ => K) (fun _ => Wb) ?_ ?_ ?_ ?_ (fun _ => B) ?_).mono (fun _ _ _ h => h) ?_
    (fun _ => le_rfl) (fun _ => le_rfl)
  · rintro xs m - ⟨rfl, -⟩; exact hK
  · rintro xs m i - ⟨rfl, hq⟩ hi; exact ⟨i, hi, rfl, hq⟩
  · rintro xs m i - ⟨rfl, hq⟩ -; exact ⟨rfl, stableH_run hQ body _ hq⟩
  · intros; exact le_rfl
  · intros; exact le_rfl
  · rintro xs m - ⟨rfl, -⟩
    simp only [hf]


/-- **`2^e` bound into the environment** (a copy of `pw2P`'s output on the heap, read back). -/
theorem pw2_A {body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} (hQ : StableH Q) {a : Atom}
    (ha : a.WS k) (hla : Atom.litb 32 a = true) {e : ℕ} (he : a.ev xs₀ = (e : ℤ)) {u : List ℤ}
    {Wb B : ℕ} (heB : e < B) (hB5 : 5 ≤ B)
    (hbody : ∀ h : ℕ, IsTwin body (k + 3 + 1)
      (fun ys m => ys = (xs₀ ++ [1, ((h + 1 : ℕ) : ℤ), (h : ℤ)]) ++ [((2 ^ e : ℕ) : ℤ)] ∧
        (Q m ∧ HeapAt m h [((2 ^ e : ℕ) : ℤ)]))
      (fun _ _ => u) (fun _ => Wb) (fun _ => B))
    (hk : xs₀.length = k := by rfl) :
    IsTwin (matP k (shiftP (pw2P.call 1 k [a]) k 1) (.hget (.var (k + 2)) body)) k
      (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 8 * (15 + 14 * e) + (2 + Wb) + 10)
      (fun _ => B) := by
  refine mat_K (v := [((2 ^ e : ℕ) : ℤ)]) hk hQ ?_ (fun h => ?_)
  · refine call_A (pw2_twin e B heB (by omega)) (fun x hx => by simp at hx; subst hx; exact ha)
      (fun _ _ => trivial) B le_rfl (fun Z' hZ x hx => ?_) rfl (by simp [argVals, he])
    simp at hx; subst hx
    exact atoms_lit (as := [x]) (by simp [hla]) Z' (le_trans hB5 hZ) x (by simp)
  · exact hget_K (xs₀ := xs₀ ++ [1, ((h + 1 : ℕ) : ℤ), (h : ℤ)]) (by simp [hk])
      (show (Atom.var (k + 2)).WS (k + 3) by simp [Atom.WS]) (A := h)
      (by simp [Atom.ev, List.getD_eq_getElem?_getD, hk])
      (fun m hq => by simpa using heapAt_read hq.2 (j := 0) (by simp) rfl) (hbody h)

/-! ### Output maps -/

theorem ofFn_range {α : Type*} {N : ℕ} (f : Fin N → α) (g : ℕ → α) (h : ∀ q : Fin N, f q = g q) :
    List.ofFn f = (List.range N).map g := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun q _ => h q

theorem seg_map {α : Type*} (g : ℕ → α) (a b : ℕ) :
    (List.range (a + b)).map g = (List.range a).map g ++ (List.range b).map (fun x => g (a + x)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem encPr_pairs (l : List ℕ) (f : ℕ → ℕ × ℕ) :
    TwinRC.encPr (l.map f) = l.flatMap fun x => [((f x).1 : ℤ), ((f x).2 : ℤ)] := by
  simp [TwinRC.encPr, List.flatMap_map]

/-- Branches of nested conditionals on naturals. -/
macro "brs13" : tactic => `(tactic| (split_ifs <;> first | (exfalso; omega) | (simp <;> omega)))

/-- `subWO q`, encoded. -/
theorem encPr_subWO (q : ℕ) :
    TwinRC.encPr (List.ofFn (subWO q)) =
      ((List.range q).flatMap fun j : ℕ => [(0 : ℤ), (j : ℤ)]) ++
        ((List.range q).flatMap fun j : ℕ => [(2 : ℤ), (j : ℤ)]) := by
  rw [ofFn_range (subWO q) (fun x : ℕ => if x < q then (0, x) else (2, x - q)) (fun _ => rfl),
    two_mul, seg_map _ q q, encPr_append, encPr_pairs, encPr_pairs]
  congr 1
  · refine List.flatMap_congr fun x hx => ?_
    have h := List.mem_range.1 hx
    brs13
  · refine List.flatMap_congr fun x hx => ?_
    brs13

/-- The four-part output maps `crO`, `phO`: bits of the two fields, then the two signs. -/
theorem encPr_four (r a b c d : ℕ) (o : Fin (2 * r + 4) → ℕ × ℕ)
    (ho : ∀ j : Fin (2 * r + 4), o j = if (j : ℕ) < r + 1 then (a, (j : ℕ))
      else if (j : ℕ) < 2 * r + 2 then (b, (j : ℕ) - (r + 1))
      else if (j : ℕ) = 2 * r + 2 then (c, 0) else (d, 0)) :
    TwinRC.encPr (List.ofFn o) =
      ((List.range (r + 1)).flatMap fun j : ℕ => [(a : ℤ), (j : ℤ)]) ++
        (((List.range (r + 1)).flatMap fun j : ℕ => [(b : ℤ), (j : ℤ)]) ++ [(c : ℤ), 0, (d : ℤ), 0]) := by
  rw [ofFn_range o (fun x : ℕ => if x < r + 1 then (a, x) else if x < 2 * r + 2 then (b, x - (r + 1))
      else if x = 2 * r + 2 then (c, 0) else (d, 0)) ho,
    show 2 * r + 4 = (r + 1) + ((r + 1) + 2) by ring, seg_map _ (r + 1) (r + 1 + 2), seg_map _ (r + 1) 2,
    encPr_append, encPr_append, encPr_pairs, encPr_pairs, show List.range 2 = [0, 1] from rfl]
  congr 1
  · refine List.flatMap_congr fun x hx => ?_
    have h := List.mem_range.1 hx
    brs13
  · congr 1
    · refine List.flatMap_congr fun x hx => ?_
      have h := List.mem_range.1 hx
      brs13
    · simp only [List.map_cons, List.map_nil, TwinRC.encPr, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append]
      brs13

theorem encPr_crO (r : ℕ) :
    TwinRC.encPr (List.ofFn (crO r)) =
      ((List.range (r + 1)).flatMap fun j : ℕ => [(23 : ℤ), (j : ℤ)]) ++
        (((List.range (r + 1)).flatMap fun j : ℕ => [(24 : ℤ), (j : ℤ)]) ++ [(25 : ℤ), 0, (26 : ℤ), 0]) :=
  encPr_four r 23 24 25 26 (crO r) (fun _ => rfl)

theorem encPr_phO (r : ℕ) :
    TwinRC.encPr (List.ofFn (PrepGW.phO r)) =
      ((List.range (r + 1)).flatMap fun j : ℕ => [(4 : ℤ), (j : ℤ)]) ++
        (((List.range (r + 1)).flatMap fun j : ℕ => [(9 : ℤ), (j : ℤ)]) ++ [(6 : ℤ), 0, (11 : ℤ), 0]) :=
  encPr_four r 4 9 6 11 (PrepGW.phO r) (fun _ => rfl)

/-- `lxorO Kh q`, encoded. -/
theorem encPr_lxorO (Kh q : ℕ) :
    TwinRC.encPr (List.ofFn (lxorO Kh q)) =
      ((List.range Kh).flatMap fun j : ℕ => [(j : ℤ), 0]) ++
        ((List.range q).flatMap fun j : ℕ => [((Kh + q + (2 ^ (Kh + 1) - 1) + j : ℕ) : ℤ), 0]) := by
  rw [ofFn_range (lxorO Kh q)
      (fun x : ℕ => if x < Kh then (x, 0) else (Kh + q + (2 ^ (Kh + 1) - 1) + (x - Kh), 0)) (fun _ => rfl),
    show (Kh + q) * 1 = Kh + q by ring, seg_map _ Kh q, encPr_append, encPr_pairs, encPr_pairs]
  congr 1
  · refine List.flatMap_congr fun x hx => ?_
    have h := List.mem_range.1 hx
    brs13
  · refine List.flatMap_congr fun x hx => ?_
    brs13

/-- `lmixO K 0 K ℓ`, encoded (`dq = dqPos (20 + 6 ℓ) 10 ℓ`). -/
theorem encPr_lmixO (K ℓ : ℕ) :
    TwinRC.encPr (List.ofFn (lmixO K 0 K ℓ)) =
      ((List.range K).flatMap fun j : ℕ => [((dqPos (20 + 6 * ℓ) 10 ℓ : ℕ) : ℤ), (j : ℤ)]) ++
        ([((19 + 6 * ℓ : ℕ) : ℤ), 0] ++
          ((List.range K).flatMap fun j : ℕ => [((16 + 6 * ℓ : ℕ) : ℤ), (j : ℤ)])) := by
  rw [ofFn_range (lmixO K 0 K ℓ) (fun x : ℕ => if x < K then (dqPos (20 + 6 * ℓ) 10 ℓ, x)
      else if x < K + 0 then (drPos (20 + 6 * ℓ) (17 + 6 * ℓ) ℓ, x - K)
      else if x = K + 0 then (19 + 6 * ℓ, 0) else (16 + 6 * ℓ, x - (K + 0 + 1))) (fun _ => rfl),
    show 1 * (K + 0 + 1 + K) = K + (1 + K) by ring, seg_map _ K (1 + K), seg_map _ 1 K, encPr_append,
    encPr_append, encPr_pairs, encPr_pairs, encPr_pairs, show List.range 1 = [0] from rfl]
  congr 1
  · refine List.flatMap_congr fun x hx => ?_
    have h := List.mem_range.1 hx
    brs13
  · congr 1
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      brs13
    · refine List.flatMap_congr fun x hx => ?_
      brs13

/-- **A loop of pairs** `[a, j]` (`a` an atom of the environment) under a fixed environment. -/
theorem pairK {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop} (hQ : StableH Q)
    (a : Atom) (ha : a.WS k) (hla : Atom.litb 32 a = true) {av : ℤ} (hav : a.ev xs₀ = av)
    {c : Atom} (hc : c.WS k) {K : ℕ} (hK : (c.ev xs₀).toNat = K) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (.loop c (outsP [a, .var k])) k (fun xs m => xs = xs₀ ∧ Q m)
      (fun _ _ => (List.range K).flatMap fun j : ℕ => [av, (j : ℤ)]) (fun _ => 2 + K * (4 + 2))
      (fun _ => B) := by
  have ha1 : a.WS (k + 1) := by cases a <;> simp_all [Atom.WS]; omega
  have hb : ∀ j < K, IsTwin (outsP [a, .var k]) (k + 1) (fun ys m => ys = xs₀ ++ [(j : ℤ)] ∧ Q m)
      (fun _ _ => [av, (j : ℤ)]) (fun _ => 4) (fun _ => B) := fun j _ =>
    outsK (k := k + 1) [a, .var k] (by
      simp only [List.map_cons, List.map_nil]
      rw [atom_ev_append hk ha, hav]
      show [av, (xs₀ ++ [(j : ℤ)]).getD k 0] = _
      rw [getD_snoc_len hk.symm]) B hB
      (by cases a <;> simp_all [Atom.wsb, Atom.WS])
      (by simp only [List.all_cons, List.all_nil, Bool.and_true, hla, Bool.true_and]; rfl)
  exact loopK hk hQ hc hK ⟨ha1, show k < k + 1 by omega, trivial⟩ hb

/-! ### Natural values bound into a chain -/

/-- `bind_A` for a natural value at most the width bound. -/
theorem bindN {body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {u : List ℤ} {Wb B : ℕ}
    (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k) {x : ℕ}
    (hx : o.app (a.ev xs₀) (b.ev xs₀) = (x : ℤ)) (hxB : x ≤ B)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [(x : ℤ)] ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) (hk : xs₀.length = k := by rfl) :
    IsTwin (.bind o a b body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) :=
  bind_A o ha hb hx (fun _ _ hZ _ _ => val_lt hxB hZ) hbody hk

/-- Evaluate one bound value. -/
macro "bx13" : tactic => `(tactic| (simp only [Op.app, Atom.ev, List.getD_cons_succ, List.getD_cons_zero,
  List.cons_append, List.nil_append, List.append_assoc, Int.toNat_natCast]; try push_cast; try ring_nf))

/-! ### The output maps' twins -/

/-- Two loops of pairs and a constant tail, over `[R]`. -/
def fourOP (a b c d : ℤ) : LProg :=
  .seq (.loop (.var 0) (outsP [.lit a, .var 1]))
    (.seq (.loop (.var 0) (outsP [.lit b, .var 1])) (outsP [.lit c, .lit 0, .lit d, .lit 0]))

theorem fourO_twin (R a b c d B : ℕ) (ha : a < 32) (hb : b < 32) (hc : c < 32) (hd : d < 32)
    (hB : 5 ≤ B) :
    IsTwin (fourOP a b c d) 1 (fun xs _ => xs = [(R : ℤ)] ∧ True)
      (fun _ _ => ((List.range R).flatMap fun j : ℕ => [(a : ℤ), (j : ℤ)]) ++
        (((List.range R).flatMap fun j : ℕ => [(b : ℤ), (j : ℤ)]) ++ [(c : ℤ), 0, (d : ℤ), 0]))
      (fun _ => (2 + R * (4 + 2)) + ((2 + R * (4 + 2)) + 8)) (fun _ => B) := by
  have h1 := pairK (xs₀ := [(R : ℤ)]) rfl (stableH_const True) (.lit a) trivial
    (by simp [Atom.litb]; omega) (av := a) rfl (c := .var 0) (by simp [Atom.WS]) (K := R)
    (by simp [Atom.ev]) B hB
  have h2 := pairK (xs₀ := [(R : ℤ)]) rfl (stableH_const True) (.lit b) trivial
    (by simp [Atom.litb]; omega) (av := b) rfl (c := .var 0) (by simp [Atom.WS]) (K := R)
    (by simp [Atom.ev]) B hB
  have h3 := outsK (k := 1) (xs₀ := [(R : ℤ)]) (Q := fun _ => True) [.lit c, .lit 0, .lit d, .lit 0]
    (v := [(c : ℤ), 0, (d : ℤ), 0]) rfl B hB rfl (by simp [Atom.litb]; omega)
  exact seqK (stableH_const True) h1 (seqK (stableH_const True) h2 h3)

theorem crO_twin (r B : ℕ) (hB : 5 ≤ B) :
    IsTwin (fourOP 23 24 25 26) 1 (fun xs _ => xs = [((r + 1 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (crO r)))
      (fun _ => (2 + (r + 1) * (4 + 2)) + ((2 + (r + 1) * (4 + 2)) + 8)) (fun _ => B) :=
  (fourO_twin (r + 1) 23 24 25 26 B (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => by rw [encPr_crO]; rfl) (fun _ => le_rfl) (fun _ => le_rfl)

theorem phO_twin (r B : ℕ) (hB : 5 ≤ B) :
    IsTwin (fourOP 4 9 6 11) 1 (fun xs _ => xs = [((r + 1 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (PrepGW.phO r)))
      (fun _ => (2 + (r + 1) * (4 + 2)) + ((2 + (r + 1) * (4 + 2)) + 8)) (fun _ => B) :=
  (fourO_twin (r + 1) 4 9 6 11 B (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => by rw [encPr_phO]; rfl) (fun _ => le_rfl) (fun _ => le_rfl)

/-- `subWO q`'s writer over `[q]`. -/
def subOP : LProg := .seq (.loop (.var 0) (outsP [.lit 0, .var 1])) (.loop (.var 0) (outsP [.lit 2, .var 1]))

theorem subO_twin (q B : ℕ) (hB : 5 ≤ B) :
    IsTwin subOP 1 (fun xs _ => xs = [(q : ℤ)] ∧ True) (fun _ _ => TwinRC.encPr (List.ofFn (subWO q)))
      (fun _ => (2 + q * (4 + 2)) + (2 + q * (4 + 2))) (fun _ => B) := by
  have h1 := pairK (xs₀ := [(q : ℤ)]) rfl (stableH_const True) (.lit 0) trivial rfl (av := 0) rfl
    (c := .var 0) (by simp [Atom.WS]) (K := q) (by simp [Atom.ev]) B hB
  have h2 := pairK (xs₀ := [(q : ℤ)]) rfl (stableH_const True) (.lit 2) trivial rfl (av := 2) rfl
    (c := .var 0) (by simp [Atom.WS]) (K := q) (by simp [Atom.ev]) B hB
  exact (seqK (stableH_const True) h1 h2).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => (encPr_subWO q).symm) (fun _ => le_rfl) (fun _ => le_rfl)

/-- `lxorO Kh q`'s writer over `[Kh, q, Kh + q + (2^(Kh+1) - 1)]`. -/
def lxorOP : LProg :=
  .seq (.loop (.var 0) (outsP [.var 3, .lit 0]))
    (.loop (.var 1) (.bind .add (.var 2) (.var 3) (outsP [.var 4, .lit 0])))

theorem lxorO_twin (Kh q B : ℕ) (hB : 5 ≤ B) (hBv : Kh + q + 2 ^ (Kh + 1) + q ≤ B) :
    IsTwin lxorOP 3 (fun xs _ => xs = [(Kh : ℤ), (q : ℤ), ((Kh + q + (2 ^ (Kh + 1) - 1) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (lxorO Kh q)))
      (fun _ => (2 + Kh * (4 + 2)) + (2 + q * ((1 + 4) + 2))) (fun _ => B) := by
  have h1 : IsTwin (.loop (.var 0) (outsP [.var 3, .lit 0])) 3
      (fun xs m => xs = [(Kh : ℤ), (q : ℤ), ((Kh + q + (2 ^ (Kh + 1) - 1) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => (List.range Kh).flatMap fun j : ℕ => [(j : ℤ), 0]) (fun _ => 2 + Kh * (4 + 2))
      (fun _ => B) :=
    loopK (xs₀ := [(Kh : ℤ), (q : ℤ), ((Kh + q + (2 ^ (Kh + 1) - 1) : ℕ) : ℤ)]) (c := .var 0) (K := Kh)
      (f := fun j : ℕ => [(j : ℤ), 0]) (body := outsP [.var 3, .lit 0]) rfl (stableH_const True)
      (by simp [Atom.WS]) (by simp [Atom.ev])
      (⟨show 3 < 4 by omega, trivial, trivial⟩) fun j _ =>
        outsK (k := 4) [.var 3, .lit 0] (by simp [Atom.ev]) B hB rfl rfl
  have h2 : IsTwin (.loop (.var 1) (.bind .add (.var 2) (.var 3) (outsP [.var 4, .lit 0]))) 3
      (fun xs m => xs = [(Kh : ℤ), (q : ℤ), ((Kh + q + (2 ^ (Kh + 1) - 1) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => (List.range q).flatMap fun j : ℕ => [((Kh + q + (2 ^ (Kh + 1) - 1) + j : ℕ) : ℤ), 0])
      (fun _ => 2 + q * ((1 + 4) + 2)) (fun _ => B) :=
    loopK (xs₀ := [(Kh : ℤ), (q : ℤ), ((Kh + q + (2 ^ (Kh + 1) - 1) : ℕ) : ℤ)]) (c := .var 1) (K := q)
      (f := fun j : ℕ => [((Kh + q + (2 ^ (Kh + 1) - 1) + j : ℕ) : ℤ), 0])
      (body := .bind .add (.var 2) (.var 3) (outsP [.var 4, .lit 0])) rfl (stableH_const True)
      (by simp [Atom.WS]) (by simp [Atom.ev])
      (⟨show 2 < 4 by omega, show 3 < 4 by omega, show 4 < 5 by omega, trivial, trivial⟩) fun j hj =>
        bindN .add (ws_var (by norm_num)) (ws_var (by norm_num))
          (x := Kh + q + (2 ^ (Kh + 1) - 1) + j) (by bx13) (by have := Nat.one_le_two_pow (n := Kh + 1); omega)
          (outsK (k := 5) [.var 4, .lit 0] (by simp [Atom.ev]) B hB rfl rfl)
  exact (seqK (stableH_const True) h1 h2).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => (encPr_lxorO Kh q).symm) (fun _ => le_rfl) (fun _ => le_rfl)

/-- `lmixO K 0 K ℓ`'s writer over `[K, dq, 19 + 6 ℓ, 16 + 6 ℓ]`. -/
def lmixOP : LProg :=
  .seq (.loop (.var 0) (outsP [.var 1, .var 4]))
    (.seq (outsP [.var 2, .lit 0]) (.loop (.var 0) (outsP [.var 3, .var 4])))

theorem lmixO_twin (K ℓ B : ℕ) (hB : 5 ≤ B) :
    IsTwin lmixOP 4 (fun xs _ => xs = [(K : ℤ), ((dqPos (20 + 6 * ℓ) 10 ℓ : ℕ) : ℤ), ((19 + 6 * ℓ : ℕ) : ℤ),
        ((16 + 6 * ℓ : ℕ) : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (lmixO K 0 K ℓ)))
      (fun _ => (2 + K * (4 + 2)) + (4 + (2 + K * (4 + 2)))) (fun _ => B) := by
  have h1 := pairK (xs₀ := [(K : ℤ), ((dqPos (20 + 6 * ℓ) 10 ℓ : ℕ) : ℤ), ((19 + 6 * ℓ : ℕ) : ℤ),
      ((16 + 6 * ℓ : ℕ) : ℤ)]) rfl (stableH_const True) (.var 1) (by simp [Atom.WS]) rfl rfl
    (c := .var 0) (by simp [Atom.WS]) (K := K) (by simp [Atom.ev]) B hB
  have h2 := outsK (k := 4) (xs₀ := [(K : ℤ), ((dqPos (20 + 6 * ℓ) 10 ℓ : ℕ) : ℤ), ((19 + 6 * ℓ : ℕ) : ℤ),
      ((16 + 6 * ℓ : ℕ) : ℤ)]) (Q := fun _ => True) [.var 2, .lit 0] (v := [((19 + 6 * ℓ : ℕ) : ℤ), 0])
    (by simp [Atom.ev]) B hB rfl rfl
  have h3 := pairK (xs₀ := [(K : ℤ), ((dqPos (20 + 6 * ℓ) 10 ℓ : ℕ) : ℤ), ((19 + 6 * ℓ : ℕ) : ℤ),
      ((16 + 6 * ℓ : ℕ) : ℤ)]) rfl (stableH_const True) (.var 3) (by simp [Atom.WS]) rfl rfl
    (c := .var 0) (by simp [Atom.WS]) (K := K) (by simp [Atom.ev]) B hB
  exact (seqK (stableH_const True) h1 (seqK (stableH_const True) h2 h3)).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => (encPr_lmixO K ℓ).symm) (fun _ => le_rfl) (fun _ => le_rfl)


end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
