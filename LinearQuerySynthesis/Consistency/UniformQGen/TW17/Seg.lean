import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.D
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
* **Cells**: a literal, or `x_q + c · t + z` (a variable, the loop counter `t`, small literals `c`, `z`).
  `Cell.prog d c` writes the cell at depth `d + 1` (the counter at level `d`); `cell_twin`.
* **Segments**: a loop over the counter below an atom, writing a list of cells each step;
  `segsP d ss` writes the segments one after the other. **`segs_twin`**: a twin with work
  `Σ (2 + N (5 |cells| + 2))` when every count is at most `N`, and bit width `Bc` when every
  variable is at most `V` in absolute value, `N ≤ V` and `64 (V + 1) ≤ 2^Bc`.
* **Binds**: `bindsP bs body` binds the values of `bs` one after the other, then runs `body`;
  **`binds_twin`**.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW17

/-! ### Weaker bounds under the precondition -/

/--  **Weaker bounds and a stronger precondition**, compared under the precondition (`monoP`). -/
theorem twin_monoP {T : LProg} {k : ℕ} {pre pre' : List ℤ → Mem → Prop} {out out' : List ℤ → Mem → List ℤ}
    {W W' B B' : List ℤ → ℕ}
    (h : IsTwin T k pre out W B) (hpre : ∀ xs m, xs.length = k → pre' xs m → pre xs m)
    (hout : ∀ xs m, xs.length = k → pre' xs m → out xs m = out' xs m)
    (hW : ∀ xs m, xs.length = k → pre' xs m → W xs ≤ W' xs)
    (hB : ∀ xs m, xs.length = k → pre' xs m → B xs ≤ B' xs) : IsTwin T k pre' out' W' B' where
  ws := h.ws
  run xs m hl hp := by rw [h.run xs m hl (hpre xs m hl hp), hout xs m hl hp]
  work xs m hl hp := (h.work xs m hl (hpre xs m hl hp)).trans (hW xs m hl hp)
  fits Z xs m hl hp hB' hE hM h1 h2 := by
    have := hW xs m hl hp
    exact h.fits Z xs m hl (hpre xs m hl hp) ((hB xs m hl hp).trans hB') hE hM (by omega) (by omega)

/-! ### Cells -/

/-- **A cell**: a literal, or `x_q + c · t + z`. -/
inductive Cell where
  | lit (z : ℤ)
  | aff (q : ℕ) (c z : ℤ)

/-- The value of a cell in the environment `ys` (the counter at level `d`). -/
def Cell.val (d : ℕ) (ys : List ℤ) : Cell → ℤ
  | .lit z => z
  | .aff q c z => ys.getD q 0 + c * ys.getD d 0 + z

/-- A cell is well formed at depth `d`: small literals, a variable at most the counter. -/
def Cell.OK (d : ℕ) : Cell → Prop
  | .lit z => z.natAbs ≤ 16
  | .aff q c z => q ≤ d ∧ c.natAbs ≤ 16 ∧ z.natAbs ≤ 16

/-- The program of a cell (environment of length `d + 1`, the counter at level `d`). -/
def Cell.prog (d : ℕ) : Cell → LProg
  | .lit z => .out (.lit z)
  | .aff q c z => .bind .mul (.lit c) (.var d) (.bind .add (.var q) (.var (d + 1))
      (.bind .add (.var (d + 2)) (.lit z) (.out (.var (d + 3)))))

theorem getD_snoc3 (ys : List ℤ) (a b c : ℤ) :
    (ys ++ [a] ++ [b] ++ [c]).getD (ys.length + 2) 0 = c := by
  simp [List.getD_eq_getElem?_getD]

theorem aff_bound (x t c z : ℤ) (V : ℕ) (hx : x.natAbs ≤ V) (ht : t.natAbs ≤ V) (hc : c.natAbs ≤ 16)
    (hz : z.natAbs ≤ 16) :
    (c * t).natAbs ≤ 16 * V ∧ (x + c * t).natAbs ≤ 17 * V ∧ (x + c * t + z).natAbs ≤ 17 * V + 16 := by
  have h1 : (c * t).natAbs ≤ 16 * V := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hc ht
  have h2 : (x + c * t).natAbs ≤ 17 * V := (Int.natAbs_add_le _ _).trans (by omega)
  exact ⟨h1, h2, (Int.natAbs_add_le _ _).trans (by omega)⟩

theorem two_pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

section CellTwin

variable (d V Bc : ℕ)

/-- **One cell is a twin.** -/
theorem cell_twin (c : Cell) (hc : c.OK d) (hV : 64 * (V + 1) ≤ 2 ^ Bc) (h16 : 16 ≤ Bc) :
    IsTwin (c.prog d) (d + 1) (fun ys _ => ∀ x ∈ ys, x.natAbs ≤ V) (fun ys _ => [c.val d ys])
      (fun _ => 5) (fun _ => Bc) := by
  cases c with
  | lit z =>
    refine TwinRC.isTwin_of (by trivial) (fun ys m _ _ => rfl) (fun _ _ _ _ => by simp [Cell.prog, LProg.work])
      ?_ (fun _ => ?_)
    · intro Z ys m _ _ _ _ _ h1 _
      show m.buf.length + 1 < 2 ^ Z
      omega
    · simp only [Cell.prog, LProg.lmax, Atom.lmax]
      have : z.natAbs ≤ 16 := hc
      omega
  | aff q c z =>
    obtain ⟨hq, hc, hz⟩ := hc
    have hrun : ∀ ys m, ys.length = d + 1 → ((Cell.aff q c z).prog d).run ys m =
        ⟨m.buf ++ [ys.getD q 0 + c * ys.getD d 0 + z], m.heap⟩ := by
      intro ys m hl
      have e1 : (ys ++ [c * ys.getD d 0]).getD q 0 = ys.getD q 0 := getD_append_lt (by omega)
      have e2 : (ys ++ [c * ys.getD d 0]).getD (d + 1) 0 = c * ys.getD d 0 := by
        simp [List.getD_eq_getElem?_getD, hl]
      have e3 : (ys ++ [c * ys.getD d 0] ++ [ys.getD q 0 + c * ys.getD d 0]).getD (d + 2) 0 =
          ys.getD q 0 + c * ys.getD d 0 := by
        simp [List.getD_eq_getElem?_getD, hl]
      have e4 : (ys ++ [c * ys.getD d 0] ++ [ys.getD q 0 + c * ys.getD d 0] ++
          [ys.getD q 0 + c * ys.getD d 0 + z]).getD (d + 3) 0 = ys.getD q 0 + c * ys.getD d 0 + z := by
        simp [List.getD_eq_getElem?_getD, hl]
      simp only [Cell.prog, LProg.run, Atom.ev, Op.app, e1, e2, e3, e4]
    refine TwinRC.isTwin_of ?_ (fun ys m hl _ => by rw [hrun ys m hl]; rfl) ?_ ?_ (fun _ => ?_)
    · simp only [Cell.prog, LProg.WS, Atom.WS, true_and]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro ys m hl _
      simp [Cell.prog, LProg.work]
    · intro Z ys m hl hp hB _ _ h1 _
      have hx : (ys.getD q 0).natAbs ≤ V := by
        by_cases h : q < ys.length
        · rw [List.getD_eq_getElem _ _ h]; exact hp _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; simp
      have ht : (ys.getD d 0).natAbs ≤ V := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hp _ (List.getElem_mem _)
      obtain ⟨b1, b2, b3⟩ := aff_bound _ _ c z V hx ht hc hz
      have hZ := two_pow_mono hB
      have e1 : (ys ++ [c * ys.getD d 0]).getD q 0 = ys.getD q 0 := getD_append_lt (by omega)
      have e2 : (ys ++ [c * ys.getD d 0]).getD (d + 1) 0 = c * ys.getD d 0 := by
        simp [List.getD_eq_getElem?_getD, hl]
      have e3 : (ys ++ [c * ys.getD d 0] ++ [ys.getD q 0 + c * ys.getD d 0]).getD (d + 2) 0 =
          ys.getD q 0 + c * ys.getD d 0 := by
        simp [List.getD_eq_getElem?_getD, hl]
      simp only [Cell.prog, LProg.Fits, Atom.ev, Op.app, e1, e2, e3]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · simp only [Cell.prog, LProg.lmax, Atom.lmax]
      omega

end CellTwin

/-! ### Lists of cells -/

/-- The cells one after the other. -/
def cellsP (d : ℕ) : List Cell → LProg
  | [] => .skip
  | c :: cs => .seq (c.prog d) (cellsP d cs)

theorem cells_twin (d V Bc : ℕ) (hV : 64 * (V + 1) ≤ 2 ^ Bc) (h16 : 16 ≤ Bc) :
    ∀ cs : List Cell, (∀ c ∈ cs, c.OK d) →
      IsTwin (cellsP d cs) (d + 1) (fun ys _ => ∀ x ∈ ys, x.natAbs ≤ V) (fun ys _ => cs.map (Cell.val d ys))
        (fun _ => 5 * cs.length) (fun _ => Bc)
  | [], _ => isTwin_skip _
  | c :: cs, h => by
    have h1 := cell_twin d V Bc c (h c List.mem_cons_self) hV h16
    have h2 := cells_twin d V Bc hV h16 cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    refine (h1.seq h2 fun _ _ _ hp => hp).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => ?_)
      (fun _ => le_rfl)
    simp only [List.length_cons]
    omega

/-! ### Segments -/

/-- **A segment**: the cells, at every counter value below the count. -/
def segP (d : ℕ) (s : Atom × List Cell) : LProg := .loop s.1 (cellsP d s.2)

/-- The segments one after the other. -/
def segsP (d : ℕ) : List (Atom × List Cell) → LProg
  | [] => .skip
  | s :: ss => .seq (segP d s) (segsP d ss)

/-- What a segment writes. -/
def segOut (d : ℕ) (xs : List ℤ) (s : Atom × List Cell) : List ℤ :=
  (List.range (s.1.ev xs).toNat).flatMap fun i : ℕ => s.2.map (Cell.val d (xs ++ [(i : ℤ)]))

/-- The work bound of segments with counts at most `N`. -/
def segsW (N : ℕ) (ss : List (Atom × List Cell)) : ℕ := (ss.map fun s => 2 + N * (5 * s.2.length + 2)).sum

/-- Well-formed segments at depth `d`. -/
def SegsOK (d : ℕ) (ss : List (Atom × List Cell)) : Prop :=
  ∀ s ∈ ss, s.1.WS d ∧ ∀ c ∈ s.2, c.OK d

theorem seg_twin (d V N Bc : ℕ) (hNV : N ≤ V) (hV : 64 * (V + 1) ≤ 2 ^ Bc) (h16 : 16 ≤ Bc)
    (s : Atom × List Cell) (hs : s.1.WS d ∧ ∀ c ∈ s.2, c.OK d) :
    IsTwin (segP d s) d (fun xs _ => (∀ x ∈ xs, x.natAbs ≤ V) ∧ (s.1.ev xs).toNat ≤ N)
      (fun xs _ => segOut d xs s) (fun _ => 2 + N * (5 * s.2.length + 2)) (fun _ => Bc) := by
  have h := cells_twin d V Bc hV h16 s.2 hs.2
  refine twin_monoP (IsTwin.loop (pre := fun xs _ => (∀ x ∈ xs, x.natAbs ≤ V) ∧ (s.1.ev xs).toNat ≤ N)
    h s.1 hs.1 (fun xs => (s.1.ev xs).toNat) (fun _ => 5 * s.2.length)
    (fun _ _ _ _ => rfl) ?_ (fun _ _ _ _ hp _ => hp) (fun _ _ _ _ _ _ => le_rfl) (fun _ => Bc)
    (fun _ _ _ _ _ _ => le_rfl)) (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) ?_
      (fun _ _ _ _ => le_rfl)
  · intro xs m i _ hp hi x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hp.1 x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      simp only [Int.natAbs_natCast]
      omega
  · intro xs m _ hp
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.2) 2

theorem segs_twin (d V N Bc : ℕ) (hNV : N ≤ V) (hV : 64 * (V + 1) ≤ 2 ^ Bc) (h16 : 16 ≤ Bc) :
    ∀ ss : List (Atom × List Cell), SegsOK d ss →
      IsTwin (segsP d ss) d (fun xs _ => (∀ x ∈ xs, x.natAbs ≤ V) ∧ ∀ s ∈ ss, (s.1.ev xs).toNat ≤ N)
        (fun xs _ => ss.flatMap (segOut d xs)) (fun _ => segsW N ss) (fun _ => Bc)
  | [], _ => isTwin_skip _
  | s :: ss, h => by
    have h1 := twin_monoP (seg_twin d V N Bc hNV hV h16 s (h s List.mem_cons_self))
      (pre' := fun xs _ => (∀ x ∈ xs, x.natAbs ≤ V) ∧ ∀ s' ∈ s :: ss, (s'.1.ev xs).toNat ≤ N)
      (fun _ _ _ hp => ⟨hp.1, hp.2 s List.mem_cons_self⟩) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have h2 := twin_monoP (segs_twin d V N Bc hNV hV h16 ss fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
      (pre' := fun xs _ => (∀ x ∈ xs, x.natAbs ≤ V) ∧ ∀ s' ∈ s :: ss, (s'.1.ev xs).toNat ≤ N)
      (fun _ _ _ hp => ⟨hp.1, fun s' hs' => hp.2 s' (List.mem_cons_of_mem _ hs')⟩) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    refine (h1.seq h2 fun _ _ _ hp => hp).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => ?_)
      (fun _ => le_rfl)
    · rw [List.flatMap_cons]
    · simp only [segsW, List.map_cons, List.sum_cons]
      exact le_rfl

/-! ### Binds -/

/-- **Bind the values of `bs` one after the other**, then run `body`. -/
def bindsP : List (Op × Atom × Atom) → LProg → LProg
  | [], body => body
  | (o, a, b) :: bs, body => .bind o a b (bindsP bs body)

/-- The environment after the binds. -/
def bindVals : List (Op × Atom × Atom) → List ℤ → List ℤ
  | [], env => env
  | (o, a, b) :: bs, env => bindVals bs (env ++ [o.app (a.ev env) (b.ev env)])

/-- The atoms of the binds are bound. -/
def BindsWS : ℕ → List (Op × Atom × Atom) → Prop
  | _, [] => True
  | d, (_, a, b) :: bs => a.WS d ∧ b.WS d ∧ BindsWS (d + 1) bs

/-- The bound values fit. -/
def BindsFit (Z : ℕ) : List (Op × Atom × Atom) → List ℤ → Prop
  | [], _ => True
  | (o, a, b) :: bs, env => (o.app (a.ev env) (b.ev env)).natAbs < 2 ^ Z ∧
      BindsFit Z bs (env ++ [o.app (a.ev env) (b.ev env)])

/-- The largest literal of the binds. -/
def bindsLmax : List (Op × Atom × Atom) → ℕ
  | [] => 0
  | (_, a, b) :: bs => max (max a.lmax b.lmax) (bindsLmax bs)

theorem length_bindVals : ∀ (bs : List (Op × Atom × Atom)) (env : List ℤ),
    (bindVals bs env).length = env.length + bs.length
  | [], _ => rfl
  | (o, a, b) :: bs, env => by
    rw [bindVals, length_bindVals bs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem run_bindsP (body : LProg) (m : Mem) : ∀ (bs : List (Op × Atom × Atom)) (env : List ℤ),
    (bindsP bs body).run env m = body.run (bindVals bs env) m
  | [], _ => rfl
  | (o, a, b) :: bs, env => by rw [bindsP, LProg.run, run_bindsP body m bs, bindVals]

theorem work_bindsP (body : LProg) (m : Mem) : ∀ (bs : List (Op × Atom × Atom)) (env : List ℤ),
    (bindsP bs body).work env m = bs.length + body.work (bindVals bs env) m
  | [], _ => by simp [bindsP, bindVals]
  | (o, a, b) :: bs, env => by
    rw [bindsP, LProg.work, work_bindsP body m bs, bindVals, List.length_cons]
    omega

theorem fits_bindsP (Z : ℕ) (body : LProg) (m : Mem) : ∀ (bs : List (Op × Atom × Atom)) (env : List ℤ),
    BindsFit Z bs env → body.Fits Z (bindVals bs env) m → (bindsP bs body).Fits Z env m
  | [], _, _, h => h
  | (_, _, _) :: bs, _, hf, h => ⟨hf.1, fits_bindsP Z body m bs _ hf.2 h⟩

theorem ws_bindsP (body : LProg) : ∀ (bs : List (Op × Atom × Atom)) (d : ℕ),
    BindsWS d bs → body.WS (d + bs.length) → (bindsP bs body).WS d
  | [], d, _, h => h
  | (o, a, b) :: bs, d, hw, h => ⟨hw.1, hw.2.1, ws_bindsP body bs (d + 1) hw.2.2 (by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h)⟩

theorem lmax_bindsP (body : LProg) : ∀ bs : List (Op × Atom × Atom),
    (bindsP bs body).lmax = max (bindsLmax bs) body.lmax
  | [] => by simp [bindsP, bindsLmax]
  | (o, a, b) :: bs => by
    rw [bindsP, LProg.lmax, lmax_bindsP body bs, bindsLmax]
    omega

theorem envB_bindVals {Z : ℕ} : ∀ (bs : List (Op × Atom × Atom)) (env : List ℤ), EnvB Z env →
    BindsFit Z bs env → EnvB Z (bindVals bs env)
  | [], _, h, _ => h
  | (_, _, _) :: bs, _, h, hf => envB_bindVals bs _ (envB_snoc h hf.1) hf.2

/-- **Binds before a twin.** -/
theorem binds_twin {body : LProg} {k : ℕ} (bs : List (Op × Atom × Atom)) {pre preB : List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W : List ℤ → ℕ} {Bc : ℕ}
    (h : IsTwin body (k + bs.length) preB out W (fun _ => Bc)) (hws : BindsWS k bs)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (bindVals bs xs) m)
    (hfit : ∀ Z xs m, xs.length = k → pre xs m → Bc ≤ Z → BindsFit Z bs xs) :
    IsTwin (bindsP bs body) k pre (fun xs m => out (bindVals bs xs) m)
      (fun xs => bs.length + W (bindVals bs xs)) (fun _ => Bc) where
  ws := ws_bindsP body bs k hws h.ws
  run xs m hl hp := by
    rw [run_bindsP]
    exact h.run _ m (by rw [length_bindVals, hl]) (hpre xs m hl hp)
  work xs m hl hp := by
    rw [work_bindsP]
    have := h.work _ m (by rw [length_bindVals, hl]) (hpre xs m hl hp)
    omega
  fits Z xs m hl hp hB hE hM h1 h2 := by
    have hf := hfit Z xs m hl hp hB
    obtain ⟨F, M⟩ := h.fits Z _ m (by rw [length_bindVals, hl]) (hpre xs m hl hp) hB
      (envB_bindVals bs xs hE hf) hM (by omega) (by omega)
    exact ⟨fits_bindsP Z body m bs xs hf F, by rw [run_bindsP]; exact M⟩

end TW17

end LP

end IBC

end LinearQuerySynthesis
