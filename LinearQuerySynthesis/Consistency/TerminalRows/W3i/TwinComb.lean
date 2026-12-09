import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinGlue
set_option autoImplicit false

/-!
* `IsTwin.ext`: a twin under one binding (a value `f xs m` appended to the parameters); its instances
  `IsTwin.bind`, `IsTwin.hget`, `IsTwin.bget`, `IsTwin.hlen`, `IsTwin.blen`.
* `IsTwin.callT`: a twin called on arguments (any atoms) is a twin over the caller's parameters.
* `isTwin_skip`, `isTwin_out`, `isTwin_push`, `isTwin_outs` (`outsP`): constant templates of atoms.
* `IsTwin.ite`: a branch.
* `IsTwin.revLoop` (`revLoopP`): the body at the indices `K - 1, K - 2, …, 0`, in that order.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

theorem getD_snoc_len {l : List ℤ} {x : ℤ} {i : ℕ} (h : i = l.length) : (l ++ [x]).getD i 0 = x := by
  subst h; exact getD_snoc_eq l x

theorem getD_snoc_lt {l : List ℤ} {x : ℤ} {i : ℕ} (h : i < l.length) : (l ++ [x]).getD i 0 = l.getD i 0 :=
  getD_append_lt h

theorem ev_var_eq (j : ℕ) (env : List ℤ) : (Atom.var j).ev env = env.getD j 0 := rfl

theorem ev_lit_eq (z : ℤ) (env : List ℤ) : (Atom.lit z).ev env = z := rfl

section Ext

variable {P body : LProg} {k : ℕ} {pre preB : List ℤ → Mem → Prop} {outB : List ℤ → Mem → List ℤ}
  {WB BB : List ℤ → ℕ}

/-- **A twin under one binding**: `P` runs `body` with the value `f xs m` bound, at a cost `c`, and
fits when `cond` holds and the body fits. -/
theorem IsTwin.ext (h : IsTwin body (k + 1) preB outB WB BB) {f : List ℤ → Mem → ℤ} {c : ℕ}
    {cond : ℕ → List ℤ → Mem → Prop} (hws : P.WS k)
    (hrun : ∀ xs m, P.run xs m = body.run (xs ++ [f xs m]) m)
    (hwork : ∀ xs m, P.work xs m = c + body.work (xs ++ [f xs m]) m)
    (hfits : ∀ Z xs m, cond Z xs m → (f xs m).natAbs < 2 ^ Z → body.Fits Z (xs ++ [f xs m]) m →
      P.Fits Z xs m)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ [f xs m]) m)
    (W B : List ℤ → ℕ) (hW : ∀ xs m, xs.length = k → pre xs m → c + WB (xs ++ [f xs m]) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z →
      cond Z xs m ∧ (f xs m).natAbs < 2 ^ Z ∧ BB (xs ++ [f xs m]) ≤ Z) :
    IsTwin P k pre (fun xs m => outB (xs ++ [f xs m]) m) W B where
  ws := hws
  run xs m hl hp := by rw [hrun]; exact h.run _ m (by simp [hl]) (hpre xs m hl hp)
  work xs m hl hp := by
    rw [hwork]
    have := h.work _ m (by simp [hl]) (hpre xs m hl hp)
    have := hW xs m hl hp
    omega
  fits Z xs m hl hp hBZ hE hM h1 h2 := by
    obtain ⟨hc, hv, hb⟩ := hB Z xs m hl hp hBZ hE hM h1 h2
    have := hW xs m hl hp
    obtain ⟨F, M⟩ := h.fits Z _ m (by simp [hl]) (hpre xs m hl hp) hb (envB_snoc hE hv) hM (by omega)
      (by omega)
    exact ⟨hfits Z xs m hc hv F, by rw [hrun]; exact M⟩

/-- `bind o a b body`. -/
theorem IsTwin.bind (h : IsTwin body (k + 1) preB outB WB BB) (o : Op) {a b : Atom} (ha : a.WS k)
    (hb : b.WS k) (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ [o.app (a.ev xs) (b.ev xs)]) m)
    (W B : List ℤ → ℕ) (hW : ∀ xs m, xs.length = k → pre xs m → 1 + WB (xs ++ [o.app (a.ev xs) (b.ev xs)]) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z →
      (o.app (a.ev xs) (b.ev xs)).natAbs < 2 ^ Z ∧ BB (xs ++ [o.app (a.ev xs) (b.ev xs)]) ≤ Z) :
    IsTwin (.bind o a b body) k pre (fun xs m => outB (xs ++ [o.app (a.ev xs) (b.ev xs)]) m) W B :=
  h.ext (P := .bind o a b body) (f := fun xs _ => o.app (a.ev xs) (b.ev xs)) (c := 1) (cond := fun _ _ _ => True)
    ⟨ha, hb, h.ws⟩ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ hv F => ⟨hv, F⟩) hpre W B hW
    (fun Z xs m hl hp hBZ hE hM h1 h2 => ⟨trivial, hB Z xs m hl hp hBZ hE hM h1 h2⟩)

/-- `hget a body`: the heap cell at `a` (inside the heap). -/
theorem IsTwin.hget (h : IsTwin body (k + 1) preB outB WB BB) {a : Atom} (ha : a.WS k)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ [m.heap.getD (a.ev xs).toNat 0]) m)
    (W B : List ℤ → ℕ)
    (hW : ∀ xs m, xs.length = k → pre xs m → 2 + WB (xs ++ [m.heap.getD (a.ev xs).toNat 0]) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z →
      (a.ev xs).toNat < m.heap.length ∧ BB (xs ++ [m.heap.getD (a.ev xs).toNat 0]) ≤ Z) :
    IsTwin (.hget a body) k pre (fun xs m => outB (xs ++ [m.heap.getD (a.ev xs).toNat 0]) m) W B :=
  h.ext (P := .hget a body) (f := fun xs m => m.heap.getD (a.ev xs).toNat 0) (c := 2)
    (cond := fun _ xs m => (a.ev xs).toNat < m.heap.length)
    ⟨ha, h.ws⟩ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ hc _ F => ⟨hc, F⟩) hpre W B hW
    (fun Z xs m hl hp hBZ hE hM h1 h2 => by
      obtain ⟨hc, hb⟩ := hB Z xs m hl hp hBZ hE hM h1 h2
      exact ⟨hc, getD_lt_of hM.2.1 _, hb⟩)

/-- `bget a body`: the output cell at `a` (inside the output). -/
theorem IsTwin.bget (h : IsTwin body (k + 1) preB outB WB BB) {a : Atom} (ha : a.WS k)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ [m.buf.getD (a.ev xs).toNat 0]) m)
    (W B : List ℤ → ℕ)
    (hW : ∀ xs m, xs.length = k → pre xs m → 2 + WB (xs ++ [m.buf.getD (a.ev xs).toNat 0]) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z →
      (a.ev xs).toNat < m.buf.length ∧ BB (xs ++ [m.buf.getD (a.ev xs).toNat 0]) ≤ Z) :
    IsTwin (.bget a body) k pre (fun xs m => outB (xs ++ [m.buf.getD (a.ev xs).toNat 0]) m) W B :=
  h.ext (P := .bget a body) (f := fun xs m => m.buf.getD (a.ev xs).toNat 0) (c := 2)
    (cond := fun _ xs m => (a.ev xs).toNat < m.buf.length)
    ⟨ha, h.ws⟩ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ hc _ F => ⟨hc, F⟩) hpre W B hW
    (fun Z xs m hl hp hBZ hE hM h1 h2 => by
      obtain ⟨hc, hb⟩ := hB Z xs m hl hp hBZ hE hM h1 h2
      exact ⟨hc, getD_lt_of hM.1 _, hb⟩)


/-- `blen body`: the output length. -/
theorem IsTwin.blen (h : IsTwin body (k + 1) preB outB WB BB)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ [(m.buf.length : ℤ)]) m)
    (W B : List ℤ → ℕ) (hW : ∀ xs m, xs.length = k → pre xs m → 1 + WB (xs ++ [(m.buf.length : ℤ)]) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z → BB (xs ++ [(m.buf.length : ℤ)]) ≤ Z) :
    IsTwin (.blen body) k pre (fun xs m => outB (xs ++ [(m.buf.length : ℤ)]) m) W B :=
  h.ext (P := .blen body) (f := fun _ m => (m.buf.length : ℤ)) (c := 1) (cond := fun _ _ _ => True)
    h.ws (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ F => F) hpre W B hW
    (fun Z xs m hl hp hBZ hE hM h1 h2 =>
      ⟨trivial, by simpa using hM.2.2.1, hB Z xs m hl hp hBZ hE hM h1 h2⟩)

end Ext

/-! ### Calls on arguments -/

theorem envB_argVals {Z : ℕ} {ys : List ℤ} (hE : EnvB Z ys) {args : List Atom} (ha : ∀ a ∈ args, a.Lit Z) :
    EnvB Z (argVals ys args) := by
  intro x hx
  simp only [argVals, List.mem_map] at hx
  obtain ⟨a, hm, rfl⟩ := hx
  exact atom_ev_lt' hE (ha a hm)


/-- **A call is a twin** over the caller's parameters. -/
theorem IsTwin.callT {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {d : ℕ} {args : List Atom} (hk : args.length = k)
    (hargs : ∀ a ∈ args, a.WS d) (pre' : List ℤ → Mem → Prop)
    (hpre : ∀ ys m, ys.length = d → pre' ys m → pre (argVals ys args) m) (W' B' : List ℤ → ℕ)
    (hW : ∀ ys m, ys.length = d → pre' ys m → W (argVals ys args) ≤ W' ys)
    (hB : ∀ Z ys m, ys.length = d → pre' ys m → B' ys ≤ Z → B (argVals ys args) ≤ Z ∧ ∀ a ∈ args, a.Lit Z) :
    IsTwin (T.call k d args) d pre' (fun ys m => out (argVals ys args) m) W' B' where
  ws := by simpa using ws_call hk hargs T 0 (by simpa using h.ws)
  run ys m hl hp := (h.call hl hk hargs m (hpre ys m hl hp)).1
  work ys m hl hp := (h.call hl hk hargs m (hpre ys m hl hp)).2.1.trans (hW ys m hl hp)
  fits Z ys m hl hp hBZ hE hM h1 h2 := by
    obtain ⟨hb, hlit⟩ := hB Z ys m hl hp hBZ
    have := hW ys m hl hp
    exact (h.call hl hk hargs m (hpre ys m hl hp)).2.2.2 Z hb (envB_argVals hE hlit) hM (by omega) (by omega)

/-! ### Constant templates -/

section Const

variable {k : ℕ} {pre : List ℤ → Mem → Prop} {B : List ℤ → ℕ}

theorem isTwin_skip (W : List ℤ → ℕ) : IsTwin .skip k pre (fun _ _ => []) W B where
  ws := trivial
  run _ m _ _ := by simp [LProg.run]
  work _ _ _ _ := Nat.zero_le _
  fits _ _ _ _ _ _ _ hM _ _ := ⟨trivial, hM⟩

/-- **One output cell.** -/
theorem isTwin_out {a : Atom} (ha : a.WS k) (hlit : ∀ xs Z, B xs ≤ Z → a.Lit Z) :
    IsTwin (.out a) k pre (fun xs _ => [a.ev xs]) (fun _ => 2) B where
  ws := ha
  run _ _ _ _ := rfl
  work _ _ _ _ := le_refl _
  fits Z xs m _ _ hB hE hM h1 _ := by
    have F : (LProg.out a).Fits Z xs m := by show m.buf.length + 1 < 2 ^ Z; omega
    exact ⟨F, memB_run _ xs m (hlit xs Z hB) hE hM F⟩


/-- The output cells `as`, in order. -/
def outsP : List Atom → LProg
  | [] => .skip
  | a :: as => .seq (.out a) (outsP as)

theorem isTwin_outs_T {k : ℕ} {B : List ℤ → ℕ} : ∀ (as : List Atom), (∀ a ∈ as, a.WS k) →
    (∀ xs Z, B xs ≤ Z → ∀ a ∈ as, a.Lit Z) →
    IsTwin (outsP as) k (fun _ _ => True) (fun xs _ => as.map (Atom.ev xs)) (fun _ => 2 * as.length) B
  | [], _, _ => isTwin_skip _
  | a :: as, hws, hlit => by
    have h1 : IsTwin (.out a) k (fun _ _ => True) (fun xs _ => [a.ev xs]) (fun _ => 2) B :=
      isTwin_out (hws a (by simp)) (fun xs Z h => hlit xs Z h a (by simp))
    have h2 := isTwin_outs_T (k := k) (B := B) as (fun b hb => hws b (by simp [hb]))
      (fun xs Z h b hb => hlit xs Z h b (by simp [hb]))
    exact (h1.seq h2 (fun _ _ _ _ => trivial)).mono (fun _ _ _ _ => trivial) (fun _ _ _ _ => by simp)
      (fun _ => by simp only [List.length_cons]; omega) (fun _ => le_refl _)

/-- **A constant template of atoms.** -/
theorem isTwin_outs (as : List Atom) (hws : ∀ a ∈ as, a.WS k) (hlit : ∀ xs Z, B xs ≤ Z → ∀ a ∈ as, a.Lit Z) :
    IsTwin (outsP as) k pre (fun xs _ => as.map (Atom.ev xs)) (fun _ => 2 * as.length) B :=
  (isTwin_outs_T as hws hlit).mono (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)

end Const





end LP

end IBC

end LinearQuerySynthesis

