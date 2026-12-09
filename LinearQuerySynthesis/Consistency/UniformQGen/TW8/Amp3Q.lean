import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Lib

/-!
* `PC`, `cBind`, `cGet`: an environment `L` followed by the first `r` values of `c L`; one binding or
  heap read adds the next value.
* `qT`: the program `qP` (depth 12) writes `encL (qL W D)`, the wires `k < W` not in the data `D`,
  then `W`, `W + 1`, at work `7 + W (11 + 9 |D|)`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace Amp3T

open SLC Elem Elem.GenQ NumL IBC IBC.LP

/-! ### Chains of bindings -/

/-- The environment is `L` (length `k0`, with `R L m`) followed by the first `r` values of `c L`. -/
def PC (k0 : ℕ) (c : List ℕ → List ℕ) (R : List ℕ → Mem → Prop) (r : ℕ) (xs : List ℤ) (m : Mem) :
    Prop :=
  ∃ L : List ℕ, L.length = k0 ∧ xs = (L ++ (c L).take r).map Nat.cast ∧ R L m

theorem snocT {L tl : List ℕ} {r : ℕ} (hr : r < tl.length) :
    (L ++ tl.take r).map (Nat.cast : ℕ → ℤ) ++ [((tl.getD r 0 : ℕ) : ℤ)] =
      (L ++ tl.take (r + 1)).map (Nat.cast : ℕ → ℤ) := by
  have h : tl.take (r + 1) = tl.take r ++ [tl.getD r 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr, List.getD_eq_getElem _ _ hr]
    rfl
  rw [h]
  simp

theorem getD_lo {L t : List ℕ} {k0 i : ℕ} (hL : L.length = k0) (h : i < k0) :
    ((L ++ t).map (Nat.cast : ℕ → ℤ)).getD i 0 = ((L.getD i 0 : ℕ) : ℤ) := by
  rw [getD_natCast, getD_app_lt (by omega)]

theorem getD_hi {L t : List ℕ} {k0 i : ℕ} (hL : L.length = k0) (h : k0 ≤ i) :
    ((L ++ t).map (Nat.cast : ℕ → ℤ)).getD i 0 = ((t.getD (i - k0) 0 : ℕ) : ℤ) := by
  rw [getD_natCast, getD_app_ge (by omega), hL]

section Chain

variable {k0 r w Bc : ℕ} {c : List ℕ → List ℕ} {R : List ℕ → Mem → Prop} {F : List ℤ → List ℤ}

theorem F_ext (hF : ∀ ys zs : List ℤ, ys.length = k0 → F (ys ++ zs) = F ys) {L : List ℕ}
    (hL : L.length = k0) (t : List ℕ) (x : ℤ) :
    F ((L ++ t).map (Nat.cast : ℕ → ℤ)) = F ((L ++ t).map (Nat.cast : ℕ → ℤ) ++ [x]) := by
  have hl : (L.map (Nat.cast : ℕ → ℤ)).length = k0 := by rw [List.length_map, hL]
  rw [List.map_append, List.append_assoc, hF _ _ hl, hF _ _ hl]

/-- **One binding of a chain.** -/
theorem cBind (hF : ∀ ys zs : List ℤ, ys.length = k0 → F (ys ++ zs) = F ys) {body : LProg} (o : Op)
    {x y : Atom} (hx : x.WS (k0 + r)) (hy : y.WS (k0 + r))
    (hb : IsTwin body (k0 + r + 1) (PC k0 c R (r + 1)) (fun ys _ => F ys) (fun _ => w) (fun _ => Bc))
    (hr : ∀ L m, L.length = k0 → R L m → r < (c L).length)
    (hval : ∀ L m, L.length = k0 → R L m →
      o.app (x.ev ((L ++ (c L).take r).map Nat.cast)) (y.ev ((L ++ (c L).take r).map Nat.cast)) =
        (((c L).getD r 0 : ℕ) : ℤ))
    (hbnd : ∀ L m, L.length = k0 → R L m →
      (c L).getD r 0 < 2 ^ Bc ∨ (c L).getD r 0 < m.heap.length) :
    IsTwin (.bind o x y body) (k0 + r) (PC k0 c R r) (fun ys _ => F ys) (fun _ => 1 + w)
      (fun _ => Bc) := by
  refine TW5.bind o x y hx hy hb ?_ ?_ (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
  · rintro xs m - ⟨L, hL, rfl, hR⟩
    exact ⟨L, hL, by rw [hval L m hL hR, snocT (hr L m hL hR)], hR⟩
  · rintro xs m - ⟨L, hL, rfl, -⟩
    exact F_ext hF hL _ _
  · rintro Z xs m - ⟨L, hL, rfl, hR⟩ hBZ - - - h2
    rw [hval L m hL hR, Int.natAbs_natCast]
    rcases hbnd L m hL hR with h | h
    · exact lt_of_lt_of_le h (pow_ge hBZ)
    · omega

/-- **One heap read of a chain.** -/
theorem cGet (hF : ∀ ys zs : List ℤ, ys.length = k0 → F (ys ++ zs) = F ys) {body : LProg} {x : Atom}
    (hx : x.WS (k0 + r))
    (hb : IsTwin body (k0 + r + 1) (PC k0 c R (r + 1)) (fun ys _ => F ys) (fun _ => w) (fun _ => Bc))
    (hr : ∀ L m, L.length = k0 → R L m → r < (c L).length)
    (hadr : ∀ L m, L.length = k0 → R L m →
      (x.ev ((L ++ (c L).take r).map Nat.cast)).toNat < m.heap.length)
    (hval : ∀ L m, L.length = k0 → R L m →
      m.heap.getD (x.ev ((L ++ (c L).take r).map Nat.cast)).toNat 0 = (((c L).getD r 0 : ℕ) : ℤ)) :
    IsTwin (.hget x body) (k0 + r) (PC k0 c R r) (fun ys _ => F ys) (fun _ => 2 + w)
      (fun _ => Bc) := by
  refine TW5.hget x hx hb ?_ ?_ (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
  · rintro xs m - ⟨L, hL, rfl, hR⟩
    exact ⟨L, hL, by rw [hval L m hL hR, snocT (hr L m hL hR)], hR⟩
  · rintro xs m - ⟨L, hL, rfl, -⟩
    exact F_ext hF hL _ _
  · rintro xs m - ⟨L, hL, rfl, hR⟩
    exact hadr L m hL hR

end Chain

theorem eq_app (x y : ℕ) : Op.app .eq (x : ℤ) (y : ℤ) = ((if x = y then 1 else 0 : ℕ) : ℤ) := by
  by_cases h : x = y
  · subst h; simp [Op.app]
  · simp [Op.app, h]

theorem two_le_pow {Bc : ℕ} (h : 1 ≤ Bc) : 2 ≤ 2 ^ Bc := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Bc := Nat.pow_le_pow_right (by norm_num) h

/-! ### One data cell (depth 15) -/

section Q

variable (W : ℕ) (D : List ℕ) (Bc : ℕ)

/-- The values `memB` binds: `D₀ + j`, `D[j]`, `[D[j] = k]`. -/
def cB (L : List ℕ) : List ℕ :=
  [L.getD 11 0 + L.getD 14 0, D.getD (L.getD 14 0) 0, if D.getD (L.getD 14 0) 0 = L.getD 12 0 then 1 else 0]

def RB (L : List ℕ) (m : Mem) : Prop := L.getD 14 0 < D.length ∧ HeapAt m (L.getD 11 0) (encL D)

/-- The output of `memB`: a cell when `D[j] = k`. -/
def FB (ys : List ℤ) : List ℤ := if D.getD (ys.getD 14 0).toNat 0 = (ys.getD 12 0).toNat then [0] else []

theorem FB_ext (ys zs : List ℤ) (h : ys.length = 15) : FB D (ys ++ zs) = FB D ys := by
  simp only [FB]
  rw [getD_app_lt (by omega), getD_app_lt (by omega)]

theorem memB_ite :
    IsTwin (.ite (v 17) (.out (.lit 0)) .skip) (15 + 2 + 1) (PC 15 (cB D) (RB D) 3) (fun ys _ => FB D ys)
      (fun _ => 3) (fun _ => Bc) := by
  refine TW5.ite (v 17) (ws_var (by omega)) (TW5.out (.lit 0) trivial (PC 15 (cB D) (RB D) 3))
    (TW5.skip (PC 15 (cB D) (RB D) 3)) ?_ ?_
  · rintro xs m - hp hc
    refine ⟨hp, ?_, le_rfl, Nat.zero_le _⟩
    obtain ⟨L, hL, rfl, -⟩ := hp
    have e17 := getD_hi (t := (cB D L).take 3) hL (show 15 ≤ 17 by norm_num)
    have e14 := getD_lo (t := (cB D L).take 3) hL (show 14 < 15 by norm_num)
    have e12 := getD_lo (t := (cB D L).take 3) hL (show 12 < 15 by norm_num)
    have hc' : D.getD (L.getD 14 0) 0 = L.getD 12 0 := by
      by_contra hne
      apply hc
      show ((L ++ (cB D L).take 3).map (Nat.cast : ℕ → ℤ)).getD 17 0 = 0
      rw [e17]
      show (((if D.getD (L.getD 14 0) 0 = L.getD 12 0 then 1 else 0 : ℕ)) : ℤ) = 0
      rw [ite_eq_right hne]; rfl
    simp only [FB]
    rw [e14, e12, Int.toNat_natCast, Int.toNat_natCast, ite_eq_left hc']
    rfl
  · rintro xs m - hp hc
    refine ⟨hp, ?_, by norm_num, Nat.zero_le _⟩
    obtain ⟨L, hL, rfl, -⟩ := hp
    have e17 := getD_hi (t := (cB D L).take 3) hL (show 15 ≤ 17 by norm_num)
    have e14 := getD_lo (t := (cB D L).take 3) hL (show 14 < 15 by norm_num)
    have e12 := getD_lo (t := (cB D L).take 3) hL (show 12 < 15 by norm_num)
    have hc' : ¬ D.getD (L.getD 14 0) 0 = L.getD 12 0 := by
      intro he
      have : ((L ++ (cB D L).take 3).map (Nat.cast : ℕ → ℤ)).getD 17 0 = 0 := hc
      rw [e17] at this
      change (((if D.getD (L.getD 14 0) 0 = L.getD 12 0 then 1 else 0 : ℕ)) : ℤ) = 0 at this
      rw [ite_eq_left he] at this
      exact one_ne_zero this
    simp only [FB]
    rw [e14, e12, Int.toNat_natCast, Int.toNat_natCast, ite_eq_right hc']

/-- **One data cell** `memB` (depth 15): a cell when `D[j] = k`, work `7`. -/
theorem memB_twin (hBc : 1 ≤ Bc) :
    IsTwin memB (15 + 0) (PC 15 (cB D) (RB D) 0) (fun ys _ => FB D ys) (fun _ => 1 + (2 + (1 + 3)))
      (fun _ => Bc) := by
  have hF := FB_ext D
  have t2 := cBind (k0 := 15) (r := 2) (c := cB D) (R := RB D) hF .eq (x := v 16) (y := v 12)
    (ws_var (by omega)) (ws_var (by omega)) (memB_ite D Bc) (fun _ _ _ _ => by simp [cB])
    (fun L m hL _ => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num), getD_lo hL (by norm_num)]
      exact eq_app _ _)
    (fun L m _ _ => Or.inl (by
      have h2 := two_le_pow hBc
      show (if D.getD (L.getD 14 0) 0 = L.getD 12 0 then 1 else 0) < 2 ^ Bc
      split <;> omega))
  have t1 := cGet (k0 := 15) (r := 1) (c := cB D) (R := RB D) hF (x := v 15) (ws_var (by omega)) t2
    (fun _ _ _ _ => by simp [cB])
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num)]
      show (((L.getD 11 0 + L.getD 14 0 : ℕ)) : ℤ).toNat < _
      rw [Int.toNat_natCast]
      have := hR.2.1
      simp only [encL, List.length_map] at this
      have := hR.1
      omega)
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num)]
      show m.heap.getD (((L.getD 11 0 + L.getD 14 0 : ℕ)) : ℤ).toNat 0 = ((D.getD (L.getD 14 0) 0 : ℕ) : ℤ)
      rw [Int.toNat_natCast]
      exact heapAt_get hR.2 hR.1)
  exact cBind (k0 := 15) (r := 0) (c := cB D) (R := RB D) hF .add (x := v 11) (y := v 14)
    (ws_var (by omega)) (ws_var (by omega)) t1 (fun _ _ _ _ => by simp [cB])
    (fun L m hL _ => by
      simp only [Atom.ev]
      rw [getD_lo hL (by norm_num), getD_lo hL (by norm_num)]
      exact (Nat.cast_add _ _).symm)
    (fun L m hL hR => Or.inr (by
      have := hR.2.1
      simp only [encL, List.length_map] at this
      have := hR.1
      show L.getD 11 0 + L.getD 14 0 < m.heap.length
      omega))

/-! ### The scan over the data (depth 14) and one candidate (depth 13) -/

/-- The environment `L` (length `k0`) with the width at 8, `|D|` at 10 and the data at `L[11]`. -/
def PD (k0 : ℕ) (xs : List ℤ) (m : Mem) : Prop :=
  ∃ L : List ℕ, L.length = k0 ∧ xs = L.map Nat.cast ∧ L.getD 8 0 = W ∧ L.getD 10 0 = D.length ∧
    HeapAt m (L.getD 11 0) (encL D)

theorem PD_run {k0 : ℕ} {xs : List ℤ} {m : Mem} (h : PD W D k0 xs m) (P : LProg) (env : List ℤ) :
    PD W D k0 xs (P.run env m) := by
  obtain ⟨L, hL, hx, h8, h10, hH⟩ := h
  exact ⟨L, hL, hx, h8, h10, TW5.heapAt_run hH P env⟩

theorem PD_snoc {k0 : ℕ} (hk : 11 < k0) {xs : List ℤ} {m : Mem} (h : PD W D k0 xs m) (x : ℕ) :
    PD W D (k0 + 1) (xs ++ [(x : ℤ)]) m := by
  obtain ⟨L, hL, rfl, h8, h10, hH⟩ := h
  refine ⟨L ++ [x], by simp [hL], by simp, ?_, ?_, ?_⟩
  · rw [getD_app_lt (by omega), h8]
  · rw [getD_app_lt (by omega), h10]
  · rw [getD_app_lt (by omega)]; exact hH

def gB (xs : List ℤ) (i : ℕ) : List ℤ := if D.getD i 0 = (xs.getD 12 0).toNat then [0] else []

theorem scanT (hBc : 1 ≤ Bc) :
    IsTwin (.loop (v 10) memB) 14 (PD W D 14) (fun xs _ => (List.range D.length).flatMap (gB D xs))
      (fun _ => 2 + 9 * D.length) (fun _ => Bc) := by
  refine TW5.loop (v 10) (ws_var (by omega)) (memB_twin D Bc hBc) (fun xs _ _ m' => PD W D 14 xs m')
    (gB D) (fun _ _ _ hp => hp) ?_ ?_ ?_ (fun _ _ _ _ _ _ => le_rfl) rfl
  · rintro xs m i m' - - hi ⟨L, hL, rfl, h8, h10, hH⟩
    have hi' : i < D.length := by rwa [v, ev_var, h10, Int.toNat_natCast] at hi
    refine ⟨⟨L ++ [i], by simp [hL], by simp, ?_, ?_⟩, ?_, ⟨L, hL, rfl, h8, h10, TW5.heapAt_run hH _ _⟩⟩
    · rw [getD_app_ge (by omega), hL]; exact hi'
    · rw [getD_app_lt (by omega)]; exact hH
    · simp only [FB, gB]
      rw [getD_app_ge (by simp [hL]), getD_app_lt (by simp [hL]), List.length_map, hL]
      rfl
  · rintro xs m - ⟨L, hL, rfl, -, h10, -⟩
    rw [v, ev_var, h10, Int.toNat_natCast]
  · rintro xs m - ⟨L, hL, rfl, -, h10, -⟩
    rw [v, ev_var, h10, Int.toNat_natCast]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

def outC (ys : List ℤ) : List ℤ := if ys.getD 13 0 ≠ 0 then [] else [ys.getD 12 0]

theorem chkT :
    IsTwin (.ite (v 13) .skip (.out (v 12))) (13 + 1) (PD W D 14) (fun ys _ => outC ys) (fun _ => 3)
      (fun _ => Bc) := by
  refine TW5.ite (v 13) (ws_var (by omega)) (TW5.skip (PD W D 14)) (TW5.out (v 12) (ws_var (by omega))
    (PD W D 14)) ?_ ?_
  · intro xs m _ hp hc
    exact ⟨hp, ite_eq_left hc, by norm_num, Nat.zero_le _⟩
  · intro xs m _ hp hc
    refine ⟨hp, ?_, le_rfl, Nat.zero_le _⟩
    show (if xs.getD 13 0 ≠ 0 then [] else [xs.getD 12 0]) = [xs.getD 12 0]
    exact ite_eq_right (not_not.2 hc)

theorem cnt_ne (k : ℕ) :
    ((List.range D.length).flatMap (fun i => if D.getD i 0 = k then [(0 : ℤ)] else [])).length ≠ 0 ↔
      k ∈ D := by
  constructor
  · intro h
    by_contra hk
    apply h
    rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    intro i hi
    rw [List.mem_range] at hi
    refine ite_eq_right fun he => hk ?_
    rw [← he, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · intro hk h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff] at h
    have := h i (List.mem_range.2 hi)
    rw [List.getD_eq_getElem _ _ hi, ite_eq_left rfl] at this
    exact List.cons_ne_nil _ _ this

/-- **One candidate** `candB` (depth 13): the wire `k` when it is not in the data. -/
theorem candT (hBc : 1 ≤ Bc) :
    IsTwin candB 13 (PD W D 13) (fun ys _ => if (ys.getD 12 0).toNat ∈ D then [] else [ys.getD 12 0])
      (fun _ => 4 + (2 + 9 * D.length) + 3) (fun _ => Bc) := by
  refine TW5.weaken (IsTwin.count (scanT W D Bc hBc) (chkT W D Bc) ?_ ?_
    (fun _ => 4 + (2 + 9 * D.length) + 3) (fun _ => Bc) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)) (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  · intro xs m _ hp
    exact PD_snoc W D (by omega) hp _
  · intro xs m _ hp
    exact PD_snoc W D (by omega) (PD_run W D hp _ _) _
  · rintro xs m - ⟨L, hL, rfl, -⟩
    have hl : (L.map (Nat.cast : ℕ → ℤ)).length = 13 := by simp [hL]
    have g12 : ∀ x : ℤ, (L.map (Nat.cast : ℕ → ℤ) ++ [x]).getD 12 0 = ((L.getD 12 0 : ℕ) : ℤ) := by
      intro x; rw [getD_app_lt (by omega), getD_natCast]
    have g13 : ∀ x : ℤ, (L.map (Nat.cast : ℕ → ℤ) ++ [x]).getD 13 0 = x := by
      intro x; rw [getD_app_ge (by omega), hl]; rfl
    have hg : ∀ x : ℤ, gB D (L.map (Nat.cast : ℕ → ℤ) ++ [x]) =
        fun i => if D.getD i 0 = L.getD 12 0 then [(0 : ℤ)] else [] := by
      intro x; funext i; simp only [gB]; rw [g12, Int.toNat_natCast]
    simp only [outC]
    rw [g13, g12, hg, getD_natCast, Int.toNat_natCast]
    have e := cnt_ne D (L.getD 12 0)
    by_cases hk : L.getD 12 0 ∈ D
    · rw [ite_eq_left hk, ite_eq_left]
      exact_mod_cast e.2 hk
    · rw [ite_eq_right hk, ite_eq_right]
      exact not_not.2 (by exact_mod_cast not_not.1 (mt e.1 hk))

theorem flatMap_filter (l : List ℕ) :
    l.flatMap (fun i => if i ∈ D then ([] : List ℤ) else [(i : ℤ)]) =
      (l.filter (fun k => decide (k ∉ D))).map Nat.cast := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases h : x ∈ D <;> simp [h]

/-- **The clean-test wires** `qP` (depth 12): `encL (qL W D)`. -/
theorem qT (hBc : 1 ≤ Bc) (hW1 : W + 1 < 2 ^ Bc) :
    IsTwin qP 12 (PD W D 12) (fun _ _ => encL (qL W D))
      (fun _ => (2 + W * (4 + (2 + 9 * D.length) + 3 + 2)) + (1 + 2 * 2)) (fun _ => Bc) := by
  have hL : IsTwin (.loop (v 8) candB) 12 (PD W D 12)
      (fun _ _ => (List.range W).flatMap (fun i => if i ∈ D then ([] : List ℤ) else [(i : ℤ)]))
      (fun _ => 2 + W * (4 + (2 + 9 * D.length) + 3 + 2)) (fun _ => Bc) := by
    refine TW5.loop (v 8) (ws_var (by omega)) (candT W D Bc hBc) (fun xs _ _ m' => PD W D 12 xs m')
      (fun _ i => if i ∈ D then ([] : List ℤ) else [(i : ℤ)]) (fun _ _ _ hp => hp) ?_ ?_ ?_
      (fun _ _ _ _ _ _ => le_rfl) rfl
    · rintro xs m i m' - - - hp
      refine ⟨PD_snoc W D (by omega) hp i, ?_, PD_run W D hp _ _⟩
      obtain ⟨L, hL, rfl, -⟩ := hp
      rw [getD_app_ge (by simp [hL]), List.length_map, hL]
      rfl
    · rintro xs m - ⟨L, hL, rfl, h8, -⟩
      rw [v, ev_var, h8, Int.toNat_natCast]
    · rintro xs m - ⟨L, hL, rfl, h8, -⟩
      rw [v, ev_var, h8, Int.toNat_natCast]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
  have hO : IsTwin (outsP [v 8, v 12]) (12 + 1) (fun _ _ => True)
      (fun xs _ => [v 8, v 12].map (Atom.ev xs)) (fun _ => 2 * [v 8, v 12].length) (fun _ => Bc) :=
    isTwin_outs [v 8, v 12] (by simp [v, Atom.WS]) (fun _ _ _ a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> trivial)
  have hT : IsTwin (.bind .add (v 8) (.lit 1) (outsP [v 8, v 12])) 12 (PD W D 12)
      (fun _ _ => [(W : ℤ), ((W + 1 : ℕ) : ℤ)]) (fun _ => 1 + 2 * 2) (fun _ => Bc) := by
    refine TW5.bind .add (v 8) (.lit 1) (ws_var (by omega)) trivial hO (fun _ _ _ _ => trivial) ?_
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
    · rintro xs m - ⟨L, hL, rfl, h8, -⟩
      simp only [List.map_cons, List.map_nil, v, Atom.ev]
      rw [getD_app_lt (by simp [hL]), getD_app_ge (by simp [hL]), getD_natCast, h8, List.length_map, hL]
      push_cast
      rfl
    · rintro Z xs m - ⟨L, hL, rfl, h8, -⟩ hBZ - - - -
      simp only [v, Op.app, ev_var, ev_lit, h8]
      rw [show ((W : ℤ) + 1) = ((W + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      exact lt_of_lt_of_le hW1 (pow_ge hBZ)
  refine TW5.weaken (TW5.seq hL hT (fun xs m _ hp => ⟨hp, PD_run W D hp _ _⟩) (fun _ _ _ _ => rfl))
    (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => by simp)
  intro xs m _ _
  rw [flatMap_filter, qL, encL, List.map_append]
  rfl

end Q

end Amp3T

end GenA2

end RS

end Refined

end LinearQuerySynthesis

