import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.ProgL
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `encLEs_lxorProg`, **`lxor_twin`**: the mask-flip program `lxorProg Kh q` (the thermometer levels
  `k < Kh`, `2^k` entries each, then the `q` flips) over `[Kh, q]`;
* Downstream in `TW13/ProgM.lean`: `encLEs_lmixProg` and `lmix_twin` (for `lmixProg K 0 K (s + 1) 1 D`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem encLEs_map {α : Type*} (l : List α) (g : α → LE) :
    encLEs (l.map g) = l.flatMap fun x => encLEs [g x] := by
  simp [encLEs, List.flatMap_map]

theorem encLEs_flatMap {α : Type*} (l : List α) (g : α → List LE) :
    encLEs (l.flatMap g) = l.flatMap fun x => encLEs (g x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, encLEs_append, ih]

/-! ### The mask-flip program -/

theorem thProg_eq (t : ℕ) : ∀ K, thProg t K = [LE.e (.cst 0)] ++ (List.range K).flatMap (thLevel t)
  | 0 => by simp [thProg]
  | K + 1 => by
    rw [thProg, thProg_eq t K, List.range_succ, List.flatMap_append]
    simp

/-- **`lxorProg Kh q`, encoded**: the constant, the levels, the flips. -/
theorem encLEs_lxorProg (Kh q : ℕ) :
    encLEs (lxorProg Kh q) =
      encLEs [LE.e (.cst 0)] ++ ((List.range Kh).flatMap (fun k =>
        ((List.range (2 ^ k)).flatMap fun j =>
          encLEs [LE.e (LX.orE (.var k) (.var (Kh + q + (2 ^ k - 1) + j)))]) ++
        ((List.range (2 ^ k)).flatMap fun j =>
          encLEs [LE.e (LX.andE (.var k) (.var (Kh + q + (2 ^ k - 1) + j)))])) ++
      (List.range q).flatMap fun j =>
        encLEs [LE.e (LX.xorE (.var (Kh + j)) (.var (Kh + q + (2 ^ Kh - 1) + j)))]) := by
  rw [lxorProg, encLEs_append, thProg_eq, encLEs_append, encLEs_flatMap, List.append_assoc]
  congr 2
  · refine List.flatMap_congr fun k _ => ?_
    rw [thLevel, encLEs_append,
      ofFn_range (thOr (Kh + q) k) (fun j => LE.e (LX.orE (.var k) (.var (Kh + q + (2 ^ k - 1) + j))))
        (fun _ => rfl),
      ofFn_range (thAnd (Kh + q) k) (fun j => LE.e (LX.andE (.var k) (.var (Kh + q + (2 ^ k - 1) + j))))
        (fun _ => rfl), encLEs_map, encLEs_map]
  · rw [ofFn_range (lxorX Kh q) (fun j => LE.e (LX.xorE (.var (Kh + j)) (.var (Kh + q + (2 ^ Kh - 1) + j))))
      (fun _ => rfl), encLEs_map]

/-- The atoms of `encLEs [e (cst 0)]`. -/
def c0Atoms : List Atom := [.lit 1, .lit 0, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- One thermometer level over `[Kh, q, k]`. -/
def thBodyP : LProg :=
  .bind .add (.var 0) (.var 1) <|
  matP 4 (shiftP (pw2P.call 1 4 [.var 2]) 4 1) <| .hget (.var 6) <|
  .bind .add (.var 3) (.var 7) <|
  .bind .sub (.var 8) (.lit 1) <|
  .seq (.loop (.var 7) (.bind .add (.var 9) (.var 10) ((outsP orTAtoms).call 2 12 [.var 2, .var 11])))
    (.loop (.var 7) (.bind .add (.var 9) (.var 10) ((outsP andTAtoms).call 2 12 [.var 2, .var 11])))

/-- The flips over `[Kh, q]`. -/
def xorPartP : LProg :=
  matP 2 (shiftP (pw2P.call 1 2 [.var 0]) 2 1) <| .hget (.var 4) <|
  .bind .add (.var 0) (.var 1) <|
  .bind .add (.var 6) (.var 5) <|
  .bind .sub (.var 7) (.lit 1) <|
  .loop (.var 1) (.bind .add (.var 0) (.var 9) (.bind .add (.var 8) (.var 9)
    ((outsP xorTAtoms).call 2 12 [.var 10, .var 11])))

/-- **The writer of `lxorProg Kh q`** over `[Kh, q]`. -/
def lxorP : LProg := .seq (outsP c0Atoms) (.seq (.loop (.var 0) thBodyP) xorPartP)

/-- **A loop of calls** `T [a, base + j]`, `j < K`, under a fixed environment. -/
theorem loopCall {T : LProg} {d : ℕ} {xs₀ : List ℤ} (hd : xs₀.length = d) {Q : Mem → Prop}
    (hQ : StableH Q) {iK iB iA : ℕ} (hiK : iK < d) (hiB : iB < d) (hiA : iA < d) {K base a : ℕ}
    (hK : xs₀.getD iK 0 = (K : ℤ)) (hBs : xs₀.getD iB 0 = (base : ℤ)) (ha : xs₀.getD iA 0 = (a : ℤ))
    {f : ℕ → List ℤ} {Wt B : ℕ}
    (hT : ∀ x : ℕ, IsTwin T 2 (fun xs _ => xs = [(a : ℤ), (x : ℤ)] ∧ True) (fun _ _ => f x) (fun _ => Wt)
      (fun _ => B))
    (hBv : base + K ≤ B) :
    IsTwin (.loop (.var iK) (.bind .add (.var iB) (.var d) (T.call 2 (d + 2) [.var iA, .var (d + 1)]))) d
      (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => (List.range K).flatMap fun j => f (base + j))
      (fun _ => 2 + K * ((1 + Wt) + 2)) (fun _ => B) := by
  have hws : (T.call 2 (d + 2) [.var iA, .var (d + 1)]).WS (d + 2) := by
    simpa using ws_call (k := 2) (d := d + 2) rfl (by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> (simp only [Atom.WS]; omega)) T 0
      (by simpa using (hT 0).ws)
  refine loopK hd hQ (show (Atom.var iK).WS d from hiK) (by simp only [Atom.ev]; rw [hK]; simp) ⟨show iB < d + 1 by omega,
    show d < d + 1 by omega, hws⟩ fun j hj => ?_
  refine bindN (k := d + 1) (xs₀ := xs₀ ++ [(j : ℤ)]) .add (show (Atom.var iB).WS (d + 1) by simp [Atom.WS]; omega)
    (show (Atom.var d).WS (d + 1) by simp [Atom.WS]) (x := base + j) ?_ (by omega) ?_ (by simp [hd])
  · show (xs₀ ++ [(j : ℤ)]).getD iB 0 + (xs₀ ++ [(j : ℤ)]).getD d 0 = _
    rw [getD_snoc_lt (by omega), getD_snoc_len hd.symm, hBs]
    push_cast; ring
  · refine call_A (hT (base + j)) (fun x hx => by
      simp at hx; rcases hx with rfl | rfl <;> (simp only [Atom.WS]; omega)) (fun _ _ => trivial) B le_rfl
      (fun Z _ x hx => by simp at hx; rcases hx with rfl | rfl <;> trivial) rfl ?_
    simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
    rw [getD_snoc_lt (by simp [hd]; omega), getD_snoc_lt (by omega), ha,
      getD_snoc_len (by simp [hd])]

/-- The work of one level, uniform in `k < Kh`. -/
def thW (Kh : ℕ) : ℕ :=
  1 + (8 * (15 + 14 * Kh) + (2 + (1 + (1 + ((2 + 2 ^ Kh * ((1 + 40) + 2)) +
    (2 + 2 ^ Kh * ((1 + 24) + 2)))))) + 10)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem thBody_twin (Kh q k B : ℕ) (hk : k < Kh) (hB : 5 ≤ B) (hBv : Kh + q + 2 * 2 ^ Kh ≤ B) :
    IsTwin thBodyP 3 (fun xs _ => xs = [(Kh : ℤ), (q : ℤ), (k : ℤ)] ∧ True)
      (fun _ _ => ((List.range (2 ^ k)).flatMap fun j =>
          encLEs [LE.e (LX.orE (.var k) (.var (Kh + q + (2 ^ k - 1) + j)))]) ++
        ((List.range (2 ^ k)).flatMap fun j =>
          encLEs [LE.e (LX.andE (.var k) (.var (Kh + q + (2 ^ k - 1) + j)))]))
      (fun _ => thW Kh) (fun _ => B) := by
  have hpk : 2 ^ k ≤ 2 ^ Kh := Nat.pow_le_pow_right (by norm_num) hk.le
  have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsub : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel hp1
  refine mono_K (W := 1 + (8 * (15 + 14 * k) + (2 + (1 + (1 + ((2 + 2 ^ k * ((1 + 40) + 2)) +
    (2 + 2 ^ k * ((1 + 24) + 2)))))) + 10)) ?_ ?_ le_rfl
  · unfold thBodyP
    exact
      bindN (x := Kh + q) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13) (by omega) <|
      pw2_A (e := k) (by stab13) (ws_var (by norm_num)) rfl (by bx13) (by omega) hB fun h =>
      bindN (x := Kh + q + 2 ^ k) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13) (by omega) <|
      bindN (x := Kh + q + (2 ^ k - 1)) .sub (ws_var (by norm_num)) trivial
        (by show ((Kh + q + 2 ^ k : ℕ) : ℤ) - 1 = _; omega) (by omega) <|
      seqK (by stab13)
        (loopCall (d := 10) (iK := 7) (iB := 9) (iA := 2) (K := 2 ^ k) (base := Kh + q + (2 ^ k - 1))
          (a := k) (by rfl) (by stab13) (by norm_num) (by norm_num) (by norm_num) (by bx13) (by bx13)
          (by bx13) (fun x => orT_twin k x B hB) (by omega))
        (loopCall (d := 10) (iK := 7) (iB := 9) (iA := 2) (K := 2 ^ k) (base := Kh + q + (2 ^ k - 1))
          (a := k) (by rfl) (by stab13) (by norm_num) (by norm_num) (by norm_num) (by bx13) (by bx13)
          (by bx13) (fun x => andT_twin k x B hB) (by omega))
  · unfold thW
    have := Nat.mul_le_mul_right ((1 + 40) + 2) hpk
    have := Nat.mul_le_mul_right ((1 + 24) + 2) hpk
    omega

/-- **A loop of calls** `T [a + j, base + j]`, `j < K`, under a fixed environment. -/
theorem loopCall2 {T : LProg} {d : ℕ} {xs₀ : List ℤ} (hd : xs₀.length = d) {Q : Mem → Prop}
    (hQ : StableH Q) {iK iA iB : ℕ} (hiK : iK < d) (hiA : iA < d) (hiB : iB < d) {K a base : ℕ}
    (hK : xs₀.getD iK 0 = (K : ℤ)) (ha : xs₀.getD iA 0 = (a : ℤ)) (hBs : xs₀.getD iB 0 = (base : ℤ))
    {f : ℕ → ℕ → List ℤ} {Wt B : ℕ}
    (hT : ∀ x y : ℕ, IsTwin T 2 (fun xs _ => xs = [(x : ℤ), (y : ℤ)] ∧ True) (fun _ _ => f x y)
      (fun _ => Wt) (fun _ => B))
    (hBv : a + base + K ≤ B) :
    IsTwin (.loop (.var iK) (.bind .add (.var iA) (.var d) (.bind .add (.var iB) (.var d)
        (T.call 2 (d + 3) [.var (d + 1), .var (d + 2)])))) d
      (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => (List.range K).flatMap fun j => f (a + j) (base + j))
      (fun _ => 2 + K * ((1 + (1 + Wt)) + 2)) (fun _ => B) := by
  have hws : (T.call 2 (d + 3) [.var (d + 1), .var (d + 2)]).WS (d + 3) := by
    simpa using ws_call (k := 2) (d := d + 3) rfl (by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> (simp only [Atom.WS]; omega)) T 0
      (by simpa using (hT 0 0).ws)
  refine loopK hd hQ (show (Atom.var iK).WS d from hiK) (by simp only [Atom.ev]; rw [hK]; simp)
    ⟨show iA < d + 1 by omega, show d < d + 1 by omega, show iB < d + 2 by omega,
      show d < d + 2 by omega, hws⟩ fun j hj => ?_
  refine bindN (k := d + 1) (xs₀ := xs₀ ++ [(j : ℤ)]) .add
    (show (Atom.var iA).WS (d + 1) by simp only [Atom.WS]; omega)
    (show (Atom.var d).WS (d + 1) by simp only [Atom.WS]; omega) (x := a + j) ?_ (by omega) ?_ (by simp [hd])
  · show (xs₀ ++ [(j : ℤ)]).getD iA 0 + (xs₀ ++ [(j : ℤ)]).getD d 0 = _
    rw [getD_snoc_lt (by omega), getD_snoc_len hd.symm, ha]
    push_cast; ring
  · refine bindN (k := d + 2) (xs₀ := (xs₀ ++ [(j : ℤ)]) ++ [((a + j : ℕ) : ℤ)]) .add
      (show (Atom.var iB).WS (d + 2) by simp only [Atom.WS]; omega)
      (show (Atom.var d).WS (d + 2) by simp only [Atom.WS]; omega) (x := base + j) ?_ (by omega) ?_
      (by simp [hd])
    · show ((xs₀ ++ [(j : ℤ)]) ++ [((a + j : ℕ) : ℤ)]).getD iB 0 +
          ((xs₀ ++ [(j : ℤ)]) ++ [((a + j : ℕ) : ℤ)]).getD d 0 = _
      rw [getD_snoc_lt (by simp [hd]; omega), getD_snoc_lt (by omega), hBs,
        getD_snoc_lt (by simp [hd]), getD_snoc_len hd.symm]
      push_cast; ring
    · refine call_A (hT (a + j) (base + j)) (fun x hx => by
        simp at hx; rcases hx with rfl | rfl <;> (simp only [Atom.WS]; omega)) (fun _ _ => trivial) B
        le_rfl (fun Z _ x hx => by simp at hx; rcases hx with rfl | rfl <;> trivial) rfl ?_
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
      rw [getD_snoc_lt (by simp [hd]), getD_snoc_len (by simp [hd]), getD_snoc_len (by simp [hd])]

/-- The work of the flips. -/
def xorW (Kh q : ℕ) : ℕ := 8 * (15 + 14 * Kh) + (2 + (1 + (1 + (1 + (2 + q * ((1 + (1 + 64)) + 2)))))) + 10

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem xorPart_twin (Kh q B : ℕ) (hB : 5 ≤ B) (hBv : Kh + q + 2 * 2 ^ Kh + 2 * q ≤ B) :
    IsTwin xorPartP 2 (fun xs _ => xs = [(Kh : ℤ), (q : ℤ)] ∧ True)
      (fun _ _ => (List.range q).flatMap fun j =>
        encLEs [LE.e (LX.xorE (.var (Kh + j)) (.var (Kh + q + (2 ^ Kh - 1) + j)))])
      (fun _ => xorW Kh q) (fun _ => B) := by
  have hp1 : 1 ≤ 2 ^ Kh := Nat.one_le_two_pow
  have hsub : 2 ^ Kh - 1 + 1 = 2 ^ Kh := Nat.sub_add_cancel hp1
  have hKh : Kh < 2 ^ Kh := Nat.lt_two_pow_self
  unfold xorPartP xorW
  exact
    pw2_A (e := Kh) (stableH_const True) (ws_var (by norm_num)) rfl (by bx13) (by omega) hB fun h =>
    bindN (x := Kh + q) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13) (by omega) <|
    bindN (x := Kh + q + 2 ^ Kh) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13) (by omega) <|
    bindN (x := Kh + q + (2 ^ Kh - 1)) .sub (ws_var (by norm_num)) trivial
      (by show ((Kh + q + 2 ^ Kh : ℕ) : ℤ) - 1 = _; omega) (by omega) <|
    loopCall2 (d := 9) (iK := 1) (iA := 0) (iB := 8) (K := q) (a := Kh) (base := Kh + q + (2 ^ Kh - 1))
      (by rfl) (by stab13) (by norm_num) (by norm_num) (by norm_num) (by bx13) (by bx13) (by bx13)
      (fun x y => xorT_twin x y B hB) (by omega)

/-- The work of the whole mask-flip program's writer. -/
def lxorW (Kh q : ℕ) : ℕ := 16 + ((2 + Kh * (thW Kh + 2)) + xorW Kh q)

theorem lxor_twin (Kh q B : ℕ) (hB : 5 ≤ B) (hBv : Kh + q + 2 * 2 ^ Kh + 2 * q ≤ B) :
    IsTwin lxorP 2 (fun xs _ => xs = [(Kh : ℤ), (q : ℤ)] ∧ True) (fun _ _ => encLEs (lxorProg Kh q))
      (fun _ => lxorW Kh q) (fun _ => B) := by
  have h0 := outsK (k := 2) (xs₀ := [(Kh : ℤ), (q : ℤ)]) (Q := fun _ => True) c0Atoms
    (v := encLEs [LE.e (.cst 0)]) (by simp [c0Atoms, Atom.ev, encLEs, encLE, encWE, opd]) B hB rfl rfl
  have h1 : IsTwin (.loop (.var 0) thBodyP) 2 (fun xs m => xs = [(Kh : ℤ), (q : ℤ)] ∧ True)
      (fun _ _ => (List.range Kh).flatMap fun k =>
        ((List.range (2 ^ k)).flatMap fun j =>
          encLEs [LE.e (LX.orE (.var k) (.var (Kh + q + (2 ^ k - 1) + j)))]) ++
        ((List.range (2 ^ k)).flatMap fun j =>
          encLEs [LE.e (LX.andE (.var k) (.var (Kh + q + (2 ^ k - 1) + j)))]))
      (fun _ => 2 + Kh * (thW Kh + 2)) (fun _ => B) :=
    loopK (xs₀ := [(Kh : ℤ), (q : ℤ)]) (c := .var 0) (K := Kh) (body := thBodyP) rfl (stableH_const True)
      (show (Atom.var 0).WS 2 by simp [Atom.WS]) (by simp [Atom.ev])
      (thBody_twin 1 0 0 B (by omega) hB (by simp; omega)).ws fun k hk =>
        thBody_twin Kh q k B hk hB (by omega)
  have h2 := xorPart_twin Kh q B hB hBv
  refine (seqK (stableH_const True) h0 (seqK (stableH_const True) h1 h2)).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => by rw [encLEs_lxorProg]) (fun _ => ?_) (fun _ => le_rfl)
  unfold lxorW; simp [c0Atoms]

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
