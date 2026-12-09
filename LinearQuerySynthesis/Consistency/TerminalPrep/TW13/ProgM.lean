import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.ProgX
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`lmixProg K 0 K (s + 1) 1 D` (the mixed exchange of the terminal's preparation: `mX = K₁`, `mY = 0`,
`ℓ = tLX K₁ = s + 1 ≥ 1`, `c_Y = 1`): the head, the first multiplication step, `s` more (a loop), the
middle, the first division step, `s` more (a loop). **`lmix_twin`** over `[K, D, s]`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem maPos_succ : ∀ s t acc : ℕ, maPos t acc (s + 1) = t + 6 * s + 5
  | 0, t, acc => by simp [maPos]
  | s + 1, t, acc => by rw [maPos, maPos_succ s (t + 6) (t + 5)]; ring

/-- **`lmixProg K 0 K (s + 1) 1 D`, encoded**, piece by piece. -/
theorem encLEs_lmixProg (K D s : ℕ) :
    encLEs (lmixProg K 0 K (s + 1) 1 D) =
      encLEs (lmixHead K 0) ++ (encLEs (LX.mulStep 11 3 10 10 1 0) ++
        ((List.range s).flatMap fun j =>
          encLEs (LX.mulStep (11 + 6 + 6 * j) (11 + 6 * j) (11 + 6 * j + 5) 10 1 (0 + 1 + j))) ++
      (encLEs (lmixMid K D (11 + 6 * s + 5) (11 + 6 * (s + 1))) ++
      (encLEs (LX.divStep (20 + 6 * (s + 1)) (17 + 6 * (s + 1)) 10 10 1 (K + 0) s) ++
        (List.range s).flatMap fun j =>
          encLEs (LX.divStep (20 + 6 * (s + 1) + 7 + 7 * j) (20 + 6 * (s + 1) + 4 + 7 * j)
            (20 + 6 * (s + 1) + 6 + 7 * j) 10 1 (K + 0) (s - 1 - j))))) := by
  rw [lmixProg, mulSteps_succ, divSteps_succ, maPos_succ]
  simp only [encLEs_append, encLEs_flatMap, List.append_assoc]

/-- One multiplication step over `[K, D, s, j]`. -/
def mulBodyP : LProg :=
  .bind .mul (.var 3) (.lit 6) <|
  .bind .add (.var 4) (.lit 17) <|
  .bind .add (.var 5) (.lit 1) <| .bind .add (.var 5) (.lit 2) <| .bind .add (.var 5) (.lit 3) <|
  .bind .add (.var 5) (.lit 4) <|
  .bind .add (.var 4) (.lit 11) <| .bind .add (.var 4) (.lit 16) <|
  .bind .add (.var 3) (.lit 1) <|
  matP 13 (shiftP (pw2P.call 1 13 [.var 12]) 13 1) <| .hget (.var 15) <|
  (outsP mulTAtoms).call 8 17 [.var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 11, .var 16]

/-- The middle over `[K, D, s]`. -/
def midP : LProg :=
  .bind .mul (.var 2) (.lit 6) <|
  .bind .add (.var 3) (.lit 16) <| .bind .add (.var 3) (.lit 17) <|
  .bind .add (.var 5) (.lit 1) <| .bind .add (.var 5) (.lit 2) <| .bind .add (.var 5) (.lit 3) <|
  .bind .add (.var 5) (.lit 4) <| .bind .add (.var 5) (.lit 6) <| .bind .add (.var 5) (.lit 7) <|
  (outsP midTAtoms).call 10 12 [.var 0, .var 1, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10,
    .var 11]

/-- The first division step over `[K, D, s]`. -/
def divFirstP : LProg :=
  matP 3 (shiftP (pw2P.call 1 3 [.var 2]) 3 1) <| .hget (.var 5) <|
  .bind .mul (.var 2) (.lit 6) <|
  .bind .add (.var 7) (.lit 26) <| .bind .add (.var 7) (.lit 23) <|
  .bind .add (.var 8) (.lit 1) <| .bind .add (.var 8) (.lit 2) <| .bind .add (.var 8) (.lit 3) <|
  .bind .add (.var 8) (.lit 5) <|
  (outsP divTAtoms).call 10 14 [.var 6, .var 9, .var 8, .var 10, .var 0, .var 11, .var 12, .var 2, .lit 10,
    .var 13]

/-- One more division step over `[K, D, s, j]`. -/
def divBodyP : LProg :=
  .bind .mul (.var 2) (.lit 6) <| .bind .mul (.var 3) (.lit 7) <| .bind .add (.var 4) (.var 5) <|
  .bind .add (.var 6) (.lit 33) <| .bind .add (.var 6) (.lit 30) <| .bind .add (.var 6) (.lit 32) <|
  .bind .add (.var 7) (.lit 1) <| .bind .add (.var 7) (.lit 2) <| .bind .add (.var 7) (.lit 3) <|
  .bind .add (.var 7) (.lit 5) <|
  .bind .sub (.var 2) (.var 3) <| .bind .sub (.var 14) (.lit 1) <|
  matP 16 (shiftP (pw2P.call 1 16 [.var 15]) 16 1) <| .hget (.var 18) <|
  (outsP divTAtoms).call 10 20 [.var 19, .var 8, .var 7, .var 10, .var 0, .var 11, .var 12, .var 15, .var 9,
    .var 13]

/-- **The writer of `lmixProg K 0 K (s + 1) 1 D`** over `[K, D, s]`. -/
def lmixP : LProg :=
  .seq ((outsP headTAtoms).call 1 3 [.var 0])
  (.seq ((outsP mulTAtoms).call 8 3 [.lit 11, .lit 12, .lit 13, .lit 14, .lit 15, .lit 3, .lit 10, .lit 1])
  (.seq (.loop (.var 2) mulBodyP)
  (.seq midP
  (.seq divFirstP (.loop (.var 2) divBodyP)))))

def mulBW (s : ℕ) : ℕ := 9 + (8 * (15 + 14 * (s + 1)) + (2 + 80) + 10)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem mulBody_twin (K D s j B : ℕ) (hj : j < s) (hB : 5 ≤ B) (hBv : 6 * s + 40 ≤ B) :
    IsTwin mulBodyP 4 (fun xs _ => xs = [(K : ℤ), (D : ℤ), (s : ℤ), (j : ℤ)] ∧ True)
      (fun _ _ => encLEs (LX.mulStep (11 + 6 + 6 * j) (11 + 6 * j) (11 + 6 * j + 5) 10 1 (0 + 1 + j)))
      (fun _ => mulBW s) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB hZ)
  obtain ⟨W, hW, h⟩ : ∃ W, W ≤ mulBW s ∧ IsTwin mulBodyP 4
      (fun xs _ => xs = [(K : ℤ), (D : ℤ), (s : ℤ), (j : ℤ)] ∧ True)
      (fun _ _ => encLEs (LX.mulStep (11 + 6 + 6 * j) (11 + 6 * j) (11 + 6 * j + 5) 10 1 (0 + 1 + j)))
      (fun _ => W) (fun _ => B) := by
    apply Exists.intro
    refine ⟨?bound, ?twin⟩
    case twin =>
      unfold mulBodyP
      exact
        bindN (x := 6 * j) .mul (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 + 6 * j) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 + 6 * j + 1) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 + 6 * j + 2) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 + 6 * j + 3) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 + 6 * j + 4) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * j) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * j + 5) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 0 + 1 + j) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        pw2_A (e := 0 + 1 + j) (by stab13) (ws_var (by norm_num)) rfl (by bx13) (by omega) hB fun h =>
        call_A (mulT_twin (11 + 6 + 6 * j) (11 + 6 * j) (11 + 6 * j + 5) 1 (0 + 1 + j) B hB)
          (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)) rfl
          (by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, one_mul])
    case bound =>
      unfold mulBW
      omega
  exact mono_K h hW le_rfl

def midW : ℕ := 9 + 144

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem mid_twin (K D s B : ℕ) (hB : 5 ≤ B) (hBv : 6 * s + 40 ≤ B) :
    IsTwin midP 3 (fun xs _ => xs = [(K : ℤ), (D : ℤ), (s : ℤ)] ∧ True)
      (fun _ _ => encLEs (lmixMid K D (11 + 6 * s + 5) (11 + 6 * (s + 1)))) (fun _ => midW) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB hZ)
  obtain ⟨W, hW, h⟩ : ∃ W, W ≤ midW ∧ IsTwin midP 3 (fun xs _ => xs = [(K : ℤ), (D : ℤ), (s : ℤ)] ∧ True)
      (fun _ _ => encLEs (lmixMid K D (11 + 6 * s + 5) (11 + 6 * (s + 1)))) (fun _ => W) (fun _ => B) := by
    apply Exists.intro
    refine ⟨?bound, ?twin⟩
    case twin =>
      unfold midP
      exact
        bindN (x := 6 * s) .mul (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * s + 5) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * (s + 1)) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * (s + 1) + 1) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * (s + 1) + 2) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * (s + 1) + 3) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * (s + 1) + 4) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * (s + 1) + 6) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 11 + 6 * (s + 1) + 7) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        call_A (midT_twin K D (11 + 6 * s + 5) (11 + 6 * (s + 1)) B hB) (atoms_ws (by rfl))
          (fun _ _ => trivial) B le_rfl (litH _ (by rfl))
    case bound =>
      unfold midW
      omega
  exact mono_K h hW le_rfl

def divFW (s : ℕ) : ℕ := 8 * (15 + 14 * s) + (2 + (7 + 112)) + 10

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem divFirst_twin (K D s B : ℕ) (hB : 5 ≤ B) (hBv : K + 13 * s + 60 ≤ B) :
    IsTwin divFirstP 3 (fun xs _ => xs = [(K : ℤ), (D : ℤ), (s : ℤ)] ∧ True)
      (fun _ _ => encLEs (LX.divStep (20 + 6 * (s + 1)) (17 + 6 * (s + 1)) 10 10 1 (K + 0) s))
      (fun _ => divFW s) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB hZ)
  obtain ⟨W, hW, h⟩ : ∃ W, W ≤ divFW s ∧ IsTwin divFirstP 3
      (fun xs _ => xs = [(K : ℤ), (D : ℤ), (s : ℤ)] ∧ True)
      (fun _ _ => encLEs (LX.divStep (20 + 6 * (s + 1)) (17 + 6 * (s + 1)) 10 10 1 (K + 0) s))
      (fun _ => W) (fun _ => B) := by
    apply Exists.intro
    refine ⟨?bound, ?twin⟩
    case twin =>
      unfold divFirstP
      exact
        pw2_A (e := s) (stableH_const True) (ws_var (by norm_num)) rfl (by bx13) (by omega) hB fun h =>
        bindN (x := 6 * s) .mul (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 20 + 6 * (s + 1)) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 17 + 6 * (s + 1)) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 1) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 2) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 3) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 5) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        call_A (divT_twin (20 + 6 * (s + 1)) (17 + 6 * (s + 1)) 10 1 (K + 0) s B hB) (atoms_ws (by rfl))
          (fun _ _ => trivial) B le_rfl (litH _ (by rfl)) rfl
          (by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, one_mul, Nat.add_zero, Nat.cast_ofNat])
    case bound =>
      unfold divFW
      omega
  exact mono_K h hW le_rfl

def divBW (s : ℕ) : ℕ := 12 + (8 * (15 + 14 * s) + (2 + 112) + 10)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem divBody_twin (K D s j B : ℕ) (hj : j < s) (hB : 5 ≤ B) (hBv : K + 13 * s + 60 ≤ B) :
    IsTwin divBodyP 4 (fun xs _ => xs = [(K : ℤ), (D : ℤ), (s : ℤ), (j : ℤ)] ∧ True)
      (fun _ _ => encLEs (LX.divStep (20 + 6 * (s + 1) + 7 + 7 * j) (20 + 6 * (s + 1) + 4 + 7 * j)
        (20 + 6 * (s + 1) + 6 + 7 * j) 10 1 (K + 0) (s - 1 - j)))
      (fun _ => divBW s) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB hZ)
  obtain ⟨W, hW, h⟩ : ∃ W, W ≤ divBW s ∧ IsTwin divBodyP 4
      (fun xs _ => xs = [(K : ℤ), (D : ℤ), (s : ℤ), (j : ℤ)] ∧ True)
      (fun _ _ => encLEs (LX.divStep (20 + 6 * (s + 1) + 7 + 7 * j) (20 + 6 * (s + 1) + 4 + 7 * j)
        (20 + 6 * (s + 1) + 6 + 7 * j) 10 1 (K + 0) (s - 1 - j)))
      (fun _ => W) (fun _ => B) := by
    apply Exists.intro
    refine ⟨?bound, ?twin⟩
    case twin =>
      unfold divBodyP
      exact
        bindN (x := 6 * s) .mul (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 7 * j) .mul (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 6 * s + 7 * j) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13) (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 7 + 7 * j) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 4 + 7 * j) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 6 + 7 * j) .add (ws_var (by norm_num)) trivial (by bx13) (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 7 + 7 * j + 1) .add (ws_var (by norm_num)) trivial (by bx13)
          (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 7 + 7 * j + 2) .add (ws_var (by norm_num)) trivial (by bx13)
          (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 7 + 7 * j + 3) .add (ws_var (by norm_num)) trivial (by bx13)
          (by omega) <|
        bindN (x := 20 + 6 * (s + 1) + 7 + 7 * j + 5) .add (ws_var (by norm_num)) trivial (by bx13)
          (by omega) <|
        bindN (x := s - j) .sub (ws_var (by norm_num)) (ws_var (by norm_num))
          (by show (s : ℤ) - (j : ℤ) = _; omega) (by omega) <|
        bindN (x := s - 1 - j) .sub (ws_var (by norm_num)) trivial
          (by show ((s - j : ℕ) : ℤ) - 1 = _; omega) (by omega) <|
        pw2_A (e := s - 1 - j) (by stab13) (ws_var (by norm_num)) rfl (by bx13) (by omega) hB fun h =>
        call_A (divT_twin (20 + 6 * (s + 1) + 7 + 7 * j) (20 + 6 * (s + 1) + 4 + 7 * j)
            (20 + 6 * (s + 1) + 6 + 7 * j) 1 (K + 0) (s - 1 - j) B hB) (atoms_ws (by rfl))
          (fun _ _ => trivial) B le_rfl (litH _ (by rfl)) rfl
          (by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, one_mul, Nat.add_zero])
    case bound =>
      unfold divBW
      omega
  exact mono_K h hW le_rfl

/-- The work of the mixed exchange's program writer. -/
def lmixW (s : ℕ) : ℕ :=
  136 + (80 + ((2 + s * (mulBW s + 2)) + (midW + (divFW s + (2 + s * (divBW s + 2))))))

theorem lmix_twin (K D s B : ℕ) (hB : 5 ≤ B) (hBv : K + 13 * s + 60 ≤ B) :
    IsTwin lmixP 3 (fun xs _ => xs = [(K : ℤ), (D : ℤ), (s : ℤ)] ∧ True)
      (fun _ _ => encLEs (lmixProg K 0 K (s + 1) 1 D)) (fun _ => lmixW s) (fun _ => B) := by
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB hZ)
  have h1 := call_A (d := 3) (xs₀ := [(K : ℤ), (D : ℤ), (s : ℤ)]) (R := fun _ => True) (headT_twin K B hB)
    (args := [.var 0]) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))
  have h2 := call_A (d := 3) (xs₀ := [(K : ℤ), (D : ℤ), (s : ℤ)]) (R := fun _ => True)
    (mulT_twin 11 3 10 1 0 B hB) (args := [.lit 11, .lit 12, .lit 13, .lit 14, .lit 15, .lit 3, .lit 10, .lit 1])
    (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl))
  have h3 : IsTwin (.loop (.var 2) mulBodyP) 3 (fun xs m => xs = [(K : ℤ), (D : ℤ), (s : ℤ)] ∧ True)
      (fun _ _ => (List.range s).flatMap fun j =>
        encLEs (LX.mulStep (11 + 6 + 6 * j) (11 + 6 * j) (11 + 6 * j + 5) 10 1 (0 + 1 + j)))
      (fun _ => 2 + s * (mulBW s + 2)) (fun _ => B) :=
    loopK (xs₀ := [(K : ℤ), (D : ℤ), (s : ℤ)]) (c := .var 2) (K := s) (body := mulBodyP) rfl
      (stableH_const True) (show (Atom.var 2).WS 3 by simp [Atom.WS]) (by simp [Atom.ev])
      (mulBody_twin 0 0 1 0 100 (by omega) (by norm_num) (by norm_num)).ws fun j hj =>
        mulBody_twin K D s j B hj hB (by omega)
  have h4 := mid_twin K D s B hB (by omega)
  have h5 := divFirst_twin K D s B hB hBv
  have h6 : IsTwin (.loop (.var 2) divBodyP) 3 (fun xs m => xs = [(K : ℤ), (D : ℤ), (s : ℤ)] ∧ True)
      (fun _ _ => (List.range s).flatMap fun j =>
        encLEs (LX.divStep (20 + 6 * (s + 1) + 7 + 7 * j) (20 + 6 * (s + 1) + 4 + 7 * j)
          (20 + 6 * (s + 1) + 6 + 7 * j) 10 1 (K + 0) (s - 1 - j)))
      (fun _ => 2 + s * (divBW s + 2)) (fun _ => B) :=
    loopK (xs₀ := [(K : ℤ), (D : ℤ), (s : ℤ)]) (c := .var 2) (K := s) (body := divBodyP) rfl
      (stableH_const True) (show (Atom.var 2).WS 3 by simp [Atom.WS]) (by simp [Atom.ev])
      (divBody_twin 0 0 1 0 100 (by omega) (by norm_num) (by norm_num)).ws fun j hj =>
        divBody_twin K D s j B hj hB hBv
  refine (seqK (stableH_const True) h1 (seqK (stableH_const True) h2 (seqK (stableH_const True) h3
    (seqK (stableH_const True) h4 (seqK (stableH_const True) h5 h6))))).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => by rw [encLEs_lmixProg]; simp only [List.append_assoc]) (fun _ => ?_) (fun _ => le_rfl)
  unfold lmixW
  omega

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
