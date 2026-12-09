import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RProg
import LinearQuerySynthesis.Consistency.SubcubicCounts.RowWords
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
set_option autoImplicit false

/-!
# The reads loop and the pins loop, generic (RowAsmJ pieces 2a, 2b)

For any field-read twin `TR` (the shape of RowSubJ's `fieldGatesR_twin`, `FGTwin`) and field-pins
twin `TP` (`fieldPinsR_twin`, `FPTwin`):

* `readsL_gen`: `rlP TR` writes `encGtL (reads U D M reg b cnt)` (`RecordRowKinds.reads`), the
 divisors and moduli `D j = dm[2j]`, `M j = dm[2j+1]` read from the heap at `aD`, the register wires
 `reg` at `aR`, when `D j, M j < 2^U` for `j < cnt`; work `(CR + 16) (cnt + 1) (U + |reg| + 1)^3`.
* `pinsL_gen`: `plP (rlP TR) TP` writes the output pins `FieldRead.pins (b + |reads j|) U (D j) (M j) B reg`
 of the reads `j < cnt`, concatenated; work `(CR + CP + 36) (cnt + 1)^2 (U + |reg| + B + 1)^3`.

No hypothesis beyond the two twins' shapes.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

namespace ReadsR

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC

attribute [-instance] Refined.instEnumPiFin

/-!  ### Two more fixed-parameter combinators (after the kit) and a vacuous twin -/

/-- **The output length**, known in advance from the memory predicate. -/
theorem blen_K {body : LProg} {k : ℕ} {xs₀ xs₁ : List ℤ} {Q : Mem → Prop} {u : List ℤ} {Wb B : ℕ}
    {x : ℤ} (hQx : ∀ m, Q m → (m.buf.length : ℤ) = x) (hnext : xs₀ ++ [x] = xs₁)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₁ ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.blen body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) := by
  refine (hbody.blen ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    exact ⟨by rw [hQx m hq, hnext], hq⟩
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m _ ⟨rfl, _⟩ hBZ _ _ _ _
    exact hBZ

/-- **One bound value** known in advance, fitting by the memory bound (heap addresses). -/
theorem bind_KM {body : LProg} {k : ℕ} {xs₀ xs₁ : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k) {x : ℤ}
    (hx : o.app (a.ev xs₀) (b.ev xs₀) = x)
    (hxB : ∀ Z m, Q m → B ≤ Z → MemB Z m → x.natAbs < 2 ^ Z) (hnext : xs₀ ++ [x] = xs₁)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₁ ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.bind o a b body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) := by
  refine (hbody.bind o ha hb ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    exact ⟨by rw [hx, hnext], hq⟩
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m _ ⟨rfl, hq⟩ hBZ _ hM _ _
    rw [hx]
    exact ⟨hxB Z m hq hBZ hM, hBZ⟩

/-- A twin whose precondition never holds. -/
theorem vacuousT {T : LProg} {k : ℕ} (hws : T.WS k) {pre : List ℤ → Mem → Prop}
    (hp : ∀ xs m, ¬ pre xs m) (out : List ℤ → Mem → List ℤ) (W B : List ℤ → ℕ) :
    IsTwin T k pre out W B where
  ws := hws
  run xs m _ h := (hp xs m h).elim
  work xs m _ h := (hp xs m h).elim
  fits _ xs m _ h := (hp xs m h).elim

/-- A value below the fit width fits. -/
theorem fitN {N M Z : ℕ} (h : N ≤ M) (hZ : M.size ≤ Z) : ((N : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [show ((N : ℕ) : ℤ).natAbs = N by simp]
  calc N ≤ M := h
    _ < 2 ^ M.size := Nat.lt_size_self M
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by omega) hZ

/-- Evaluate one operation of a template on a flat environment. -/
macro "evt" : tactic =>
  `(tactic| (simp only [Atom.ev, Op.app, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Int.toNat_natCast] <;> (try push_cast) <;> omega))

theorem encL_length : type_of% @_root_.LinearQuerySynthesis.TwinLX.TW9.length_encL :=
  @_root_.LinearQuerySynthesis.TwinLX.TW9.length_encL

theorem natAbs_nat (n : ℕ) : ((n : ℕ) : ℤ).natAbs = n := by simp

theorem encL_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    encL (l.flatMap f) = l.flatMap fun a => encL (f a) := by
  simp [encL, List.map_flatMap]

/-! ### The twins' shapes -/

/-- The shape of RowSubJ's `fieldGatesR_twin`. -/
def FGTwin (T : LProg) (C : ℕ) : Prop := ∀ (base U D M : ℕ) (reg : List ℕ) (a : ℕ),
    IsTwin T 7 (fun xs m => xs = [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (a : ℤ), (reg.length : ℤ),
          (FieldRead.bits U D M : ℤ)] ∧ HeapAt m a (encL reg))
      (fun _ _ => encGtL (FieldRead.gates base U D M reg))
      (fun _ => C * (FieldRead.bits U D M + reg.length + 1) ^ 3)
      (fun _ => (base + C * (FieldRead.bits U D M + reg.length + 1) ^ 3).size +
        C * (FieldRead.bits U D M + 1))

/-- The shape of RowSubJ's `fieldPinsR_twin`. -/
def FPTwin (T : LProg) (C : ℕ) : Prop := ∀ (base U D M B : ℕ) (reg : List ℕ) (a : ℕ),
    IsTwin T 8 (fun xs m => xs = [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (B : ℤ), (a : ℤ),
          (reg.length : ℤ), (FieldRead.bits U D M : ℤ)] ∧ HeapAt m a (encL reg))
      (fun _ _ => encL (FieldRead.pins base U D M B reg))
      (fun _ => C * (FieldRead.bits U D M + reg.length + B + 1) ^ 3)
      (fun _ => (base + C * (FieldRead.bits U D M + reg.length + 1) ^ 3).size +
        C * (FieldRead.bits U D M + 1))

/-! ### Values -/

/-- Divisor of read `j` in the interleaved table `dm = [D 0, M 0, D 1, M 1, …]`. -/
def Dd (dm : List ℕ) (j : ℕ) : ℕ := dm.getD (2 * j) 0

/-- Modulus of read `j` in the interleaved table. -/
def Md (dm : List ℕ) (j : ℕ) : ℕ := dm.getD (2 * j + 1) 0

/-- The reads `0, …, j - 1` from `b`. -/
def rds (U : ℕ) (dm reg : List ℕ) (b j : ℕ) : List Gt :=
  RecordRowKinds.reads U (Dd dm) (Md dm) reg b j

theorem rds_zero (U : ℕ) (dm reg : List ℕ) (b : ℕ) : rds U dm reg b 0 = [] := rfl

theorem rds_succ (U : ℕ) (dm reg : List ℕ) (b j : ℕ) :
    rds U dm reg b (j + 1) = rds U dm reg b j ++
      FieldRead.gates (b + (rds U dm reg b j).length) U (Dd dm j) (Md dm j) reg := rfl

theorem encGtL_rds (U : ℕ) (dm reg : List ℕ) (b : ℕ) : ∀ n, encGtL (rds U dm reg b n) =
    (List.range n).flatMap fun j =>
      encGtL (FieldRead.gates (b + (rds U dm reg b j).length) U (Dd dm j) (Md dm j) reg)
  | 0 => rfl
  | n + 1 => by
    rw [rds_succ, encGtL_append, encGtL_rds U dm reg b n, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- A read writes at most a third of its work in gates. -/
theorem fg_len {T : LProg} {C : ℕ} (h : FGTwin T C) (base U D M : ℕ) (reg : List ℕ) :
    3 * (FieldRead.gates base U D M reg).length ≤ C * (FieldRead.bits U D M + reg.length + 1) ^ 3 := by
  have := outLen (h base U D M reg 0) (m := ⟨[], [] ++ encL reg⟩)
    (xs := [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (0 : ℕ), (reg.length : ℤ), (FieldRead.bits U D M : ℤ)])
    rfl ⟨rfl, heapAt_append_self _ _ _⟩
  rwa [encGtL_length] at this

theorem rds_len {T : LProg} {C : ℕ} (h : FGTwin T C) {U : ℕ} {dm reg : List ℕ} (b : ℕ) :
    ∀ n, (∀ j < n, Dd dm j < 2 ^ U ∧ Md dm j < 2 ^ U) →
      3 * (rds U dm reg b n).length ≤ n * (C * (U + reg.length + 1) ^ 3)
  | 0, _ => by simp [rds_zero]
  | n + 1, hn => by
    have ih := rds_len h (U := U) (dm := dm) (reg := reg) b n (fun j hj => hn j (by omega))
    obtain ⟨hD, hM⟩ := hn n (by omega)
    have hg := fg_len h (b + (rds U dm reg b n).length) U (Dd dm n) (Md dm n) reg
    rw [FieldRead.bits_eq hD hM] at hg
    rw [rds_succ, List.length_append, Nat.add_mul, Nat.one_mul]
    omega

/-! ### The reads loop -/

section Reads

variable {TR : LProg} {CR : ℕ}

/-- **The body of the reads loop** at read `j`, the output holding the reads before `j`. -/
theorem rl_body (hR : FGTwin TR CR) {b U cnt aD aR ℓ0 j X Wt : ℕ} {dm reg : List ℕ}
    (hdm : 2 * cnt ≤ dm.length) (hj : j < cnt) (hDj : Dd dm j < 2 ^ U) (hMj : Md dm j < 2 ^ U)
    (hXe : (U + reg.length + 1) ^ 3 = X) (hr : 3 * (rds U dm reg b j).length ≤ cnt * (CR * X))
    (hWt : cnt * (CR * X) + CR * X + 2 * cnt ≤ Wt) :
    IsTwin (rlBody TR) 8
      (fun ys m => ys = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
          (j : ℤ)] ∧
        (m.buf.length = ℓ0 + 3 * (rds U dm reg b j).length ∧
          (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg))))
      (fun _ _ => encGtL (FieldRead.gates (b + (rds U dm reg b j).length) U (Dd dm j) (Md dm j) reg))
      (fun _ => 11 + CR * X) (fun _ => (b + Wt).size + (CR + 16) * (U + 1)) := by
  generalize hrr : (rds U dm reg b j).length = r at hr ⊢
  have hlenD := encL_length dm
  have hUU : CR * (U + 1) ≤ (CR + 16) * (U + 1) := Nat.mul_le_mul_right _ (by omega)
  have hc := hR (b + r) U (Dd dm j) (Md dm j) reg aR
  rw [FieldRead.bits_eq hDj hMj, hXe] at hc
  have hcall := callP (d := 17) (args := [.var 11, .var 1, .var 14, .var 16, .var 4, .var 5, .var 1]) hc
    rfl (by simp [Atom.WS])
    (P := fun xs => xs = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
      (j : ℤ), ((ℓ0 + 3 * r : ℕ) : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ),
      ((aD + 2 * j : ℕ) : ℤ), ((Dd dm j : ℕ) : ℤ), ((aD + 2 * j + 1 : ℕ) : ℤ), ((Md dm j : ℕ) : ℤ)])
    (fun xs hx => by subst hx; rfl)
    (R := fun m => m.buf.length = ℓ0 + 3 * r ∧ (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg)))
    (fun m hq => hq.2.2) ((b + Wt).size + (CR + 16) * (U + 1))
    (by have := Nat.size_le_size (show b + r + CR * X ≤ b + Wt by omega); omega)
    (fun Z _ => by simp [Atom.Lit])
  have h16 := hget_K (k := 16) (a := .var 15) (by simp [Atom.WS]) (A := aD + 2 * j + 1)
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
      (j : ℤ), ((ℓ0 + 3 * r : ℕ) : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ),
      ((aD + 2 * j : ℕ) : ℤ), ((Dd dm j : ℕ) : ℤ), ((aD + 2 * j + 1 : ℕ) : ℤ)])
    (by evt) (x := ((Md dm j : ℕ) : ℤ))
    (fun m hq => ⟨by have := hq.2.1.1; omega, by
      rw [show aD + 2 * j + 1 = aD + (2 * j + 1) by omega]
      exact TW5.heapAt_encL hq.2.1 (by omega)⟩) rfl hcall
  have h15 := bind_KM (k := 15) .add (a := .var 13) (b := .lit 1) (by simp [Atom.WS]) trivial
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
      (j : ℤ), ((ℓ0 + 3 * r : ℕ) : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ),
      ((aD + 2 * j : ℕ) : ℤ), ((Dd dm j : ℕ) : ℤ)])
    (x := ((aD + 2 * j + 1 : ℕ) : ℤ)) (by evt)
    (fun Z m hq _ hM => by
      have h1 := hq.2.1.1; have h2 := hM.2.2.2
      rw [natAbs_nat]; omega) rfl h16
  have h14 := hget_K (k := 14) (a := .var 13) (by simp [Atom.WS]) (A := aD + 2 * j)
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
      (j : ℤ), ((ℓ0 + 3 * r : ℕ) : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ),
      ((aD + 2 * j : ℕ) : ℤ)])
    (by evt) (x := ((Dd dm j : ℕ) : ℤ))
    (fun m hq => ⟨by have := hq.2.1.1; omega, TW5.heapAt_encL hq.2.1 (by omega)⟩) rfl h15
  have h13 := bind_KM (k := 13) .add (a := .var 3) (b := .var 12) (by simp [Atom.WS]) (by simp [Atom.WS])
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
      (j : ℤ), ((ℓ0 + 3 * r : ℕ) : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ)])
    (x := ((aD + 2 * j : ℕ) : ℤ)) (by evt)
    (fun Z m hq _ hM => by
      have h1 := hq.2.1.1; have h2 := hM.2.2.2
      rw [natAbs_nat]; omega) rfl h14
  have h12 := bind_K (k := 12) .add (a := .var 7) (b := .var 7) (by simp [Atom.WS]) (by simp [Atom.WS])
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
      (j : ℤ), ((ℓ0 + 3 * r : ℕ) : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ)])
    (x := ((2 * j : ℕ) : ℤ)) (by evt) (fun Z hZ => fitN (M := b + Wt) (by omega) (by omega)) rfl h13
  have h11 := bind_K (k := 11) .add (a := .var 0) (b := .var 10) (by simp [Atom.WS]) (by simp [Atom.WS])
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
      (j : ℤ), ((ℓ0 + 3 * r : ℕ) : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ)])
    (x := ((b + r : ℕ) : ℤ)) (by evt) (fun Z hZ => fitN (M := b + Wt) (by omega) (by omega)) rfl h12
  have h10 := bind_K (k := 10) .div (a := .var 9) (b := .lit 3) (by simp [Atom.WS]) trivial
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
      (j : ℤ), ((ℓ0 + 3 * r : ℕ) : ℤ), ((3 * r : ℕ) : ℤ)])
    (x := (r : ℤ)) (by evt) (fun Z hZ => fitN (M := b + Wt) (by omega) (by omega)) rfl h11
  have h9 := bind_K (k := 9) .sub (a := .var 8) (b := .var 6) (by simp [Atom.WS]) (by simp [Atom.WS])
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
      (j : ℤ), ((ℓ0 + 3 * r : ℕ) : ℤ)])
    (x := ((3 * r : ℕ) : ℤ)) (by evt) (fun Z hZ => fitN (M := b + Wt) (by omega) (by omega)) rfl h10
  have h8 := blen_K (k := 8)
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ), (j : ℤ)])
    (x := ((ℓ0 + 3 * r : ℕ) : ℤ)) (fun m hq => by rw [hq.1]) rfl h9
  exact mono_K h8 (by omega) le_rfl

/-- The body of the reads loop is well scoped. -/
theorem ws_rlBody (hR : FGTwin TR CR) : (rlBody TR).WS 8 :=
  (rl_body hR (b := 0) (U := 1) (cnt := 1) (aD := 0) (aR := 0) (ℓ0 := 0) (j := 0) (X := 8)
    (Wt := 1 * (CR * 8) + CR * 8 + 2 * 1) (dm := [0, 0]) (reg := []) (by simp) (by omega)
    (by decide) (by decide) rfl (by simp [rds_zero]) le_rfl).ws

/-- **The reads loop** after the output length `ℓ₀` is bound. -/
theorem rl_loop (hR : FGTwin TR CR) {b U cnt aD aR ℓ0 : ℕ} {dm reg : List ℕ}
    (hdm : 2 * cnt ≤ dm.length) (hDM : ∀ j < cnt, Dd dm j < 2 ^ U ∧ Md dm j < 2 ^ U) :
    IsTwin (.loop (.var 2) (rlBody TR)) 7
      (fun ys m => ys = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ)] ∧
        (m.buf.length = ℓ0 ∧ (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg))))
      (fun _ _ => encGtL (rds U dm reg b cnt))
      (fun _ => 2 + cnt * (11 + CR * (U + reg.length + 1) ^ 3 + 2))
      (fun _ => (b + (CR + 16) * (cnt + 1) * (U + reg.length + 1) ^ 3).size + (CR + 16) * (U + 1)) := by
  have hX1 : 1 ≤ (U + reg.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hWt : cnt * (CR * (U + reg.length + 1) ^ 3) + CR * (U + reg.length + 1) ^ 3 + 2 * cnt ≤
      (CR + 16) * (cnt + 1) * (U + reg.length + 1) ^ 3 := by
    have e : (CR + 16) * (cnt + 1) * (U + reg.length + 1) ^ 3 = cnt * (CR * (U + reg.length + 1) ^ 3) +
        CR * (U + reg.length + 1) ^ 3 + 16 * (cnt * (U + reg.length + 1) ^ 3) +
        16 * (U + reg.length + 1) ^ 3 := by ring
    have : cnt ≤ cnt * (U + reg.length + 1) ^ 3 := Nat.le_mul_of_pos_right _ hX1
    omega
  have hbody : ∀ j : ℕ, IsTwin (rlBody TR) 8
      (fun ys m => ys = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ),
          (j : ℤ)] ∧ (j < cnt ∧ (m.buf.length = ℓ0 + 3 * (rds U dm reg b j).length ∧
          (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg)))))
      (fun ys _ => encGtL (FieldRead.gates (b + (rds U dm reg b (ys.getD 7 0).toNat).length) U
        (Dd dm (ys.getD 7 0).toNat) (Md dm (ys.getD 7 0).toNat) reg))
      (fun _ => 11 + CR * (U + reg.length + 1) ^ 3)
      (fun _ => (b + (CR + 16) * (cnt + 1) * (U + reg.length + 1) ^ 3).size + (CR + 16) * (U + 1)) := by
    intro j
    by_cases hj : j < cnt
    · have h3 := rds_len hR (dm := dm) (reg := reg) b j (fun j' hj' => hDM j' (by omega))
      have hr : 3 * (rds U dm reg b j).length ≤ cnt * (CR * (U + reg.length + 1) ^ 3) :=
        h3.trans (Nat.mul_le_mul_right _ hj.le)
      refine (rl_body hR (aD := aD) (aR := aR) (ℓ0 := ℓ0) hdm hj (hDM j hj).1 (hDM j hj).2 rfl hr hWt).mono
        (fun _ _ _ h => ⟨h.1, h.2.2⟩) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
      rintro ys m _ ⟨rfl, -⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Int.toNat_natCast]
    · exact vacuousT (ws_rlBody hR) (fun _ _ h => hj h.2.1) _ _ _
  have hB' := exI (α := ℕ) hbody
  refine TW5.loop (.var 2) (by simp [Atom.WS]) hB'
    (fun _ _ i m' => m'.buf.length = ℓ0 + 3 * (rds U dm reg b i).length ∧
      (HeapAt m' aD (encL dm) ∧ HeapAt m' aR (encL reg)))
    (fun _ i => encGtL (FieldRead.gates (b + (rds U dm reg b i).length) U (Dd dm i) (Md dm i) reg))
    ?_ ?_ ?_ ?_ ?_ rfl
  · rintro xs m - ⟨rfl, h1, h2⟩
    exact ⟨by simp [h1, rds_zero], h2⟩
  · rintro xs m i m' - ⟨rfl, -⟩ hi ⟨hb1, hb2⟩
    have hi' : i < cnt := by
      simpa only [Atom.ev, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Int.toNat_natCast] using hi
    have hp : (fun ys m => ∃ j : ℕ, ys = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ),
        (ℓ0 : ℤ), (j : ℤ)] ∧ (j < cnt ∧ (m.buf.length = ℓ0 + 3 * (rds U dm reg b j).length ∧
          (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg)))))
        ([(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ)] ++ [(i : ℤ)]) m' :=
      ⟨i, rfl, hi', hb1, hb2⟩
    have ho : ([(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (ℓ0 : ℤ)] ++
        [(i : ℤ)]).getD 7 0 = (i : ℤ) := rfl
    refine ⟨hp, by simp only [ho, Int.toNat_natCast], ?_⟩
    have hrun := hB'.run _ m' (by simp) hp
    simp only [ho, Int.toNat_natCast] at hrun
    refine ⟨?_, TW5.heapAt_run hb2.1 _ _, TW5.heapAt_run hb2.2 _ _⟩
    rw [hrun, List.length_append, hb1, encGtL_length, rds_succ, List.length_append]
    ring
  · rintro xs m - ⟨rfl, -⟩
    have e : ((Atom.var 2).ev [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ),
        (ℓ0 : ℤ)]).toNat = cnt := by
      simp only [Atom.ev, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Int.toNat_natCast]
    rw [e]
    exact encGtL_rds U dm reg b cnt
  · rintro xs m - ⟨rfl, -⟩
    have e : ((Atom.var 2).ev [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ),
        (ℓ0 : ℤ)]).toNat = cnt := by
      simp only [Atom.ev, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Int.toNat_natCast]
    simp only [e, Finset.sum_const, Finset.card_range, smul_eq_mul, le_refl]
  · intro _ _ _ _ _ _
    exact le_refl _

/-- **The reads loop** (RowAsmJ piece 2a, generic): `rlP TR` writes the `cnt` field reads from `b`. -/
theorem readsL_gen (hR : FGTwin TR CR) {b U cnt aD aR : ℕ} {dm reg : List ℕ}
    (hdm : 2 * cnt ≤ dm.length) (hDM : ∀ j < cnt, Dd dm j < 2 ^ U ∧ Md dm j < 2 ^ U) :
    IsTwin (rlP TR) 6
      (fun xs m => xs = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ)] ∧
        (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg)))
      (fun _ _ => encGtL (rds U dm reg b cnt))
      (fun _ => (CR + 16) * (cnt + 1) * (U + reg.length + 1) ^ 3)
      (fun _ => (b + (CR + 16) * (cnt + 1) * (U + reg.length + 1) ^ 3).size + (CR + 16) * (U + 1)) := by
  have hL := exI (α := ℕ) fun ℓ0 => rl_loop (b := b) (aD := aD) (aR := aR) (ℓ0 := ℓ0) (reg := reg) hR hdm hDM
  refine (hL.blen ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)
  · rintro xs m - ⟨rfl, hH⟩
    exact ⟨m.buf.length, rfl, rfl, hH⟩
  · intro _ _ _ _
    have hX1 : 1 ≤ (U + reg.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have e1 : cnt * (11 + CR * (U + reg.length + 1) ^ 3 + 2) =
        13 * cnt + cnt * (CR * (U + reg.length + 1) ^ 3) := by ring
    have e2 : (CR + 16) * (cnt + 1) * (U + reg.length + 1) ^ 3 = cnt * (CR * (U + reg.length + 1) ^ 3) +
        CR * (U + reg.length + 1) ^ 3 + 16 * (cnt * (U + reg.length + 1) ^ 3) +
        16 * (U + reg.length + 1) ^ 3 := by ring
    have : cnt ≤ cnt * (U + reg.length + 1) ^ 3 := Nat.le_mul_of_pos_right _ hX1
    omega
  · rintro Z xs m - - hBZ - - - -
    exact hBZ

end Reads

/-! ### The pins loop -/

section Pins

variable {TR TP : LProg} {CR CP : ℕ}

/-- **The body of the pins loop** at read `j`. -/
theorem pl_body (hR : FGTwin TR CR) (hP : FPTwin TP CP) {b U cnt B aD aR j X Y Wt : ℕ}
    {dm reg : List ℕ} (hdm : 2 * cnt ≤ dm.length) (hj : j < cnt)
    (hDM : ∀ j' < cnt, Dd dm j' < 2 ^ U ∧ Md dm j' < 2 ^ U)
    (hXe : (U + reg.length + 1) ^ 3 = X) (hYe : (U + reg.length + B + 1) ^ 3 = Y)
    (hr : 3 * (rds U dm reg b j).length ≤ cnt * (CR * X))
    (hWt : (CR + 16) * (cnt + 1) * X + cnt * (CR * X) + CP * X + 2 * cnt ≤ Wt) :
    IsTwin (plBody (rlP TR) TP) 8
      (fun ys m => ys = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
          (j : ℤ)] ∧ (j < cnt ∧ (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg))))
      (fun _ _ => encL (FieldRead.pins (b + (rds U dm reg b j).length) U (Dd dm j) (Md dm j) B reg))
      (fun _ => 13 + (CR + 16) * (cnt + 1) * X + CP * Y)
      (fun _ => (b + Wt).size + (CR + CP + 36) * (U + 1)) := by
  have hQ : StableH (fun m => j < cnt ∧ (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg))) :=
    stableH_and (stableH_const _) (stableH_and (stableH_heapAt _ _) (stableH_heapAt _ _))
  -- the count of the reads before `j`
  have hRL := readsL_gen hR (b := b) (cnt := j) (aD := aD) (aR := aR) (dm := dm) (reg := reg)
    (by omega) (fun j' hj' => hDM j' (by omega))
  rw [hXe] at hRL
  have hXj : (CR + 16) * (j + 1) * X ≤ (CR + 16) * (cnt + 1) * X :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hU1 : (CR + 16) * (U + 1) ≤ (CR + CP + 36) * (U + 1) := Nat.mul_le_mul_right _ (by omega)
  have hU2 : CP * (U + 1) ≤ (CR + CP + 36) * (U + 1) := Nat.mul_le_mul_right _ (by omega)
  have hRL' := mono_K hRL hXj (B' := (b + Wt).size + (CR + CP + 36) * (U + 1))
    (by have := Nat.size_le_size (show b + (CR + 16) * (j + 1) * X ≤ b + Wt by omega); omega)
  have hp := callP (d := 9) (args := [.var 0, .var 1, .var 7, .var 3, .var 4, .var 5]) hRL' rfl
    (by simp [Atom.WS])
    (P := fun ys => ∃ t : ℤ, ys = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ),
      (B : ℤ), (j : ℤ)] ++ [t])
    (fun xs hx => by obtain ⟨t, rfl⟩ := hx; rfl)
    (R := fun m => j < cnt ∧ (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg)))
    (fun m hq => hq.2) ((b + Wt).size + (CR + CP + 36) * (U + 1)) le_rfl
    (fun Z _ => by simp [Atom.Lit])
  -- the rest at `r = |reads before j|`
  generalize hrr : (rds U dm reg b j).length = r at hr ⊢
  have hlenD := encL_length dm
  have hc := hP (b + r) U (Dd dm j) (Md dm j) B reg aR
  rw [FieldRead.bits_eq (hDM j hj).1 (hDM j hj).2, hXe, hYe] at hc
  have hcall := callP (d := 16) (args := [.var 10, .var 1, .var 13, .var 15, .var 6, .var 4, .var 5, .var 1])
    hc rfl (by simp [Atom.WS])
    (P := fun xs => xs = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
      (j : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ),
      ((aD + 2 * j : ℕ) : ℤ), ((Dd dm j : ℕ) : ℤ), ((aD + 2 * j + 1 : ℕ) : ℤ), ((Md dm j : ℕ) : ℤ)])
    (fun xs hx => by subst hx; rfl)
    (R := fun m => j < cnt ∧ (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg)))
    (fun m hq => hq.2.2) ((b + Wt).size + (CR + CP + 36) * (U + 1))
    (by have := Nat.size_le_size (show b + r + CP * X ≤ b + Wt by omega); omega)
    (fun Z _ => by simp [Atom.Lit])
  have h15 := hget_K (k := 15) (a := .var 14) (by simp [Atom.WS]) (A := aD + 2 * j + 1)
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
      (j : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ),
      ((aD + 2 * j : ℕ) : ℤ), ((Dd dm j : ℕ) : ℤ), ((aD + 2 * j + 1 : ℕ) : ℤ)])
    (by evt) (x := ((Md dm j : ℕ) : ℤ))
    (fun m hq => ⟨by have := hq.2.1.1; omega, by
      rw [show aD + 2 * j + 1 = aD + (2 * j + 1) by omega]
      exact TW5.heapAt_encL hq.2.1 (by omega)⟩) rfl hcall
  have h14 := bind_KM (k := 14) .add (a := .var 12) (b := .lit 1) (by simp [Atom.WS]) trivial
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
      (j : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ),
      ((aD + 2 * j : ℕ) : ℤ), ((Dd dm j : ℕ) : ℤ)])
    (x := ((aD + 2 * j + 1 : ℕ) : ℤ)) (by evt)
    (fun Z m hq _ hM => by
      have h1 := hq.2.1.1; have h2 := hM.2.2.2
      rw [natAbs_nat]; omega) rfl h15
  have h13 := hget_K (k := 13) (a := .var 12) (by simp [Atom.WS]) (A := aD + 2 * j)
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
      (j : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ),
      ((aD + 2 * j : ℕ) : ℤ)])
    (by evt) (x := ((Dd dm j : ℕ) : ℤ))
    (fun m hq => ⟨by have := hq.2.1.1; omega, TW5.heapAt_encL hq.2.1 (by omega)⟩) rfl h14
  have h12 := bind_KM (k := 12) .add (a := .var 3) (b := .var 11) (by simp [Atom.WS]) (by simp [Atom.WS])
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
      (j : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ), ((2 * j : ℕ) : ℤ)])
    (x := ((aD + 2 * j : ℕ) : ℤ)) (by evt)
    (fun Z m hq _ hM => by
      have h1 := hq.2.1.1; have h2 := hM.2.2.2
      rw [natAbs_nat]; omega) rfl h13
  have h11 := bind_K (k := 11) .add (a := .var 7) (b := .var 7) (by simp [Atom.WS]) (by simp [Atom.WS])
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
      (j : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ), ((b + r : ℕ) : ℤ)])
    (x := ((2 * j : ℕ) : ℤ)) (by evt) (fun Z hZ => fitN (M := b + Wt) (by omega) (by omega)) rfl h12
  have h10 := bind_K (k := 10) .add (a := .var 0) (b := .var 9) (by simp [Atom.WS]) (by simp [Atom.WS])
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
      (j : ℤ), ((3 * r : ℕ) : ℤ), (r : ℤ)])
    (x := ((b + r : ℕ) : ℤ)) (by evt) (fun Z hZ => fitN (M := b + Wt) (by omega) (by omega)) rfl h11
  have h9 := bind_K (k := 9) .div (a := .var 8) (b := .lit 3) (by simp [Atom.WS]) trivial
    (xs₀ := [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
      (j : ℤ), ((3 * r : ℕ) : ℤ)])
    (x := (r : ℤ)) (by evt) (fun Z hZ => fitN (M := b + Wt) (by omega) (by omega)) rfl h10
  have h8 := count_K hQ hp (by rw [encGtL_length, hrr]; rfl) h9
  exact mono_K h8 (by omega) le_rfl

/-- The body of the pins loop is well scoped. -/
theorem ws_plBody (hR : FGTwin TR CR) (hP : FPTwin TP CP) : (plBody (rlP TR) TP).WS 8 :=
  (pl_body hR hP (b := 0) (U := 1) (cnt := 1) (B := 0) (aD := 0) (aR := 0) (j := 0) (X := 8) (Y := 8)
    (Wt := (CR + 16) * (1 + 1) * 8 + 1 * (CR * 8) + CP * 8 + 2 * 1) (dm := [0, 0]) (reg := [])
    (by simp) (by omega) (fun j' hj' => by
      obtain rfl : j' = 0 := by omega
      exact ⟨by decide, by decide⟩) rfl rfl (by simp [rds_zero]) le_rfl).ws

theorem pl_work (CR CP cnt X Y : ℕ) (hXY : X ≤ Y) (hY : 1 ≤ Y) :
    2 + cnt * (13 + (CR + 16) * (cnt + 1) * X + CP * Y + 2) ≤ (CR + CP + 36) * (cnt + 1) ^ 2 * Y ∧
      (CR + 16) * (cnt + 1) * X + cnt * (CR * X) + CP * X + 2 * cnt ≤
        (CR + CP + 36) * (cnt + 1) ^ 2 * Y := by
  have h1 : (CR + 16) * (cnt + 1) * X ≤ (CR + 16) * (cnt + 1) * Y := Nat.mul_le_mul_left _ hXY
  have h2 : CR * X ≤ CR * Y := Nat.mul_le_mul_left _ hXY
  have h3 : CP * X ≤ CP * Y := Nat.mul_le_mul_left _ hXY
  have h4 : cnt * ((CR + 16) * (cnt + 1) * X) ≤ cnt * ((CR + 16) * (cnt + 1) * Y) :=
    Nat.mul_le_mul_left _ h1
  have h5 : cnt * (CR * X) ≤ cnt * (CR * Y) := Nat.mul_le_mul_left _ h2
  have e : (CR + CP + 36) * (cnt + 1) ^ 2 * Y = cnt * ((CR + 16) * (cnt + 1) * Y) +
      (CR + 16) * (cnt + 1) * Y + cnt * (CP * Y) + CP * Y + cnt * (cnt * (CP * Y)) + cnt * (CP * Y) +
      20 * ((cnt + 1) * (cnt + 1) * Y) := by ring
  have e2 : cnt * (13 + (CR + 16) * (cnt + 1) * X + CP * Y + 2) =
      15 * cnt + cnt * ((CR + 16) * (cnt + 1) * X) + cnt * (CP * Y) := by ring
  have e3 : cnt * ((CR + 16) * (cnt + 1) * Y) = cnt * (CR * Y) + cnt * (cnt * (CR * Y)) +
      cnt * (16 * ((cnt + 1) * Y)) := by ring
  have h6 : cnt + 1 ≤ (cnt + 1) * (cnt + 1) * Y :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ hY)
  have h7 : 0 ≤ cnt * (16 * ((cnt + 1) * Y)) := Nat.zero_le _
  constructor <;> omega

/-- **The pins loop** (RowAsmJ piece 2b, generic): the output pins of the `cnt` field reads from
`b`, concatenated. -/
theorem pinsL_gen (hR : FGTwin TR CR) (hP : FPTwin TP CP) {b U cnt B aD aR : ℕ} {dm reg : List ℕ}
    (hdm : 2 * cnt ≤ dm.length) (hDM : ∀ j < cnt, Dd dm j < 2 ^ U ∧ Md dm j < 2 ^ U) :
    IsTwin (plP (rlP TR) TP) 7
      (fun xs m => xs = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ)] ∧
        (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg)))
      (fun _ _ => encL ((List.range cnt).flatMap fun j =>
        FieldRead.pins (b + (rds U dm reg b j).length) U (Dd dm j) (Md dm j) B reg))
      (fun _ => (CR + CP + 36) * (cnt + 1) ^ 2 * (U + reg.length + B + 1) ^ 3)
      (fun _ => (b + (CR + CP + 36) * (cnt + 1) ^ 2 * (U + reg.length + B + 1) ^ 3).size +
        (CR + CP + 36) * (U + 1)) := by
  have hXY : (U + reg.length + 1) ^ 3 ≤ (U + reg.length + B + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have hY : 1 ≤ (U + reg.length + B + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hW1, hW2⟩ := pl_work CR CP cnt _ _ hXY hY
  have hbody : ∀ j : ℕ, IsTwin (plBody (rlP TR) TP) 8
      (fun ys m => ys = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ),
          (j : ℤ)] ∧ (j < cnt ∧ (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg))))
      (fun ys _ => encL (FieldRead.pins (b + (rds U dm reg b (ys.getD 7 0).toNat).length) U
        (Dd dm (ys.getD 7 0).toNat) (Md dm (ys.getD 7 0).toNat) B reg))
      (fun _ => 13 + (CR + 16) * (cnt + 1) * (U + reg.length + 1) ^ 3 + CP * (U + reg.length + B + 1) ^ 3)
      (fun _ => (b + (CR + CP + 36) * (cnt + 1) ^ 2 * (U + reg.length + B + 1) ^ 3).size +
        (CR + CP + 36) * (U + 1)) := by
    intro j
    by_cases hj : j < cnt
    · have h3 := rds_len hR (dm := dm) (reg := reg) b j (fun j' hj' => hDM j' (by omega))
      have hr : 3 * (rds U dm reg b j).length ≤ cnt * (CR * (U + reg.length + 1) ^ 3) :=
        h3.trans (Nat.mul_le_mul_right _ hj.le)
      refine (pl_body hR hP (B := B) (aD := aD) (aR := aR) hdm hj hDM rfl rfl hr hW2).mono
        (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
      rintro ys m _ ⟨rfl, -⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Int.toNat_natCast]
    · exact vacuousT (ws_plBody hR hP) (fun _ _ h => hj h.2.1) _ _ _
  have hS : TW5.Stable (fun xs m => xs = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ),
      (reg.length : ℤ), (B : ℤ)] ∧ (HeapAt m aD (encL dm) ∧ HeapAt m aR (encL reg))) :=
    fun _ _ P env h => ⟨h.1, TW5.heapAt_run h.2.1 P env, TW5.heapAt_run h.2.2 P env⟩
  have e : ∀ xs : List ℤ, xs = [(b : ℤ), (U : ℤ), (cnt : ℤ), (aD : ℤ), (aR : ℤ), (reg.length : ℤ), (B : ℤ)] →
      ((Atom.var 2).ev xs).toNat = cnt := by
    rintro xs rfl
    simp only [Atom.ev, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Int.toNat_natCast]
  refine TW5.weaken (TW5.loopS (.var 2) (by simp [Atom.WS]) rfl hS (exI (α := ℕ) hbody) ?_ ?_
      (B := fun _ => (b + (CR + CP + 36) * (cnt + 1) ^ 2 * (U + reg.length + B + 1) ^ 3).size +
        (CR + CP + 36) * (U + 1)))
    (fun _ _ _ h => h) ?_ ?_ ?_
  · rintro xs m i - ⟨rfl, hH⟩ hi
    rw [e _ rfl] at hi
    exact ⟨i, rfl, hi, hH⟩
  · intro _ _ _ _ _ _
    exact le_refl _
  · rintro xs m - ⟨rfl, -⟩
    rw [e _ rfl, encL_flatMap]
    congr 1
  · rintro xs m - ⟨rfl, -⟩
    simpa only [e _ rfl, Finset.sum_const, Finset.card_range, smul_eq_mul] using hW1
  · intro _ _ _ _
    exact le_refl _

end Pins

end ReadsR

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis

