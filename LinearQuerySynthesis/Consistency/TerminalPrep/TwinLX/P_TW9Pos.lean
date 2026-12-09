import LinearQuerySynthesis.Gen.Tmpl
import LinearQuerySynthesis.Refined.DecRange
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Pos
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW9Kit
set_option autoImplicit false

/-!
`posP` over `[Wd, K, n, G, N, dflt, aD, aP, aW]` loops over `s < N` and writes `lwordPos Wd K f dflt s`:
`q = s / Wd`; when `Wd ≠ 0` and `q < n` (that is `s < n Wd`) the data table at `s % Wd + K q` or the
padding table at `q (Wd - K) + (s % Wd - K)`, else the work table at `s - n Wd` (computed only there,
where `n Wd ≤ s`) or `dflt`. `TW9.lwordPos_twinX`: explicit constants (work `32 N + 2`, width `1`);
`TW9.lwordPos_twin`: the interface statement.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC


/-- One entry of the table, at the index `s` (level 9). -/
def posBody : LProg :=
  .bind .div (V 9) (V 0) (.bind .lt (V 10) (V 2) (.bind .mul (V 11) (V 0) (.ite (V 12)
    (.bind .mod (V 9) (V 0) (.bind .lt (V 13) (V 1) (.ite (V 14)
      (.bind .mul (V 1) (V 10) (.bind .add (V 13) (V 15) (.bind .add (V 6) (V 16)
        (.hget (V 17) (.out (V 18))))))
      (.bind .sub (V 0) (V 1) (.bind .mul (V 10) (V 15) (.bind .sub (V 13) (V 1)
        (.bind .add (V 16) (V 17) (.bind .add (V 7) (V 18) (.hget (V 19) (.out (V 20)))))))))))
    (.bind .mul (V 2) (V 0) (.bind .sub (V 9) (V 13) (.bind .lt (V 14) (V 3) (.ite (V 15)
      (.bind .add (V 8) (V 14) (.hget (V 16) (.out (V 17))))
      (.out (V 5)))))))))

/-- **The wire map below `N`.** -/
def posP : LProg := .loop (V 4) posBody

section Tables

variable {Wd K n G : ℕ} (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ)

/-- The data table. -/
def tD : List ℤ := encL (List.ofFn fun d : Fin (n * K) => f (.inl d))

/-- The padding table, row by row. -/
def tP : List ℤ := encL ((List.finRange n).flatMap fun i =>
  (List.finRange (Wd - K)).map fun j => f (.inr (.inl (i, j))))

/-- The work table. -/
def tW : List ℤ := encL (List.ofFn fun g : Fin G => f (.inr (.inr g)))

theorem length_tD : (tD f).length = n * K := by simp [tD, encL]

theorem length_tW : (tW f).length = G := by simp [tW, encL]

theorem tP_eq : tP f = (List.finRange n).flatMap fun i =>
    (List.finRange (Wd - K)).map fun j => ((f (.inr (.inl (i, j))) : ℕ) : ℤ) := by
  simp [tP, encL, List.map_flatMap, Function.comp_def]

theorem length_tP : (tP f).length = n * (Wd - K) := by
  rw [tP_eq, length_flatMap_w _ (Wd - K) (by simp)]
  simp [Nat.mul_comm]

theorem getD_tD {d : ℕ} (hd : d < n * K) : (tD f).getD d 0 = ((f (.inl ⟨d, hd⟩) : ℕ) : ℤ) := by
  rw [tD, getD_encL _ (by simpa using hd), getD_ofFn _ hd]

theorem getD_tW {g : ℕ} (hg : g < G) : (tW f).getD g 0 = ((f (.inr (.inr ⟨g, hg⟩)) : ℕ) : ℤ) := by
  rw [tW, getD_encL _ (by simpa using hg), getD_ofFn _ hg]

theorem getD_tP {i j : ℕ} (hi : i < n) (hj : j < Wd - K) :
    (tP f).getD (i * (Wd - K) + j) 0 = ((f (.inr (.inl (⟨i, hi⟩, ⟨j, hj⟩))) : ℕ) : ℤ) := by
  rw [tP_eq, show i * (Wd - K) + j = (Wd - K) * i + j by ring,
    getD_flatMap_w _ (Wd - K) (by simp) _ ⟨0, by omega⟩ i j (by simpa using hi) hj]
  simp [List.getD_eq_getElem?_getD, hi, hj]

end Tables

section Body

variable {Wd K n G : ℕ} (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ) (dflt N aD aP aW : ℕ)
  {m : Mem}

/-- The environment of one entry. -/
def posEnv (s : ℕ) : List ℤ := [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ), (N : ℤ), (dflt : ℤ), (aD : ℤ),
  (aP : ℤ), (aW : ℤ), (s : ℤ)]

/-- What one entry does. -/
def PosSpec (s : ℕ) (m : Mem) : Prop :=
  posBody.run (posEnv (Wd := Wd) (K := K) (n := n) (G := G) dflt N aD aP aW s) m =
      ⟨m.buf ++ [((lwordPos Wd K f dflt s : ℕ) : ℤ)], m.heap⟩ ∧
    posBody.work (posEnv (Wd := Wd) (K := K) (n := n) (G := G) dflt N aD aP aW s) m ≤ 30 ∧
    ∀ Z, 1 ≤ Z → s < 2 ^ Z → Wd < 2 ^ Z → m.heap.length < 2 ^ Z → m.buf.length + 1 < 2 ^ Z →
      posBody.Fits Z (posEnv (Wd := Wd) (K := K) (n := n) (G := G) dflt N aD aP aW s) m

attribute [local simp] posBody posEnv LProg.run LProg.work LProg.Fits Atom.ev Op.app List.cons_append
  List.nil_append List.getD_cons_succ List.getD_cons_zero Int.natAbs_mul Int.natAbs_natCast

theorem one_lt_two_pow' : type_of% @_root_.LinearQuerySynthesis.Gen.one_lt_two_pow :=
  @_root_.LinearQuerySynthesis.Gen.one_lt_two_pow

theorem ite01_natAbs (c : Prop) [Decidable c] : (if c then (1 : ℤ) else 0).natAbs ≤ 1 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.DecC.natAbs_ite, *]


/-- Close the bit bounds: split the conjunction, then each conjunct by `omega` (absolute values
through `natAbs_lt'`). -/
macro "fits_close" : tactic => `(tactic| (repeat' apply And.intro) <;>
  first | assumption | exact natAbs_lt' (by omega) (by push_cast; omega) | omega)

/-- The work wires (`Wd = 0`, or `s / Wd ≥ n`). -/
theorem posSpec_work (hW : HeapAt m aW (tW f)) (s : ℕ) (hs : Wd = 0 ∨ n ≤ s / Wd) :
    PosSpec f dflt N aD aP aW s m := by
  have hnW : n * Wd ≤ s := by
    rcases hs with h | h
    · simp [h]
    · calc n * Wd ≤ s / Wd * Wd := Nat.mul_le_mul_right _ h
        _ ≤ s := Nat.div_mul_le_self s Wd
  have hqle : s / Wd ≤ s := Nat.div_le_self s Wd
  obtain ⟨q, hqd⟩ : ∃ q, s / Wd = q := ⟨_, rfl⟩
  have hq : (s : ℤ) / (Wd : ℤ) = (q : ℤ) := by rw [← hqd]; exact (Int.natCast_div s Wd).symm
  rw [hqd] at hqle hs
  have hc : (q < n ∧ ¬ Wd = 0) ↔ False := iff_false_intro (by omega)
  obtain ⟨nw, hnw⟩ : ∃ nw, n * Wd = nw := ⟨_, rfl⟩
  have enw : (n : ℤ) * (Wd : ℤ) = (nw : ℤ) := by rw [← hnw]; push_cast; ring
  rw [hnw] at hnW
  have h2 := ite01_natAbs ((q : ℤ) < (n : ℤ))
  by_cases hg : s - nw < G
  · have hr := HeapAt.read hW (j := s - nw) (by rw [length_tW]; exact hg)
    rw [getD_tW f hg] at hr
    have e3 : ((aW : ℤ) + ((s : ℤ) - (nw : ℤ))).toNat = aW + (s - nw) := by omega
    have hlw : lwordPos Wd K f dflt s = f (.inr (.inr ⟨s - nw, hg⟩)) := by
      subst hnw; exact lwordPos_work f dflt (by omega) hg
    have e4 : ((s : ℤ) - (nw : ℤ) < (G : ℤ)) := by omega
    refine ⟨?_, ?_, fun Z hZ hsZ hWZ hH hB => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, hq, hc, enw, e3, e4, hr.2, hlw]
    · simp [hq, hc, enw, e4]
    · have h1 := one_lt_two_pow' hZ
      simp [-List.getD_eq_getElem?_getD, hq, hc, enw, e3, e4]
      fits_close
  · have hlw : lwordPos Wd K f dflt s = dflt := by
      subst hnw; rw [lwordPos, dite_eq_right (by omega), dite_eq_right hg]
    have e4 : ¬ ((s : ℤ) - (nw : ℤ) < (G : ℤ)) := by omega
    refine ⟨?_, ?_, fun Z hZ hsZ hWZ hH hB => ?_⟩
    · simp [hq, hc, enw, e4, hlw]
    · simp [hq, hc, enw, e4]
    · have h1 := one_lt_two_pow' hZ
      simp [hq, hc, enw, e4]
      fits_close

/-- The data wires (`s / Wd < n`, `s % Wd < K`). -/
theorem posSpec_data (hD : HeapAt m aD (tD f)) (s : ℕ) (hW0 : 0 < Wd) (hs : s / Wd < n)
    (hK : s % Wd < K) : PosSpec f dflt N aD aP aW s m := by
  have hsn : s < n * Wd := by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hW0).1 hs
  have hqle : s / Wd ≤ s := Nat.div_le_self s Wd
  have hrle : s % Wd ≤ s := Nat.mod_le s Wd
  obtain ⟨q, hqd⟩ : ∃ q, s / Wd = q := ⟨_, rfl⟩
  obtain ⟨r, hrd'⟩ : ∃ r, s % Wd = r := ⟨_, rfl⟩
  have hq : (s : ℤ) / (Wd : ℤ) = (q : ℤ) := by rw [← hqd]; exact (Int.natCast_div s Wd).symm
  have hr : (s : ℤ) % (Wd : ℤ) = (r : ℤ) := by rw [← hrd']; exact (Int.natCast_mod s Wd).symm
  obtain ⟨t, htd⟩ : ∃ t, K * q = t := ⟨_, rfl⟩
  have hd : r + t < n * K := by
    have : K * (q + 1) ≤ K * n := Nat.mul_le_mul_left K (by omega)
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm n K]; omega
  have hlw : lwordPos Wd K f dflt s = f (.inl ⟨r + t, hd⟩) := by
    subst hqd hrd' htd; rw [lwordPos, dite_eq_left hsn, dite_eq_left hK]
  rw [hqd] at hqle hs
  rw [hrd'] at hrle hK
  have hrd := HeapAt.read hD (j := r + t) (by rw [length_tD]; exact hd)
  rw [getD_tD f hd] at hrd
  have hW0' : Wd ≠ 0 := hW0.ne'
  have e2 : (r : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have eKq : (K : ℤ) * (q : ℤ) = (t : ℤ) := by rw [← htd]; push_cast; ring
  have e3 : ((aD : ℤ) + ((r : ℤ) + (t : ℤ))).toNat = aD + (r + t) := by omega
  have h2 := ite01_natAbs ((q : ℤ) < (n : ℤ))
  have h3 := ite01_natAbs ((r : ℤ) < (K : ℤ))
  have hHl := hrd.1
  refine ⟨?_, ?_, fun Z hZ hsZ hWZ hH hB => ?_⟩
  · simp [-List.getD_eq_getElem?_getD, hq, hr, hs, hW0', e2, eKq, e3, hrd.2, hlw]
  · simp [hq, hr, hs, hW0', e2]
  · have h1 := one_lt_two_pow' hZ
    simp [-List.getD_eq_getElem?_getD, hq, hr, hs, hW0', e2, eKq, e3]
    fits_close

/-- The padding wires (`s / Wd < n`, `s % Wd ≥ K`). -/
theorem posSpec_pad (hP : HeapAt m aP (tP f)) (s : ℕ) (hW0 : 0 < Wd) (hs : s / Wd < n)
    (hK : ¬ s % Wd < K) : PosSpec f dflt N aD aP aW s m := by
  have hsn : s < n * Wd := by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hW0).1 hs
  have hqle : s / Wd ≤ s := Nat.div_le_self s Wd
  have hrle : s % Wd ≤ s := Nat.mod_le s Wd
  have hrW : s % Wd < Wd := Nat.mod_lt s hW0
  have hj : s % Wd - K < Wd - K := by omega
  obtain ⟨q, hqd⟩ : ∃ q, s / Wd = q := ⟨_, rfl⟩
  obtain ⟨r, hrd'⟩ : ∃ r, s % Wd = r := ⟨_, rfl⟩
  have hq : (s : ℤ) / (Wd : ℤ) = (q : ℤ) := by rw [← hqd]; exact (Int.natCast_div s Wd).symm
  have hr : (s : ℤ) % (Wd : ℤ) = (r : ℤ) := by rw [← hrd']; exact (Int.natCast_mod s Wd).symm
  have hlw : lwordPos Wd K f dflt s = f (.inr (.inl (⟨q, hqd ▸ hs⟩, ⟨r - K, hrd' ▸ hj⟩))) := by
    subst hqd hrd'; rw [lwordPos, dite_eq_left hsn, dite_eq_right hK]
  rw [hqd] at hqle hs
  rw [hrd'] at hrle hK hrW hj
  obtain ⟨wk, hwk⟩ : ∃ wk, Wd - K = wk := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, q * wk = u := ⟨_, rfl⟩
  have hidx : u + (r - K) < n * wk := by
    have : (q + 1) * wk ≤ n * wk := Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at this; omega
  have hrd := HeapAt.read hP (j := u + (r - K)) (by rw [length_tP, hwk]; exact hidx)
  rw [← hu, ← hwk, getD_tP f hs hj] at hrd
  have hW0' : Wd ≠ 0 := hW0.ne'
  have e2 : ¬ (r : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have ewk : (Wd : ℤ) - (K : ℤ) = (wk : ℤ) := by omega
  have eu : (q : ℤ) * (wk : ℤ) = (u : ℤ) := by rw [← hu]; push_cast; ring
  have e3 : ((aP : ℤ) + ((u : ℤ) + ((r : ℤ) - (K : ℤ)))).toNat = aP + (q * (Wd - K) + (r - K)) := by
    rw [← hwk] at hu; omega
  have h2 := ite01_natAbs ((q : ℤ) < (n : ℤ))
  have h3 := ite01_natAbs ((r : ℤ) < (K : ℤ))
  have hHl := hrd.1
  rw [hwk, hu] at hHl
  refine ⟨?_, ?_, fun Z hZ hsZ hWZ hH hB => ?_⟩
  · simp [-List.getD_eq_getElem?_getD, hq, hr, hs, hW0', e2, ewk, eu, e3, hrd.2, hlw]
  · simp [hq, hr, hs, hW0', e2]
  · have h1 := one_lt_two_pow' hZ
    simp [-List.getD_eq_getElem?_getD, hq, hr, hs, hW0', e2, ewk, eu, e3]
    fits_close

/-- **One entry.** -/
theorem posSpec (hD : HeapAt m aD (tD f)) (hP : HeapAt m aP (tP f)) (hW : HeapAt m aW (tW f))
    (s : ℕ) : PosSpec f dflt N aD aP aW s m := by
  rcases Nat.eq_zero_or_pos Wd with h0 | h0
  · exact posSpec_work f dflt N aD aP aW hW s (Or.inl h0)
  by_cases hs : s / Wd < n
  · by_cases hK : s % Wd < K
    · exact posSpec_data f dflt N aD aP aW hD s h0 hs hK
    · exact posSpec_pad f dflt N aD aP aW hP s h0 hs hK
  · exact posSpec_work f dflt N aD aP aW hW s (Or.inr (Nat.not_lt.1 hs))

end Body

section Loop

variable {Wd K n G : ℕ} (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ) (dflt N aD aP aW : ℕ)

/-- The tables on the heap. -/
def PosHeap (m : Mem) : Prop := HeapAt m aD (tD f) ∧ HeapAt m aP (tP f) ∧ HeapAt m aW (tW f)

/-- The parameters of the loop. -/
def posPar : List ℤ := [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ), (N : ℤ), (dflt : ℤ), (aD : ℤ), (aP : ℤ), (aW : ℤ)]

theorem posPar_snoc (s : ℕ) :
    posPar (Wd := Wd) (K := K) (n := n) (G := G) dflt N aD aP aW ++ [(s : ℤ)] =
      posEnv (Wd := Wd) (K := K) (n := n) (G := G) dflt N aD aP aW s := rfl

theorem posBody_ws : posBody.WS 10 := by simp [posBody, LProg.WS, Atom.WS]

theorem posBody_lmax : posBody.lmax = 0 := by simp [posBody, LProg.lmax, Atom.lmax]

/-- **One entry, as a twin.** -/
theorem posBody_twin : IsTwin posBody 10
    (fun ys m => (∃ s : ℕ, ys = posEnv (Wd := Wd) (K := K) (n := n) (G := G) dflt N aD aP aW s) ∧
      PosHeap f aD aP aW m)
    (fun ys _ => [((lwordPos Wd K f dflt (ys.getD 9 0).toNat : ℕ) : ℤ)]) (fun _ => 30) (fun _ => 1) := by
  refine isTwin_of posBody_ws ?_ ?_ ?_ (fun _ => by rw [posBody_lmax]; exact Nat.zero_le _)
  · rintro ys m - ⟨⟨s, rfl⟩, hD, hP, hW⟩
    rw [(posSpec f dflt N aD aP aW hD hP hW s).1]
    simp [posEnv]
  · rintro ys m - ⟨⟨s, rfl⟩, hD, hP, hW⟩
    exact (posSpec f dflt N aD aP aW hD hP hW s).2.1
  · rintro Z ys m - ⟨⟨s, rfl⟩, hD, hP, hW⟩ hZ hE - h1 h2
    have hs := hE (s : ℤ) (by simp [posEnv])
    have hWd := hE (Wd : ℤ) (by simp [posEnv])
    simp only [Int.natAbs_natCast] at hs hWd
    exact (posSpec f dflt N aD aP aW hD hP hW s).2.2 Z hZ hs hWd (by omega) (by omega)

/-- **The wire map below `N`**, explicit constants. -/
theorem lwordPos_twinX : IsTwin posP 9
    (fun ys m => ys = posPar (Wd := Wd) (K := K) (n := n) (G := G) dflt N aD aP aW ∧ PosHeap f aD aP aW m)
    (fun _ _ => tbl N (lwordPos Wd K f dflt)) (fun _ => 32 * (N + 1)) (fun _ => 1) := by
  have h := IsTwin.loop (posBody_twin f dflt N aD aP aW) (V 4) (by simp [Atom.WS]) (fun _ => N) (fun _ => 30)
    (pre := fun ys m => ys = posPar (Wd := Wd) (K := K) (n := n) (G := G) dflt N aD aP aW ∧
      PosHeap f aD aP aW m)
    (by rintro xs m - ⟨rfl, -⟩; simp [posPar, Atom.ev])
    (by rintro xs m i - ⟨rfl, hH⟩ -; exact ⟨⟨i, posPar_snoc dflt N aD aP aW i⟩, hH⟩)
    (by
      rintro xs m i - ⟨rfl, hD, hP, hW⟩ -
      exact ⟨rfl, HeapAt.run' hD _ _, HeapAt.run' hP _ _, HeapAt.run' hW _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 1) (fun _ _ _ _ _ _ => le_refl _)
  refine h.mono (fun _ _ _ hp => hp) ?_ (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  rintro xs m - ⟨rfl, -⟩
  simp only [tbl, encL, posPar, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    Int.toNat_natCast]
  generalize List.range N = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

end Loop

/--  **The wire map of a compiled program with word inputs**. -/
theorem lwordPos_twin : ∃ (T : LProg) (C : ℕ), ∀ (Wd K n G N : ℕ)
    (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ) (dflt aD aP aW : ℕ),
    IsTwin T 9 (fun ys m => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ), (N : ℤ), (dflt : ℤ), (aD : ℤ),
        (aP : ℤ), (aW : ℤ)] ∧
        HeapAt m aD (encL (List.ofFn fun d : Fin (n * K) => f (.inl d))) ∧
        HeapAt m aP (encL ((List.finRange n).flatMap fun i =>
          (List.finRange (Wd - K)).map fun j => f (.inr (.inl (i, j))))) ∧
        HeapAt m aW (encL (List.ofFn fun g : Fin G => f (.inr (.inr g)))))
      (fun _ _ => tbl N (lwordPos Wd K f dflt))
      (fun _ => C * (N + 1)) (fun _ => C) :=
  ⟨posP, 32, fun _ _ _ _ N f dflt aD aP aW =>
    (lwordPos_twinX f dflt N aD aP aW).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
      (fun _ => le_refl _) (fun _ => by norm_num)⟩


end TW9

end TwinLX

end LinearQuerySynthesis

