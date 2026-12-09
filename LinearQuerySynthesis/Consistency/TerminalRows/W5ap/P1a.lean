import LinearQuerySynthesis.Consistency.TerminalRows.W5ap.P1
set_option autoImplicit false

/-!
`p1a_pt`: at `termArgs`-shaped arguments `[d, L, Q, K₁, K₂, prec, Bbits, e, W]`, `p1a` computes
`base₀`, `2^K₁`, `2^K₂` (two tables `2^i` on the heap), `colD`, `d + L`, `labD` (`mk1`) and calls `p1b`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PreTwin

open IBC IBC.LP IBC.LP.TW5 GuardTwin TermTwin.FR TwinRC

macro "avTa" : tactic => `(tactic| (simp only [argVals, List.map_cons, List.map_nil, Atom.ev,
  List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, In1.L1b, mk1] <;> rfl))

theorem p1a_pt (TM : LProg) (S : Subs) (d L Q k1 k2 pr Bb e W BF : ℕ) {o : List ℤ} {Wn : ℕ}
    (h1b : PT (p1b TM S) (mk1 d L Q k1 k2 pr Bb e W).L1b (fun _ => True) o Wn BF)
    (hd : 1 ≤ d) (hQ1 : 1 ≤ Q) (hk1 : k1 + 1 ≤ BF) (hk2 : k2 + 1 ≤ BF)
    (hV : W + W + 2 + (d * d * (e + 4) + d * d * (e + 4)) + d * 2 * 2 * (2 ^ k1 * (2 ^ k2 * 2 ^ k1) * Q) +
      Q * (2 ^ k2 * 2 ^ k1) + d + L + e + 4 < 2 ^ BF) :
    PT (p1a TM S) [(d : ℤ), (L : ℤ), (Q : ℤ), (k1 : ℤ), (k2 : ℤ), (pr : ℤ), (Bb : ℤ), (e : ℤ), (W : ℤ)]
      (fun _ => True) o (Wn + 100 + 8 * k1 + 8 * k2) BF := by
  have hA : 1 ≤ 2 ^ k1 := Nat.one_le_two_pow
  have hB : 1 ≤ 2 ^ k2 := Nat.one_le_two_pow
  have f1 : d * d ≤ d * d * (e + 4) := Nat.le_mul_of_pos_right _ (by omega)
  have f2 : 2 ^ k1 ≤ 2 ^ k2 * 2 ^ k1 := Nat.le_mul_of_pos_left _ (by omega)
  have f3 : 2 ^ k2 ≤ 2 ^ k2 * 2 ^ k1 := Nat.le_mul_of_pos_right _ (by omega)
  have f4 : 2 ^ k2 * 2 ^ k1 ≤ 2 ^ k1 * (2 ^ k2 * 2 ^ k1) := Nat.le_mul_of_pos_left _ (by omega)
  have f5 : 2 ^ k1 * (2 ^ k2 * 2 ^ k1) ≤ 2 ^ k1 * (2 ^ k2 * 2 ^ k1) * Q := Nat.le_mul_of_pos_right _ (by omega)
  have f6 : 2 ^ k1 * (2 ^ k2 * 2 ^ k1) * Q ≤ d * 2 * 2 * (2 ^ k1 * (2 ^ k2 * 2 ^ k1) * Q) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have f7 : d * 2 * 2 ≤ d * 2 * 2 * (2 ^ k1 * (2 ^ k2 * 2 ^ k1) * Q) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have f8 : 2 ^ k2 * 2 ^ k1 ≤ Q * (2 ^ k2 * 2 ^ k1) := Nat.le_mul_of_pos_left _ (by omega)
  have hvB : ∀ x : ℕ, x ≤ W + W + 2 + (d * d * (e + 4) + d * d * (e + 4)) +
      d * 2 * 2 * (2 ^ k1 * (2 ^ k2 * 2 ^ k1) * Q) + Q * (2 ^ k2 * 2 ^ k1) + d + L + e + 4 → ∀ Z, BF ≤ Z →
      ((x : ℕ) : ℤ).natAbs < 2 ^ Z := fun x hx Z hZ => natAbs_le_lt hx hV hZ
  have hpow : ∀ K Z, K + 1 ≤ Z → ∀ i < K,
      (((2 ^ (i + 1) : ℕ) : ℤ)).natAbs < 2 ^ Z := fun K Z hZ i hi => by
    simp only [Int.natAbs_natCast]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold p1a
  apply pt_of_ex
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · exact
    pt_bindK 9 (by lenT) .add (.var 7) (.lit 4) (by wsT) (by wsT) (x := ((e + 4 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 10 (by lenT) .add (.var 8) (.var 8) (by wsT) (by wsT) (x := ((W + W : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 11 (by lenT) .mul (.var 0) (.var 0) (by wsT) (by wsT) (x := ((d * d : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 12 (by lenT) .mul (.var 11) (.var 9) (by wsT) (by wsT) (x := ((d * d * (e + 4) : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 13 (by lenT) .add (.var 12) (.var 12) (by wsT) (by wsT)
      (x := ((d * d * (e + 4) + d * d * (e + 4) : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 14 (by lenT) .add (.var 10) (.lit 2) (by wsT) (by wsT) (x := ((W + W + 2 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 15 (by lenT) .add (.var 14) (.var 13) (by wsT) (by wsT)
      (x := ((W + W + 2 + (d * d * (e + 4) + d * d * (e + 4)) : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_mono (B' := BF) (pt_tab (o := .mul) (v := 2) (x0 := .lit 1) (c := .var 3) (k := 16) (by lenT) hs_true
      trivial (by simp [Atom.WS]) rfl (fun i => ((2 ^ i : ℕ) : ℤ)) (K := k1) (by ev_simp)
      (by simp [Atom.ev]) (fun i => by simp only [Op.app]; push_cast; ring) (Bt := k1 + 1)
      (fun Z hZ _ i hi => hpow k1 Z hZ i hi) (fun h1 =>
    pt_bindK 17 (by lenT) .add (.var 16) (.var 3) (by wsT) (by wsT) (x := ((h1 + k1 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m _ _ hM hq => by
        have := tab_lt hq.2 (le_refl k1); have := hM.2.2.2
        simp only [Int.natAbs_natCast]; omega) (
    pt_hgetK 18 (by lenT) (.var 17) (by wsT) (x := ((2 ^ k1 : ℕ) : ℤ))
      (fun m hq => by ev_simp; exact tab_get hq.2 (le_refl k1))
      (fun m hq => by ev_simp; exact tab_lt hq.2 (le_refl k1)) (
    pt_mono (B' := BF) (pt_tab (o := .mul) (v := 2) (x0 := .lit 1) (c := .var 4) (k := 19) (by lenT)
      (hs_and hs_true (hs_heapAt _ _))
      trivial (by simp [Atom.WS]) rfl (fun i => ((2 ^ i : ℕ) : ℤ)) (K := k2) (by ev_simp)
      (by simp [Atom.ev]) (fun i => by simp only [Op.app]; push_cast; ring) (Bt := k2 + 1)
      (fun Z hZ _ i hi => hpow k2 Z hZ i hi) (fun h2 =>
    pt_bindK 20 (by lenT) .add (.var 19) (.var 4) (by wsT) (by wsT) (x := ((h2 + k2 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m _ _ hM hq => by
        have := tab_lt hq.2 (le_refl k2); have := hM.2.2.2
        simp only [Int.natAbs_natCast]; omega) (
    pt_hgetK 21 (by lenT) (.var 20) (by wsT) (x := ((2 ^ k2 : ℕ) : ℤ))
      (fun m hq => by ev_simp; exact tab_get hq.2 (le_refl k2))
      (fun m hq => by ev_simp; exact tab_lt hq.2 (le_refl k2)) (
    pt_bindK 22 (by lenT) .mul (.var 21) (.var 18) (by wsT) (by wsT) (x := ((2 ^ k2 * 2 ^ k1 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 23 (by lenT) .mul (.var 18) (.var 22) (by wsT) (by wsT)
      (x := ((2 ^ k1 * (2 ^ k2 * 2 ^ k1) : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 24 (by lenT) .mul (.var 23) (.var 2) (by wsT) (by wsT)
      (x := ((2 ^ k1 * (2 ^ k2 * 2 ^ k1) * Q : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 25 (by lenT) .mul (.var 0) (.lit 2) (by wsT) (by wsT) (x := ((d * 2 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 26 (by lenT) .mul (.var 25) (.lit 2) (by wsT) (by wsT) (x := ((d * 2 * 2 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 27 (by lenT) .mul (.var 26) (.var 24) (by wsT) (by wsT)
      (x := ((d * 2 * 2 * (2 ^ k1 * (2 ^ k2 * 2 ^ k1) * Q) : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 28 (by lenT) .add (.var 0) (.var 1) (by wsT) (by wsT) (x := ((d + L : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 29 (by lenT) .mul (.var 2) (.var 22) (by wsT) (by wsT) (x := ((Q * (2 ^ k2 * 2 ^ k1) : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_callK 30 (by lenT) h1b
      [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 15,
        .var 18, .var 27, .var 28, .var 29] rfl (by simp [Atom.WS])
      (by avTa) (fun _ _ => trivial) le_rfl (by simp [argsLmax, Atom.lmax])))))))))))))
      le_rfl (by simp [Atom.lmax]; omega))))) le_rfl (by simp [Atom.lmax]; omega))))))))
  · linarith only []

end PreTwin

end RandomSubcubic

end LinearQuerySynthesis
