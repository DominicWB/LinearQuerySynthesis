import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.BitsT
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.PureE

set_option autoImplicit false

/-!
`lev_twin`: over `[h]`, the twin `levP k r` writes the pairs `(k^H, count k r H)` for `H ≤ h`
(`pf (levPairs k r h)`), each from the previous pair read back from the output.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit

/-- The pairs `(k^H, count k r H)`, `H ≤ h`. -/
def levPairs (k r h : ℕ) : List (ℤ × ℤ) :=
  (List.range (h + 1)).map fun H => (((k ^ H : ℕ) : ℤ), ((count k r H : ℕ) : ℤ))

/-- One level at `[h, h + 1, H]`. -/
def levB (k r : ℕ) : LProg :=
  .bind .eq (.var 2) (.lit 0) <|
  .ite (.var 3) (.seq (.out (.lit 1)) (.out (.lit 1)))
    (.blen <| .bind .sub (.var 4) (.lit 2) <| .bget (.var 5) <| .bind .sub (.var 4) (.lit 1) <| .bget (.var 7) <|
      .bind .mul (.lit k) (.var 6) <| .bind .mul (.var 6) (.var 6) <| .bind .mul (.lit (2 * r)) (.var 10) <|
      .bind .mul (.lit r) (.var 8) <| .bind .mul (.var 9) (.var 9) <| .bind .add (.var 11) (.var 12) <|
      .bind .add (.var 14) (.var 13) <| .seq (.out (.var 9)) (.out (.var 15)))

/-- **The level table** over `[h]`. -/
def levP (k r : ℕ) : LProg := .bind .add (.var 0) (.lit 1) (.loop (.var 1) (levB k r))

theorem count_mono {k r : ℕ} (hr : 0 < r) : ∀ H, count k r H ≤ count k r (H + 1) := by
  intro H; simp only [count]; nlinarith

theorem count_le {k r : ℕ} (hr : 0 < r) {H h : ℕ} (hH : H ≤ h) : count k r H ≤ count k r h := by
  induction h with
  | zero => rw [Nat.le_zero.mp hH]
  | succ h ih =>
    rcases Nat.lt_or_ge H (h + 1) with h1 | h1
    · exact (ih (by omega)).trans (count_mono hr h)
    · rw [show H = h + 1 by omega]

theorem cells_le_count {k r : ℕ} : ∀ H, cells k H ≤ count k r H
  | 0 => by simp [cells, count]
  | H + 1 => by simp only [count]; omega

theorem pow_le_cells {k : ℕ} (hk : 0 < k) (H : ℕ) : k ^ H ≤ cells k H := by
  unfold cells; exact Nat.le_mul_of_pos_right _ (pow_pos hk H)

/-- The pair of level `H`. -/
def levPair (k r H : ℕ) : ℤ × ℤ := (((k ^ H : ℕ) : ℤ), ((count k r H : ℕ) : ℤ))

theorem levPairs_eq (k r h : ℕ) : levPairs k r h = (List.range (h + 1)).map (levPair k r) := rfl

/-- The fit width of the level table. -/
def levB' (k r h : ℕ) : ℕ := (count k r h + cells k h + k + 2 * r + 2).size + k + 2 * r + 2

theorem levB_twin (k r h : ℕ) (hk : 0 < k) (hr : 0 < r) :
    IsTwin (levB k r) (2 + 1)
      (fun ys m => ∃ (H : ℕ) (pfx : List ℤ), ys = [(h : ℤ), ((h + 1 : ℕ) : ℤ), (H : ℤ)] ∧ H < h + 1 ∧
        m.buf = pfx ++ pf ((List.range H).map (levPair k r)))
      (fun ys _ => pf [levPair k r (ys.getD 2 0).toNat]) (fun _ => 30) (fun _ => levB' k r h) := by
  have hcap : ∀ Z, levB' k r h ≤ Z → count k r h + cells k h + k + 2 * r + 2 < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold levB' at hZ; omega))
  refine TW5.ofFits (by simp [levB, LProg.WS, Atom.WS]) ?_ ?_ ?_ ?_
  · rintro ys m - ⟨H, pfx, rfl, hH, hbuf⟩
    rcases H with _ | H
    · simp [levB, LProg.run, Atom.ev, pf, levPair, count]
    · have hlen : m.buf.length = pfx.length + 2 * (H + 1) := by
        rw [hbuf, List.length_append, pf_length]; simp
      have g := pf_getD ((List.range (H + 1)).map (levPair k r)) H (by simp)
      have e2 : ((m.buf.length : ℤ) - 2).toNat = pfx.length + 2 * H := by rw [hlen]; omega
      have e1 : m.buf.length - 1 = pfx.length + (2 * H + 1) := by rw [hlen]; omega
      have e0 : (H : ℤ) + 1 ≠ 0 := by omega
      have r2 : m.buf[pfx.length + 2 * H]?.getD 0 = ((k ^ H : ℕ) : ℤ) := by
        rw [← List.getD_eq_getElem?_getD, hbuf, getD_app_right, g.1]; simp [levPair]
      have r1 : m.buf[pfx.length + (2 * H + 1)]?.getD 0 = ((count k r H : ℕ) : ℤ) := by
        rw [← List.getD_eq_getElem?_getD, hbuf, getD_app_right, g.2]; simp [levPair]
      simp [levB, LProg.run, Atom.ev, e0, e1, e2, r1, r2, pf, levPair, count, cells, pow_succ]
      constructor <;> ring
  · rintro ys m - -
    simp only [levB, LProg.work]
    split_ifs <;> simp
  · rintro Z ys m - ⟨H, pfx, rfl, hH, hbuf⟩ hB _ hM h1 _
    have hZ := hcap Z hB
    have hLZ := hM.2.2.1
    rcases H with _ | H
    · have : 1 < 2 ^ Z := by omega
      simp [levB, LProg.Fits, LProg.run, Atom.ev]
      exact ⟨by rintro rfl; simp at this, by omega, by omega⟩
    · have hlen : m.buf.length = pfx.length + 2 * (H + 1) := by
        rw [hbuf, List.length_append, pf_length]; simp
      have g := pf_getD ((List.range (H + 1)).map (levPair k r)) H (by simp)
      have e2 : ((m.buf.length : ℤ) - 2).toNat = pfx.length + 2 * H := by rw [hlen]; omega
      have e1 : m.buf.length - 1 = pfx.length + (2 * H + 1) := by rw [hlen]; omega
      have e0 : (H : ℤ) + 1 ≠ 0 := by omega
      have r2 : m.buf[pfx.length + 2 * H]?.getD 0 = ((k ^ H : ℕ) : ℤ) := by
        rw [← List.getD_eq_getElem?_getD, hbuf, getD_app_right, g.1]; simp [levPair]
      have r1 : m.buf[pfx.length + (2 * H + 1)]?.getD 0 = ((count k r H : ℕ) : ℤ) := by
        rw [← List.getD_eq_getElem?_getD, hbuf, getD_app_right, g.2]; simp [levPair]
      simp [levB, LProg.Fits, LProg.run, Atom.ev, e0, e1, e2, r1, r2]
      have c1 := count_le (k := k) hr (show H ≤ h by omega)
      have c2 := count_le (k := k) hr (show H + 1 ≤ h by omega)
      have c3 := cells_le_count (k := k) (r := r) H
      have c4 := cells_le_count (k := k) (r := r) (H + 1)
      have c5 : count k r (H + 1) = 2 * r * (k ^ H * k ^ H) + r * count k r H + k * k ^ H * (k * k ^ H) := by
        simp only [count, cells, pow_succ]; ring
      have c6 : cells k (H + 1) = k * k ^ H * (k * k ^ H) := by simp only [cells, pow_succ]; ring
      have c7 : k * k ^ H ≤ cells k (H + 1) := by rw [← pow_succ']; exact pow_le_cells hk _
      unfold cells at c3
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩ <;>
        (norm_cast; omega)
  · intro _
    simp [levB, LProg.lmax, Atom.lmax, levB']
    omega

theorem count_ge {k r : ℕ} (hk : 0 < k) (hr : 0 < r) : ∀ h, h + 1 ≤ count k r h
  | 0 => by simp [count]
  | h + 1 => by
    have := count_ge hk hr h
    have : 0 < cells k (h + 1) := Nat.mul_pos (pow_pos hk _) (pow_pos hk _)
    simp only [count]; nlinarith

/-- **The level table.** -/
theorem lev_twin (k r h : ℕ) (hk : 0 < k) (hr : 0 < r) :
    IsTwin (levP k r) 1 (fun xs _ => xs = [(h : ℤ)]) (fun _ _ => pf (levPairs k r h))
      (fun _ => 32 * (h + 1) + 3) (fun _ => levB' k r h) := by
  have hb := levB_twin k r h hk hr
  have hl := TW5.loop (k := 2) (.var 1) (by simp [Atom.WS]) hb
    (pre := fun xs' _ => xs' = [(h : ℤ), ((h + 1 : ℕ) : ℤ)])
    (out := fun _ _ => pf (levPairs k r h))
    (W := fun _ => 32 * (h + 1) + 2) (B := fun _ => levB' k r h)
    (fun _ m i m' => ∃ pfx, m'.buf = pfx ++ pf ((List.range i).map (levPair k r)))
    (fun _ i => pf [levPair k r i])
    (fun _ m _ _ => ⟨m.buf, by simp [pf]⟩)
    (by
      rintro xs m i m' - rfl hi ⟨pfx, hbuf⟩
      simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi
      have hpre : ∃ (H : ℕ) (pfx : List ℤ), [(h : ℤ), ((h + 1 : ℕ) : ℤ)] ++ [(i : ℤ)] =
          [(h : ℤ), ((h + 1 : ℕ) : ℤ), (H : ℤ)] ∧ H < h + 1 ∧ m'.buf = pfx ++ pf ((List.range H).map (levPair k r)) :=
        ⟨i, pfx, rfl, hi, hbuf⟩
      refine ⟨hpre, by simp, pfx, ?_⟩
      rw [hb.run _ _ (by simp) hpre, hbuf]
      simp [List.range_succ, pf_append])
    (by
      rintro xs m - rfl
      simp [levPairs_eq, pf, List.flatMap_map, Atom.ev])
    (by
      rintro xs m - rfl
      simp [Atom.ev]
      ring_nf; omega)
    (fun _ _ _ _ _ _ => le_refl _) rfl
  have hw := TW5.bind (k := 1) .add (.var 0) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) hl
    (pre := fun xs _ => xs = [(h : ℤ)]) (out := fun _ _ => pf (levPairs k r h))
    (W := fun _ => 32 * (h + 1) + 3) (B := fun _ => levB' k r h)
    (by rintro xs m - rfl; simp [Atom.ev])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z xs m - rfl hB _ _ _ _
      have hc := count_ge hk hr h
      have := lt_of_lt_of_le (Nat.lt_size_self (count k r h + cells k h + k + 2 * r + 2))
        (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show (count k r h + cells k h + k + 2 * r + 2).size ≤ Z by
          unfold levB' at hB; omega))
      simp only [Atom.ev, List.getD_cons_zero, app_add']
      omega)
  exact hw

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
