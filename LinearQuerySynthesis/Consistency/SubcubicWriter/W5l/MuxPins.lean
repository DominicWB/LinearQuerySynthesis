import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Plan

set_option autoImplicit false

/-! # Selector output-pin twin (`muxPins_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- Level 11 body (`t K m n w-1… i`): wire `t + 4 + 3 w (n - 1) + 3 i`. -/
def mpBody : LProg := .bind .mul (.var 11) (.lit 3) (.bind .add (.var 10) (.var 12) (.out (.var 13)))

def muxPinsP : LProg :=
  .bind .add (.var 1) (.var 2) (.bind .add (.var 4) (.lit 1) (.ite (.var 3)
    (.bind .sub (.var 3) (.lit 1) (.bind .mul (.var 6) (.var 5) (.bind .mul (.var 7) (.lit 3)
      (.bind .add (.var 0) (.var 8) (.bind .add (.var 9) (.lit 4) (.loop (.var 5) mpBody))))))
    (.loop (.var 5) (.out (.var 0)))))

theorem out_E {k : ℕ} {L : List ℤ} {Q : Mem → Prop} (hk : L.length = k) (j : ℕ) (hj : j < k) :
    IsTwin (.out (.var j)) k (PE L Q) (fun _ _ => [L.getD j 0]) (fun _ => 2) (fun _ => 0) :=
  (TW5.out (.var j) (by simp [Atom.WS]; omega) (PE L Q)).mono (fun _ _ _ h => h)
    (by rintro xs m - ⟨rfl, -⟩; rfl) (fun _ => le_rfl) (fun _ => by simp [Atom.lmax])

theorem range_flatMap_const (w : ℕ) (x : ℤ) : (List.range w).flatMap (fun _ => [x]) = List.replicate w x := by
  induction w with
  | zero => rfl
  | succ w ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; rfl

theorem muxPins_prog (K t m : ℕ) (ls : List (WiredChoice.Lane K)) (hp : ∀ l ∈ ls, l.payload.length = m) :
    IsTwin muxPinsP 4 (PE [(t : ℤ), (K : ℤ), (m : ℤ), (ls.length : ℤ)] (fun _ => True))
      (fun _ _ => encL (WiredChoice.plan t m ls).out)
      (fun _ => 1 + (1 + (1 + max (1 + (1 + (1 + (1 + (1 + (2 + (K + m + 1) * (1 + (1 + 2) + 2)))))))
        (2 + (K + m + 1) * (2 + 2)))))
      (fun _ => (t + 3 * (K + m + 1) * (ls.length + 1)).size + 3) := by
  set n := ls.length
  set w := K + m + 1
  set Bf := (t + 3 * w * (n + 1)).size + 3
  have hbig : ∀ v, v ≤ t + 3 * w * (n + 1) + 4 → v < 2 ^ Bf := by
    intro v hv
    have h1 := Nat.lt_size_self (t + 3 * w * (n + 1))
    have : 2 ^ Bf = 8 * 2 ^ (t + 3 * w * (n + 1)).size := by simp only [Bf, pow_add]; ring
    rw [this]
    have : 1 ≤ 2 ^ (t + 3 * w * (n + 1)).size := Nat.one_le_two_pow
    omega
  have hw3 : w ≤ 3 * w * (n + 1) := by nlinarith
  have hwdef : w = K + m + 1 := rfl
  have hn3 : n ≤ 3 * w * (n + 1) := by nlinarith [show 1 ≤ w from by omega]
  have hKm : K + m + 1 ≤ 3 * w * (n + 1) := by rw [← hwdef]; exact hw3
  have hwd : WiredChoice.width K m = w := by simp only [WiredChoice.width, w]; omega
  have hsel := select_next_out (t + 2) w (List.replicate w t) (ls.map (WiredChoice.row t)) (by simp)
    (by
      intro c hc
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
      simp [WiredChoice.row, hp l hl, w])
  have hout : (WiredChoice.plan t m ls).out =
      if ls = [] then List.replicate w t else (List.range w).map fun i => t + 2 + 3 * w * (n - 1) + 2 + 3 * i := by
    rw [WiredChoice.plan, hwd, hsel.2]
    simp only [List.map_eq_nil_iff, List.length_map, n]
  -- branch n = 0
  let L6 : List ℤ := [(t : ℤ), (K : ℤ), (m : ℤ), (n : ℤ), ((K + m : ℕ) : ℤ), ((K + m + 1 : ℕ) : ℤ)]
  have hB0 : IsTwin (.loop (.var 5) (.out (.var 0))) 6
      (fun xs mm => PE [(t : ℤ), (K : ℤ), (m : ℤ), (n : ℤ), ((K + m : ℕ) : ℤ), ((K + m + 1 : ℕ) : ℤ)]
        (fun _ => True) xs mm ∧ (Atom.var 3).ev [(t : ℤ), (K : ℤ), (m : ℤ), (n : ℤ), ((K + m : ℕ) : ℤ),
          ((K + m + 1 : ℕ) : ℤ)] = 0)
      (fun _ _ => encL (List.replicate w t)) (fun _ => 2 + w * (2 + 2)) (fun _ => Bf) := by
    have := loopE (k := 6) (L := L6) (MS_const True) (.var 5) (by simp [Atom.WS]) (by simp [L6]) w
      (by simp only [L6, Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]; rfl)
      (f := fun _ => [(t : ℤ)]) (Wu := 2) (Bu := 0) (by simp [LProg.WS, Atom.WS])
      (fun i _ => (out_E (L := L6 ++ [(i : ℤ)]) (Q := fun _ => True) (by simp [L6]) 0 (by omega)).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
        (fun _ => le_rfl) (fun _ => le_rfl))
    refine this.mono (fun _ _ _ h => h.1) (fun _ _ _ _ => ?_) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
    rw [range_flatMap_const]; simp [encL, List.map_replicate]
  have hvac : ∀ {T : LProg} {k : ℕ} {L : List ℤ} {o : List ℤ} {W B : ℕ} (P : Prop), T.WS k → ¬ P →
      IsTwin T k (fun xs mm => PE L (fun _ => True) xs mm ∧ P) (fun _ _ => o) (fun _ => W) (fun _ => B) :=
    fun P hws hP => ⟨hws, (fun _ _ _ h => absurd h.2 hP), (fun _ _ _ h => absurd h.2 hP),
      (fun _ _ _ _ h => absurd h.2 hP)⟩
  have hA : n ≠ 0 → IsTwin (.bind .sub (.var 3) (.lit 1) (.bind .mul (.var 6) (.var 5) (.bind .mul (.var 7) (.lit 3)
      (.bind .add (.var 0) (.var 8) (.bind .add (.var 9) (.lit 4) (.loop (.var 5) mpBody)))))) 6
      (PE L6 (fun _ => True))
      (fun _ _ => encL ((List.range w).map fun i => t + 2 + 3 * w * (n - 1) + 2 + 3 * i))
      (fun _ => 1 + (1 + (1 + (1 + (1 + (2 + w * (1 + (1 + 2) + 2))))))) (fun _ => Bf) := by
    intro hn
    have hn1 : n - 1 + 1 = n := by omega
    have hW2 : (n - 1) * w * 3 + 3 * w ≤ 3 * w * (n + 1) := by
      have : (n - 1) * w * 3 + 3 * w = 3 * w * ((n - 1) + 1) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    let Lb : List ℤ := L6 ++ [((n - 1 : ℕ) : ℤ)] ++ [(((n - 1) * w : ℕ) : ℤ)] ++
        [(((n - 1) * w * 3 : ℕ) : ℤ)] ++ [((t + (n - 1) * w * 3 : ℕ) : ℤ)] ++ [((t + (n - 1) * w * 3 + 4 : ℕ) : ℤ)]
    have hbody : ∀ i < w, IsTwin mpBody 12 (PE (Lb ++ [(i : ℤ)]) (fun _ => True))
        (fun _ _ => [((t + 2 + 3 * w * (n - 1) + 2 + 3 * i : ℕ) : ℤ)]) (fun _ => 1 + (1 + 2)) (fun _ => Bf) := by
      intro i hi
      have hi3 : i * 3 ≤ 3 * w := by omega
      refine (bindE (o := .mul) (a := .var 11) (b := .lit 3) (L := Lb ++ [(i : ℤ)]) (k := 12)
        (by simp [Lb, L6]) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := i * 3)
        (by show (i : ℤ) * 3 = _; push_cast; ring)
        (bindE (o := .add) (a := .var 10) (b := .var 12) (k := 13) (by simp [Lb, L6]) (by simp [Atom.WS])
          (by simp [Atom.WS]) (v := t + (n - 1) * w * 3 + 4 + i * 3)
          (by show ((t + (n - 1) * w * 3 + 4 : ℕ) : ℤ) + ((i * 3 : ℕ) : ℤ) = _; push_cast; ring)
          ((out_E (by simp [Lb, L6]) 13 (by omega)).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_rfl)
            (fun _ => Nat.zero_le _)) (Or.inl (hbig _ (by omega)))) (Or.inl (hbig _ (by omega)))).mono
          (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      simp only [Lb, L6, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      congr 2
      have : 3 * w * (n - 1) = (n - 1) * w * 3 := by ring
      omega
    have hl := loopE (k := 11) (L := Lb) (MS_const True) (.var 5) (by simp [Atom.WS]) (by simp [Lb, L6]) w
      (by simp only [Lb, L6, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, Int.toNat_natCast]; rfl)
      (by simp [mpBody, LProg.WS, Atom.WS]) hbody
    refine (bindE (k := 6) (by simp [L6]) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := n - 1)
      (by show (n : ℤ) - 1 = _; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring)
      (bindE (k := 7) (by simp [L6]) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := (n - 1) * w)
        (by show ((n - 1 : ℕ) : ℤ) * ((K + m + 1 : ℕ) : ℤ) = _; rw [hwdef, Nat.cast_mul])
        (bindE (k := 8) (by simp [L6]) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := (n - 1) * w * 3)
          (by show (((n - 1) * w : ℕ) : ℤ) * 3 = _; push_cast; ring)
          (bindE (k := 9) (by simp [L6]) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := t + (n - 1) * w * 3)
            (by show (t : ℤ) + (((n - 1) * w * 3 : ℕ) : ℤ) = _; push_cast; ring)
            (bindE (k := 10) (by simp [L6]) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := t + (n - 1) * w * 3 + 4)
              (by show ((t + (n - 1) * w * 3 : ℕ) : ℤ) + 4 = _; push_cast; ring) hl
              (Or.inl (hbig _ (by omega)))) (Or.inl (hbig _ (by omega)))) (Or.inl (hbig _ (by omega))))
          (Or.inl (hbig _ (by omega)))) (Or.inl (hbig _ (by omega)))).mono (fun _ _ _ h => h) ?_
        (fun _ => le_rfl) (fun _ => le_rfl)
    intro _ _ _ _
    rw [encL_map]
  have hite : IsTwin (.ite (.var 3) (.bind .sub (.var 3) (.lit 1) (.bind .mul (.var 6) (.var 5)
      (.bind .mul (.var 7) (.lit 3) (.bind .add (.var 0) (.var 8) (.bind .add (.var 9) (.lit 4)
        (.loop (.var 5) mpBody)))))) (.loop (.var 5) (.out (.var 0)))) 6 (PE L6 (fun _ => True))
      (fun _ _ => encL (WiredChoice.plan t m ls).out)
      (fun _ => 1 + max (1 + (1 + (1 + (1 + (1 + (2 + w * (1 + (1 + 2) + 2))))))) (2 + w * (2 + 2)))
      (fun _ => Bf) := by
    by_cases hn : n = 0
    · have hls : ls = [] := List.eq_nil_of_length_eq_zero hn
      refine (iteE (.var 3) (by simp [Atom.WS]) (hvac (L := L6) (o := []) (W := 0) (B := 0) _
        (by simp [LProg.WS, Atom.WS, mpBody]) (by simp [Atom.ev, L6, hn])) hB0).mono
        (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => by omega) (fun _ => by omega)
      rw [hout]; simp [Atom.ev, L6, hn, hls]
    · refine (iteE (.var 3) (by simp [Atom.WS]) ((hA hn).mono (fun _ _ _ h => h.1) (fun _ _ _ _ => rfl)
        (fun _ => le_rfl) (fun _ => le_rfl)) (hvac (L := L6) (o := []) (W := 0) (B := 0) _ hB0.ws
        (by simp [Atom.ev, L6, hn]))).mono
        (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => by omega) (fun _ => by omega)
      have hls : ls ≠ [] := fun h => hn (by simp [n, h])
      simp [Atom.ev, L6, hn, hout, hls]
  refine (bindE (k := 4) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := K + m)
    (by show (K : ℤ) + (m : ℤ) = _; push_cast; ring)
    (bindE (k := 5) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := K + m + 1)
      (by show ((K + m : ℕ) : ℤ) + 1 = _; push_cast; ring) hite (Or.inl (hbig (K + m + 1) (hKm.trans (Nat.le_add_left _ _ |>.trans (Nat.le_add_right _ _))))))
    (Or.inl (hbig (K + m) ((Nat.le_succ _).trans (hKm.trans (Nat.le_add_left _ _ |>.trans
      (Nat.le_add_right _ _))))))).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => by simp)

theorem muxPins_twin' : ∃ (T : LProg) (C : ℕ), ∀ (K t m : ℕ) (ls : List (WiredChoice.Lane K)),
    (∀ l ∈ ls, l.payload.length = m) →
    IsTwin T 4 (fun xs _ => xs = [(t : ℤ), (K : ℤ), (m : ℤ), (ls.length : ℤ)])
      (fun _ _ => encL (WiredChoice.plan t m ls).out)
      (fun _ => C * (K + m + 1)) (fun _ => (t + 3 * (K + m + 1) * (ls.length + 1)).size + C) :=
  ⟨muxPinsP, 40, fun K t m ls hp => (muxPins_prog K t m ls hp).mono (fun _ _ _ h => ⟨h, trivial⟩)
    (fun _ _ _ _ => rfl) (fun _ => by simp only [max_def]; split_ifs <;> omega) (fun _ => by omega)⟩

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
