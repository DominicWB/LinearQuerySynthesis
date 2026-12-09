import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.TabsA

set_option autoImplicit false

/-!
**`aeTab`**: a table `i ↦ g u i` (`i < len`, zero beyond), where `u = u n p` and `len = len n p` are package
expressions over the atoms `[n, p, J n]` and the entry `g u i` is an expression `eg` over the atoms `[u, i]`
evaluated at the value width `size u + 2` (so one entry costs `O(u)`, not `O((n + p)^3)`), has a writer at the
budget `BdG`. The program: setup, `u`, `size u + 2` and `len` by the evaluator, then the indexed table writer
whose body evaluates `eg` on `[u, i]`.

* `cube_le_pow`: `(s + 6)^3 ≤ 300 · 2^s`; `pow_size_le`: `2^{size u} ≤ 2u + 1`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen Gen.AE Gen.PrmC Refined W1jB

theorem cube_le_pow : ∀ s : ℕ, (s + 6) ^ 3 ≤ 300 * 2 ^ s
  | 0 => by norm_num
  | s + 1 => by
    have ih := cube_le_pow s
    have h : (s + 1 + 6) ^ 3 ≤ 2 * (s + 6) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (s ^ 3), Nat.zero_le (s ^ 2)]
    rw [pow_succ (2 : ℕ) s]; omega

theorem pow_size_le (u : ℕ) : 2 ^ u.size ≤ 2 * u + 1 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · have hs : 0 < u.size := Nat.size_pos.2 hu
    by_contra hc
    have : u < 2 ^ (u.size - 1) := by
      have e : 2 ^ u.size = 2 * 2 ^ (u.size - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have := Nat.size_le.2 this
    omega

/-- The node charge at the width `size u + 2` is linear in `u`. -/
theorem opC_size_le (u : ℕ) : AE.opC (u.size + 2) ≤ 19200 * (2 * u + 1) := by
  have h := opC_le (Z := u.size + 2) (Kz := u.size + 2) (Q := 1) (by omega)
  have h2 : (u.size + 2 + 4) ^ 3 ≤ 300 * 2 ^ u.size := by
    have := cube_le_pow u.size; simpa [Nat.add_assoc] using this
  have h3 := pow_size_le u
  calc AE.opC (u.size + 2) ≤ 64 * ((u.size + 2 + 4) ^ 3 * 1 ^ 3) := h
    _ ≤ 64 * (300 * 2 ^ u.size * 1) := by rw [one_pow]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ 19200 * (2 * u + 1) := by omega

/-- The time of an expression-entry table. -/
theorem aeTab_arith {Kz cL cU opsU opsZ opsL opsG Q L U Zi Z c1 c2 c3 c4 c5 B : ℕ} (hQ1 : 1 ≤ Q)
    (hZ : Z + 2 ≤ (Kz + 4) * Q) (hL : L + 1 ≤ (cL + 1) * Q) (hU : U ≤ cU * Q) (hB : Q ^ 3 ≤ B)
    (h1 : c1 ≤ 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12))
    (h2 : c2 ≤ 8 * (opsU + 1) * AE.opC Z * cB (Zi + 12))
    (h3 : c3 ≤ 8 * (opsZ + 1) * AE.opC Z * cB (Zi + 12))
    (h4 : c4 ≤ 8 * (opsL + 1) * AE.opC Z * cB (Zi + 12))
    (h5 : c5 ≤ (3 * (Zi + 12 + L) + 4) + L * (3 * cB (Zi + 12 + L) +
      8 * (opsG + 1) * AE.opC (U.size + 2) * cB (Zi + 12) + 10 * (Zi + 12 + L) + 2 * (U.size + 2) + 8)) :
    c1 + (c2 + (c3 + (c4 + c5))) ≤
      10 ^ 12 * ((Kz + 4) ^ 3 * (opsU + opsZ + opsL + opsG + 1) * (cL + 1) ^ 3 * (cU + 1)) * B * cB Zi := by
  obtain ⟨hZc, h4c⟩ := le_cB Zi
  have k12 : cB (Zi + 12) ≤ 625 * cB Zi := cB_12 Zi
  have kA := opC_le (Z := Z) (Kz := Kz) (Q := Q) hZ
  have kG := opC_size_le U
  have kL := loop_arith (L := L) (Zi := Zi) (Q := Q) (Y := cL + 1) hL hQ1 (by omega)
  have hsz : U.size ≤ U := Nat.size_le.2 Nat.lt_two_pow_self |>.trans le_rfl
  generalize hX : cB Zi = X at *
  generalize hO : opsU + opsZ + opsL + opsG + 1 = O at *
  have f1 : 1 ≤ (Kz + 4) ^ 3 * O * (cL + 1) ^ 3 * (cU + 1) := Nat.one_le_iff_ne_zero.2 (by
    rw [← hO]; positivity)
  generalize hF : (Kz + 4) ^ 3 * O * (cL + 1) ^ 3 * (cU + 1) = F at *
  have hM : F * Q ^ 3 * X ≤ F * B * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)
  have hXM : X ≤ F * Q ^ 3 * X := by
    calc X = 1 * 1 * X := by ring
      _ ≤ F * Q ^ 3 * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul f1 (Nat.one_le_pow _ _ hQ1))
  have K4 : (Kz + 4) ^ 3 * O ≤ F := by
    rw [← hF]
    calc (Kz + 4) ^ 3 * O = (Kz + 4) ^ 3 * O * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (by omega)
  have g1 : 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 625000000 * (F * Q ^ 3 * X) := by
    have a : (Kz + 4) ^ 2 ≤ F := by
      have : (Kz + 4) ^ 2 ≤ (Kz + 4) ^ 3 * O := by
        have := Nat.pow_le_pow_right (show 1 ≤ Kz + 4 by omega) (show 2 ≤ 3 by norm_num)
        calc (Kz + 4) ^ 2 ≤ (Kz + 4) ^ 3 * 1 := by simpa using this
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    calc 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 1000000 * F * Q ^ 3 * (625 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)) k12
      _ = 625000000 * (F * Q ^ 3 * X) := by ring
  have gev : ∀ o, o + 1 ≤ O → 8 * (o + 1) * AE.opC Z * cB (Zi + 12) ≤ 320000 * (F * Q ^ 3 * X) := by
    intro o ho
    have a : (o + 1) * (Kz + 4) ^ 3 ≤ F := by
      have : (o + 1) * (Kz + 4) ^ 3 ≤ (Kz + 4) ^ 3 * O := by
        calc (o + 1) * (Kz + 4) ^ 3 = (Kz + 4) ^ 3 * (o + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ ho
      omega
    calc 8 * (o + 1) * AE.opC Z * cB (Zi + 12) ≤ 8 * (o + 1) * (64 * ((Kz + 4) ^ 3 * Q ^ 3)) * (625 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ kA) k12
      _ = 320000 * (((o + 1) * (Kz + 4) ^ 3) * Q ^ 3 * X) := by ring
      _ ≤ 320000 * (F * Q ^ 3 * X) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a))
  have g2 := gev opsU (by omega)
  have g3 := gev opsZ (by omega)
  have g4 := gev opsL (by omega)
  -- the loop: split the entry charge from the rest
  have hLQ : L ≤ (cL + 1) * Q := by omega
  have hE : 8 * (opsG + 1) * AE.opC (U.size + 2) * cB (Zi + 12) ≤
      8 * O * (19200 * (2 * U + 1)) * (625 * X) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) kG) k12
  have hE2 : L * (8 * O * (19200 * (2 * U + 1)) * (625 * X)) ≤ 192000000 * (F * Q ^ 3 * X) := by
    have a : L * (2 * U + 1) ≤ (cL + 1) * Q * ((2 * cU + 1) * Q) := by
      refine Nat.mul_le_mul hLQ ?_
      have : (2 * cU + 1) * Q = 2 * (cU * Q) + Q := by ring
      omega
    have b : (cL + 1) * Q * ((2 * cU + 1) * Q) ≤ 2 * ((cL + 1) * (cU + 1) * Q ^ 2) := by
      have : (2 * cU + 1) ≤ 2 * (cU + 1) := by omega
      calc (cL + 1) * Q * ((2 * cU + 1) * Q) = (cL + 1) * (2 * cU + 1) * Q ^ 2 := by ring
        _ ≤ (cL + 1) * (2 * (cU + 1)) * Q ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
        _ = 2 * ((cL + 1) * (cU + 1) * Q ^ 2) := by ring
    have c : O * ((cL + 1) * (cU + 1)) ≤ F := by
      rw [← hF]
      have h1 : 1 ≤ (Kz + 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
      have h2 : (cL + 1) ≤ (cL + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      calc O * ((cL + 1) * (cU + 1)) = 1 * O * (cL + 1) * (cU + 1) := by ring
        _ ≤ (Kz + 4) ^ 3 * O * (cL + 1) ^ 3 * (cU + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2)
    have d : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by norm_num)
    calc L * (8 * O * (19200 * (2 * U + 1)) * (625 * X)) = 96000000 * (O * (L * (2 * U + 1)) * X) := by ring
      _ ≤ 96000000 * (O * (2 * ((cL + 1) * (cU + 1) * Q ^ 2)) * X) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (a.trans b)))
      _ = 192000000 * ((O * ((cL + 1) * (cU + 1))) * Q ^ 2 * X) := by ring
      _ ≤ 192000000 * (F * Q ^ 3 * X) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul c d) le_rfl)
  have hsplit : (3 * (Zi + 12 + L) + 4) + L * (3 * cB (Zi + 12 + L) +
      8 * (opsG + 1) * AE.opC (U.size + 2) * cB (Zi + 12) + 10 * (Zi + 12 + L) + 2 * (U.size + 2) + 8) ≤
      ((3 * (Zi + 12 + L) + 4) + L * (3 * cB (Zi + 12 + L) + (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1)) +
        10 * (Zi + 12 + L) + 2 * (L + 1) + 8)) + L * (8 * O * (19200 * (2 * U + 1)) * (625 * X)) +
        L * (2 * U + 2) := by
    have := Nat.mul_le_mul_left L hE
    have e1 : L * (3 * cB (Zi + 12 + L) + 8 * (opsG + 1) * AE.opC (U.size + 2) * cB (Zi + 12) +
        10 * (Zi + 12 + L) + 2 * (U.size + 2) + 8) =
        L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 2 * (U.size + 2) + 8) +
        L * (8 * (opsG + 1) * AE.opC (U.size + 2) * cB (Zi + 12)) := by ring
    have e2 : L * (3 * cB (Zi + 12 + L) + (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1)) +
        10 * (Zi + 12 + L) + 2 * (L + 1) + 8) =
        L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 2 * (L + 1) + 8) +
        L * (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1)) := by ring
    have e3 : L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 2 * (U.size + 2) + 8) ≤
        L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 2 * (L + 1) + 8) + L * (2 * U + 2) := by
      have : 2 * (U.size + 2) ≤ 2 * (L + 1) + (2 * U + 2) := by omega
      have := Nat.mul_le_mul_left L this
      have e4 : L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 2 * (U.size + 2) + 8) =
          L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 8) + L * (2 * (U.size + 2)) := by ring
      have e5 : L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 2 * (L + 1) + 8) =
          L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 8) + L * (2 * (L + 1)) := by ring
      have e6 : L * (2 * (L + 1) + (2 * U + 2)) = L * (2 * (L + 1)) + L * (2 * U + 2) := by ring
      omega
    rw [e1, e2]; omega
  have hLU : L * (2 * U + 2) ≤ 4 * (F * Q ^ 3 * X) := by
    have a : L * (2 * U + 2) ≤ (cL + 1) * Q * (2 * (cU + 1) * Q) := by
      refine Nat.mul_le_mul hLQ ?_
      have : 2 * (cU + 1) * Q = 2 * (cU * Q) + 2 * Q := by ring
      omega
    have c : (cL + 1) * (cU + 1) ≤ F := by
      rw [← hF]
      have h1 : 1 ≤ (Kz + 4) ^ 3 * O := Nat.one_le_iff_ne_zero.2 (by rw [← hO]; positivity)
      have h2 : (cL + 1) ≤ (cL + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      calc (cL + 1) * (cU + 1) = 1 * (cL + 1) * (cU + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    have d : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by norm_num)
    have e : Q ^ 3 ≤ Q ^ 3 * X := Nat.le_mul_of_pos_right _ (by omega)
    calc L * (2 * U + 2) ≤ (cL + 1) * Q * (2 * (cU + 1) * Q) := a
      _ = 2 * ((cL + 1) * (cU + 1) * Q ^ 2) := by ring
      _ ≤ 2 * (F * Q ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul c d)
      _ ≤ 2 * (F * (Q ^ 3 * X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)
      _ ≤ 4 * (F * Q ^ 3 * X) := by rw [Nat.mul_assoc F]; omega
  have g5 : 5000 * ((cL + 1) ^ 3 * Q ^ 3 * X) ≤ 5000 * (F * Q ^ 3 * X) := by
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
    rw [← hF]
    have h1 : 1 ≤ (Kz + 4) ^ 3 * O := Nat.one_le_iff_ne_zero.2 (by rw [← hO]; positivity)
    calc (cL + 1) ^ 3 = 1 * (cL + 1) ^ 3 * 1 := by ring
      _ ≤ (Kz + 4) ^ 3 * O * (cL + 1) ^ 3 * (cU + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (by omega)
  have e1 : 10 ^ 12 * F * B * X = 10 ^ 12 * (F * B * X) := by ring
  rw [e1]
  have : (10 : ℕ) ^ 12 = 1000000000000 := by norm_num
  rw [this]
  omega

/-! ### The table -/

/-- The program: setup, `u`, `size u + 2`, `len`, then the table writer evaluating `eg` on `[u, i]`. -/
def aeP (Kz : ℕ) (eu ez el eg : AE) (A b : ℕ) : Prog :=
  .seq (setupP b Kz)
    (.seq (W1ga.evP b 3 (b + 7) (b + 16) (b + 12) eu)
      (.seq (W1ga.evP b 3 (b + 7) (b + 16) (b + 14) ez)
        (.seq (W1ga.evP b 3 (b + 7) (b + 16) (b + 8) el)
          (wrLoop A (b + 13) (b + 9) (b + 8) (W1ga.evP (b + 12) 2 (b + 14) (b + 16) (b + 9) eg)))))

/-- **A table of small expression entries has a writer.** -/
theorem aeTab (eu ez el eg : AE) (u len : ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ) (Kz cL cU : ℕ)
    (hu : ∀ n p, eu.eval [n, p, Prm.J n] = u n p)
    (hz : ∀ n p, ez.eval [n, p, Prm.J n] = (u n p).size + 2)
    (hl : ∀ n p, el.eval [n, p, Prm.J n] = len n p)
    (hLu : ∀ n p, eu.Lt [n, p, Prm.J n] (Kz * (n + p + 1) + 2))
    (hLz : ∀ n p, ez.Lt [n, p, Prm.J n] (Kz * (n + p + 1) + 2))
    (hLl : ∀ n p, el.Lt [n, p, Prm.J n] (Kz * (n + p + 1) + 2))
    (hlen : ∀ n p, len n p ≤ cL * (n + p + 1)) (huQ : ∀ n p, u n p ≤ cU * (n + p + 1))
    (hg : ∀ n p i, i < len n p → eg.Lt [u n p, i] ((u n p).size + 2) ∧ eg.eval [u n p, i] = g (u n p) i)
    (hs1 : W1ga.scr eu ≤ 4000) (hs2 : W1ga.scr ez ≤ 4000) (hs3 : W1ga.scr el ≤ 4000)
    (hs4 : W1ga.scr eg ≤ 4000) :
    TabW (fun n p i => if i < len n p then ((g (u n p) i : ℕ) : ℤ) else 0) := by
  refine ⟨fun A b _ => aeP Kz eu ez el eg A b,
    10 ^ 12 * ((Kz + 4) ^ 3 * (eu.ops + ez.ops + el.ops + eg.ops + 1) * (cL + 1) ^ 3 * (cU + 1)),
    fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hA0⟩ := hs
  set Q := n + p + 1 with hQ
  set L := len n p with hLdef
  set U := u n p with hUdef
  set Z := Kz * Q + 2 with hZdef
  set Ze := U.size + 2 with hZe
  have hbig : 4096 * 2 ^ Zi = 2 ^ (Zi + 12) := by rw [pow_add]; ring
  have hb12 : ∀ j, j ≤ b + 5000 → j < 2 ^ (Zi + 12) := fun j hj => by omega
  -- the setup
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := setupP_spec n p b Kz (Zi + 12) hb (hb12 _ (by omega)) s h0 h1
  set s1 := ((setupP b Kz).run s).val with hs1
  have hAt1 : W1ga.AtomsAt s1 b [n, p, Prm.J n] (b + 7) Z := by
    refine ⟨fun i hi => ?_, by rw [u4]⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simpa using u1
    · simpa using u2
    · simpa using u3
  -- `u`
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 16) (b + 12) eu [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLu n p) (hb12 _ (by omega)) (hb12 _ (by omega)) s1 hAt1
  set s2 := ((W1ga.evP b 3 (b + 7) (b + 16) (b + 12) eu).run s1).val with hs2
  have hAt2 : W1ga.AtomsAt s2 b [n, p, Prm.J n] (b + 7) Z := by
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      rw [v2 (b + i) (by omega) (Or.inl (by omega))]; exact hAt1.1 i (by simpa using hi)
    · rw [v2 (b + 7) (by omega) (Or.inl (by omega))]; exact hAt1.2
  -- `size u + 2`
  obtain ⟨⟨w1, w2, w3, w4⟩, wc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 16) (b + 14) ez [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLz n p) (hb12 _ (by omega)) (hb12 _ (by omega)) s2 hAt2
  set s3 := ((W1ga.evP b 3 (b + 7) (b + 16) (b + 14) ez).run s2).val with hs3
  have hAt3 : W1ga.AtomsAt s3 b [n, p, Prm.J n] (b + 7) Z := by
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      rw [w2 (b + i) (by omega) (Or.inl (by omega))]; exact hAt2.1 i (by simpa using hi)
    · rw [w2 (b + 7) (by omega) (Or.inl (by omega))]; exact hAt2.2
  -- `len`
  obtain ⟨⟨x1, x2, x3, x4⟩, xc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 16) (b + 8) el [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLl n p) (hb12 _ (by omega)) (hb12 _ (by omega)) s3 hAt3
  set s4 := ((W1ga.evP b 3 (b + 7) (b + 16) (b + 8) el).run s3).val with hs4
  have s4_8 : s4.reg (b + 8) = (L : ℤ) := by rw [x1, hl]
  have s4_12 : s4.reg (b + 12) = (U : ℤ) := by
    rw [x2 (b + 12) (by omega) (Or.inl (by omega)), w2 (b + 12) (by omega) (Or.inl (by omega)), v1, hu]
  have s4_14 : s4.reg (b + 14) = (Ze : ℤ) := by
    rw [x2 (b + 14) (by omega) (Or.inl (by omega)), w1, hz]
  have s4r : ∀ j, j < b → s4.reg j = s.reg j := fun j hj => by
    rw [x2 j (by omega) (Or.inl (by omega)), w2 j (by omega) (Or.inl (by omega)),
      v2 j (by omega) (Or.inl (by omega)), u5 j (Or.inl hj)]
  have s4a : s4.arr = s.arr := by rw [x3, w3, v3, u6]
  have s4o : s4.out = s.out := by rw [x4, w4, v4, u7]
  -- the loop
  let I : ℕ → St → Prop := fun _ t => t.reg (b + 12) = U ∧ t.reg (b + 14) = Ze ∧
    (∀ j < b, t.reg j = s.reg j) ∧ (∀ B, B ≠ A → t.arr B = s.arr B) ∧ t.out = s.out
  have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
  have hZw : ∀ j, j ≤ b + 5000 → j < 2 ^ (Zi + 12 + L) := fun j hj =>
    lt_of_lt_of_le (hb12 j hj) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hloop := wrLoopI_spec A (b + 13) (b + 9) (b + 8) (W1ga.evP (b + 12) 2 (b + 14) (b + 16) (b + 9) eg) L
    (Zi + 12 + L) Ze (8 * (eg.ops + 1) * AE.opC Ze * cB (Zi + 12)) (fun k => ((g U k : ℕ) : ℤ)) I (by omega)
    (lt_of_lt_of_le (show A < 2 ^ Zi by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (hZw _ (by omega)) (hZw _ (by omega)) (hZw _ (by omega))
    (lt_of_lt_of_le hLlt (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
    (fun k hk => by
      obtain ⟨g1, g2⟩ := hg n p k hk
      rw [Int.natAbs_natCast, ← g2]; exact lt_of_Lt (by omega) eg g1)
    (fun k hk t ⟨⟨it1, it2, it3, it4, it5⟩, itj⟩ => by
      obtain ⟨g1, g2⟩ := hg n p k hk
      have hAt : W1ga.AtomsAt t (b + 12) [U, k] (b + 14) Ze := by
        refine ⟨fun i hi => ?_, it2⟩
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simpa using it1
        · simpa using itj
      obtain ⟨⟨y1, y2, y3, y4⟩, yc⟩ := W1ga.evP_spec (b + 12) 2 (b + 14) (b + 16) (b + 9) eg [U, k] Ze (Zi + 12)
        rfl (by omega) (by omega) (by omega) g1 (hb12 _ (by omega)) (hb12 _ (by omega)) t hAt
      refine ⟨⟨?_, by rw [y1, g2], by rw [y3], ?_, ?_, ?_, ?_, ?_⟩, yc⟩
      · rw [y2 (b + 13) (by omega) (Or.inl (by omega)), itj]
      · show (Function.update _ (b + 13) _) (b + 12) = _
        rw [Function.update_of_ne (by omega)]
        show (((W1ga.evP (b + 12) 2 (b + 14) (b + 16) (b + 9) eg).run t).val.reg (b + 12)) = _
        rw [y2 (b + 12) (by omega) (Or.inl (by omega)), it1]
      · show (Function.update _ (b + 13) _) (b + 14) = _
        rw [Function.update_of_ne (by omega)]
        show (((W1ga.evP (b + 12) 2 (b + 14) (b + 16) (b + 9) eg).run t).val.reg (b + 14)) = _
        rw [y2 (b + 14) (by omega) (Or.inl (by omega)), it2]
      · intro j hj
        show (Function.update _ (b + 13) _) j = _
        rw [Function.update_of_ne (by omega)]
        show (((W1ga.evP (b + 12) 2 (b + 14) (b + 16) (b + 9) eg).run t).val.reg j) = _
        rw [y2 j (by omega) (Or.inl (by omega)), it3 j hj]
      · intro B hB
        show (Function.update _ A _) B = _
        rw [Function.update_of_ne hB, y3]; exact it4 B hB
      · show ((W1ga.evP (b + 12) 2 (b + 14) (b + 16) (b + 9) eg).run t).val.out = _
        rw [y4, it5])
  have hpre : I 0 (s4.setReg (b + 13) 0) ∧ s4.reg (b + 8) = L ∧ ∀ i, s4.arr A i = 0 := by
    refine ⟨⟨?_, ?_, fun j hj => ?_, fun B _ => ?_, s4o⟩, s4_8, fun i => ?_⟩
    · rw [reg_set, ite_eq_right (by omega)]; exact s4_12
    · rw [reg_set, ite_eq_right (by omega)]; exact s4_14
    · rw [reg_set, ite_eq_right (by omega)]; exact s4r j hj
    · show s4.arr B = s.arr B; rw [s4a]
    · rw [s4a]; exact hA0 i
  obtain ⟨⟨⟨_, _, z3, z4, z5⟩, z6⟩, zc⟩ := hloop s4 hpre
  -- assembling
  have hrun : ((aeP Kz eu ez el eg A b).run s).val =
      ((wrLoop A (b + 13) (b + 9) (b + 8) (W1ga.evP (b + 12) 2 (b + 14) (b + 16) (b + 9) eg)).run s4).val := by
    simp only [aeP, run_seq_val, ← hs1, ← hs2, ← hs3, ← hs4]
  refine ⟨⟨fun i => by rw [hrun, z6 i], fun j hj => by rw [hrun]; exact z3 j hj,
    fun B _ hB => by rw [hrun]; exact z4 B hB, by rw [hrun]; exact z5⟩, ?_⟩
  -- the time
  simp only [aeP, run_seq_cost, ← hs1, ← hs2, ← hs3, ← hs4]
  have hQ1 : 1 ≤ Q := by omega
  have hZ2 : Z + 2 ≤ (Kz + 4) * Q := by rw [hZdef, add_mul]; omega
  have hL1 : L + 1 ≤ (cL + 1) * Q := by
    have h := hlen n p
    rw [← hQ, ← hLdef] at h
    rw [add_one_mul]; omega
  have hU1 : U ≤ cU * Q := by
    have h := huQ n p
    rw [← hQ, ← hUdef] at h; exact h
  exact aeTab_arith hQ1 hZ2 hL1 hU1 (Q3_le_BdG n p) u8 vc wc xc zc

end W1gd

end IBC

end LinearQuerySynthesis

