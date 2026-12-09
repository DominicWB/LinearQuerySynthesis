import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cRouteTw

set_option autoImplicit false

/-! Supporting definitions and lemmas (`cls3`, `rN_le`, `i0N_lt'`, `G47G`, `G47G_get`, `G38_length`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute

theorem cls3 (d s I : ℕ) :
    (x0N d s I = 1 ∧ uN d s I = 1 ∧ iiN d s (i0N d s I) = i0N d s I ∧ i0N d s I < d ∧ i0N d s I < d) ∨
    (x0N d s I = 0 ∧ uN d s I = 1 ∧ iiN d s (i0N d s I) = i0N d s I - d ∧ d ≤ i0N d s I ∧ i0N d s I < d + s) ∨
    (x0N d s I = 0 ∧ uN d s I = 0 ∧ iiN d s (i0N d s I) = i0N d s I - (d + s) ∧ d + s ≤ i0N d s I ∧
      d + s ≤ i0N d s I) := by
  unfold x0N uN iiN
  by_cases h0 : i0N d s I < d
  · left; simp [h0, show i0N d s I < d + s by omega]
  · by_cases h1 : i0N d s I < d + s
    · right; left; simp [h0, h1]; omega
    · right; right; simp [h0, h1]; omega

theorem rN_le (d s I : ℕ) : rN d s I ≤ 1 := by unfold rN; split_ifs <;> omega

theorem i0N_lt' (d s I : ℕ) (hI : I < d + s + d + (d + s + d)) : i0N d s I < d + s + d := by
  unfold i0N; split_ifs <;> omega

section Site

variable (d s W e z o aA aB aC aD aZ : ℕ) (R : Ports d s)

def G47G (I J : ℕ) : List ℤ := G38 d s W e z o aA aB aC aD aZ I J ++ encL (SVG d s I J)

theorem G47G_get (I J : ℕ) :
    (G47G d s W e z o aA aB aC aD aZ I J).length = 47 ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 0 0 = d ∧ (G47G d s W e z o aA aB aC aD aZ I J).getD 1 0 = s ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 2 0 = W ∧ (G47G d s W e z o aA aB aC aD aZ I J).getD 3 0 = e ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 4 0 = z ∧ (G47G d s W e z o aA aB aC aD aZ I J).getD 5 0 = o ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 6 0 = aA ∧ (G47G d s W e z o aA aB aC aD aZ I J).getD 7 0 = aB ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 8 0 = aC ∧ (G47G d s W e z o aA aB aC aD aZ I J).getD 9 0 = aD ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 15 0 = rN d s I ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 25 0 = iiN d s (i0N d s I) ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 27 0 = rN d s J ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 37 0 = iiN d s (i0N d s J) ∧
    (G47G d s W e z o aA aB aC aD aZ I J).getD 46 0 = (SVG d s I J).getD 8 0 ∧
    px (G47G d s W e z o aA aB aC aD aZ I J) 14 = I ∧ px (G47G d s W e z o aA aB aC aD aZ I J) 26 = J := by
  simp [G47G, G38, G26, L14, RV, SVG, encL, px]

theorem G38_length (I J : ℕ) : (G38 d s W e z o aA aB aC aD aZ I J).length = 38 := by
  simp [G38, G26, L14, RV, encL]

theorem G47G_ind (I J i : ℕ) :
    (G47G d s W e z o aA aB aC aD aZ I J).getD (38 + i) 0 = (((SVG d s I J).getD i 0 : ℕ) : ℤ) := by
  rw [G47G, gd_app_ge (by rw [G38_length]; omega), G38_length, show 38 + i - 38 = i by omega, encL_getD]

/-- The output of an entry of `route … gSite`. -/
def outG (xs : List ℤ) : List ℤ := encL ((List.range W).map (gV R e z o (px xs 14) (px xs 26)))

/-- The precondition of the branch chain after `k` zero indicators. -/
def preK (k : ℕ) (xs : List ℤ) (mm : Mem) : Prop :=
  (∃ I J : ℕ, I < d + s + d + (d + s + d) ∧ J < d + s + d + (d + s + d) ∧
    xs = G47G d s W e z o aA aB aC aD aZ I J ∧ ∀ i < k, (SVG d s I J).getD i 0 = 0) ∧
    PortsAt mm W R aA aB aC aD aZ

variable (Bc : ℕ) (hB1 : 1 ≤ Bc) (hb : ∀ Z, Bc ≤ Z → (d + s + (d + s)) * ((d + s + (d + s)) * (W + 1)) < 2 ^ Z)

include hb in
theorem hbP (n m : ℕ) (hn : n ≤ d + s) (hm : m ≤ d + s) : ∀ Z, Bc ≤ Z → (n + n) * ((m + m) * (W + 1)) < 2 ^ Z := by
  intro Z hZ
  have := hb Z hZ
  have : (n + n) * ((m + m) * (W + 1)) ≤ (d + s + (d + s)) * ((d + s + (d + s)) * (W + 1)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (le_refl _))
  omega

omit hb in
theorem constG_eq (I J t : ℕ) (hz : ∀ i < 4, (SVG d s I J).getD i 0 = 0) :
    gV R e z o I J t = if (SVG d s I J).getD 8 0 = 1 ∧ t = e then o else z := by
  have z0 := hz 0 (by omega)
  have z1 := hz 1 (by omega)
  have z2 := hz 2 (by omega)
  have z3 := hz 3 (by omega)
  unfold gV
  rcases cls3 d s I with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
  rcases cls3 d s J with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ <;>
    simp only [SVG, eqN, a1, a2, a3, b1, b2, b3, List.getD_cons_succ, List.getD_cons_zero, Nat.sub_self,
      Nat.sub_zero, zero_mul, mul_zero, one_mul, mul_one] at z0 z1 z2 z3 ⊢
  all_goals (split_ifs <;> first | rfl | omega | simp_all)

include hB1 hb in
theorem chainD_twin : IsTwin (.ite (av 41) (portB (av 1) (av 1) (av 9)) constB) 47
    (preK d s W e z o aA aB aC aD aZ R 3) (fun xs _ => outG d s W e z o R xs) (fun _ => 12 + W * 9) (fun _ => Bc) := by
  refine ite (av 41) (by show 41 < 47; omega)
    (portB_twin s s W aD R.D 1 1 9 Bc (by omega) (by omega) (by omega) (hbP d s W Bc hb s s (by omega) (by omega)))
    (constB_twin W e z o Bc hB1) ?_ ?_
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, -⟩, hP⟩ := hp
    obtain ⟨hk, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g15, g25, g27, g37, -, p14, p26⟩ :=
      G47G_get d s W e z o aA aB aC aD aZ I J
    have hc' := G47G_ind d s W e z o aA aB aC aD aZ I J 3
    have hx := i0N_lt' d s I hI
    have hy := i0N_lt' d s J hJ
    simp only [show (Atom.var 41).ev (G47G d s W e z o aA aB aC aD aZ I J) =
      (G47G d s W e z o aA aB aC aD aZ I J).getD (38 + 3) 0 from rfl, hc'] at hc
    rcases cls3 d s I with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases cls3 d s J with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ <;>
      simp [SVG, a1, a2, b1, b2] at hc
    refine ⟨⟨⟨rN d s I, rN d s J, iiN d s (i0N d s I), iiN d s (i0N d s J),
      ⟨hk, g2, g15, g25, g27, g37, g1, g1, g9⟩, rN_le d s I, rN_le d s J, by omega, by omega⟩, hP.2.2.2.1⟩,
      ?_, by omega, le_refl _⟩
    rw [outG, p14, p26]
    congr 1
    apply List.map_congr_left
    intro t _
    have q15 : px (G47G d s W e z o aA aB aC aD aZ I J) 15 = rN d s I := by simp only [px, g15, Int.toNat_natCast]
    have q25 : px (G47G d s W e z o aA aB aC aD aZ I J) 25 = iiN d s (i0N d s I) := by
      simp only [px, g25, Int.toNat_natCast]
    have q27 : px (G47G d s W e z o aA aB aC aD aZ I J) 27 = rN d s J := by simp only [px, g27, Int.toNat_natCast]
    have q37 : px (G47G d s W e z o aA aB aC aD aZ I J) 37 = iiN d s (i0N d s J) := by
      simp only [px, g37, Int.toNat_natCast]
    rw [q15, q25, q27, q37]
    unfold gV
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, hz⟩, hP⟩ := hp
    obtain ⟨hk, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g15, g25, g27, g37, g46, p14, p26⟩ :=
      G47G_get d s W e z o aA aB aC aD aZ I J
    have hc' := G47G_ind d s W e z o aA aB aC aD aZ I J 3
    simp only [show (Atom.var 41).ev (G47G d s W e z o aA aB aC aD aZ I J) =
      (G47G d s W e z o aA aB aC aD aZ I J).getD (38 + 3) 0 from rfl, hc'] at hc
    have z0 := hz 0 (by omega)
    have z1 := hz 1 (by omega)
    have z2 := hz 2 (by omega)
    have hx := i0N_lt' d s I hI
    have hy := i0N_lt' d s J hJ
    have hbit : (SVG d s I J).getD 8 0 ≤ 1 := by
      have h4 : ∀ a b c d' : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → d' ≤ 1 → a * b * c * d' ≤ 1 := by
        intro a b c d' ha hb hc hd
        interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d' <;> simp
      simp only [SVG, List.getD_cons_succ, List.getD_cons_zero]
      exact h4 _ _ _ _ (by omega) (by omega) (by unfold eqN; split_ifs <;> omega) (by unfold eqN; split_ifs <;> omega)
    refine ⟨⟨(SVG d s I J).getD 8 0, ⟨hk, g2, g3, g4, g5, g46⟩, hbit⟩, ?_, by omega, le_refl _⟩
    rw [outG, p14, p26]
    congr 1
    apply List.map_congr_left
    intro t _
    have q46 : px (G47G d s W e z o aA aB aC aD aZ I J) 46 = (SVG d s I J).getD 8 0 := by
      simp only [px, g46, Int.toNat_natCast]
    have q3 : px (G47G d s W e z o aA aB aC aD aZ I J) 3 = e := by simp only [px, g3, Int.toNat_natCast]
    have q4 : px (G47G d s W e z o aA aB aC aD aZ I J) 4 = z := by simp only [px, g4, Int.toNat_natCast]
    have q5 : px (G47G d s W e z o aA aB aC aD aZ I J) 5 = o := by simp only [px, g5, Int.toNat_natCast]
    simp only [constOut, q46, q3, q4, q5]
    exact constG_eq d s e z o R I J t (fun i hi => by
      rcases (show i < 3 ∨ i = 3 by omega) with h | rfl
      · exact hz i h
      · exact_mod_cast hc)

include hB1 hb in
theorem chainC_twin : IsTwin (.ite (av 40) (portB (av 1) (av 0) (av 8)) (.ite (av 41) (portB (av 1) (av 1) (av 9)) constB)) 47
    (preK d s W e z o aA aB aC aD aZ R 2) (fun xs _ => outG d s W e z o R xs) (fun _ => 13 + W * 9) (fun _ => Bc) := by
  refine ite (av 40) (by show 40 < 47; omega)
    (portB_twin s d W aC R.C 1 0 8 Bc (by omega) (by omega) (by omega) (hbP d s W Bc hb s d (by omega) (by omega)))
    (chainD_twin d s W e z o aA aB aC aD aZ R Bc hB1 hb) ?_ ?_
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, -⟩, hP⟩ := hp
    obtain ⟨hk, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g15, g25, g27, g37, -, p14, p26⟩ :=
      G47G_get d s W e z o aA aB aC aD aZ I J
    have hc' := G47G_ind d s W e z o aA aB aC aD aZ I J 2
    have hx := i0N_lt' d s I hI
    have hy := i0N_lt' d s J hJ
    simp only [show (Atom.var 40).ev (G47G d s W e z o aA aB aC aD aZ I J) =
      (G47G d s W e z o aA aB aC aD aZ I J).getD (38 + 2) 0 from rfl, hc'] at hc
    rcases cls3 d s I with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases cls3 d s J with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ <;>
      simp [SVG, a1, a2, b1, b2] at hc
    refine ⟨⟨⟨rN d s I, rN d s J, iiN d s (i0N d s I), iiN d s (i0N d s J),
      ⟨hk, g2, g15, g25, g27, g37, g1, g0, g8⟩, rN_le d s I, rN_le d s J, by omega, by omega⟩, hP.2.2.1⟩,
      ?_, by omega, le_refl _⟩
    rw [outG, p14, p26]
    congr 1
    apply List.map_congr_left
    intro t _
    have q15 : px (G47G d s W e z o aA aB aC aD aZ I J) 15 = rN d s I := by simp only [px, g15, Int.toNat_natCast]
    have q25 : px (G47G d s W e z o aA aB aC aD aZ I J) 25 = iiN d s (i0N d s I) := by
      simp only [px, g25, Int.toNat_natCast]
    have q27 : px (G47G d s W e z o aA aB aC aD aZ I J) 27 = rN d s J := by simp only [px, g27, Int.toNat_natCast]
    have q37 : px (G47G d s W e z o aA aB aC aD aZ I J) 37 = iiN d s (i0N d s J) := by
      simp only [px, g37, Int.toNat_natCast]
    rw [q15, q25, q27, q37]
    unfold gV
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, hz⟩, hP⟩ := hp
    have hc' := G47G_ind d s W e z o aA aB aC aD aZ I J 2
    simp only [show (Atom.var 40).ev (G47G d s W e z o aA aB aC aD aZ I J) =
      (G47G d s W e z o aA aB aC aD aZ I J).getD (38 + 2) 0 from rfl, hc'] at hc
    refine ⟨⟨⟨I, J, hI, hJ, rfl, fun i hi => ?_⟩, hP⟩, rfl, by omega, le_refl _⟩
    rcases (show i < 2 ∨ i = 2 by omega) with h | rfl
    · exact hz i h
    · exact_mod_cast hc

include hB1 hb in
theorem chainB_twin : IsTwin (.ite (av 39) (portB (av 0) (av 1) (av 7)) (.ite (av 40) (portB (av 1) (av 0) (av 8)) (.ite (av 41) (portB (av 1) (av 1) (av 9)) constB))) 47
    (preK d s W e z o aA aB aC aD aZ R 1) (fun xs _ => outG d s W e z o R xs) (fun _ => 14 + W * 9) (fun _ => Bc) := by
  refine ite (av 39) (by show 39 < 47; omega)
    (portB_twin d s W aB R.B 0 1 7 Bc (by omega) (by omega) (by omega) (hbP d s W Bc hb d s (by omega) (by omega)))
    (chainC_twin d s W e z o aA aB aC aD aZ R Bc hB1 hb) ?_ ?_
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, -⟩, hP⟩ := hp
    obtain ⟨hk, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g15, g25, g27, g37, -, p14, p26⟩ :=
      G47G_get d s W e z o aA aB aC aD aZ I J
    have hc' := G47G_ind d s W e z o aA aB aC aD aZ I J 1
    have hx := i0N_lt' d s I hI
    have hy := i0N_lt' d s J hJ
    simp only [show (Atom.var 39).ev (G47G d s W e z o aA aB aC aD aZ I J) =
      (G47G d s W e z o aA aB aC aD aZ I J).getD (38 + 1) 0 from rfl, hc'] at hc
    rcases cls3 d s I with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases cls3 d s J with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ <;>
      simp [SVG, a1, a2, b1, b2] at hc
    refine ⟨⟨⟨rN d s I, rN d s J, iiN d s (i0N d s I), iiN d s (i0N d s J),
      ⟨hk, g2, g15, g25, g27, g37, g0, g1, g7⟩, rN_le d s I, rN_le d s J, by omega, by omega⟩, hP.2.1⟩,
      ?_, by omega, le_refl _⟩
    rw [outG, p14, p26]
    congr 1
    apply List.map_congr_left
    intro t _
    have q15 : px (G47G d s W e z o aA aB aC aD aZ I J) 15 = rN d s I := by simp only [px, g15, Int.toNat_natCast]
    have q25 : px (G47G d s W e z o aA aB aC aD aZ I J) 25 = iiN d s (i0N d s I) := by
      simp only [px, g25, Int.toNat_natCast]
    have q27 : px (G47G d s W e z o aA aB aC aD aZ I J) 27 = rN d s J := by simp only [px, g27, Int.toNat_natCast]
    have q37 : px (G47G d s W e z o aA aB aC aD aZ I J) 37 = iiN d s (i0N d s J) := by
      simp only [px, g37, Int.toNat_natCast]
    rw [q15, q25, q27, q37]
    unfold gV
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, hz⟩, hP⟩ := hp
    have hc' := G47G_ind d s W e z o aA aB aC aD aZ I J 1
    simp only [show (Atom.var 39).ev (G47G d s W e z o aA aB aC aD aZ I J) =
      (G47G d s W e z o aA aB aC aD aZ I J).getD (38 + 1) 0 from rfl, hc'] at hc
    refine ⟨⟨⟨I, J, hI, hJ, rfl, fun i hi => ?_⟩, hP⟩, rfl, by omega, le_refl _⟩
    rcases (show i < 1 ∨ i = 1 by omega) with h | rfl
    · exact hz i h
    · exact_mod_cast hc

include hB1 hb in
theorem chainA_twin : IsTwin (.ite (av 38) (portB (av 0) (av 0) (av 6)) (.ite (av 39) (portB (av 0) (av 1) (av 7)) (.ite (av 40) (portB (av 1) (av 0) (av 8)) (.ite (av 41) (portB (av 1) (av 1) (av 9)) constB)))) 47
    (preK d s W e z o aA aB aC aD aZ R 0) (fun xs _ => outG d s W e z o R xs) (fun _ => 15 + W * 9) (fun _ => Bc) := by
  refine ite (av 38) (by show 38 < 47; omega)
    (portB_twin d d W aA R.A 0 0 6 Bc (by omega) (by omega) (by omega) (hbP d s W Bc hb d d (by omega) (by omega)))
    (chainB_twin d s W e z o aA aB aC aD aZ R Bc hB1 hb) ?_ ?_
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, -⟩, hP⟩ := hp
    obtain ⟨hk, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g15, g25, g27, g37, -, p14, p26⟩ :=
      G47G_get d s W e z o aA aB aC aD aZ I J
    have hc' := G47G_ind d s W e z o aA aB aC aD aZ I J 0
    have hx := i0N_lt' d s I hI
    have hy := i0N_lt' d s J hJ
    simp only [show (Atom.var 38).ev (G47G d s W e z o aA aB aC aD aZ I J) =
      (G47G d s W e z o aA aB aC aD aZ I J).getD (38 + 0) 0 from rfl, hc'] at hc
    rcases cls3 d s I with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases cls3 d s J with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ <;>
      simp [SVG, a1, a2, b1, b2] at hc
    refine ⟨⟨⟨rN d s I, rN d s J, iiN d s (i0N d s I), iiN d s (i0N d s J),
      ⟨hk, g2, g15, g25, g27, g37, g0, g0, g6⟩, rN_le d s I, rN_le d s J, by omega, by omega⟩, hP.1⟩,
      ?_, by omega, le_refl _⟩
    rw [outG, p14, p26]
    congr 1
    apply List.map_congr_left
    intro t _
    have q15 : px (G47G d s W e z o aA aB aC aD aZ I J) 15 = rN d s I := by simp only [px, g15, Int.toNat_natCast]
    have q25 : px (G47G d s W e z o aA aB aC aD aZ I J) 25 = iiN d s (i0N d s I) := by
      simp only [px, g25, Int.toNat_natCast]
    have q27 : px (G47G d s W e z o aA aB aC aD aZ I J) 27 = rN d s J := by simp only [px, g27, Int.toNat_natCast]
    have q37 : px (G47G d s W e z o aA aB aC aD aZ I J) 37 = iiN d s (i0N d s J) := by
      simp only [px, g37, Int.toNat_natCast]
    rw [q15, q25, q27, q37]
    unfold gV
    rw [ite_eq_left (by omega)]
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, hz⟩, hP⟩ := hp
    have hc' := G47G_ind d s W e z o aA aB aC aD aZ I J 0
    simp only [show (Atom.var 38).ev (G47G d s W e z o aA aB aC aD aZ I J) =
      (G47G d s W e z o aA aB aC aD aZ I J).getD (38 + 0) 0 from rfl, hc'] at hc
    refine ⟨⟨⟨I, J, hI, hJ, rfl, fun i hi => ?_⟩, hP⟩, rfl, by omega, le_refl _⟩
    rcases (show i < 0 ∨ i = 0 by omega) with h | rfl
    · exact hz i h
    · exact_mod_cast hc

def G47P (I J : ℕ) : List ℤ := G38 d s W e z o aA aB aC aD aZ I J ++ encL (SVP d s I J)

theorem G47P_get (I J : ℕ) :
    (G47P d s W e z o aA aB aC aD aZ I J).length = 47 ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 0 0 = d ∧ (G47P d s W e z o aA aB aC aD aZ I J).getD 1 0 = s ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 2 0 = W ∧ (G47P d s W e z o aA aB aC aD aZ I J).getD 3 0 = e ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 4 0 = z ∧ (G47P d s W e z o aA aB aC aD aZ I J).getD 5 0 = o ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 6 0 = aA ∧ (G47P d s W e z o aA aB aC aD aZ I J).getD 7 0 = aB ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 8 0 = aC ∧ (G47P d s W e z o aA aB aC aD aZ I J).getD 9 0 = aD ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 10 0 = aZ ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 15 0 = rN d s I ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 25 0 = iiN d s (i0N d s I) ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 27 0 = rN d s J ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 37 0 = iiN d s (i0N d s J) ∧
    (G47P d s W e z o aA aB aC aD aZ I J).getD 46 0 = (SVP d s I J).getD 8 0 ∧
    px (G47P d s W e z o aA aB aC aD aZ I J) 14 = I ∧ px (G47P d s W e z o aA aB aC aD aZ I J) 26 = J := by
  simp [G47P, G38, G26, L14, RV, SVP, encL, px]

theorem G47P_ind (I J i : ℕ) :
    (G47P d s W e z o aA aB aC aD aZ I J).getD (38 + i) 0 = (((SVP d s I J).getD i 0 : ℕ) : ℤ) := by
  rw [G47P, gd_app_ge (by rw [G38_length]; omega), G38_length, show 38 + i - 38 = i by omega, encL_getD]

/-- The output of an entry of `route … pSite`. -/
def outP (xs : List ℤ) : List ℤ := encL ((List.range W).map (pV R e z o (px xs 14) (px xs 26)))

/-- The precondition of the branch chain after `k` zero indicators. -/
def preKP (k : ℕ) (xs : List ℤ) (mm : Mem) : Prop :=
  (∃ I J : ℕ, I < d + s + d + (d + s + d) ∧ J < d + s + d + (d + s + d) ∧
    xs = G47P d s W e z o aA aB aC aD aZ I J ∧ ∀ i < k, (SVP d s I J).getD i 0 = 0) ∧
    PortsAt mm W R aA aB aC aD aZ

omit hb in
theorem constP_eq (I J t : ℕ) (hz : (SVP d s I J).getD 0 0 = 0) :
    pV R e z o I J t = if (SVP d s I J).getD 8 0 = 1 ∧ t = e then o else z := by
  have z0 := hz
  unfold pV
  rcases cls3 d s I with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
  rcases cls3 d s J with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ <;>
    simp only [SVP, eqN, a1, a2, a3, b1, b2, b3, List.getD_cons_succ, List.getD_cons_zero, Nat.sub_self,
      Nat.sub_zero, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at z0 ⊢
  all_goals (split_ifs <;> first | rfl | omega | simp_all)

include hB1 hb in
theorem chainP_twin : IsTwin (.ite (av 38) (portB (av 1) (av 1) (av 10)) constB) 47
    (preKP d s W e z o aA aB aC aD aZ R 0) (fun xs _ => outP d s W e z o R xs) (fun _ => 12 + W * 9) (fun _ => Bc) := by
  refine ite (av 38) (by show 38 < 47; omega)
    (portB_twin s s W aZ R.Z 1 1 10 Bc (by omega) (by omega) (by omega) (hbP d s W Bc hb s s (by omega) (by omega)))
    (constB_twin W e z o Bc hB1) ?_ ?_
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, -⟩, hP⟩ := hp
    obtain ⟨hk, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g15, g25, g27, g37, -, p14, p26⟩ :=
      G47P_get d s W e z o aA aB aC aD aZ I J
    have hc' := G47P_ind d s W e z o aA aB aC aD aZ I J 0
    have hx := i0N_lt' d s I hI
    have hy := i0N_lt' d s J hJ
    simp only [show (Atom.var 38).ev (G47P d s W e z o aA aB aC aD aZ I J) =
      (G47P d s W e z o aA aB aC aD aZ I J).getD (38 + 0) 0 from rfl, hc'] at hc
    rcases cls3 d s I with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases cls3 d s J with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ <;>
      simp [SVP, a1, a2, b1, b2] at hc
    refine ⟨⟨⟨rN d s I, rN d s J, iiN d s (i0N d s I), iiN d s (i0N d s J),
      ⟨hk, g2, g15, g25, g27, g37, g1, g1, g10⟩, rN_le d s I, rN_le d s J, by omega, by omega⟩, hP.2.2.2.2⟩,
      ?_, by omega, le_refl _⟩
    rw [outP, p14, p26]
    congr 1
    apply List.map_congr_left
    intro t _
    have q15 : px (G47P d s W e z o aA aB aC aD aZ I J) 15 = rN d s I := by simp only [px, g15, Int.toNat_natCast]
    have q25 : px (G47P d s W e z o aA aB aC aD aZ I J) 25 = iiN d s (i0N d s I) := by
      simp only [px, g25, Int.toNat_natCast]
    have q27 : px (G47P d s W e z o aA aB aC aD aZ I J) 27 = rN d s J := by simp only [px, g27, Int.toNat_natCast]
    have q37 : px (G47P d s W e z o aA aB aC aD aZ I J) 37 = iiN d s (i0N d s J) := by
      simp only [px, g37, Int.toNat_natCast]
    rw [q15, q25, q27, q37]
    unfold pV
    rw [ite_eq_left (by omega)]
  · intro xs mm _ hp hc
    obtain ⟨⟨I, J, hI, hJ, rfl, -⟩, hP⟩ := hp
    obtain ⟨hk, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g15, g25, g27, g37, g46, p14, p26⟩ :=
      G47P_get d s W e z o aA aB aC aD aZ I J
    have hc' := G47P_ind d s W e z o aA aB aC aD aZ I J 0
    simp only [show (Atom.var 38).ev (G47P d s W e z o aA aB aC aD aZ I J) =
      (G47P d s W e z o aA aB aC aD aZ I J).getD (38 + 0) 0 from rfl, hc'] at hc
    have hx := i0N_lt' d s I hI
    have hy := i0N_lt' d s J hJ
    have hbit : (SVP d s I J).getD 8 0 ≤ 1 := by
      have h4 : ∀ a b c d' : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → d' ≤ 1 → a * b * c * d' ≤ 1 := by
        intro a b c d' ha hb hc hd
        interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d' <;> simp
      have hs : x0N d s I * x0N d s J + (1 - uN d s I) * (1 - uN d s J) ≤ 1 := by
        rcases cls3 d s I with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;>
        rcases cls3 d s J with ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩ <;> simp [a1, a2, b1, b2]
      simp only [SVP, List.getD_cons_succ, List.getD_cons_zero]
      have := h4 _ 1 (eqN (iiN d s (i0N d s I)) (iiN d s (i0N d s J))) (eqN (rN d s I) (rN d s J)) hs (le_refl 1)
        (by unfold eqN; split_ifs <;> omega) (by unfold eqN; split_ifs <;> omega)
      simpa using this
    refine ⟨⟨(SVP d s I J).getD 8 0, ⟨hk, g2, g3, g4, g5, g46⟩, hbit⟩, ?_, by omega, le_refl _⟩
    rw [outP, p14, p26]
    congr 1
    apply List.map_congr_left
    intro t _
    have q46 : px (G47P d s W e z o aA aB aC aD aZ I J) 46 = (SVP d s I J).getD 8 0 := by
      simp only [px, g46, Int.toNat_natCast]
    have q3 : px (G47P d s W e z o aA aB aC aD aZ I J) 3 = e := by simp only [px, g3, Int.toNat_natCast]
    have q4 : px (G47P d s W e z o aA aB aC aD aZ I J) 4 = z := by simp only [px, g4, Int.toNat_natCast]
    have q5 : px (G47P d s W e z o aA aB aC aD aZ I J) 5 = o := by simp only [px, g5, Int.toNat_natCast]
    simp only [constOut, q46, q3, q4, q5]
    exact constP_eq d s e z o R I J t (by exact_mod_cast hc)

end Site

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
