import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5LeafFit
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Work

set_option autoImplicit false

/-! Supporting definitions and lemmas (`natAbs_lt`, `pow_int`, `digStep_fits`, `iterF_dig`, `digLoop_fits`, `bitStep_fits`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5 G5Iter

theorem natAbs_lt {x : ℤ} {Z : ℕ} (h1 : -((2 : ℤ) ^ Z) < x) (h2 : x < (2 : ℤ) ^ Z) : x.natAbs < 2 ^ Z := by
  have : ((x.natAbs : ℕ) : ℤ) < ((2 ^ Z : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact abs_lt.2 ⟨h1, h2⟩
  exact_mod_cast this

theorem pow_int (Z : ℕ) : ((2 ^ Z : ℕ) : ℤ) = (2 : ℤ) ^ Z := by push_cast; ring

theorem digStep_fits (Z L r s i V : ℕ) (hs : s ≤ 1) (H b : List ℤ) (hlen : H.length + 4 < 2 ^ Z)
    (hi : i < 2 ^ Z) (hV : V * r + s * SampledCodes.slot (i % L) < 2 ^ Z) (hZ : 16 ≤ 2 ^ Z) :
    digStep.Fits Z [(L : ℤ), (r : ℤ), (s : ℤ)] ⟨b, H ++ [(i : ℤ), (V : ℤ)]⟩ := by
  simp only [digStep, av, al, LProg.Fits, LProg.run, Op.app, List.append_assoc, ev_var, ev_lit,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, top2_fst, top2_snd]
  have hm : (i : ℤ) % (L : ℤ) = ((i % L : ℕ) : ℤ) := by norm_cast
  have hd : (i : ℤ) / (L : ℤ) = ((i / L : ℕ) : ℤ) := by norm_cast
  have hum : i % L ≤ i := Nat.mod_le _ _
  have hdl : i / L ≤ i := Nat.div_le_self _ _
  rw [hm, hd]
  have hsl : SampledCodes.slot (i % L) = 9 * (i % L / 11) + if i % L % 11 < 9 then i % L % 11 else i % L % 11 - 3 :=
    rfl
  rw [hsl] at hV
  generalize hQ : V * r = Q at hV
  have hVr : ((Q : ℕ) : ℤ) = (V : ℤ) * (r : ℤ) := by rw [← hQ]; push_cast; ring
  rw [← hVr]
  generalize i % L = u at hum hV ⊢
  generalize i / L = q at hdl ⊢
  have hP := pow_int Z
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hc : ((u : ℤ) % 11 < 9) ↔ u % 11 < 9 := by omega
  simp only [hc]
  interval_cases s <;> by_cases hu9 : u % 11 < 9 <;> simp only [hu9, ↓reduceIte] at hV ⊢ <;> split_ands <;>
    omega

theorem iterF_dig (Z L r s : ℕ) (hs : s ≤ 1) (hL : 0 < L) (hr : 1 ≤ r)
    (hsl : ∀ d < L, s * SampledCodes.slot d < r) (b : List ℤ) (hZ : 16 ≤ 2 ^ Z) :
    ∀ (k c i V : ℕ) (H : List ℤ), H.length + 2 * k + 2 < 2 ^ Z → i < 2 ^ Z → (V + 1) * r ^ k < 2 ^ Z →
      iterF (fun _ m' => digStep.run [(L : ℤ), (r : ℤ), (s : ℤ)] m')
        (fun _ m' => digStep.Fits Z [(L : ℤ), (r : ℤ), (s : ℤ)] m') c k ⟨b, H ++ [(i : ℤ), (V : ℤ)]⟩
  | 0, _, _, _, _, _, _, _ => trivial
  | k + 1, c, i, V, H, hl, hi, hV => by
    have h1 := hsl (i % L) (Nat.mod_lt _ hL)
    have hrk : r ≤ r ^ (k + 1) := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (k + 1) := Nat.pow_le_pow_right hr (by omega)
    have h2 : V * r + s * SampledCodes.slot (i % L) + 1 ≤ (V + 1) * r := by nlinarith
    have h3 : (V + 1) * r ≤ (V + 1) * r ^ (k + 1) := Nat.mul_le_mul_left _ hrk
    refine ⟨digStep_fits Z L r s i V hs H b (by omega) hi (by omega) hZ, ?_⟩
    dsimp only
    rw [digStep_run L r s i V hs H b]
    apply iterF_dig Z L r s hs hL hr hsl b hZ k (c + 1) (i / L) _ (H ++ [(i : ℤ), (V : ℤ)])
      (by simp; omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hi)
    calc (V * r + s * SampledCodes.slot (i % L) + 1) * r ^ k ≤ (V + 1) * r * r ^ k :=
          Nat.mul_le_mul_right _ h2
      _ = (V + 1) * r ^ (k + 1) := by ring
      _ < 2 ^ Z := hV

theorem digLoop_fits (Z g L r s i V : ℕ) (hs : s ≤ 1) (hL : 0 < L) (hr : 1 ≤ r)
    (hsl : ∀ d < L, s * SampledCodes.slot d < r) (H b : List ℤ) (hlen : H.length + 2 * g + 2 < 2 ^ Z)
    (hi : i < 2 ^ Z) (hV : (V + 1) * r ^ g < 2 ^ Z) (hZ : 16 ≤ 2 ^ Z) :
    digLoop.Fits Z [(g : ℤ), (L : ℤ), (r : ℤ), (s : ℤ)] ⟨b, H ++ [(i : ℤ), (V : ℤ)]⟩ := by
  simp only [digLoop, LProg.Fits, ev_var, av, List.getD_cons_zero, Int.toNat_natCast]
  have hf : (fun (c : ℕ) (m' : Mem) => (digStep.call 3 5 [Atom.var 1, Atom.var 2, Atom.var 3]).run
      ([(g : ℤ), (L : ℤ), (r : ℤ), (s : ℤ)] ++ [(c : ℤ)]) m') = fun _ m' => digStep.run [(L : ℤ), (r : ℤ), (s : ℤ)] m' := by
    funext c m'
    rw [run_call (by simp) (by simp) (by simp [Atom.WS])]
    simp [argVals, ev_var]
  have hF : (fun (c : ℕ) (m' : Mem) => (digStep.call 3 5 [Atom.var 1, Atom.var 2, Atom.var 3]).Fits Z
      ([(g : ℤ), (L : ℤ), (r : ℤ), (s : ℤ)] ++ [(c : ℤ)]) m') =
        fun _ m' => digStep.Fits Z [(L : ℤ), (r : ℤ), (s : ℤ)] m' := by
    funext c m'
    rw [fits_call (by simp) (by simp) (by simp [Atom.WS])]
    simp [argVals, ev_var]
  rw [hf, hF]
  exact iterF_dig Z L r s hs hL hr hsl b hZ g 0 i V H hlen hi hV

theorem bitStep_fits (Z v : ℕ) (H b : List ℤ) (hlen : H.length + 2 < 2 ^ Z) (hb : b.length + 1 < 2 ^ Z)
    (hv : v < 2 ^ Z) : bitStep.Fits Z [] ⟨b, H ++ [(v : ℤ)]⟩ := by
  simp only [bitStep, av, al, LProg.Fits, LProg.run, Op.app, ev_var, ev_lit,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, top_snoc]
  simp only [List.length_append, List.length_cons, List.length_nil]
  split_ands <;> omega

theorem iterF_bit (Z : ℕ) : ∀ (k c v : ℕ) (H b : List ℤ), H.length + k + 1 < 2 ^ Z → b.length + k < 2 ^ Z →
    v < 2 ^ Z → iterF (fun _ m' => bitStep.run [] m') (fun _ m' => bitStep.Fits Z [] m') c k ⟨b, H ++ [(v : ℤ)]⟩
  | 0, _, _, _, _, _, _, _ => trivial
  | k + 1, c, v, H, b, hl, hb, hv => by
    refine ⟨bitStep_fits Z v H b (by omega) (by omega) hv, ?_⟩
    dsimp only
    rw [bitStep_run v H b]
    exact iterF_bit Z k (c + 1) (v / 2) (H ++ [(v : ℤ)]) (b ++ [((v % 2 : ℕ) : ℤ)]) (by simp; omega)
      (by simp; omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hv)

theorem bitLoop_fits (Z K v : ℕ) (H b : List ℤ) (hlen : H.length + K + 1 < 2 ^ Z) (hb : b.length + K < 2 ^ Z)
    (hv : v < 2 ^ Z) : bitLoop.Fits Z [(K : ℤ)] ⟨b, H ++ [(v : ℤ)]⟩ := by
  simp only [bitLoop, LProg.Fits, ev_var, av, List.getD_cons_zero, Int.toNat_natCast]
  have hf : (fun (c : ℕ) (m' : Mem) => (bitStep.call 0 2 []).run ([(K : ℤ)] ++ [(c : ℤ)]) m') =
      fun _ m' => bitStep.run [] m' := by
    funext c m'
    rw [run_call (by simp) (by simp) (by simp)]
    rfl
  have hF : (fun (c : ℕ) (m' : Mem) => (bitStep.call 0 2 []).Fits Z ([(K : ℤ)] ++ [(c : ℤ)]) m') =
      fun _ m' => bitStep.Fits Z [] m' := by
    funext c m'
    rw [fits_call (by simp) (by simp) (by simp)]
    rfl
  rw [hf, hF]
  exact iterF_bit Z K 0 v H b hlen hb hv

theorem seedStep_fits (Z Bq M g L r s K addr a : ℕ) (hs : s ≤ 1) (hL : 0 < L) (hr : 1 ≤ r)
    (hsl : ∀ d < L, s * SampledCodes.slot d < r) (Hh b : List ℤ) (ha : Hh.getD addr 0 = (a : ℤ))
    (haddr : addr < Hh.length) (hav : a < 2 ^ Z) (hlen : Hh.length + 2 * g + K + 4 < 2 ^ Z)
    (hb : b.length + K < 2 ^ Z) (hrg : r ^ g < 2 ^ Z) (hZ : 16 ≤ 2 ^ Z) :
    seedStep.Fits Z (sArgs Bq M g L r s K addr) ⟨b, Hh⟩ := by
  have hidx : (if a < Bq then a % M else 0) ≤ a := by split_ifs; exact Nat.mod_le _ _; omega
  have hZ0 : Z ≠ 0 := by rintro rfl; simp at hZ
  have hmod : ((a : ℤ) % (M : ℤ)) = ((a % M : ℕ) : ℤ) := by norm_cast
  have hmle : a % M ≤ a := Nat.mod_le _ _
  obtain ⟨H1, hl1, he1⟩ := digLoop_run g L r s (if a < Bq then a % M else 0) 0 hs hL Hh b
  simp only [Nat.cast_zero] at he1
  have hhv := hornerV_lt L r (fun d => s * SampledCodes.slot d) hsl hL g (if a < Bq then a % M else 0) 0 (by simp)
  simp only [seedStep, sArgs, av, al, LProg.Fits, LProg.run, Op.app, ev_var, ev_lit, List.append_assoc,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ha, seedIdx_eq]
  rw [fits_call (by simp) (by simp) (by simp [Atom.WS]), fits_call (by simp) (by simp) (by simp [Atom.WS]),
    run_call (by simp) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ]
  rw [he1]
  simp only [hmod, Int.natAbs_natCast, List.length_append, List.length_cons, List.length_nil]
  refine ⟨haddr, by split_ifs <;> simp [hZ0], by omega, by omega, by omega, by omega,
    digLoop_fits Z g L r s _ 0 hs hL hr hsl Hh b (by omega) (by omega) (by simpa using hrg) hZ, ?_⟩
  have := bitLoop_fits Z K (hornerV L r (fun d => s * SampledCodes.slot d) g (if a < Bq then a % M else 0) 0)
    (H1 ++ [(((if a < Bq then a % M else 0) / L ^ g : ℕ) : ℤ)]) b (by simp; omega) hb (by simp at hhv; omega)
  simpa only [List.append_assoc, List.singleton_append] using this

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
