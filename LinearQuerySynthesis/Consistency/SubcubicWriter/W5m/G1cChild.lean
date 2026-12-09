import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cOut

set_option autoImplicit false

/-! Supporting definitions and lemmas (`ofFamily'`, `outWordP_ws`, `BnV`, `outD`, `Lw`, `outWord_u`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
  ComplexFeedbackFull

theorem ofFamily' {ι : Type} {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} {preF : ι → List ℤ → Mem → Prop} {outF : ι → List ℤ → Mem → List ℤ}
    {WF BF : ι → List ℤ → ℕ} (h : ∀ p, IsTwin T k (preF p) (outF p) (WF p) (BF p)) (hws : T.WS k)
    (hsel : ∀ xs m, xs.length = k → pre xs m →
      ∃ p, preF p xs m ∧ outF p xs m = out xs m ∧ WF p xs ≤ W xs ∧ BF p xs ≤ B xs) :
    IsTwin T k pre out W B where
  ws := hws
  run xs m hk hp := by
    obtain ⟨p, h1, h2, -, -⟩ := hsel xs m hk hp
    rw [← h2]; exact (h p).run xs m hk h1
  work xs m hk hp := by
    obtain ⟨p, h1, -, h3, -⟩ := hsel xs m hk hp
    exact ((h p).work xs m hk h1).trans h3
  fits Z xs m hk hp hB hE hM h1 h2 := by
    obtain ⟨p, a1, -, a3, a4⟩ := hsel xs m hk hp
    exact (h p).fits Z xs m hk a1 (a4.trans hB) hE hM (by omega) (by omega)

theorem outWordP_ws : outWordP.WS 16 :=
  (outWordN_twin 0 1 1 0 0 0 0 0 0 0 0 0 false 0 0 0 (fun _ _ _ => 0) (by simp [Iv]) (by simp [Jv]) (le_refl 1) 100
    (fun Z hZ => le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)) (by simp)).ws

section Child

variable (K : Kernel) (d s base z o e m grid V : ℕ) (R : Ports d s) (H : side d s + side d s ≤ K.k ^ K.h) (aK : ℕ)

/-- The width number for `childPins_twin_explicit`. -/
def BnV : ℕ := (K.k ^ K.h + 1) * (K.k ^ K.h + 1) * (K.W + 1) + base + (m + 1) * K.cost + K.p + K.gs.length +
  (m + 1) * (e + e) + grid + V + d + s

/-- Child word `(k, i, j)` on natural indices (empty outside). -/
def outD (k i j : ℕ) : List ℕ :=
  if h : i < d ∧ j < d then outWord K base z o e m grid V R H (decide (k ≠ 0)) ⟨i, h.1⟩ ⟨j, h.2⟩ else []

/-- The parameters of one child word. -/
def Lw (imag : Bool) (i j : Fin d) : List ℤ :=
  [(K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.cost : ℤ), ((K.p + K.gs.length : ℕ) : ℤ), (d : ℤ), (s : ℤ), (base : ℤ),
    (e : ℤ), (m : ℤ), (grid : ℤ), (V : ℤ), (z : ℤ), (if imag then 1 else 0), ((i : ℕ) : ℤ), ((j : ℕ) : ℤ), (aK : ℤ)]

/-- **One child word, uniform in `(imag, i, j)`.** -/
theorem outWord_u : IsTwin outWordP 16
    (fun xs mm => (∃ (imag : Bool) (i j : Fin d), xs = Lw K d s base z e m grid V aK imag i j) ∧
      HeapAt mm aK (encPort K.W (kOut K)))
    (fun xs _ => encL (outD K d s base z o e m grid V R H (px xs 12) (px xs 13) (px xs 14)))
    (fun _ => 25 + 10 * K.W + 12 * V) (fun _ => (BnV K d s base e m grid V).size + 3) := by
  refine ofFamily' (ι := Bool × Fin d × Fin d)
    (fun p => outWord_twin_explicit K d s base z o e m grid V R H p.1 p.2.1 p.2.2 aK) outWordP_ws ?_
  intro xs mm _ hp
  obtain ⟨⟨imag, i, j, rfl⟩, hT⟩ := hp
  refine ⟨(imag, i, j), ⟨rfl, hT⟩, ?_, le_refl _, le_refl _⟩
  cases imag <;> simp [px, outD, Lw, i.isLt, j.isLt]

/-- The parameters of the child loop. -/
def L13 : List ℤ :=
  [(K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.cost : ℤ), ((K.p + K.gs.length : ℕ) : ℤ), (d : ℤ), (s : ℤ), (base : ℤ),
    (e : ℤ), (m : ℤ), (grid : ℤ), (V : ℤ), (z : ℤ), (aK : ℤ)]

/-- The parameters of the call for word `q`. -/
def CL (q : ℕ) : List ℤ :=
  L13 K d s base z e m grid V aK ++ encL [d * d, d * d + d * d, q, q / 2, q % 2, q / 2 / d, q / 2 % d]

theorem argVals_CL (q : ℕ) (hq : q < d * d + d * d) :
    ∃ (hi : q / 2 / d < d) (hj : q / 2 % d < d), argVals (CL K d s base z e m grid V aK q)
      [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9, av 10, av 11, av 17, av 18, av 19, av 12] =
      Lw K d s base z e m grid V aK (decide (q % 2 ≠ 0)) ⟨q / 2 / d, hi⟩ ⟨q / 2 % d, hj⟩ := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hq
    · exact h
  have hi : q / 2 / d < d := by rw [Nat.div_lt_iff_lt_mul hd]; omega
  refine ⟨hi, Nat.mod_lt _ hd, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;>
    simp [argVals, CL, L13, Lw, encL, Atom.ev, h]

theorem callC_twin : IsTwin (outWordP.call 16 20 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9, av 10,
      av 11, av 17, av 18, av 19, av 12]) 20
    (fun ys mm => (∃ q : ℕ, q < d * d + d * d ∧ ys = CL K d s base z e m grid V aK q) ∧
      HeapAt mm aK (encPort K.W (kOut K)))
    (fun ys _ => encL (outD K d s base z o e m grid V R H (px ys 15 % 2) (px ys 15 / 2 / d) (px ys 15 / 2 % d)))
    (fun _ => 25 + 10 * K.W + 12 * V) (fun _ => (BnV K d s base e m grid V).size + 3) := by
  refine weaken (call (outWord_u K d s base z o e m grid V R H aK) _ rfl (by simp [Atom.WS]) _ ?_)
    (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_refl _) ?_
  · intro ys mm _ hp
    obtain ⟨⟨q, hq, rfl⟩, hT⟩ := hp
    obtain ⟨hi, hj, he⟩ := argVals_CL K d s base z e m grid V aK q hq
    exact ⟨⟨_, _, _, he⟩, hT⟩
  · intro ys mm _ hp
    obtain ⟨⟨q, hq, rfl⟩, -⟩ := hp
    obtain ⟨hi, hj, he⟩ := argVals_CL K d s base z e m grid V aK q hq
    rw [he]
    have h15 : px (CL K d s base z e m grid V aK q) 15 = q := by simp [px, CL, L13, encL]
    rw [h15]
    simp only [px, Lw, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]
  · intro _ _ _ _
    simp [argsLmax, Atom.lmax]

theorem idx_lt (q : ℕ) (hq : q < d * d + d * d) : q / 2 / d < d ∧ q / 2 % d < d := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hq
    · exact h
  exact ⟨by rw [Nat.div_lt_iff_lt_mul hd]; omega, Nat.mod_lt _ hd⟩

theorem chain_cell (q : ℕ) :
    chain (L13 K d s base z e m grid V aK ++ encL [d * d, d * d + d * d, q])
      [(.div, av 15, al 2), (.mod, av 15, al 2), (.div, av 16, av 4), (.mod, av 16, av 4)] =
      CL K d s base z e m grid V aK q := by
  simp only [chain, CL, L13, encL, List.map_cons, List.map_nil, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero]
  push_cast
  rfl

theorem cellC_twin : IsTwin cellC 16
    (fun ys mm => (∃ q : ℕ, q < d * d + d * d ∧ ys = L13 K d s base z e m grid V aK ++ encL [d * d, d * d + d * d, q]) ∧
      HeapAt mm aK (encPort K.W (kOut K)))
    (fun ys _ => encL (outD K d s base z o e m grid V R H (px ys 15 % 2) (px ys 15 / 2 / d) (px ys 15 / 2 % d)))
    (fun _ => 4 + (25 + 10 * K.W + 12 * V)) (fun _ => (BnV K d s base e m grid V).size + 3) := by
  refine binds_twin _ (by simp [ChainWS, Atom.WS]) (callC_twin K d s base z o e m grid V R H aK) ?_ ?_
  · intro ys mm _ hp
    obtain ⟨⟨q, hq, rfl⟩, hT⟩ := hp
    rw [chain_cell]
    refine ⟨⟨⟨q, hq, rfl⟩, hT⟩, ?_, by simp, le_refl _⟩
    simp [px, CL, L13, encL]
  · intro Z ys mm _ hp _ hE _
    obtain ⟨⟨q, hq, rfl⟩, -⟩ := hp
    have hqZ : q < 2 ^ Z := by
      have := hE (q : ℤ) (by simp [encL])
      simpa using this
    rw [chain_cell, show CL K d s base z e m grid V aK q = (L13 K d s base z e m grid V aK ++
      encL [d * d, d * d + d * d, q]) ++ encL [q / 2, q % 2, q / 2 / d, q / 2 % d] by simp [CL, encL]]
    refine envB_append hE ?_
    have h1 := Nat.div_le_self (q / 2) d
    have h2 := Nat.mod_le (q / 2) d
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> omega

theorem loopC_twin : IsTwin (.loop (av 14) cellC) 15
    (fun xs mm => xs = L13 K d s base z e m grid V aK ++ encL [d * d, d * d + d * d] ∧
      HeapAt mm aK (encPort K.W (kOut K)))
    (fun _ _ => encAP (fun i j k => outWord K base z o e m grid V R H (decide (k ≠ 0)) i j))
    (fun _ => 2 + (d * d + d * d) * (31 + 10 * K.W + 12 * V)) (fun _ => (BnV K d s base e m grid V).size + 3) := by
  have e14 : ((Atom.var 14).ev (L13 K d s base z e m grid V aK ++ encL [d * d, d * d + d * d])).toNat =
      d * d + d * d := by
    simp only [L13, encL, List.map_cons, List.map_nil, Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
  have hS : Stable (fun xs mm => xs = L13 K d s base z e m grid V aK ++ encL [d * d, d * d + d * d] ∧
      HeapAt mm aK (encPort K.W (kOut K))) := fun _ _ P env hp => ⟨hp.1, heapAt_run hp.2 P env⟩
  refine weaken (loopS (B := fun _ => (BnV K d s base e m grid V).size + 3) (av 14) (by show 14 < 15; omega) rfl hS
    (cellC_twin K d s base z o e m grid V R H aK) ?_ (fun _ _ _ _ _ _ => le_refl _)) (fun _ _ _ h => h) ?_ ?_
    (fun _ _ _ _ => le_refl _)
  · intro xs mm q _ hp hq
    obtain ⟨rfl, hT⟩ := hp
    rw [e14] at hq
    exact ⟨⟨q, hq, by simp [encL]⟩, hT⟩
  · intro xs mm _ hp
    obtain ⟨rfl, -⟩ := hp
    rw [e14, encAP_eq]
    apply List.flatMap_congr
    intro q hq
    have hq' := List.mem_range.1 hq
    obtain ⟨hi, hj⟩ := idx_lt d q hq'
    have h15 : px (L13 K d s base z e m grid V aK ++ encL [d * d, d * d + d * d] ++ [(q : ℤ)]) 15 = q := by
      simp [px, L13, encL]
    rw [h15]
    simp [extQ, ext3, outD, hi, hj, Nat.mod_lt q (show 0 < 2 by norm_num), Fin.ext_iff]
  · intro xs mm _ hp
    obtain ⟨rfl, -⟩ := hp
    rw [e14, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h : 4 + (25 + 10 * K.W + 12 * V) + 2 = 31 + 10 * K.W + 12 * V := by omega
    exact Nat.le_of_eq (by rw [h])

/-- **All rounded child words, explicit twin (`childPins_twin_explicit`)**: work
`4 + 2 d d (31 + 10 W + 12 V)`, width bound `B.size + 3`. -/
theorem childPins_twin_explicit : IsTwin childP 13
    (fun xs mm => xs = [(K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.cost : ℤ), ((K.p + K.gs.length : ℕ) : ℤ), (d : ℤ),
      (s : ℤ), (base : ℤ), (e : ℤ), (m : ℤ), (grid : ℤ), (V : ℤ), (z : ℤ), (aK : ℤ)] ∧
      HeapAt mm aK (encPort K.W (kOut K)))
    (fun _ _ => encAP (fun i j k => outWord K base z o e m grid V R H (decide (k ≠ 0)) i j))
    (fun _ => 2 + (2 + (d * d + d * d) * (31 + 10 * K.W + 12 * V))) (fun _ => (BnV K d s base e m grid V).size + 3) := by
  refine binds_twin _ (by simp [ChainWS, Atom.WS]) (loopC_twin K d s base z o e m grid V R H aK) ?_ ?_
  · intro xs mm _ hp
    obtain ⟨rfl, hT⟩ := hp
    refine ⟨⟨?_, hT⟩, rfl, by simp, le_refl _⟩
    simp only [chain, L13, encL, List.map_cons, List.map_nil, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    rfl
  · intro Z xs mm _ hp hB hE _
    obtain ⟨rfl, -⟩ := hp
    have hZ := pow_bound _ 3 Z (le_refl _) hB
    have hN : d * d ≤ (K.k ^ K.h + 1) * (K.k ^ K.h + 1) * (K.W + 1) := by
      simp only [side] at H
      calc d * d ≤ (K.k ^ K.h + 1) * (K.k ^ K.h + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    have hc : chain [(K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.cost : ℤ), ((K.p + K.gs.length : ℕ) : ℤ), (d : ℤ),
        (s : ℤ), (base : ℤ), (e : ℤ), (m : ℤ), (grid : ℤ), (V : ℤ), (z : ℤ), (aK : ℤ)]
        [(.mul, av 4, av 4), (.add, av 13, av 13)] = L13 K d s base z e m grid V aK ++ encL [d * d, d * d + d * d] := by
      simp only [chain, L13, encL, List.map_cons, List.map_nil, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      push_cast
      rfl
    rw [hc]
    refine envB_append hE ?_
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    simp only [BnV] at hZ
    rcases hn with rfl | rfl <;> omega

end Child

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
