import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgG

set_option autoImplicit false

/-!
`formPart k r` at depth `19` (the line `[h, aT, aC, lev, x, oa, ob, base]`, then the level data
`[1, h - lev, H, 2H, aT + 2H, P, aT + 2H + 1, cnt, c, F, 1]`): the indices of the form line, then `formT`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit

theorem dotEnc_congr (n : ℕ) (c c' : ℕ → ℤ) (y y' : ℕ → ℕ) (hc : ∀ t < n, c t = c' t) (hy : ∀ t < n, y t = y' t) :
    dotEnc n c y = dotEnc n c' y' := by
  unfold dotEnc
  congr 2
  apply List.flatMap_congr; intro t ht
  have := List.mem_range.mp ht
  rw [hc t this, hy t this]

theorem formEnc_congr (n : ℕ) (c c' : ℕ → ℕ → ℤ) (y y' : ℕ → ℕ → ℕ) (hc : ∀ i < n, ∀ j < n, c i j = c' i j)
    (hy : ∀ i < n, ∀ j < n, y i j = y' i j) : formEnc n c y = formEnc n c' y' := by
  unfold formEnc
  congr 2
  apply List.flatMap_congr; intro i hi
  have := List.mem_range.mp hi
  exact dotEnc_congr n _ _ _ _ (hc i this) (hy i this)

/-- The form-line branch at depth `19`. -/
def formPart (k r : ℕ) : LProg :=
  chain [(.add, .var 16, .var 16), (.div, .var 4, .var 19), (.div, .var 4, .var 16), (.mod, .var 21, .lit 2),
      (.mod, .var 4, .var 16), (.div, .var 23, .var 13), (.mod, .var 23, .var 13), (.sub, .var 6, .var 5),
      (.mul, .var 22, .var 26), (.add, .var 5, .var 27), (.mul, .lit k, .var 13), (.mul, .lit (r * k * k), .var 22),
      (.mul, .lit (k * k), .var 20), (.add, .var 2, .var 30), (.add, .var 32, .var 31)] <|
  (formT k).call 8 34 [.lit (k * k), .var 24, .var 25, .var 28, .var 13, .var 29, .var 33, .lit k]

theorem coefTab_length {k r : ℕ} (q : Scheme k r) : (coefTab q).length = 3 * (r * (k * k)) := by
  simp [coefTab, List.length_flatMap]; ring

/-- The line data at depth `19` for the form and output branches. -/
def env19 (k r h aT aC lev x oa ob base : ℕ) : List ℤ :=
  [(h : ℤ), (aT : ℤ), (aC : ℤ), (lev : ℤ), (x : ℤ), (oa : ℤ), (ob : ℤ), (base : ℤ), 1, ((h - lev : ℕ) : ℤ),
    ((h - lev - 1 : ℕ) : ℤ), ((2 * (h - lev - 1) : ℕ) : ℤ), ((aT + 2 * (h - lev - 1) : ℕ) : ℤ),
    ((k ^ (h - lev - 1) : ℕ) : ℤ), ((aT + 2 * (h - lev - 1) + 1 : ℕ) : ℤ), ((count k r (h - lev - 1) : ℕ) : ℤ),
    ((cells k (h - lev - 1) : ℕ) : ℤ), ((2 * r * cells k (h - lev - 1) : ℕ) : ℤ)]

/-- The fit width of the form branch. -/
def formPB (k r Y x c : ℕ) : ℕ :=
  (Y + (k * k + k + 2) * (c + 1) * (k + 1) + x + 2 * c + 3 * (r * (k * k)) + 2).size + litMax k + k * k + r * k * k + 2

set_option maxHeartbeats 2000000 in
/-- **The form branch.** -/
theorem formPart_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) (h aT aC lev x oa ob base Y : ℕ)
    (_hlev : lev < h) (hx : x < 2 * r * cells k (h - lev - 1)) (hoa : oa ≤ Y) (hob : ob ≤ Y) :
    IsTwin (formPart k r) 19
      (fun xs m => xs = env19 k r h aT aC lev x oa ob base ++ [1] ∧ HeapAt m aC (coefTab q))
      (fun _ _ => formLineEnc q (h - lev - 1) oa ob x)
      (fun _ => 15 + (2 + k * k * (60 + 8 * k + 2) + 2 * (formTail k).length))
      (fun _ => formPB k r Y x (cells k (h - lev - 1))) := by
  set H := h - lev - 1 with hH
  set P := k ^ H with hP
  set c := cells k H with hc
  have hcP : c = P * P := rfl
  have hPpos : 0 < P := pow_pos hk H
  have hcpos : 0 < c := Nat.mul_pos hPpos hPpos
  set t := x / (2 * c) with ht
  set sd := x / c % 2 with hsd
  set z := x % c with hz
  set U := z / P with hU
  set V := z % P with hV
  set o := (if sd = 0 then oa else ob) with ho
  set cbo := sd * (r * k * k) + t * (k * k) with hcbo
  have htr : t < r := by rw [ht, Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
  have hsd2 : sd < 2 := Nat.mod_lt _ (by norm_num)
  have hzc : z < c := Nat.mod_lt _ hcpos
  have hUP : U < P := by rw [hU, Nat.div_lt_iff_lt_mul hPpos]; rw [hcP] at hzc; exact hzc
  have hVP : V < P := Nat.mod_lt _ hPpos
  have hcbo_le : cbo + k * k ≤ (coefTab q).length := by
    rw [coefTab_length, hcbo]
    have : t * (k * k) + k * k ≤ r * (k * k) := by nlinarith
    have : sd * (r * k * k) ≤ r * (k * k) := by
      have : sd ≤ 1 := by omega
      calc sd * (r * k * k) ≤ 1 * (r * k * k) := Nat.mul_le_mul_right _ this
        _ = r * (k * k) := by ring
    omega
  have hP1 : 1 ≤ k * P := Nat.mul_pos hk hPpos
  have hoY : o ≤ Y := by rw [ho]; split_ifs <;> assumption
  set X0 := Y + (k * k + k + 2) * (c + 1) * (k + 1) with hX0
  have hX : o + (k * P + U) * (k * P) + k * P + V ≤ X0 := by
    have e1 : (k * P + U) * (k * P) ≤ (k * k + k) * c := by
      have : k * P + U ≤ (k + 1) * P := by nlinarith
      calc (k * P + U) * (k * P) ≤ ((k + 1) * P) * (k * P) := Nat.mul_le_mul_right _ this
        _ = (k * k + k) * c := by rw [hcP]; ring
    have e2 : k * P + V ≤ (k + 1) * c := by
      have : P ≤ c := by rw [hcP]; exact Nat.le_mul_of_pos_right _ hPpos
      nlinarith
    have e3 : (k * k + k) * c + (k + 1) * c ≤ (k * k + k + 2) * (c + 1) * (k + 1) := by nlinarith
    omega
  -- the call of `formT`
  have hF := formT_twin q U V o P (k * P) aC cbo X0 hk hcbo_le hP1 hX
  set ops : List (IBC.Op × Atom × Atom) := [(.add, .var 16, .var 16), (.div, .var 4, .var 19), (.div, .var 4, .var 16),
      (.mod, .var 21, .lit 2), (.mod, .var 4, .var 16), (.div, .var 23, .var 13), (.mod, .var 23, .var 13),
      (.sub, .var 6, .var 5), (.mul, .var 22, .var 26), (.add, .var 5, .var 27), (.mul, .lit k, .var 13),
      (.mul, .lit (r * k * k), .var 22), (.mul, .lit (k * k), .var 20), (.add, .var 2, .var 30),
      (.add, .var 32, .var 31)] with hops
  have hargs : argVals (env19 k r h aT aC lev x oa ob base ++ [1] ++
      chainVals ops (env19 k r h aT aC lev x oa ob base ++ [1]))
      [.lit (k * k), .var 24, .var 25, .var 28, .var 13, .var 29, .var 33, .lit k] =
      [((k * k : ℕ) : ℤ), (U : ℤ), (V : ℤ), (o : ℤ), (P : ℤ), ((k * P : ℕ) : ℤ), ((aC + cbo : ℕ) : ℤ), (k : ℤ)] := by
    have hsdz : (x : ℤ) / (c : ℤ) % 2 = (sd : ℤ) := by rw [hsd]; push_cast; rfl
    have htz : (x : ℤ) / ((c : ℤ) + (c : ℤ)) = (t : ℤ) := by rw [ht, ← two_mul]; push_cast; rfl
    have hUz : (x : ℤ) % (c : ℤ) / (P : ℤ) = (U : ℤ) := by rw [hU, hz]; push_cast; rfl
    have hVz : (x : ℤ) % (c : ℤ) % (P : ℤ) = (V : ℤ) := by rw [hV, hz]; push_cast; rfl
    have hPz : (k : ℤ) ^ H = (P : ℤ) := by rw [hP]; push_cast; rfl
    simp [argVals, chainVals, env19, Atom.ev, hops]
    simp only [← hH, ← hc, hUz, hVz, hPz, hsdz, htz, true_or, true_and]
    refine ⟨?_, ?_⟩
    · rw [ho]
      rcases (show sd = 0 ∨ sd = 1 by omega) with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    · rw [hcbo]; push_cast; ring
  have hlenops : ops.length = 15 := by rw [hops]; rfl
  have hC := TW5.callS (k := 19 + ops.length)
    (pre := fun ys m => ys = env19 k r h aT aC lev x oa ob base ++ [1] ++
      chainVals ops (env19 k r h aT aC lev x oa ob base ++ [1]) ∧ HeapAt m aC (coefTab q)) hF
    [.lit (k * k), .var 24, .var 25, .var 28, .var 13, .var 29, .var 33, .lit k] rfl
    (by rw [hlenops]; simp [Atom.WS])
    (by rintro ys m - ⟨rfl, hT⟩; rw [hargs]; exact ⟨rfl, hT⟩)
  have hch := chain_twin ops (k := 19) (pre := fun xs m => xs = env19 k r h aT aC lev x oa ob base ++ [1] ∧
      HeapAt m aC (coefTab q)) (B := fun _ => formPB k r Y x c)
    (by rw [hops]; simp [ChainWS, Atom.WS]) hC
    (by rintro xs m - ⟨rfl, hT⟩; exact ⟨rfl, hT⟩)
    (by
      rintro xs m - ⟨rfl, -⟩
      have hkk : k * k ≤ 3 * (r * (k * k)) := by nlinarith
      simp only [max_le_iff]
      refine ⟨?_, ?_⟩
      · unfold formTB formPB
        have := Nat.size_le_size (show X0 + k * k ≤ Y + (k * k + k + 2) * (c + 1) * (k + 1) + x + 2 * c +
          3 * (r * (k * k)) + 2 by rw [hX0]; omega)
        omega
      · simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
          Int.natAbs_mul, Int.natAbs_natCast]
        unfold formPB
        have := Nat.le_mul_self k
        omega)
    (by
      rintro Z xs m - ⟨rfl, hT⟩ hBZ hM v hv
      have hcap : Y + (k * k + k + 2) * (c + 1) * (k + 1) + x + 2 * c + 3 * (r * (k * k)) + 2 < 2 ^ Z :=
        lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold formPB at hBZ; omega))
      have hHl := hT.1
      rw [coefTab_length] at hHl
      have hHZ := hM.2.2.2
      have hsdz : (x : ℤ) / (c : ℤ) % 2 = (sd : ℤ) := by rw [hsd]; push_cast; rfl
      have htz : (x : ℤ) / ((c : ℤ) + (c : ℤ)) = (t : ℤ) := by rw [ht, ← two_mul]; push_cast; rfl
      have hUz : (x : ℤ) % (c : ℤ) / (P : ℤ) = (U : ℤ) := by rw [hU, hz]; push_cast; rfl
      have hVz : (x : ℤ) % (c : ℤ) % (P : ℤ) = (V : ℤ) := by rw [hV, hz]; push_cast; rfl
      have hPz : (k : ℤ) ^ H = (P : ℤ) := by rw [hP]; push_cast; rfl
      have hxc : (x : ℤ) / (c : ℤ) = ((x / c : ℕ) : ℤ) := by push_cast; rfl
      have hzz : (x : ℤ) % (c : ℤ) = (z : ℤ) := by rw [hz]; push_cast; rfl
      have hUz' : (z : ℤ) / (P : ℤ) = (U : ℤ) := by rw [hU]; push_cast; rfl
      have hVz' : (z : ℤ) % (P : ℤ) = (V : ℤ) := by rw [hV]; push_cast; rfl
      simp [chainVals, env19, Atom.ev, hops] at hv
      have hsdz' : ((x / c : ℕ) : ℤ) % 2 = (sd : ℤ) := by rw [hsd]; push_cast; rfl
      simp only [← hH, ← hc, hPz, htz, hxc, hzz, hUz', hVz', hsdz'] at hv
      have b1 : t ≤ x := Nat.div_le_self _ _
      have b2 : x / c ≤ x := Nat.div_le_self _ _
      have b3 : P ≤ c := by rw [hcP]; exact Nat.le_mul_of_pos_right _ hPpos
      have b4 : k * P ≤ (k * k + k + 2) * (c + 1) * (k + 1) := by
        calc k * P ≤ k * c := Nat.mul_le_mul_left _ b3
          _ ≤ (k * k + k + 2) * ((c + 1) * (k + 1)) := Nat.mul_le_mul (by omega) (by nlinarith)
          _ = (k * k + k + 2) * (c + 1) * (k + 1) := by ring
      have b5 : r * k * k * sd ≤ r * (k * k) := by
        have : sd ≤ 1 := by omega
        calc r * k * k * sd ≤ r * k * k * 1 := Nat.mul_le_mul_left _ this
          _ = r * (k * k) := by ring
      have b6 : k * k * t ≤ r * (k * k) := by nlinarith
      have hsd1 : sd ≤ 1 := by omega
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [Int.natAbs_natCast]; omega)
        | omega
        | (norm_cast; omega)
        | (rcases (show sd = 0 ∨ sd = 1 by omega) with hsdv | hsdv <;> rw [hsdv] <;> simp <;> omega))
  refine hch.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => by rw [hlenops]) (fun _ => le_refl _)
  unfold formLineEnc
  dsimp only
  congr 1
  refine formEnc_congr k _ _ _ _ (fun i hi j hj => ?_) (fun i _ j _ => ?_)
  · simp only [← hc, ← ht, ← hsd]
    rcases (show sd = 0 ∨ sd = 1 by omega) with h0 | h1
    · simp only [hcbo, h0, zero_mul, zero_add, ↓reduceIte]
      exact coefTab_L q t i j htr hi hj
    · simp only [hcbo, h1, one_mul, one_ne_zero, ↓reduceIte]
      rw [show r * k * k + t * (k * k) + (i * k + j) = r * (k * k) + (t * (k * k) + (i * k + j)) by ring]
      exact coefTab_R q t i j htr hi hj
  · simp only [← hc, ← hsd, ← hz, ← hP, ← hU, ← hV, ho, pow_succ']

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
