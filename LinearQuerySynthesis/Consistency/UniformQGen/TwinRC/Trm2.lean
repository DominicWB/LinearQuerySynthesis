import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Trm1

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `cf_read`: the coefficients `cfE n p` on the heap (`encCF`): `attAE`, `attBE` at `0, 1`, the pair `k` at
  `2 + 2k`, `3 + 2k`.
* `gvbP` (one rotation, its coefficients read from the heap), `gvfP` (the `d₀ - 1` rotations),
  `gvaP` (their adjoint, by `IsTwin.mat` and `adjC_twin`), over `[n, p, a, x, y, z, d₀]`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL Explicit

namespace TT

/-! ### The coefficients on the heap -/

theorem length_pairs (f g : ℕ → ℤ) (m : ℕ) : ((List.range m).flatMap fun i => [f i, g i]).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; ring

theorem pairs_getD (f g : ℕ → ℤ) : ∀ m k, k < m →
    ((List.range m).flatMap fun i => [f i, g i]).getD (2 * k) 0 = f k ∧
      ((List.range m).flatMap fun i => [f i, g i]).getD (2 * k + 1) 0 = g k
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | m + 1, k, h => by
    have hl := length_pairs f g m
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact pairs_getD f g m k h
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
      simp

variable (n p : ℕ)

theorem encCF_eq : encCF (cfE n p) = [attAE (rCh n p) (Prm.d₀ n), attBE (rCh n p) (Prm.d₀ n)] ++
    (List.range (Prm.d₀ n - 1)).flatMap fun k => [gvAE (rCh n p) (Prm.d₀ n) k, gvBE (rCh n p) (Prm.d₀ n) k] := by
  simp [encCF, cfE, List.flatMap_map]

theorem length_encCF : (encCF (cfE n p)).length = 2 * Prm.d₀ n := by
  have := (Prm.ok n p).hd0
  rw [encCF_eq, List.length_append, length_pairs]
  simp
  omega

/-- **The coefficients read from the heap.** -/
theorem cf_read {m : Mem} {a : ℕ} (h : HeapAt m a (encCF (cfE n p))) :
    a + 2 * Prm.d₀ n ≤ m.heap.length ∧
    m.heap.getD (a + 0) 0 = attAE (rCh n p) (Prm.d₀ n) ∧ m.heap.getD (a + 1) 0 = attBE (rCh n p) (Prm.d₀ n) ∧
    ∀ k, k + 1 < Prm.d₀ n → m.heap.getD (a + (2 * k + 2)) 0 = gvAE (rCh n p) (Prm.d₀ n) k ∧
      m.heap.getD (a + (2 * k + 3)) 0 = gvBE (rCh n p) (Prm.d₀ n) k := by
  have hd := (Prm.ok n p).hd0
  have hL := length_encCF n p
  refine ⟨by have := h.1; omega, ?_, ?_, fun k hk => ?_⟩
  · rw [h.2 0 (by omega), encCF_eq]; rfl
  · rw [h.2 1 (by omega), encCF_eq]; rfl
  · obtain ⟨h1, h2⟩ := pairs_getD (fun k => gvAE (rCh n p) (Prm.d₀ n) k) (fun k => gvBE (rCh n p) (Prm.d₀ n) k)
      (Prm.d₀ n - 1) k (by omega)
    refine ⟨?_, ?_⟩
    · rw [h.2 _ (by omega), encCF_eq, List.getD_append_right _ _ _ _ (by simp)]
      simpa [show 2 * k + 2 - 2 = 2 * k by omega] using h1
    · rw [h.2 _ (by omega), encCF_eq, List.getD_append_right _ _ _ _ (by simp)]
      simpa [show 2 * k + 3 - 2 = 2 * k + 1 by omega] using h2

/-! ### The leaves, bundled -/

/-- The leaf twins (at one constant `C`, exponent `j`) the composition is built from. -/
structure Lv (TP TG TA TS TR TD PN : LProg) (C j : ℕ) : Prop where
  hP : ∀ n p : ℕ, IsTwin TP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => encNLU tgP (prepV n p))
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  hG : ∀ n p k : ℕ, IsTwin TG 5 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (k : ℤ), gvAE (rCh n p) (Prm.d₀ n) k,
      gvBE (rCh n p) (Prm.d₀ n) k] ∧ k + 1 < Prm.d₀ n) (fun _ _ => encC (gvN n p k))
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  hA : ∀ n p : ℕ, IsTwin TA 4 (fun xs _ => xs = [(n : ℤ), (p : ℤ), attAE (rCh n p) (Prm.d₀ n),
      attBE (rCh n p) (Prm.d₀ n)]) (fun _ _ => encC (atN n p))
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  hS : ∀ n p : ℕ, IsTwin TS 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => encC (tswN n p))
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  hR : ∀ (n p : ℕ) (neg : Bool), IsTwin TR 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), TwinLX.bZ neg])
    (fun _ _ => encC (trN n p neg)) (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  hD : ∀ n p : ℕ, IsTwin TD 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => [(Prm.d₀ n : ℤ)])
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  hN : ∀ {T : Type} (tg : T → ℤ) (os : List (NOp T)) (a : ℕ),
    IsTwin PN 2 (fun xs m => xs = [(a : ℤ), ((encNLU tg os).length : ℤ)] ∧ HeapAt m a (encNLU tg os))
      (fun _ _ => encNLU tg (nopAdjL os)) (fun _ => 12 * (encNLU tg os).length + 48 * os.length + 24)
      (fun _ => 3)
  hC : 30 ≤ C

/-! ### One Givens rotation -/

/-- One rotation, over `[n, p, a, x, y, z, d₀, d₀ - 1, k]`. -/
def gvbP (TG : LProg) : LProg :=
  .bind .mul (L 2) (V 8) (.bind .add (V 2) (V 9) (.bind .add (V 10) (L 2) (.hget (V 11)
    (.bind .add (V 10) (L 3) (.hget (V 13) (TG.call 5 15 [V 0, V 1, V 8, V 12, V 14]))))))

/-- The rotations, over `[n, p, a, x, y, z, d₀]`. -/
def gvfP (TG : LProg) : LProg := .bind .sub (V 6) (L 1) (.loop (V 7) (gvbP TG))

/-- The adjoint stage, over `[n, p, a, x, y, z, d₀, l, e, s]`. -/
def gvzP : LProg := .bind .div (V 7) (L 3) (adjCP.call 2 11 [V 9, V 10])

/-- **The adjoint of the Givens product**, over `[n, p, a, x, y, z, d₀]`. -/
def gvaP (TG : LProg) : LProg := matP 7 (shiftP (gvfP TG) 7 1) gvzP

section Gv

variable {TP TG TA TS TR TD PN : LProg} {C j : ℕ} (hL : Lv TP TG TA TS TR TD PN C j) (a : ℕ)

/-- The base of the parameters of the levels inside the terminal. -/
def b7 (x y z : ℤ) : List ℤ := [(n : ℤ), (p : ℤ), (a : ℤ), x, y, z, (Prm.d₀ n : ℤ)]

/-- The stage precondition of one rotation (`k` fixed). -/
def stG (k : ℕ) (e : List ℤ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ x y z : ℤ, ys = b7 n p a x y z ++ [(Prm.d₀ n : ℤ) - 1, (k : ℤ)] ++ e ∧ k + 1 < Prm.d₀ n ∧
    HeapAt m a (encCF (cfE n p))

include hL in
theorem gvbTw (k : ℕ) : IsTwin (gvbP TG) 9 (stG n p a k [])
    (fun _ _ => encC (gvN n p k)) (fun _ => C * (n + p + 1) ^ j + 8) (fun _ => C * (n + p + 1)) := by
  have hb : ∀ {e : List ℤ} {ys : List ℤ} {m : Mem}, stG n p a k e ys m → a + 2 * Prm.d₀ n ≤ m.heap.length ∧
      k + 1 < Prm.d₀ n := fun ⟨_, _, _, _, hk, hH⟩ => ⟨(cf_read n p hH).1, hk⟩
  have e6 := (hL.hG n p k).callT (d := 15) (args := [V 0, V 1, V 8, V 12, V 14]) rfl (by simp [ws_V])
    (stG n p a k [2 * (k : ℤ), (a : ℤ) + 2 * k, (a : ℤ) + 2 * k + 2, gvAE (rCh n p) (Prm.d₀ n) k,
      (a : ℤ) + 2 * k + 3, gvBE (rCh n p) (Prm.d₀ n) k])
    (by rintro ys m - ⟨x, y, z, rfl, hk, -⟩; exact ⟨by simp [argVals, b7], hk⟩)
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have e5 := e6.hget (a := V 13) (ws_V (by norm_num))
    (pre := stG n p a k [2 * (k : ℤ), (a : ℤ) + 2 * k, (a : ℤ) + 2 * k + 2, gvAE (rCh n p) (Prm.d₀ n) k,
      (a : ℤ) + 2 * k + 3])
    (by
      rintro ys m - ⟨x, y, z, rfl, hk, hH⟩
      have g := ((cf_read n p hH).2.2.2 k hk).2
      refine ⟨x, y, z, ?_, hk, hH⟩
      have t : ((a : ℤ) + 2 * k + 3).toNat = a + (2 * k + 3) := by omega
      rw [List.getD_eq_getElem?_getD] at g
      simp [b7, t, g])
    (fun _ => 2 + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun Z ys m _ hs hB _ hM _ _ => by
      obtain ⟨h1, hk⟩ := hb hs
      obtain ⟨x, y, z, rfl, -⟩ := hs
      have := hM.2.2.2
      refine ⟨?_, hB⟩
      simp [b7]
      omega)
  have e4 := e5.bind .add (a := V 10) (b := L 3) (ws_V (by norm_num)) ws_L
    (pre := stG n p a k [2 * (k : ℤ), (a : ℤ) + 2 * k, (a : ℤ) + 2 * k + 2, gvAE (rCh n p) (Prm.d₀ n) k])
    (fun ys m _ ⟨x, y, z, hys, hk, hH⟩ => ⟨x, y, z, by subst hys; simp [b7, Op.app], hk, hH⟩)
    (fun _ => 3 + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => by omega)
    (fun Z ys m _ hs hB _ hM _ _ => by
      obtain ⟨h1, hk⟩ := hb hs
      obtain ⟨x, y, z, rfl, -⟩ := hs
      have := hM.2.2.2
      refine ⟨?_, hB⟩
      simp [b7, Op.app]
      omega)
  have e3 := e4.hget (a := V 11) (ws_V (by norm_num))
    (pre := stG n p a k [2 * (k : ℤ), (a : ℤ) + 2 * k, (a : ℤ) + 2 * k + 2])
    (by
      rintro ys m - ⟨x, y, z, rfl, hk, hH⟩
      have g := ((cf_read n p hH).2.2.2 k hk).1
      refine ⟨x, y, z, ?_, hk, hH⟩
      have t : ((a : ℤ) + 2 * k + 2).toNat = a + (2 * k + 2) := by omega
      rw [List.getD_eq_getElem?_getD] at g
      simp [b7, t, g])
    (fun _ => 5 + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => by omega)
    (fun Z ys m _ hs hB _ hM _ _ => by
      obtain ⟨h1, hk⟩ := hb hs
      obtain ⟨x, y, z, rfl, -⟩ := hs
      have := hM.2.2.2
      refine ⟨?_, hB⟩
      simp [b7]
      omega)
  have e2 := e3.bind .add (a := V 10) (b := L 2) (ws_V (by norm_num)) ws_L
    (pre := stG n p a k [2 * (k : ℤ), (a : ℤ) + 2 * k])
    (fun ys m _ ⟨x, y, z, hys, hk, hH⟩ => ⟨x, y, z, by subst hys; simp [b7, Op.app], hk, hH⟩)
    (fun _ => 6 + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => by omega)
    (fun Z ys m _ hs hB _ hM _ _ => by
      obtain ⟨h1, hk⟩ := hb hs
      obtain ⟨x, y, z, rfl, -⟩ := hs
      have := hM.2.2.2
      refine ⟨?_, hB⟩
      simp [b7, Op.app]
      omega)
  have e1 := e2.bind .add (a := V 2) (b := V 9) (ws_V (by norm_num)) (ws_V (by norm_num))
    (pre := stG n p a k [2 * (k : ℤ)])
    (fun ys m _ ⟨x, y, z, hys, hk, hH⟩ => ⟨x, y, z, by subst hys; simp [b7, Op.app], hk, hH⟩)
    (fun _ => 7 + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => by omega)
    (fun Z ys m _ hs hB _ hM _ _ => by
      obtain ⟨h1, hk⟩ := hb hs
      obtain ⟨x, y, z, rfl, -⟩ := hs
      have := hM.2.2.2
      refine ⟨?_, hB⟩
      simp [b7, Op.app]
      omega)
  exact e1.bind .mul (a := L 2) (b := V 8) ws_L (ws_V (by norm_num)) (pre := stG n p a k [])
    (fun ys m _ ⟨x, y, z, hys, hk, hH⟩ => ⟨x, y, z, by subst hys; simp [b7, Op.app], hk, hH⟩)
    (fun _ => C * (n + p + 1) ^ j + 8) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => by omega)
    (fun Z ys m _ hs hB _ hM _ _ => by
      obtain ⟨h1, hk⟩ := hb hs
      obtain ⟨x, y, z, rfl, -⟩ := hs
      have := hM.2.2.2
      refine ⟨?_, hB⟩
      simp [b7, Op.app]
      omega)

/-- The precondition at the level of the terminal: `[n, p, a, x, y, z, d₀]` and the coefficients. -/
def pre7 (ys : List ℤ) (m : Mem) : Prop :=
  ∃ x y z : ℤ, ys = b7 n p a x y z ∧ HeapAt m a (encCF (cfE n p))

include hL in
theorem gvfTw : IsTwin (gvfP TG) 7 (pre7 n p a) (fun _ _ => encC (gvPN n p))
    (fun _ => 3 + 255 * (C * (n + p + 1) ^ j + 10)) (fun _ => C * (n + p + 1)) := by
  have hd := (Prm.ok n p).hd0
  have hd' := (Prm.ok n p).hd0'
  have hB := IsTwin.exOut (out' := fun ys _ => encC (gvN n p (ys.getD 8 0).toNat))
    (gvbTw n p hL a 0).ws (fun k => gvbTw n p hL a k)
    (fun k ys m ⟨x, y, z, hys, _⟩ => by subst hys; simp [b7])
  have hLp := IsTwin.loop hB (V 7) (show 7 < 8 by omega) (fun _ => Prm.d₀ n - 1)
    (fun _ => C * (n + p + 1) ^ j + 8)
    (pre := fun xs m => ∃ x y z : ℤ, xs = b7 n p a x y z ++ [(Prm.d₀ n : ℤ) - 1] ∧
      HeapAt m a (encCF (cfE n p)))
    (fun xs _ _ ⟨x, y, z, hxs, _⟩ => by subst hxs; simp [b7])
    (fun xs _ i _ ⟨x, y, z, hxs, hH⟩ hi => ⟨i, x, y, z, by subst hxs; simp [b7], by omega, hH⟩)
    (fun _ _ _ _ ⟨x, y, z, hxs, hH⟩ _ => ⟨x, y, z, hxs, HeapAt.run hH _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => C * (n + p + 1)) (fun _ _ _ _ _ _ => le_refl _)
  refine (hLp.bind .sub (a := V 6) (b := L 1) (ws_V (by norm_num)) ws_L
    (fun xs m _ ⟨x, y, z, hxs, hH⟩ => ⟨x, y, z, by subst hxs; simp [b7, Op.app], hH⟩)
    (fun _ => 3 + 255 * (C * (n + p + 1) ^ j + 10)) (fun _ => C * (n + p + 1))
    (fun _ _ _ _ => by
      have := Nat.mul_le_mul_right (C * (n + p + 1) ^ j + 8 + 2) (show Prm.d₀ n - 1 ≤ 255 by omega)
      omega)
    (fun Z xs m _ ⟨x, y, z, hxs, _⟩ hB hE _ _ _ => by
      have := hE _ (show ((Prm.d₀ n : ℕ) : ℤ) ∈ xs by subst hxs; simp [b7])
      subst hxs
      refine ⟨?_, hB⟩
      simp [b7, Op.app]
      omega)).mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - ⟨x, y, z, rfl, -⟩
  rw [encC_gvPN]
  apply List.flatMap_congr
  intro k _
  simp [b7]

include hL in
theorem gvaTw : IsTwin (gvaP TG) 7 (pre7 n p a) (fun _ _ => encC (ECirc.adj (gvPN n p)))
    (fun _ => 3 + 255 * (C * (n + p + 1) ^ j + 10) + 57 * (gvPN n p).length + 15)
    (fun _ => C * (n + p + 1)) := by
  have hC := hL.hC
  have hZ := IsTwin.exOut (adjC_twin (gvPN n p) 0).ws (fun s => adjC_twin (gvPN n p) s) (fun _ _ _ _ => rfl)
  have hz := hZ.callT (d := 11) (args := [V 9, V 10]) rfl (by simp [ws_V])
    (fun ys m => ∃ x y z : ℤ, ∃ s e : ℕ, ys = b7 n p a x y z ++ [3 * ((gvPN n p).length : ℤ), (e : ℤ), (s : ℤ),
      ((gvPN n p).length : ℤ)] ∧ HeapAt m s (encC (gvPN n p)))
    (by rintro ys m - ⟨x, y, z, s, e, rfl, h⟩; exact ⟨s, by simp [argVals, b7], h⟩)
    (fun _ => 36 * (gvPN n p).length + 4) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨by nlinarith, by simp [lit_V]⟩)
  have hb := hz.bind .div (a := V 7) (b := L 3) (ws_V (by norm_num)) ws_L
    (pre := fun ys m => ∃ x y z : ℤ, ∃ s e : ℕ, ys = b7 n p a x y z ++ [3 * ((gvPN n p).length : ℤ), (e : ℤ),
      (s : ℤ)] ∧ HeapAt m s (encC (gvPN n p)))
    (fun ys m _ ⟨x, y, z, s, e, hys, h⟩ => ⟨x, y, z, s, e, by subst hys; simp [b7, Op.app], h⟩)
    (fun _ => 1 + (36 * (gvPN n p).length + 4)) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun Z ys m _ ⟨x, y, z, s, e, hys, _⟩ hB hE _ _ _ => by
      have := hE _ (show 3 * ((gvPN n p).length : ℤ) ∈ ys by subst hys; simp [b7])
      subst hys
      refine ⟨?_, hB⟩
      simp [b7, Op.app]
      omega)
  refine IsTwin.mat (gvfTw n p hL a) hb ?_ _ _ ?_ (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  · rintro xs m - ⟨x, y, z, rfl, -⟩
    refine ⟨x, y, z, ((gvfP TG).run (b7 n p a x y z) m).heap.length,
      ((gvfP TG).run (b7 n p a x y z) m).heap.length + 3 * (gvPN n p).length, ?_, heapAt_matNew _ _ _⟩
    simp [matEnv, length_encC, b7]
  · rintro xs m - -
    rw [length_encC]
    omega

end Gv

end TT

end GenA2

end RS

end Refined

end LinearQuerySynthesis
