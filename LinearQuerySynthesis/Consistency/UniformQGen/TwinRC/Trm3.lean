import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Trm2

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Over `[n, p, a, x, y, z, d₀]`: `tunP` writes the unamplified terminal (preparation, the adjoint of the
Givens product, the attenuation with its coefficients read from the heap, the exchange); `rndP` (with
the round counter) one round: the port reflection, the adjoint of `tunP`'s output (materialised, then
calling its `PN` parameter supplied by `adjNLU_twin`), the negated reflection, `tunP` again. `trmP` over `[n, p, a]` reads `d₀` (`d₀_twin`,
materialised), writes `tunP` and `26` rounds.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL Explicit

namespace TT

/-- The attenuation with its coefficients `heap[a]`, `heap[a + 1]`, over `[n, p, a, x, y, z, d₀]`. -/
def atcP (TA : LProg) : LProg :=
  .hget (V 2) (.bind .add (V 2) (L 1) (.hget (V 8) (TA.call 4 10 [V 0, V 1, V 7, V 9])))

/-- **The unamplified terminal**, over `[n, p, a, x, y, z, d₀]`. -/
def tunP (TP TG TA TS : LProg) : LProg :=
  .seq (TP.call 2 7 [V 0, V 1]) (.seq (gvaP TG) (.seq (atcP TA) (TS.call 2 7 [V 0, V 1])))

/-- `tunP` over `[n, p, a, x, y, z, d₀, i]`. -/
def tuncP (TP TG TA TS : LProg) : LProg := (tunP TP TG TA TS).call 7 8 [V 0, V 1, V 2, V 3, V 4, V 5, V 6]

/-- **The adjoint of the unamplified terminal**, over `[n, p, a, x, y, z, d₀, i]`. -/
def adjuP (TP TG TA TS PN : LProg) : LProg := matP 8 (shiftP (tuncP TP TG TA TS) 8 1) (PN.call 2 11 [V 10, V 8])

/-- **One round**, over `[n, p, a, x, y, z, d₀, i]`. -/
def rndP (TP TG TA TS TR PN : LProg) : LProg :=
  .seq (TR.call 3 8 [V 0, V 1, L (TwinLX.bZ false)]) (.seq (adjuP TP TG TA TS PN)
    (.seq (TR.call 3 8 [V 0, V 1, L (TwinLX.bZ true)]) (tuncP TP TG TA TS)))

/-- The terminal after `d₀`, over `[n, p, a, x, y, z, d₀]`. -/
def b2P (TP TG TA TS TR PN : LProg) : LProg :=
  .seq (tunP TP TG TA TS) (.loop (L 26) (rndP TP TG TA TS TR PN))

/-- **The terminal**, over `[n, p, a]` (`a`: the coefficients `encCF (cfE n p)` on the heap). -/
def trmP (TP TG TA TS TR TD PN : LProg) : LProg :=
  matP 3 (shiftP (TD.call 2 3 [V 0, V 1]) 3 1) (.hget (V 5) (b2P TP TG TA TS TR PN))

section Comp

variable (n p : ℕ) {TP TG TA TS TR TD PN : LProg} {C j : ℕ} (hL : Lv TP TG TA TS TR TD PN C j) (a : ℕ)

/-- The stage precondition of the attenuation. -/
def stA (e : List ℤ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ x y z : ℤ, ys = b7 n p a x y z ++ e ∧ HeapAt m a (encCF (cfE n p))

include hL in
theorem atcTw : IsTwin (atcP TA) 7 (pre7 n p a) (fun _ _ => encC (atN n p))
    (fun _ => C * (n + p + 1) ^ j + 5) (fun _ => C * (n + p + 1)) := by
  have hb : ∀ {e : List ℤ} {ys : List ℤ} {m : Mem}, stA n p a e ys m → a + 2 * Prm.d₀ n ≤ m.heap.length :=
    fun ⟨_, _, _, _, hH⟩ => (cf_read n p hH).1
  have hd := (Prm.ok n p).hd0
  have e3 := (hL.hA n p).callT (d := 10) (args := [V 0, V 1, V 7, V 9]) rfl (by simp [ws_V])
    (stA n p a [attAE (rCh n p) (Prm.d₀ n), (a : ℤ) + 1, attBE (rCh n p) (Prm.d₀ n)])
    (by rintro ys m - ⟨x, y, z, rfl, -⟩; simp [argVals, b7])
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have e2 := e3.hget (a := V 8) (ws_V (by norm_num))
    (pre := stA n p a [attAE (rCh n p) (Prm.d₀ n), (a : ℤ) + 1])
    (by
      rintro ys m - ⟨x, y, z, rfl, hH⟩
      have g := (cf_read n p hH).2.2.1
      refine ⟨x, y, z, ?_, hH⟩
      have t : ((a : ℤ) + 1).toNat = a + 1 := by omega
      rw [List.getD_eq_getElem?_getD] at g
      simp [b7, t, g])
    (fun _ => 2 + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun Z ys m _ hs hB _ hM _ _ => by
      have h1 := hb hs
      obtain ⟨x, y, z, rfl, -⟩ := hs
      have := hM.2.2.2
      refine ⟨?_, hB⟩
      simp [b7]
      omega)
  have e1 := e2.bind .add (a := V 2) (b := L 1) (ws_V (by norm_num)) ws_L
    (pre := stA n p a [attAE (rCh n p) (Prm.d₀ n)])
    (fun ys m _ ⟨x, y, z, hys, hH⟩ => ⟨x, y, z, by subst hys; simp [b7, Op.app], hH⟩)
    (fun _ => 3 + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => by omega)
    (fun Z ys m _ hs hB _ hM _ _ => by
      have h1 := hb hs
      obtain ⟨x, y, z, rfl, -⟩ := hs
      have := hM.2.2.2
      refine ⟨?_, hB⟩
      simp [b7, Op.app]
      omega)
  refine (e1.hget (a := V 2) (ws_V (by norm_num)) (pre := stA n p a [])
    (by
      rintro ys m - ⟨x, y, z, rfl, hH⟩
      have g := (cf_read n p hH).2.1
      refine ⟨x, y, z, ?_, hH⟩
      rw [Nat.add_zero, List.getD_eq_getElem?_getD] at g
      simp [b7, g])
    (fun _ => C * (n + p + 1) ^ j + 5) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => by omega)
    (fun Z ys m _ hs hB _ hM _ _ => by
      have h1 := hb hs
      obtain ⟨x, y, z, rfl, -⟩ := hs
      have := hM.2.2.2
      refine ⟨?_, hB⟩
      simp [b7]
      omega)).mono (fun _ _ _ ⟨x, y, z, h, hH⟩ => ⟨x, y, z, by simp [h], hH⟩) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)

/-- The work bound of the unamplified terminal. -/
noncomputable def wT : ℕ := 300 * (C * (n + p + 1) ^ j) + 3000 + 57 * (gvPN n p).length

theorem pre7_keep : ∀ xs m, xs.length = 7 → pre7 n p a xs m → ∀ (P : LProg) (env : List ℤ),
    pre7 n p a xs (P.run env m) :=
  fun _ _ _ ⟨x, y, z, h, hH⟩ P env => ⟨x, y, z, h, HeapAt.run hH P env⟩

include hL in
theorem tunTw : IsTwin (tunP TP TG TA TS) 7 (pre7 n p a) (fun _ _ => encNLU tgP (tUnN n p))
    (fun _ => wT n p (C := C) (j := j)) (fun _ => C * (n + p + 1)) := by
  have hP := (hL.hP n p).callT (d := 7) (args := [V 0, V 1]) rfl (by simp [ws_V]) (pre7 n p a)
    (by rintro ys m - ⟨x, y, z, rfl, -⟩; simp [argVals, b7])
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have hS := (hL.hS n p).callT (d := 7) (args := [V 0, V 1]) rfl (by simp [ws_V]) (pre7 n p a)
    (by rintro ys m - ⟨x, y, z, rfl, -⟩; simp [argVals, b7])
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have kp := pre7_keep n p a
  refine (hP.seq ((gvaTw n p hL a).seq ((atcTw n p hL a).seq hS (fun xs m hl h => kp xs m hl h _ _))
    (fun xs m hl h => kp xs m hl h _ _)) (fun xs m hl h => kp xs m hl h _ _)).mono (fun _ _ _ h => h) ?_
    (fun _ => by simp only [wT]; omega) (fun _ => le_refl _)
  intro xs m _ _
  simp only [tUnN, encNLU_append, encNLU_nofCirc]

/-- The precondition of a round: `[n, p, a, x, y, z, d₀, i]`. -/
def pre8 (ys : List ℤ) (m : Mem) : Prop :=
  ∃ x y z i : ℤ, ys = b7 n p a x y z ++ [i] ∧ HeapAt m a (encCF (cfE n p))

theorem pre8_keep : ∀ xs m, xs.length = 8 → pre8 n p a xs m → ∀ (P : LProg) (env : List ℤ),
    pre8 n p a xs (P.run env m) :=
  fun _ _ _ ⟨x, y, z, i, h, hH⟩ P env => ⟨x, y, z, i, h, HeapAt.run hH P env⟩

include hL in
theorem tuncTw : IsTwin (tuncP TP TG TA TS) 8 (pre8 n p a) (fun _ _ => encNLU tgP (tUnN n p))
    (fun _ => wT n p (C := C) (j := j)) (fun _ => C * (n + p + 1)) :=
  (tunTw n p hL a).callT rfl (by simp [ws_V]) _
    (by rintro ys m - ⟨x, y, z, i, rfl, hH⟩; exact ⟨x, y, z, by simp [argVals, b7], hH⟩)
    _ _ (fun _ _ _ _ => le_refl _) (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)

include hL in
theorem trTw (neg : Bool) : IsTwin (TR.call 3 8 [V 0, V 1, L (TwinLX.bZ neg)]) 8 (pre8 n p a)
    (fun _ _ => encC (trN n p neg)) (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  have hC := hL.hC
  exact (hL.hR n p neg).callT rfl (by simp [ws_V]) _
    (by rintro ys m - ⟨x, y, z, i, rfl, -⟩; simp [argVals, b7]) _ _ (fun _ _ _ _ => le_refl _)
    (fun Z _ _ _ _ hB => ⟨hB, by
      have hZ : 1 ≤ Z := le_trans (by nlinarith) hB
      have h2 : 2 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lit_V
      · exact lit_V
      · exact lit_L (by cases neg <;> simp [TwinLX.bZ]; omega)⟩)

include hL in
theorem adjuTw : IsTwin (adjuP TP TG TA TS PN) 8 (pre8 n p a) (fun _ _ => encNLU tgP (nopAdjL (tUnN n p)))
    (fun _ => wT n p (C := C) (j := j) + 19 * (encNLU tgP (tUnN n p)).length + 48 * (tUnN n p).length + 34)
    (fun _ => C * (n + p + 1)) := by
  have hC := hL.hC
  have hN := IsTwin.exOut (hL.hN tgP (tUnN n p) 0).ws (fun s => hL.hN tgP (tUnN n p) s) (fun _ _ _ _ => rfl)
  have hb := hN.callT (d := 11) (args := [V 10, V 8]) rfl (by simp [ws_V])
    (fun ys m => ∃ x y z i : ℤ, ∃ s e : ℕ, ys = b7 n p a x y z ++ [i, ((encNLU tgP (tUnN n p)).length : ℤ),
      (e : ℤ), (s : ℤ)] ∧ HeapAt m s (encNLU tgP (tUnN n p)))
    (by
      rintro ys m - ⟨x, y, z, i, s, e, rfl, h⟩
      refine ⟨s, ?_, h⟩
      simp only [argVals, b7, List.map_cons, List.map_nil, List.cons_append, List.nil_append, ev_V,
        List.getD_cons_succ, List.getD_cons_zero])
    (fun _ => 12 * (encNLU tgP (tUnN n p)).length + 48 * (tUnN n p).length + 24) (fun _ => C * (n + p + 1))
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ _ hB => ⟨by nlinarith, by simp [lit_V]⟩)
  refine IsTwin.mat (tuncTw n p hL a) hb ?_ _ _ ?_ (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  · rintro xs m - ⟨x, y, z, i, rfl, -⟩
    refine ⟨x, y, z, i, ((tuncP TP TG TA TS).run (b7 n p a x y z ++ [i]) m).heap.length,
      ((tuncP TP TG TA TS).run (b7 n p a x y z ++ [i]) m).heap.length + (encNLU tgP (tUnN n p)).length, ?_,
      heapAt_matNew _ _ _⟩
    simp only [matEnv, b7, List.cons_append, List.nil_append]
  · rintro xs m - -
    omega

include hL in
theorem rndTw : IsTwin (rndP TP TG TA TS TR PN) 8 (pre8 n p a) (fun _ _ => encNLU tgP (rdN n p))
    (fun _ => 2 * (C * (n + p + 1) ^ j) + 2 * wT n p (C := C) (j := j) +
      19 * (encNLU tgP (tUnN n p)).length + 48 * (tUnN n p).length + 34) (fun _ => C * (n + p + 1)) := by
  have kp := pre8_keep n p a
  refine ((trTw n p hL a false).seq ((adjuTw n p hL a).seq ((trTw n p hL a true).seq (tuncTw n p hL a)
    (fun xs m hl h => kp xs m hl h _ _)) (fun xs m hl h => kp xs m hl h _ _))
    (fun xs m hl h => kp xs m hl h _ _)).mono (fun _ _ _ h => h) ?_ (fun _ => by omega) (fun _ => le_refl _)
  intro xs m _ _
  simp only [rdN, encNLU_append, encNLU_nofCirc]

theorem encNLU_flatMap {T : Type} (tg : T → ℤ) (l : List (NOp T)) (r : List ℕ) :
    encNLU tg (r.flatMap fun _ => l) = r.flatMap fun _ => encNLU tg l := by
  induction r with
  | nil => rfl
  | cons i r ih => simp only [List.flatMap_cons, encNLU_append, ih]

include hL in
theorem b2Tw : IsTwin (b2P TP TG TA TS TR PN) 7 (pre7 n p a)
    (fun _ _ => encNLU tgP ((e0E n p).map (EOp.num num)))
    (fun _ => wT n p (C := C) (j := j) + 2 + 26 * (2 * (C * (n + p + 1) ^ j) + 2 * wT n p (C := C) (j := j) +
      19 * (encNLU tgP (tUnN n p)).length + 48 * (tUnN n p).length + 34 + 2)) (fun _ => C * (n + p + 1)) := by
  have hR := (rndTw n p hL a).mono (out' := fun _ _ => encNLU tgP (rdN n p)) (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _)
  have hLp := IsTwin.loop hR (L 26) ws_L (fun _ => 26)
    (fun _ => 2 * (C * (n + p + 1) ^ j) + 2 * wT n p (C := C) (j := j) +
      19 * (encNLU tgP (tUnN n p)).length + 48 * (tUnN n p).length + 34)
    (pre := pre7 n p a) (fun _ _ _ _ => rfl)
    (fun xs _ i _ ⟨x, y, z, hxs, hH⟩ _ => ⟨x, y, z, i, by rw [hxs], hH⟩)
    (fun xs m i hl h _ => pre7_keep n p a xs m hl h _ _) (fun _ _ _ _ _ _ => le_refl _)
    (fun _ => C * (n + p + 1)) (fun _ _ _ _ _ _ => le_refl _)
  refine ((tunTw n p hL a).seq hLp (fun xs m hl h => pre7_keep n p a xs m hl h _ _)).mono (fun _ _ _ h => h) ?_
    (fun _ => by omega) (fun _ => le_refl _)
  intro xs m _ _
  simp only [e0E_num, encNLU_append, encNLU_flatMap]

include hL in
theorem trmTw : IsTwin (trmP TP TG TA TS TR TD PN) 3
    (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ)] ∧ HeapAt m a (encCF (cfE n p)))
    (fun _ _ => encNLU tgP ((e0E n p).map (EOp.num num)))
    (fun _ => C * (n + p + 1) ^ j + 19 + (wT n p (C := C) (j := j) + 2 + 26 * (2 * (C * (n + p + 1) ^ j) +
      2 * wT n p (C := C) (j := j) + 19 * (encNLU tgP (tUnN n p)).length + 48 * (tUnN n p).length + 34 + 2)))
    (fun _ => C * (n + p + 1)) := by
  have hC := hL.hC
  have hD := (hL.hD n p).callT (d := 3) (args := [V 0, V 1]) rfl (by simp [ws_V])
    (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ)] ∧ HeapAt m a (encCF (cfE n p)))
    (by rintro ys m - ⟨rfl, -⟩; simp [argVals])
    (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have hG := (b2Tw n p hL a).hget (a := V 5) (ws_V (by norm_num))
    (pre := fun ys m => ∃ s : ℕ, ys = [(n : ℤ), (p : ℤ), (a : ℤ), 1, (s : ℤ) + 1, (s : ℤ)] ∧
      HeapAt m s [(Prm.d₀ n : ℤ)] ∧ HeapAt m a (encCF (cfE n p)))
    (by
      rintro ys m - ⟨s, rfl, hs, hH⟩
      refine ⟨1, (s : ℤ) + 1, s, ?_, hH⟩
      have g := hs.2 0 (by simp)
      rw [Nat.add_zero, List.getD_eq_getElem?_getD] at g
      simp [b7, g])
    _ (fun _ => C * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun Z ys m _ ⟨s, hys, hs, _⟩ hB _ _ _ _ => by
      have := hs.1
      simp only [List.length_singleton] at this
      subst hys
      refine ⟨?_, hB⟩
      simp
      omega)
  refine IsTwin.mat hD hG ?_ _ _ ?_ (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  · rintro xs m - ⟨rfl, hH⟩
    refine ⟨((TD.call 2 3 [V 0, V 1]).run [(n : ℤ), (p : ℤ), (a : ℤ)] m).heap.length, ?_, heapAt_matNew _ _ _,
      heapAt_matOld hH _⟩
    simp [matEnv]
  · rintro xs m - -
    simp
    omega

end Comp

end TT

end GenA2

end RS

end Refined

end LinearQuerySynthesis
