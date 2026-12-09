import LinearQuerySynthesis.Consistency.UniformQGen.TW18.Bits

set_option autoImplicit false

/-!
* `rndTw`: after the tables `tblC ++ tblG` are copied to the heap (address `h`), `rndB` runs
`roundWP` on `[r, pkN.z, h, h + 2r + 5]` (`roundTw`, the injective numbering `rhoJ_inj`).
* `oneSTw`: the gadget `[H] ++ setRC↓ ++ roundW ++ setRC↓` after the reads.
* `oneTwJ`: `oneP` over `[o, a, r, e_*, j]` with the coefficient table at `a` writes `oneOut r L ab o j`;
 `oneTw`: the same for every `j < e_*` at once (output read from the parameter `j`).
-/

namespace LinearQuerySynthesis

namespace TW18

open IBC IBC.LP TwinRC Elem Elem.GenQ
open Refined Refined.RS Refined.RS.GenA2

theorem list4_eq {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    [a, b, c, d] = [a', b', c', d'] := by rw [h1, h2, h3, h4]

theorem length_rngOut (s c : ℕ) : (rngOut s c).length = c := by simp [rngOut]

theorem length_tabOut (base oj r : ℕ) : (tabOut base oj r).length = 12 * r + 18 := by
  simp only [tabOut, List.length_append, length_rngOut, List.length_singleton]
  omega

theorem oneEnv_eq (o a r E j : ℕ) : letsEnv oneL [(o : ℤ), (a : ℤ), (r : ℤ), (E : ℤ), (j : ℤ)] =
    [(o : ℤ), (a : ℤ), (r : ℤ), (E : ℤ), (j : ℤ), (E : ℤ) * 9, (E : ℤ) * 9 + 1, (o : ℤ) + ((E : ℤ) * 9 + 1),
      (o : ℤ) + (j : ℤ), (j : ℤ) * 2, (a : ℤ) + (j : ℤ) * 2, (a : ℤ) + (j : ℤ) * 2 + 1] := rfl

/-- The work bound of the gadget after the reads. -/
def WoneS (base r : ℕ) : ℕ :=
  6 + (Wset base r + ((Wtab base r + 7 * (12 * r + 18) + (3 + 82000 * (r + 1)) + 10) + Wset base r))

/-- **The work bound of one reference qubit.** -/
def Wone (o r E : ℕ) : ℕ := 7 + (2 + (2 + WoneS (o + (9 * E + 1)) r))

section One

variable (o a r L : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (j : ℕ) (hj : j < estar L)

/-- The environment of the gadget after the reads (level `14`). -/
def env14 : List ℤ :=
  letsEnv oneL [(o : ℤ), (a : ℤ), (r : ℤ), (estar L : ℤ), (j : ℤ)] ++ [(ab ⟨j, hj⟩).1] ++ [(ab ⟨j, hj⟩).2]

theorem rndTw : IsTwin rndB 17
    (fun ys m => ∃ h : ℕ, ys = env14 o a r L ab j hj ++
        [((tabOut (o + (9 * estar L + 1)) (o + j) r).length : ℤ),
          ((h + (tabOut (o + (9 * estar L + 1)) (o + j) r).length : ℕ) : ℤ), (h : ℤ)] ∧
      HeapAt m h (tabOut (o + (9 * estar L + 1)) (o + j) r))
    (fun _ _ => encC (ECirc.map (rhoJ r L o ⟨j, hj⟩) (CoefG.roundW (Function.Embedding.refl (RefP.Xq r)) .z)))
    (fun _ => 3 + 82000 * (r + 1)) (fun _ => 16) := by
  set ρ := rhoJ r L o ⟨j, hj⟩
  set T := tabOut (o + (9 * estar L + 1)) (o + j) r
  have hR := TwinRC.IsTwin.ex (ι := ℕ × ℕ)
    (pre := fun q => preV r (Function.Embedding.refl (RefP.Xq r)) .z ρ q.1 q.2)
    (roundTw r (Function.Embedding.refl (RefP.Xq r)) .z ρ 0 0).ws
    (fun q => roundTw r (Function.Embedding.refl (RefP.Xq r)) .z ρ q.1 q.2)
  have hC := hR.callT (d := 20) (args := [V 2, .lit 1, V 16, V 19]) rfl (by simp [Atom.WS])
    (fun ys m => ∃ h : ℕ, ys = env14 o a r L ab j hj ++ [(T.length : ℤ), ((h + T.length : ℕ) : ℤ), (h : ℤ)] ++
        [(r : ℤ) * 2, (r : ℤ) * 2 + 5, (h : ℤ) + ((r : ℤ) * 2 + 5)] ∧ HeapAt m h T)
    (by
      rintro ys m - ⟨h, rfl, hH⟩
      have hT : T = tblC (Function.Embedding.refl (RefP.Xq r)) ρ ++ tblG ρ := (tab_eq r L o ⟨j, hj⟩).symm
      refine ⟨(h, h + (2 * r + 5)), ?_, ?_, ?_, rhoJ_inj r L o ⟨j, hj⟩⟩
      · show argVals _ _ = _
        rw [show argVals (env14 o a r L ab j hj ++ [(T.length : ℤ), ((h + T.length : ℕ) : ℤ), (h : ℤ)] ++
            [(r : ℤ) * 2, (r : ℤ) * 2 + 5, (h : ℤ) + ((r : ℤ) * 2 + 5)]) [V 2, .lit 1, V 16, V 19] =
            [(r : ℤ), 1, (h : ℤ), (h : ℤ) + ((r : ℤ) * 2 + 5)] by
          simp only [env14, oneEnv_eq]; rfl]
        exact list4_eq rfl rfl rfl (by push_cast; ring)
      · rw [hT] at hH
        exact TW5.heapAt_take hH
      · rw [hT] at hH
        have := TW5.heapAt_drop hH
        rwa [length_tblC] at this)
    (fun _ => 82000 * (r + 1)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [trivial, lit_of_le (z := 1) (by omega) (by decide), trivial, trivial]⟩)
  refine IsTwin.lets rndL (k := 17) hC (by simp [rndL, LetsWS, Atom.WS]) ?_ _ _ ?_ ?_
  · rintro ys m - ⟨h, rfl, hH⟩
    refine ⟨h, ?_, hH⟩
    simp only [env14, oneEnv_eq]
    rfl
  · intro _ _ _ _
    simp [rndL]
  · rintro Z ys m - ⟨h, rfl, hH⟩ hB hE - - -
    refine ⟨?_, hB⟩
    have hl : (((h + T.length : ℕ) : ℤ)).natAbs < 2 ^ Z := hE _ (by simp)
    have hrT : T.length = 12 * r + 18 := length_tabOut _ _ _
    have e : (letsEnv rndL (env14 o a r L ab j hj ++ [(T.length : ℤ), ((h + T.length : ℕ) : ℤ), (h : ℤ)])).drop 17 =
        [(r : ℤ) * 2, (r : ℤ) * 2 + 5, (h : ℤ) + ((r : ℤ) * 2 + 5)] := by
      simp only [env14, oneEnv_eq]
      rfl
    rw [e]
    intro w hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> omega

/-- **The gadget after the reads.** -/
theorem oneSTw : IsTwin oneS 14 (fun ys _ => ys = env14 o a r L ab j hj)
    (fun _ _ => encC [EG.H (o + j)] ++ (setOut (o + (9 * estar L + 1)) (ab ⟨j, hj⟩).1 (ab ⟨j, hj⟩).2 r ++
      (encC (ECirc.map (rhoJ r L o ⟨j, hj⟩) (CoefG.roundW (Function.Embedding.refl (RefP.Xq r)) .z)) ++
        setOut (o + (9 * estar L + 1)) (ab ⟨j, hj⟩).1 (ab ⟨j, hj⟩).2 r)))
    (fun _ => WoneS (o + (9 * estar L + 1)) r) (fun _ => 16) := by
  set base := o + (9 * estar L + 1)
  set T := tabOut base (o + j) r
  have hargs : argVals (env14 o a r L ab j hj) [V 7, V 12, V 13, V 2] =
      [(base : ℤ), (ab ⟨j, hj⟩).1, (ab ⟨j, hj⟩).2, (r : ℤ)] := by
    rw [show argVals (env14 o a r L ab j hj) [V 7, V 12, V 13, V 2] =
        [(o : ℤ) + ((estar L : ℤ) * 9 + 1), (ab ⟨j, hj⟩).1, (ab ⟨j, hj⟩).2, (r : ℤ)] by
      simp only [env14, oneEnv_eq]; rfl]
    exact list4_eq (by push_cast [base]; ring) rfl rfl rfl
  have p1 := emitTw (k := 14) (fun ys _ => ys = env14 o a r L ab j hj) (tH (V 8)) (by simp [tH, Atom.WS]) 16
    (by simp [tH, lmaxL, Atom.lmax])
  have p2 := (setTw base (ab ⟨j, hj⟩).1 (ab ⟨j, hj⟩).2 r).callT (d := 14) (args := [V 7, V 12, V 13, V 2]) rfl
    (by simp [Atom.WS]) (fun ys _ => ys = env14 o a r L ab j hj) (by rintro ys m - rfl; exact hargs)
    (fun _ => Wset base r) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  have pT := (tabTw base (o + j) r).callT (d := 14) (args := [V 7, V 8, V 2]) rfl (by simp [Atom.WS])
    (fun ys _ => ys = env14 o a r L ab j hj)
    (by
      rintro ys m - rfl
      rw [show argVals (env14 o a r L ab j hj) [V 7, V 8, V 2] =
          [(o : ℤ) + ((estar L : ℤ) * 9 + 1), (o : ℤ) + (j : ℤ), (r : ℤ)] by
        simp only [env14, oneEnv_eq]; rfl]
      exact list3_eq (by push_cast [base]; ring) (by push_cast; ring) rfl)
    (fun _ => Wtab base r) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  have p3 := IsTwin.mat pT (rndTw o a r L ab j hj)
    (by
      rintro xs m - rfl
      exact ⟨((tabP.call 3 14 [V 7, V 8, V 2]).run (env14 o a r L ab j hj) m).heap.length, rfl,
        heapAt_matNew _ _ _⟩)
    (fun _ => Wtab base r + 7 * (12 * r + 18) + (3 + 82000 * (r + 1)) + 10) (fun _ => 16)
    (by rintro xs m - -; exact le_of_eq (by simp only [length_tabOut]))
    (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  have kp : ∀ (xs : List ℤ) (m : Mem), xs.length = 14 → xs = env14 o a r L ab j hj →
      ∀ (P : LProg), xs = env14 o a r L ab j hj := fun _ _ _ h _ => h
  have hS := p1.seq (p2.seq (p3.seq p2 (fun xs m hl h => kp xs m hl h .skip))
    (fun xs m hl h => kp xs m hl h .skip)) (fun xs m hl h => kp xs m hl h .skip)
  refine hS.mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - rfl
  rw [ev_tH (x := o + j) (by simp only [env14, oneEnv_eq]; push_cast; rfl)]

include hj in
/-- **One reference qubit `j`.** -/
theorem oneTwJ : IsTwin oneP 5
    (fun xs m => xs = [(o : ℤ), (a : ℤ), (r : ℤ), (estar L : ℤ), (j : ℤ)] ∧ HeapAt m a (encAB ab))
    (fun _ _ => oneOut r L ab o j) (fun _ => Wone o r (estar L)) (fun _ => 16) := by
  set env12 := letsEnv oneL [(o : ℤ), (a : ℤ), (r : ℤ), (estar L : ℤ), (j : ℤ)] with h12
  have hAB := getD_encAB ab hj
  have hlen := length_encAB ab
  have hin := oneSTw o a r L ab j hj
  have h13 := hin.hget (k := 13) (a := V 11) (by simp [Atom.WS])
    (pre := fun ys m => ys = env12 ++ [(ab ⟨j, hj⟩).1] ∧ HeapAt m a (encAB ab))
    (by
      rintro ys m - ⟨rfl, hH⟩
      have hv : ((V 11).ev (env12 ++ [(ab ⟨j, hj⟩).1])).toNat = a + (2 * j + 1) := by
        rw [h12, oneEnv_eq]; simp; omega
      rw [hv, hH.2 (2 * j + 1) (by omega), hAB.2]
      rfl)
    (fun _ => 2 + WoneS (o + (9 * estar L + 1)) r) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨rfl, hH⟩ hB - - - -
      refine ⟨?_, hB⟩
      have hv : ((V 11).ev (env12 ++ [(ab ⟨j, hj⟩).1])).toNat = a + (2 * j + 1) := by
        rw [h12, oneEnv_eq]; simp; omega
      rw [hv]
      have := hH.1
      omega)
  have h12' := h13.hget (k := 12) (a := V 10) (by simp [Atom.WS])
    (pre := fun ys m => ys = env12 ∧ HeapAt m a (encAB ab))
    (by
      rintro ys m - ⟨rfl, hH⟩
      have hv : ((V 10).ev env12).toNat = a + 2 * j := by
        rw [h12, oneEnv_eq]; simp; omega
      refine ⟨?_, hH⟩
      rw [hv, hH.2 (2 * j) (by omega), hAB.1])
    (fun _ => 2 + (2 + WoneS (o + (9 * estar L + 1)) r)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨rfl, hH⟩ hB - - - -
      refine ⟨?_, hB⟩
      have hv : ((V 10).ev env12).toNat = a + 2 * j := by
        rw [h12, oneEnv_eq]; simp; omega
      rw [hv]
      have := hH.1
      omega)
  have hL := IsTwin.lets oneL (k := 5) h12'
    (pre := fun xs m => xs = [(o : ℤ), (a : ℤ), (r : ℤ), (estar L : ℤ), (j : ℤ)] ∧ HeapAt m a (encAB ab))
    (by simp [oneL, LetsWS, Atom.WS]) (by rintro xs m - ⟨rfl, hH⟩; exact ⟨rfl, hH⟩)
    (fun _ => Wone o r (estar L)) (fun _ => 16) (by intro _ _ _ _; simp [oneL, Wone])
    (by
      rintro Z xs m - ⟨rfl, hH⟩ hB hE hM h1 -
      refine ⟨?_, hB⟩
      have hb : o + (9 * estar L + 1) + 2 * r + 52 ≤ (r + 1) * (o + (9 * estar L + 1) + 2 * r + 52) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hhl := hH.1
      have hM' := hM.2.2.2
      simp only [Wone, WoneS, Wset] at h1
      rw [oneEnv_eq]
      intro w hw
      simp only [List.drop, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  refine hL.mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - -
  rw [oneOut_eq r L ab o j hj]
  simp only [List.append_assoc]

/-- **One reference qubit, every `j < e_*`**: the output read from the parameter `j`. -/
theorem oneTw : IsTwin oneP 5
    (fun xs m => ∃ q : {j : ℕ // j < estar L},
      xs = [(o : ℤ), (a : ℤ), (r : ℤ), (estar L : ℤ), (q.1 : ℤ)] ∧ HeapAt m a (encAB ab))
    (fun xs _ => oneOut r L ab o (xs.getD 4 0).toNat) (fun _ => Wone o r (estar L)) (fun _ => 16) :=
  TwinRC.IsTwin.ex (oneTwJ 0 0 0 1 (fun _ => (0, 0)) 0
      (show 0 < Nat.clog 2 (2 * 1 + 1) from Nat.clog_pos (by norm_num) (by norm_num))).ws fun q =>
    (oneTwJ o a r L ab q.1 q.2).mono (fun _ _ _ h => h) (fun xs m _ h => by rw [h.1]; simp)
      (fun _ => le_refl _) (fun _ => le_refl _)

end One

end TW18

end LinearQuerySynthesis
