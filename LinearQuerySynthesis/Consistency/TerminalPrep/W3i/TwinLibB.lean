import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinIfaceDefs
set_option autoImplicit false

/-! Proof of the descending-loop statement of `TwinIface.lean`, under the same name. -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

theorem take_snoc_of_len {k : ℕ} {xs : List ℤ} (hl : xs.length = k) (x : ℤ) : (xs ++ [x]).take k = xs := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.TN.take_snoc, *]

/-- **A descending loop**: the body at `K - 1, K - 2, …, 0`. -/
theorem IsTwin.revLoop {T : LProg} {k : ℕ} {pre preB : List ℤ → Mem → Prop} {outB : List ℤ → List ℤ}
    {WB BB : List ℤ → ℕ} (h : IsTwin T (k + 1) preB (fun ys _ => outB ys) WB BB) {c : Atom} (hc : c.WS k)
    (K Wu Bl : List ℤ → ℕ) (hK : ∀ xs m, xs.length = k → pre xs m → (c.ev xs).toNat = K xs)
    (hpre : ∀ xs m i, xs.length = k → pre xs m → i < K xs → preB (xs ++ [(i : ℤ)]) m)
    (hkeep : ∀ xs m i, xs.length = k → pre xs m → i < K xs → pre xs (T.run (xs ++ [(i : ℤ)]) m))
    (hWu : ∀ xs m i, xs.length = k → pre xs m → i < K xs → WB (xs ++ [(i : ℤ)]) ≤ Wu xs)
    (hBl : ∀ xs m i, xs.length = k → pre xs m → i < K xs → BB (xs ++ [(i : ℤ)]) ≤ Bl xs)
    (hcB : ∀ xs Z, xs.length = k → Bl xs ≤ Z → c.Lit Z) :
    IsTwin (revLoopP c k T) k pre
      (fun xs _ => (List.range (K xs)).flatMap fun i : ℕ => outB (xs ++ [((K xs - 1 - i : ℕ) : ℤ)]))
      (fun xs => 2 + K xs * (Wu xs + 4)) Bl := by
  have hcK : ∀ xs m (i : ℕ), xs.length = k → pre xs m → i < K xs →
      c.ev xs - (i : ℤ) - 1 = ((K xs - 1 - i : ℕ) : ℤ) := by
    intro xs m i hl hp hi
    have := hK xs m hl hp
    omega
  let preR : List ℤ → Mem → Prop := fun ys m =>
    ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = k ∧ pre xs m ∧ i < K xs
  let outR : List ℤ → List ℤ := fun ys =>
    outB (ys.take k ++ [((K (ys.take k) - 1 - (ys.getD k 0).toNat : ℕ) : ℤ)])
  have houtR : ∀ xs (i : ℕ), xs.length = k →
      outR (xs ++ [(i : ℤ)]) = outB (xs ++ [((K xs - 1 - i : ℕ) : ℤ)]) := by
    intro xs i hl
    simp only [outR, take_snoc_of_len hl, getD_snoc_len hl.symm, Int.toNat_natCast]
  have hR : IsTwin (revBody c k T) (k + 1) preR (fun ys _ => outR ys) (fun ys => 2 + Wu (ys.take k))
      (fun ys => Bl (ys.take k)) := by
    refine ⟨ws_revBody hc h.ws, ?_, ?_, ?_⟩
    · rintro ys m - ⟨xs, i, rfl, hl, hp, hi⟩
      have hj : K xs - 1 - i < K xs := by omega
      rw [run_revBody hc T hl, hcK xs m i hl hp hi, h.run _ m (by simp [hl]) (hpre xs m _ hl hp hj),
        houtR xs i hl]
    · rintro ys m - ⟨xs, i, rfl, hl, hp, hi⟩
      have hj : K xs - 1 - i < K xs := by omega
      rw [work_revBody hc T hl, hcK xs m i hl hp hi, take_snoc_of_len hl]
      have := h.work _ m (by simp [hl]) (hpre xs m _ hl hp hj)
      have := hWu xs m _ hl hp hj
      omega
    · rintro Z ys m - ⟨xs, i, rfl, hl, hp, hi⟩ hB hE hM h1 h2
      have hj : K xs - 1 - i < K xs := by omega
      rw [take_snoc_of_len hl] at hB h1 h2
      have hEx : EnvB Z xs := fun x hx => hE x (List.mem_append_left _ hx)
      have hcl := atom_ev_lt' hEx (hcB xs Z hl hB)
      have hKx := hK xs m hl hp
      have hKZ : K xs < 2 ^ Z := by omega
      have e := hcK xs m i hl hp hi
      have w1 := h.work _ m (by simp [hl]) (hpre xs m _ hl hp hj)
      have w2 := hWu xs m _ hl hp hj
      obtain ⟨F, M⟩ := h.fits Z (xs ++ [((K xs - 1 - i : ℕ) : ℤ)]) m (by simp [hl]) (hpre xs m _ hl hp hj)
        ((hBl xs m _ hl hp hj).trans hB) (envB_snoc hEx (by simp only [Int.natAbs_natCast]; omega)) hM
        (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · rw [fits_revBody hc T hl, e]
        refine ⟨?_, by simp only [Int.natAbs_natCast]; omega, F⟩
        have e2 : c.ev xs - (i : ℤ) = ((K xs - i : ℕ) : ℤ) := by omega
        rw [e2, Int.natAbs_natCast]; omega
      · rw [run_revBody hc T hl, e]; exact M
  have hL := IsTwin.loop (pre := pre) hR c hc K (fun xs => 2 + Wu xs) hK
    (fun xs m i hl hp hi => ⟨xs, i, rfl, hl, hp, hi⟩)
    (fun xs m i hl hp hi => by
      rw [run_revBody hc T hl, hcK xs m i hl hp hi]
      exact hkeep xs m _ hl hp (by omega))
    (fun xs m i hl _ _ => by rw [take_snoc_of_len hl])
    Bl (fun xs m i hl _ _ => by rw [take_snoc_of_len hl])
  refine hL.mono (fun _ _ _ h => h) (fun xs m hl _ => ?_) (fun xs => le_of_eq (by ring)) (fun _ => le_refl _)
  show (List.range (K xs)).flatMap (fun i : ℕ => outR (xs ++ [(i : ℤ)])) = _
  congr 1
  funext i
  exact houtR xs i hl

end LP

end IBC

end LinearQuerySynthesis

