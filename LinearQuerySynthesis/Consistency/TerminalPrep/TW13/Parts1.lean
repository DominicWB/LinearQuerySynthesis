import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.ProgM
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Sel
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`scalL n p = [qQ, rCh, Kh, K₁, d₀, 2^qQ, 2^rCh, 2^(rCh+2), 2^Kh, 2^(Kh+1)]` (`scalL_np`, from TwinNum's
`prmV_twin`); every let-program, output map and one-qubit word of the terminal preparation as an
`NPTwin` (`np_sel` on `scalL`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-! ### The scalars -/

noncomputable def scalA (n p : ℕ) : List ℤ :=
  [(Prm.qQ n p : ℤ), (rCh n p : ℤ), (Prm.Kh n p : ℤ), (Prm.K₁ n p : ℤ), (Prm.d₀ n : ℤ)]

/-- The identity template over `k` parameters. -/
def idP (k : ℕ) : LProg := outsP ((List.range k).map Atom.var)

theorem id_twin (k : ℕ) (xs₀ : List ℤ) (hk : xs₀.length = k) (B : ℕ) :
    IsTwin (idP k) k (fun xs _ => xs = xs₀ ∧ True) (fun _ _ => xs₀) (fun _ => 2 * k) (fun _ => B) := by
  refine (isTwin_outs (k := k) (B := fun _ => B) ((List.range k).map Atom.var) ?_ ?_).mono
    (fun _ _ _ h => h) (fun xs _ _ hp => ?_) (fun _ => by simp) (fun _ => le_rfl)
  · intro a ha; simp only [List.mem_map, List.mem_range] at ha; obtain ⟨i, hi, rfl⟩ := ha; exact hi
  · intro _ _ _ a ha; simp only [List.mem_map, List.mem_range] at ha; obtain ⟨i, _, rfl⟩ := ha; trivial
  · rw [hp.1]
    apply List.ext_getElem (by simp [hk])
    intro t h1 h2
    simp [Atom.ev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem scalA_np : NPTwin scalA := by
  refine np_sel (T := idP 5) prmV_twin [4, 6, 5, 2, 8] (fun n p i hi => by
    have := prmV_length n p; simp at hi; omega) (Poly.const 10) 0 fun n p B _ _ => ?_
  refine (id_twin 5 (scalA n p) rfl B).mono (fun xs _ _ hp => ⟨hp.1.trans ?_, trivial⟩)
    (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
  simp only [scalA, prmV, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append]

/-- `2^e` of one scalar of `prmV`, over `[n, p]`. -/
theorem pw2_np (i : ℕ) (hi : i < 21) (e : ℕ → ℕ → ℕ) (he : ∀ n p, (prmV n p).getD i 0 = (e n p : ℤ))
    (c : ℕ) (hc : ∀ n p, e n p ≤ c * (n + p + 1)) :
    NPTwin fun n p => [((2 ^ e n p : ℕ) : ℤ)] := by
  refine np_sel (T := pw2P) (Wt := fun n p => 15 + 14 * e n p) prmV_twin [i] (fun n p j hj => by
    have := prmV_length n p; simp at hj; omega)
    (Poly.mono ((Poly.const 15).add (Poly.np (14 * c) 1)) (fun n p => by
      have := hc n p; simp only [pow_one]; nlinarith)) (c + 1) fun n p B hB hB5 => ?_
  have := hc n p
  refine (pw2_twin (e n p) B (by nlinarith) (by omega)).mono (fun xs _ _ hp => ⟨hp.1.trans ?_, trivial⟩)
    (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
  rw [List.map_cons, List.map_nil, he n p]

/-- `2^(e + a)` of one scalar of `prmV`, over `[n, p]`. -/
def pw2aP (a : ℕ) : LProg := .bind .add (.var 0) (.lit a) (pw2P.call 1 2 [.var 1])

theorem pw2a_np (i : ℕ) (hi : i < 21) (a : ℕ) (ha : a < 32) (e : ℕ → ℕ → ℕ)
    (he : ∀ n p, (prmV n p).getD i 0 = (e n p : ℤ)) (c : ℕ) (hc : ∀ n p, e n p ≤ c * (n + p + 1)) :
    NPTwin fun n p => [((2 ^ (e n p + a) : ℕ) : ℤ)] := by
  refine np_sel (T := pw2aP a) (Wt := fun n p => 1 + (15 + 14 * (e n p + a))) prmV_twin [i]
    (fun n p j hj => by
    have := prmV_length n p; simp at hj; omega)
    (Poly.mono ((Poly.const (16 + 14 * a)).add (Poly.np (14 * c) 1)) (fun n p => by
      have := hc n p; simp only [pow_one]; nlinarith)) (c + 32) fun n p B hB hB5 => ?_
  have := hc n p
  have hpre : IsTwin (pw2aP a) 1 (fun xs _ => xs = [(e n p : ℤ)] ∧ True)
      (fun _ _ => [((2 ^ (e n p + a) : ℕ) : ℤ)]) (fun _ => 1 + (15 + 14 * (e n p + a))) (fun _ => B) :=
    bindN (x := e n p + a) .add (ws_var (by norm_num)) trivial (by bx13) (by nlinarith) <|
      call_A (pw2_twin (e n p + a) B (by nlinarith) (by omega)) (atoms_ws (by rfl)) (fun _ _ => trivial) B
        le_rfl (fun _ _ x hx => by simp at hx; subst hx; trivial)
  refine hpre.mono (fun xs _ _ hp => ⟨hp.1.trans (by rw [List.map_cons, List.map_nil, he n p]), trivial⟩)
    (fun _ _ _ _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- **The scalar list.** -/
noncomputable def scalL (n p : ℕ) : List ℤ :=
  scalA n p ++ [((2 ^ Prm.qQ n p : ℕ) : ℤ)] ++ [((2 ^ rCh n p : ℕ) : ℤ)] ++ [((2 ^ (rCh n p + 2) : ℕ) : ℤ)] ++
    [((2 ^ Prm.Kh n p : ℕ) : ℤ)] ++ [((2 ^ (Prm.Kh n p + 1) : ℕ) : ℤ)]

theorem scalL_np : NPTwin scalL := by
  have hq : ∀ n p, (prmV n p).getD 4 0 = (Prm.qQ n p : ℤ) := prmV_q
  have hr : ∀ n p, (prmV n p).getD 6 0 = (rCh n p : ℤ) := prmV_r
  have hK : ∀ n p, (prmV n p).getD 5 0 = (Prm.Kh n p : ℤ) := prmV_Kh
  exact npTwin_append (npTwin_append (npTwin_append (npTwin_append (npTwin_append scalA_np
    (pw2_np 4 (by norm_num) _ hq 748 fun n p => (scal_le n p).2.1))
    (pw2_np 6 (by norm_num) _ hr 127 fun n p => (scal_le n p).2.2.2.1))
    (pw2a_np 6 (by norm_num) 2 (by norm_num) _ hr 127 fun n p => (scal_le n p).2.2.2.1))
    (pw2_np 5 (by norm_num) _ hK 748 fun n p => (scal_le n p).2.2.1))
    (pw2a_np 5 (by norm_num) 1 (by norm_num) _ hK 748 fun n p => (scal_le n p).2.2.1)

theorem scalL_eq (n p : ℕ) : scalL n p = [(Prm.qQ n p : ℤ), (rCh n p : ℤ), (Prm.Kh n p : ℤ),
    (Prm.K₁ n p : ℤ), (Prm.d₀ n : ℤ), ((2 ^ Prm.qQ n p : ℕ) : ℤ), ((2 ^ rCh n p : ℕ) : ℤ),
    ((2 ^ (rCh n p + 2) : ℕ) : ℤ), ((2 ^ Prm.Kh n p : ℕ) : ℤ), ((2 ^ (Prm.Kh n p + 1) : ℕ) : ℤ)] := by
  simp only [scalL, scalA, List.cons_append, List.nil_append]

theorem scalL_length (n p : ℕ) : (scalL n p).length = 10 := by
  rw [scalL_eq]; rfl

/-- The selected cells of `scalL`. -/
macro "selv13" : tactic => `(tactic| simp only [scalL_eq, List.map_cons, List.map_nil,
  List.getD_cons_succ, List.getD_cons_zero])

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
