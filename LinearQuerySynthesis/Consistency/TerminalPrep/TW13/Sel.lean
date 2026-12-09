import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Params
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`selP is d body`: read the cells `is` of the list whose address is the variable `4` (two bound values
per cell: its address, its value), then run `body`. **`np_sel`**: a twin `T` over `|is|` parameters,
called on the cells `is` of an `NPTwin` list `L`, is an `NPTwin` (the call reads the values at the
variables `6, 8, 10, …`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- Read the cells `is`, then `body`. -/
def selP : List ℕ → ℕ → LProg → LProg
  | [], _, body => body
  | i :: is, d, body => .bind .add (.var 4) (.lit i) (.hget (.var d) (selP is (d + 2) body))

/-- The bound values of `selP`: per cell its address and its value. -/
def selEnv (hP : ℕ) (vP : List ℤ) (is : List ℕ) : List ℤ :=
  is.flatMap fun i => [((hP + i : ℕ) : ℤ), vP.getD i 0]


theorem sel_twin {body : LProg} {Q : Mem → Prop} {u : List ℤ} {Wb B hP : ℕ} {vP : List ℤ}
    (hQ : ∀ m, Q m → HeapAt m hP vP) :
    ∀ (is : List ℕ) (d : ℕ) (xs₀ : List ℤ), xs₀.length = d → 4 < d → xs₀.getD 4 0 = (hP : ℤ) →
      (∀ i ∈ is, i < vP.length) →
      IsTwin body (d + 2 * is.length) (fun ys m => ys = xs₀ ++ selEnv hP vP is ∧ Q m) (fun _ _ => u)
        (fun _ => Wb) (fun _ => B) →
      IsTwin (selP is d body) d (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 3 * is.length + Wb)
        (fun _ => B)
  | [], d, xs₀, _, _, _, _, hb => by
    simpa [selP, selEnv] using hb
  | i :: is, d, xs₀, hd, h4, ha, his, hb => by
    have hk : d + 2 * (i :: is).length = d + 2 + 2 * is.length := by simp; ring
    rw [hk] at hb
    have ih := sel_twin hQ is (d + 2) (xs₀ ++ [((hP + i : ℕ) : ℤ), vP.getD i 0]) (by simp [hd]) (by omega)
      (by rw [getD_append_lt (by omega)]; exact ha) (fun j hj => his j (by simp [hj]))
      (by simpa [selEnv, List.append_assoc] using hb)
    refine (readA (k := d) ha h4 hQ i (his i (by simp))
      (ih.mono (pre' := fun ys m => ys = (xs₀ ++ [((hP + i : ℕ) : ℤ)]) ++ [vP.getD i 0] ∧ Q m)
        (fun ys m _ hp => ⟨by rw [hp.1, List.append_assoc]; rfl, hp.2⟩) (fun _ _ _ _ => rfl)
        (fun _ => le_rfl) (fun _ => le_rfl)) hd).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => ?_) (fun _ => le_rfl)
    simp only [List.length_cons]
    omega

theorem selEnv_get (hP : ℕ) (vP : List ℤ) :
    ∀ (is : List ℕ) (xs₀ : List ℤ) (t : ℕ), t < is.length →
      (xs₀ ++ selEnv hP vP is).getD (xs₀.length + 2 * t + 1) 0 = vP.getD (is.getD t 0) 0
  | [], _, t, ht => by simp at ht
  | i :: is, xs₀, 0, _ => by
    simp only [selEnv, List.flatMap_cons, List.getD_cons_zero]
    rw [← List.append_assoc, getD_append_lt (by simp), show xs₀.length + 2 * 0 + 1 = xs₀.length + 1 by ring,
      getD_app_len]
    rfl
  | i :: is, xs₀, t + 1, ht => by
    have := selEnv_get hP vP is (xs₀ ++ [((hP + i : ℕ) : ℤ), vP.getD i 0]) t (by simp at ht; omega)
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    simp only [selEnv, List.flatMap_cons, List.getD_cons_succ]
    rw [← List.append_assoc]
    convert this using 2 <;> first | rfl | omega

/-- The arguments of the call after `selP`: the values at `d + 1, d + 3, …`. -/
def selArgs (d k : ℕ) : List Atom := (List.range k).map fun t => .var (d + 2 * t + 1)

theorem argVals_sel (hP : ℕ) (vP : List ℤ) (is : List ℕ) (xs₀ : List ℤ) :
    argVals (xs₀ ++ selEnv hP vP is) (selArgs xs₀.length is.length) = is.map fun i => vP.getD i 0 := by
  apply List.ext_getElem (by simp [argVals, selArgs])
  intro t h1 h2
  simp only [argVals, selArgs, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
    Atom.ev]
  simp only [List.length_map] at h2
  rw [selEnv_get hP vP is xs₀ t h2, List.getD_eq_getElem _ _ h2]

/-- **A twin called on cells of a scalar list.** -/
def npSelP (TL T : LProg) (is : List ℕ) : LProg :=
  matP 2 (shiftP TL 2 1) (selP is 5 (T.call is.length (5 + 2 * is.length) (selArgs 5 is.length)))

theorem np_sel {L : ℕ → ℕ → List ℤ} (hL : NPTwin L) (is : List ℕ)
    (his : ∀ n p, ∀ i ∈ is, i < (L n p).length) {T : LProg} {out : ℕ → ℕ → List ℤ}
    {Wt : ℕ → ℕ → ℕ} (hWt : Poly Wt) (CT : ℕ)
    (hT : ∀ n p B : ℕ, CT * (n + p + 1) ≤ B → 5 ≤ B →
      IsTwin T is.length (fun xs _ => xs = is.map (fun i => (L n p).getD i 0) ∧ True)
        (fun _ _ => out n p) (fun _ => Wt n p) (fun _ => B)) :
    NPTwin out := by
  obtain ⟨TL, CL, jL, hTL⟩ := hL
  have hP := (Poly.np (8 * CL) jL).add ((Poly.const (3 * is.length + 10)).add hWt)
  refine np_of_chain (T := npSelP TL T is) hP (CL + CT + 5) fun n p =>
    ⟨8 * (CL * (n + p + 1) ^ jL) + (3 * is.length + Wt n p) + 10, le_of_eq (by ring), ?_⟩
  have hB : CL * (n + p + 1) ≤ (CL + CT + 5) * (n + p + 1) := Nat.mul_le_mul_right _ (by omega)
  have hB' : CT * (n + p + 1) ≤ (CL + CT + 5) * (n + p + 1) := Nat.mul_le_mul_right _ (by omega)
  have hB5 : 5 ≤ (CL + CT + 5) * (n + p + 1) := by nlinarith
  exact mat_A (stableH_const True) (np_at hTL n p _ hB) fun h =>
    sel_twin (Q := fun m => True ∧ HeapAt m h (L n p)) (hP := h) (vP := L n p) (fun m hq => hq.2) is 5
      ([(n : ℤ), (p : ℤ)] ++ [(((L n p).length : ℕ) : ℤ), ((h + (L n p).length : ℕ) : ℤ), (h : ℤ)]) rfl
      (by norm_num) (by simp) (his n p)
      (call_A (hT n p _ hB' hB5) (fun a ha => by
          simp only [selArgs, List.mem_map, List.mem_range] at ha
          obtain ⟨t, ht, rfl⟩ := ha
          show 5 + 2 * t + 1 < 5 + 2 * is.length
          omega)
        (fun _ _ => trivial) _ le_rfl
        (fun Z _ a ha => by
          simp only [selArgs, List.mem_map, List.mem_range] at ha
          obtain ⟨t, _, rfl⟩ := ha
          trivial)
        (by simp [selArgs]) (argVals_sel h (L n p) is _))

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
