import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceBCore
set_option autoImplicit false

/-!
`lwcirc_spec` and `lletCirc_spec` (`Refined/LinX.lean`) state well-formedness (`WF`) and the wire
bound (`Below`) of the compiled circuit together with its correctness, under the hypothesis that every
value of the program lies in range. Both facts are structural: here they are proved for every
program, by running the per-instruction lemma `lcompIns_spec` on the two's complement
representatives of the words the circuit itself holds (which are always in range).

* `lcomp_wf`: the compiler's gates are well formed and its register words lie among its wires;
* `lwcirc_wf`: the same for `lwcirc`;
* `lletsCirc_wf`, `lpo_lt`: for a let-program, and its output wires (`lpo`) lie below
  `n Wd + |lwcirc|`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open SLC Refined Refined.LX

namespace TW4

/-- The two's complement value of a `W`-bit word with value `v`. -/
def wrapW (W v : ℕ) : ℤ := if 2 ^ (W - 1) ≤ v then (v : ℤ) - 2 ^ W else v

theorem holds_wrap {w : ℕ → ZMod 2} {ws : List ℕ} {W : ℕ} (hW : 1 ≤ W) (hl : ws.length = W) :
    Holds w ws W (wrapW W (numW w ws)) ∧ InRange W (wrapW W (numW w ws)) := by
  have hlt := numW_lt w ws
  rw [hl] at hlt
  have hpow : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hlt' : (numW w ws : ℤ) < 2 ^ W := by exact_mod_cast hlt
  have hpow' : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by exact_mod_cast hpow
  have hp : (0 : ℤ) < 2 ^ W := by positivity
  refine ⟨⟨hl, ?_⟩, ?_⟩
  · unfold wrapW
    split_ifs
    · rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _),
        Int.emod_eq_of_lt (by positivity) hlt']
    · rw [Int.emod_eq_of_lt (by positivity) hlt']
  · unfold wrapW InRange
    split_ifs with h
    · have h' : (2 : ℤ) ^ (W - 1) ≤ (numW w ws : ℤ) := by exact_mod_cast h
      constructor <;> linarith
    · have h' : (numW w ws : ℤ) < 2 ^ (W - 1) := by exact_mod_cast (not_le.1 h)
      constructor
      · have : (0 : ℤ) ≤ numW w ws := by positivity
        have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
        linarith
      · exact h'

/-- **The compiler's gates are well formed and its words lie among its wires**, for every program. -/
theorem lcomp_wf {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List LIns) (w : ℕ → ZMod 2) (k : ℕ)
    (R : ℕ → List ℕ) (n : ℕ), LWWF n prog → z0 < k → z1 < k → w z0 = 0 → w z1 = 1 →
    (∀ i < n, (R i).length = W ∧ Below k (R i)) →
    WF k (lcomp W z0 z1 k R n prog).1 ∧
      ∀ m < n + prog.length,
        Below (k + (lcomp W z0 z1 k R n prog).1.length) ((lcomp W z0 z1 k R n prog).2 m)
  | [], _, k, R, n, _, _, _, _, _, hR => by
    refine ⟨fun j hj => by simp [lcomp] at hj, fun m hm => ?_⟩
    simp only [List.length_nil, add_zero] at hm
    simpa [lcomp] using (hR m hm).2
  | ins :: is, w, k, R, n, hwf, hz0, hz1, hw0, hw1, hR => by
    have hins : ins.Reads n := by
      have := hwf 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at this
      exact this
    have hwf' : LWWF (n + 1) is := fun j' hj' => by
      have := hwf (j' + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
    have hRr : ∀ i < n, Holds w (R i) W (wrapW W (numW w (R i))) ∧ Below k (R i) ∧
        InRange W (wrapW W (numW w (R i))) := by
      intro i hi
      obtain ⟨h1, h2⟩ := holds_wrap (w := w) hW (hR i hi).1
      exact ⟨h1, (hR i hi).2, h2⟩
    obtain ⟨hwf1, hbel1, hhol1, -⟩ := lcompIns_spec w hW hz0 hz1 hw0 hw1 hRr hins
    set p := lcompIns W z0 z1 k R ins with hp
    set w₁ := run w k p.1 with hw₁
    have hR' : ∀ i < n + 1, (Function.update R n p.2 i).length = W ∧
        Below (k + p.1.length) (Function.update R n p.2 i) := by
      intro i hi
      by_cases hin : i = n
      · subst hin
        simp only [Function.update_self]
        exact ⟨hhol1.1, hbel1⟩
      · rw [Function.update_of_ne hin]
        have hi' : i < n := by omega
        exact ⟨(hR i hi').1, (hR i hi').2.mono (by omega)⟩
    obtain ⟨hwf2, hbel2⟩ := lcomp_wf (z0 := z0) (z1 := z1) hW is w₁ (k + p.1.length)
      (Function.update R n p.2) (n + 1) hwf' (by omega) (by omega)
      (by rw [hw₁, run_lt _ _ _ hz0, hw0]) (by rw [hw₁, run_lt _ _ _ hz1, hw1]) hR'
    refine ⟨?_, fun m hm => ?_⟩
    · simp only [lcomp, ← hp]; exact WF_append hwf1 hwf2
    · have h2 := hbel2 m (by simp at hm; omega)
      simp only [lcomp, ← hp, List.length_append]
      rw [← Nat.add_assoc]; exact h2

/-- The wire values with the constant `1` on wire `c`. -/
def oneAt (c : ℕ) (i : ℕ) : ZMod 2 := if i = c then 1 else 0

/-- **The circuit of a word program is well formed and its words lie among its wires**, for every
well-formed program. -/
theorem lwcirc_wf {W nIn : ℕ} (hW : 1 ≤ W) {prog : List LIns} (hwf : LWWF nIn prog) :
    WF (nIn * W) (lwcirc W nIn prog) ∧
      ∀ m < nIn + prog.length,
        Below (nIn * W + (lwcirc W nIn prog).length) (lwout W nIn prog m) := by
  have hR : ∀ i < nIn, (inWords W i).length = W ∧ Below (nIn * W + 2) (inWords W i) := by
    intro i hi
    refine ⟨by simp [inWords], fun t ht => ?_⟩
    rw [inWords, List.mem_range'_1] at ht
    nlinarith
  obtain ⟨hwf2, hbel⟩ := lcomp_wf (z0 := nIn * W) (z1 := nIn * W + 1) hW prog
    (oneAt (nIn * W + 1)) (nIn * W + 2) (inWords W) nIn hwf (by omega) (by omega)
    (by simp [oneAt]) (by simp [oneAt]) hR
  have hsplit : lwcirc W nIn prog = [Gt.const 0, Gt.const 1] ++
      (lcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).1 := rfl
  refine ⟨?_, fun m hm => ?_⟩
  · rw [hsplit]
    refine WF_append (fun j hj => ?_) hwf2
    match j, hj with
    | 0, _ => trivial
    | 1, _ => trivial
  · rw [lwout, hsplit, List.length_append]
    have := hbel m hm
    simpa [Nat.add_assoc] using this

/-- **The circuit of a let-program is well formed**, whatever its values. -/
theorem lletsCirc_wf {Wd n : ℕ} (hW : 1 ≤ Wd) {xs : List LE} (hok : LLetsOK xs n) :
    WF (n * Wd) (lwcirc Wd n (lletsProg n xs)) := by
  have henv : WExp.EnvOK id n n (fun _ => 0) (fun _ => 0) := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, -⟩ := lletsComp_spec xs id n n (fun _ => 0) (fun _ => 0) hok henv
  exact (lwcirc_wf hW h1).1

/-- **The output wires of a let-program lie among the wires of its circuit.** -/
theorem lpo_lt {Wd n : ℕ} (hW : 1 ≤ Wd) {xs : List LE} (hok : LLetsOK xs n) {q : ℕ × ℕ}
    (hq : q.1 < n + xs.length) :
    lpo Wd n xs q < n * Wd + (lwcirc Wd n (lletsProg n xs)).length := by
  have henv : WExp.EnvOK id n n (fun _ => 0) (fun _ => 0) := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, -, -, h3, -⟩ := lletsComp_spec xs id n n (fun _ => 0) (fun _ => 0) hok henv
  have hreg := (h3 q.1 hq).1
  have hbel := (lwcirc_wf hW h1).2 _ hreg
  have h2 : 2 ≤ (lwcirc Wd n (lletsProg n xs)).length := by simp [lwcirc]
  unfold lpo
  by_cases hl : q.2 < (lwout Wd n (lletsProg n xs) (lletsReg n xs q.1)).length
  · rw [List.getD_eq_getElem _ _ hl]
    exact hbel _ (List.getElem_mem hl)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

end TW4

end TwinLX

end LinearQuerySynthesis
