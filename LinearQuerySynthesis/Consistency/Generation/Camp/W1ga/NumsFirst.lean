import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.NumStage

set_option autoImplicit false

/-!
* **`genNums`**: an environment of numbers only, whose numbers are the values of a checked list of
 expressions over `aG n p`, has a generator `EnvGenZAB BdG` at every block `g ≥ 4` and every `T`
 (program `nsP b g es`, constant `KN`);
* **`okNums`**: such an environment meets `EnvOKA` with `c = 100000002`;
* **`numsFirst: W1jB.NumsFirst`**, with the templates `NE.prm j` and the environment
 `envG [Wh, n_in, J, o_A, A_w] [] [] []`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB

theorem pow_room (b a Zi : ℕ) (hb : 8 ≤ b) (hZ : b + a < 2 ^ Zi) : b + 4096 < 2 ^ (Zi + 12) ∧
    2 ^ Zi ≤ 2 ^ (Zi + 12) := by
  have e : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  refine ⟨?_, by omega⟩
  rw [e]; omega

theorem vals_lt {es : List AE} (hw : wfL 1 caG es = true) (hm : mxL caG es ≤ 50000) (n p i : ℕ) :
    (es.map (AE.eval (aG n p))).getD i 0 < 2 ^ ZG n p := by
  by_cases hi : i < es.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact lt_of_Lt (by have := ZG_ge n p; omega) _ (ltG hw hm n p _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by simpa using hi)]; positivity

/-- **A generator for an environment of numbers** (unconditional: no input promise needed). -/
theorem genNums (es : List AE) (hw : wfL 1 caG es = true) (hm : mxL caG es ≤ 50000) (hops : opsL es ≤ 1000)
    (hlen : es.length ≤ 20) (f : ℕ → ℕ → List ℕ) (hf : ∀ n p, es.map (AE.eval (aG n p)) = f n p)
    (g T : ℕ) : EnvGenZB BdG (fun n p _ => envG (f n p) [] [] []) g T := by
  refine ⟨fun b _ => nsP b g es, KN, fun b a Zi hb ha hg hZ n p Uin s hs => ?_⟩
  obtain ⟨h0, h1, -, hz⟩ := hs
  obtain ⟨hbZ, hpw⟩ := pow_room b a Zi hb hZ
  obtain ⟨⟨k1, k2, -, -, -, -, -, -, c1, c2, c3⟩, hc⟩ :=
    nsP_ht b g (Zi + 12) (by omega) hbZ (by omega) es hw hm hops hlen n p s h0 h1 s rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, k1, fun A _ hA => c3 A (by omega), k2⟩, hc.trans (nsP_budget n p Zi es hops hlen)⟩
  · intro i
    by_cases hi : i < es.length
    · rw [c1 i hi, hf]; rfl
    · rw [c2 i (by omega), hz g le_rfl (by omega) i]
      show (0 : ℤ) = (((f n p).getD i 0 : ℕ) : ℤ)
      rw [List.getD_eq_default _ _ (by rw [← hf]; simpa using hi)]; rfl
  · intro i
    rw [c3 _ (by omega), hz _ (by omega) (by omega) i]; rfl
  · intro t ht i
    refine ⟨?_, ?_⟩
    · rw [c3 _ (by omega), hz _ (by omega) (by omega) i]; simp [envG]
    · rw [c3 _ (by omega), hz _ (by omega) (by omega) i]; simp [envG]
  · intro t _ i
    simp [envG]

/-- **The bounds of an environment of numbers.** -/
theorem okNums (es : List AE) (hw : wfL 1 caG es = true) (hm : mxL caG es ≤ 50000) (f : ℕ → ℕ → List ℕ)
    (hf : ∀ n p, es.map (AE.eval (aG n p)) = f n p) (T : ℕ) :
    EnvOKA (fun n p _ => envG (f n p) [] [] []) T := by
  refine ⟨100000002, fun n p _ _ => ⟨⟨⟨fun i => ?_, fun t i => by simp [envG]⟩, fun i => by simp [envG],
    fun t i => by simp [envG]⟩, envG_tabOK _ _ _ _, fun t _ i => by simp [envG]⟩⟩
  show (f n p).getD i 0 ≤ _
  rw [← hf]
  have h1 := vals_lt hw hm n p i
  have h2 : 2 ^ ZG n p ≤ 2 ^ (100000002 * (n + p + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by rw [ZG_eq]; omega)
  omega

/-- **`NumsFirst`**, proved. -/
theorem numsFirst : NumsFirst := by
  intro T
  refine ⟨fun j => .prm j, fun n p _ => envG [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
    WireP.oA n p (RS.rCh n p), Aw n p] [] [] [], fun n p _ _ j _ => rfl, fun g _ => ?_, ?_⟩
  · exact (genNums firstE firstE_wf firstE_mx firstE_ops (by decide) _ (fun n p => firstE_val n p) g T).toA
  · exact okNums firstE firstE_wf firstE_mx _ (fun n p => firstE_val n p) T

end W1ga

end IBC

end LinearQuerySynthesis

