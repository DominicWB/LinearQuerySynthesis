import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.LvRun

set_option autoImplicit false

/-!
# Number writers

* **`numW`**: a checked list of expressions over atoms `aG` (`n, p, J, gS`) has a writer of its values
 into an array (`nsP`), a `TabW` at `BdG`;
* Atom setup `aG7`, `aG7r`, `atomsG7`, `ltG7` for the summed-expression number writer `stW` (proved
 downstream in `W12p/StW3.lean`);
* **`genN_of_tab`**: a writer of a list of numbers is a generator of the environment of those numbers
 (no table) at every table count.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-! ### Numbers over `aG` -/

set_option maxHeartbeats 1000000 in
/--  **A list of numbers over `aG`** has a writer (`nsP`). -/
theorem numW (es : List AE) (hw : wfL 1 caG es = true) (hm : mxL caG es ≤ 50000) (hops : opsL es ≤ 1000)
    (hlen : es.length ≤ 20) :
    TabW (fun n p i => (((es.map (AE.eval (aG n p))).getD i 0 : ℕ) : ℤ)) := by
  refine ⟨fun A b _ => nsP b A es, KN, fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hz⟩ := hs
  have e4 : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  obtain ⟨⟨k1, k2, -, -, -, -, -, -, c1, c2, c3⟩, hc⟩ :=
    nsP_ht b A (Zi + 12) (by omega) (by rw [e4]; omega) (by rw [e4]; omega) es hw hm hops hlen n p s h0 h1 s rfl
  beta_reduce
  refine ⟨⟨fun i => ?_, k1, fun B _ hB => c3 B hB, k2⟩, hc.trans (nsP_budget n p Zi es hops hlen)⟩
  by_cases hi : i < es.length
  · rw [c1 i hi]
  · rw [c2 i (by omega), hz i, List.getD_eq_default _ _ (by simpa using hi)]; rfl

/-! ### From a writer of numbers to a generator -/

/-- **A writer of a list of numbers is a generator of their environment**, at every table count. -/
theorem genN_of_tab (f : ℕ → ℕ → List ℕ) (h : TabW (fun n p i => (((f n p).getD i 0 : ℕ) : ℤ))) (T g : ℕ) :
    EnvGenZAB BdG (fun n p _ => envG (f n p) [] [] []) g T := by
  obtain ⟨P, K, hP⟩ := h
  refine ⟨fun b a => P g b a, K, fun b a Zi hb ha _ hZ n p Uin _ s hs => ?_⟩
  obtain ⟨h0, h1, -, hz⟩ := hs
  -- Pass through the tape-preservation conjunct `k4` (`s'.out = s.out`).
  obtain ⟨⟨k1, k2, k3, k4⟩, kc⟩ := hP g b a Zi hb (by omega) hZ n p s ⟨h0, h1, hz g le_rfl (by omega)⟩
  refine ⟨⟨⟨fun i => by rw [k1 i]; rfl, fun i => ?_, fun t ht i => ⟨?_, ?_⟩, fun t _ i => by simp [envG]⟩,
    k2, fun A hA hA' => k3 A hA (by omega), k4⟩, kc⟩
  · rw [k3 (g + 1) (by omega) (by omega), hz (g + 1) (by omega) (by omega) i]; simp [envG]
  · rw [k3 _ (by omega) (by omega), hz _ (by omega) (by omega) i]; simp [envG]
  · rw [k3 _ (by omega) (by omega), hz _ (by omega) (by omega) i]; simp [envG]

/-! ### The atoms of the stage numbers -/

/--  The atoms of the stage numbers: `aG`, the width `ZG` (unused), `d₀`, and `itS n (J - 1)`. -/
def aG7 (n p : ℕ) : List ℕ := [n, p, Prm.J n, gS n p, ZG n p, Prm.d₀ n, itS n (Prm.J n - 1)]

/-- The same atoms in the form the reflection meets them. -/
def aG7r (n p : ℕ) : List ℕ := [n, p, Prm.J n, gS n p, ZG n p, scheduleNext^[Prm.J n - 0] (2 ^ n),
  scheduleNext^[Prm.J n - (0 + 1)] (2 ^ n)]

theorem aG7r_eq (n p : ℕ) : aG7r n p = aG7 n p := rfl

/-- Their static bounds (`ZG` unbounded: no expression reads it). -/
def caG7 : List SB := caG ++ [(0, dInf, 0, dInf), (255, 0, 8, 0), (0, dInf, 1, 1)]

theorem atomsG7 (n p : ℕ) : AtomsOK (Prm.Tb n p) (aG7 n p) caG7 := by
  have hG := atomsG n p
  have hd : Prm.d₀ n ≤ 255 := by have := PrmC.d0_lt n; omega
  have h1 : itS n (Prm.J n - 1) ≤ 2 ^ (1 * Prm.Tb n p ^ 1) := by
    rw [one_mul, pow_one]
    exact (itS_le n _).trans (Nat.pow_le_pow_right (by norm_num) (by unfold Prm.Tb; omega))
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · exact hG 0
  · exact hG 1
  · exact hG 2
  · exact hG 3
  · exact ⟨fun h => absurd h (by simp [caG7, caG, AE.dInf]), fun h => absurd h (by simp [caG7, caG, AE.dInf])⟩
  · exact PrmC.meets_255 hd
  · exact PrmC.meets_exp h1
  · exact ⟨fun h => by simp [caG7, caG, AE.nb, AE.dInf] at h, fun h => by simp [caG7, caG, AE.nb, AE.dInf] at h⟩

/-- **Every expression of a checked list over `aG7` is below `2^{ZG}`.** -/
theorem ltG7 {es : List AE} (hw : wfL 1 caG7 es = true) (hm : mxL caG7 es ≤ 50000) (n p : ℕ) :
    ∀ e ∈ es, e.Lt (aG7 n p) (ZG n p) := by
  intro e he
  have h1 : e.wf 1 caG7 = true := List.all_eq_true.1 hw e he
  have h2 : e.mx caG7 ≤ 50000 := (_root_.LinearQuerySynthesis.IBC.W12m.mx_le_mxL he).trans hm
  have := lt_of_static (by have := Prm.Tb_ge n p; omega) (atomsG7 n p) (by decide) e h1 h2
  rwa [pow_one] at this

end W12p

end IBC

end LinearQuerySynthesis

