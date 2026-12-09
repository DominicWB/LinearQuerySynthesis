import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Pure
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0WF
import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRLib
import LinearQuerySynthesis.Gen.CompileCost
import LinearQuerySynthesis.SLLen
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Mid1
set_option autoImplicit false

/-!
Provides word-compiler well-formedness (`comp_WF`, `wwf_cons`) and the gate-count bound `wcirc_len_le`
in the `ConnTwin` namespace alongside `G0Iface`.

`comp_WF`: structural (no semantic hypothesis), so that the relocation twins get their wire bounds.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open SLC

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (wwf_cons)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (addSum_lt')

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (below_append)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (below_replicate)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (mulStep_wf)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (mulAux_wf)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (compIns_wf)

theorem compIns_len0 {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hRl : ∀ i, (R i).length = W) (ins : WIns) :
    (compIns W z0 z1 k R ins).2.length = W := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.compIns_snd_length, *]

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (comp_WF)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (wcirc_drop_WF)

export _root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR (wcirc_reads)

theorem comp_len_le {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → (SLC.comp W z0 z1 k R n prog).1.length ≤ (prog.map (Refined.LX.wcost W)).sum
  | [], _, _, _, _ => by simp [SLC.comp]
  | ins :: is, k, R, n, hR => by
    have h1 := (Refined.LX.lcompIns_len (z0 := z0) (z1 := z1) (k := k) hR (.w ins)).1
    have hR' : ∀ i, (Function.update R n (compIns W z0 z1 k R ins).2 i).length = W := by
      intro i
      by_cases h : i = n
      · subst h; simpa using compIns_len0 hR ins
      · rw [Function.update_of_ne h]; exact hR i
    have h2 := comp_len_le (z0 := z0) (z1 := z1) is (k + (compIns W z0 z1 k R ins).1.length) _ (n + 1) hR'
    simp only [SLC.comp, List.length_append, List.map_cons, List.sum_cons]
    have : (compIns W z0 z1 k R ins).1.length ≤ Refined.LX.wcost W ins := h1
    omega

theorem wcost_le (W : ℕ) (ins : WIns) : Refined.LX.wcost W ins ≤ 6 * W ^ 2 := by
  have h : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) W
  cases ins <;> simp only [Refined.LX.wcost] <;> omega

theorem wcirc_len_le (W n : ℕ) (prog : List WIns) : (wcirc W n prog).length ≤ 2 + 6 * W ^ 2 * prog.length := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.SLC.length_wcirc_le, *]

theorem letsProg_wwf {n : ℕ} {es : List WExp} (hok : LetsOK es n) : WWF n (letsProg n es) :=
  (letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun _ hu => ⟨hu, rfl⟩)).1

theorem letsProg_length {n : ℕ} {es : List WExp} (hok : LetsOK es n) : (letsProg n es).length = letsSize es :=
  (letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun _ hu => ⟨hu, rfl⟩)).2.1

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
