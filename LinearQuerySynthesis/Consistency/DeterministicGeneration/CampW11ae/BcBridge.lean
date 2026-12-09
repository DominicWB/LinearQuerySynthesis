import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcIns
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcEmit
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The block instruction from the compiler own well-formedness `YIns.Reads`

`YC.YIns.Reads m (.bc args gs os)` (what the let-compile of a `YE.VarsLt` block gives: argument registers below
`m`, `WF |args| gs`, outputs below `|args| + |gs|`) discharges the three shape hypotheses of `bcP_spec`
(`bcP_spec_reads`). `lst_of_word`: a list written in `WrA` form (`getD` cells from `o`) is an `LSt`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCY

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT

theorem Gt.reads_mono {g : Gt} {n n' : ℕ} (h : g.Reads n) (hn : n ≤ n') : g.Reads n' := by
  cases g with
  | const _ => trivial
  | not x => exact lt_of_lt_of_le (show x < n from h) hn
  | and x y => exact ⟨lt_of_lt_of_le h.1 hn, lt_of_lt_of_le h.2 hn⟩
  | xor x y => exact ⟨lt_of_lt_of_le h.1 hn, lt_of_lt_of_le h.2 hn⟩

/-- A well-formed block reads only its virtual wires. -/
theorem reads_of_WF {n : ℕ} {gs : List Gt} (h : WF n gs) : ∀ g ∈ gs, g.Reads (n + gs.length) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact Gt.reads_mono (h j hj) (by omega)

/--  A list written cell by cell (`getD` form, `WrA`) is an `LSt`. -/
theorem lst_of_word {s : St} {A o : ℕ} {ws : List ℕ}
    (h : ∀ i < ws.length, s.arr A (o + i) = ((ws.getD i 0 : ℕ) : ℤ)) : LSt s A o ws := by
  intro j hj
  rw [h j hj, getD_eq_get 0 hj]

/-- **`bcP_spec` from `YIns.Reads`** (the instruction as the let-compile produces it). -/
theorem bcP_spec_reads {Z b a v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St}
    {W z0 z1 k m : ℕ} {R : ℕ → List ℕ} {c : YC.Cache} {args : List (ℕ × ℕ)} {gs : List Gt} {os : List ℕ}
    (hb4 : 4 ≤ b) (ha2 : 2 ≤ a) (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hrd : YC.YIns.Reads m (.bc args gs os)) (hRk : ∀ l < m, ∀ x ∈ R l, x < k) (hz0k : z0 < k)
    (hosW : os.length ≤ W) (hngZ : args.length + gs.length < 2 ^ Z) (hkZ : k + gs.length < 2 ^ Z)
    (hmW : (m + 2) * (W + 1) < 2 ^ Z) (hco : CacheOK Z k c)
    (hc : ECtx Z s v kr B tab e) (hk : s.reg b = k) (hW : s.reg (b + 1) = W) (hz0 : s.reg (b + 2) = z0)
    (hm : s.reg (b + 5) = m) (hna : s.reg (b + 9) = args.length) (hng : s.reg (b + 10) = gs.length)
    (hno : s.reg (b + 11) = os.length) (haw : LSt s a 0 (awR z0 R args)) (hg : GSt s (a + 1) args.length gs)
    (hos : LSt s (a + 4) 0 os) (hca : CacheAt s a c) :
    ∃ s', Step (bcP b a) s s' (110 * (args.length + gs.length + W + 1) * U (Z + 1) v) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (YC.ycompIns W z0 z1 k R c (.bc args gs os)).1 ∧
      s'.reg b = ((k + (YC.ycompIns W z0 z1 k R c (.bc args gs os)).1.length : ℕ) : ℤ) ∧
      Word s' (m * W) (YC.ycompIns W z0 z1 k R c (.bc args gs os)).2.1 ∧
      (YC.ycompIns W z0 z1 k R c (.bc args gs os)).2.1.length = W ∧
      (∀ x ∈ (YC.ycompIns W z0 z1 k R c (.bc args gs os)).2.1,
        x < k + (YC.ycompIns W z0 z1 k R c (.bc args gs os)).1.length) ∧
      CacheAt s' a (YC.ycompIns W z0 z1 k R c (.bc args gs os)).2.2 ∧
      CacheOK Z (k + (YC.ycompIns W z0 z1 k R c (.bc args gs os)).1.length)
        (YC.ycompIns W z0 z1 k R c (.bc args gs os)).2.2 ∧
      (∀ i, (i < m * W ∨ m * W + W ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
      (∀ A, A ≠ 1 → (A < a + 5 ∨ a + 9 < A) → s'.arr A = s.arr A) ∧
      ∀ r, r ≠ b → (r < b + 12 ∨ b + 25 ≤ r) → s'.reg r = s.reg r :=
  bcP_spec hb4 ha2 hbZ haZ hrd.1 hRk hz0k (reads_of_WF hrd.2.1) hrd.2.2 hosW hngZ hkZ hmW hco hc hk hW hz0 hm hna
    hng hno haw hg hos hca

end BCY

end D11G

end IBC

end LinearQuerySynthesis
