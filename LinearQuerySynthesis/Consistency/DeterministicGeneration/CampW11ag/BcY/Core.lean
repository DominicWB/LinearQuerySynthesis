import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcBridge
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcEmit
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcIns
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

/-!
# The block instruction with the cache kept at its own base

`coreP b a c`: the cache read in from the base `c` (`cpIn`), the block instruction `bcP b a` (frame `(b, a)`,
its cache in `a + 5 … a + 9`), the cache written back to `c` (`cpC`). **`coreP_spec`**: the same as the base specification
`bcP_spec_reads` with the cache at `c` (`CacheB s c`) in place of `a + 5`: the tape, the counter, the output row,
the new cache `r.2.2` at `c` (fitting at the new counter), the frame; within `208 (|args| + |gs| + W + 1) U (Z+1) v`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCYc

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT BCY

/-- **The block instruction with the cache at the base `c`.** -/
def coreP (b a c : ℕ) : Prog := .seq (cpIn b a c) (.seq (bcP b a) (cpC b (a + 5) c))

/-- The new cache of a block is the block itself, at some base. -/
theorem ycompIns_cache (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (cc : YC.Cache) (args : List (ℕ × ℕ)) (gs : List Gt)
    (os : List ℕ) : ∃ base, (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).2.2 = some (awR z0 R args, gs, base) := by
  cases h : hitB cc (awR z0 R args) gs
  · exact ⟨k, by rw [ycompIns_miss os h]⟩
  · rw [ycompIns_hit os h]
    rcases cc with _ | ⟨aw', gs', b'⟩
    · simp [hitB] at h
    · simp only [hitB, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b', rfl⟩

/-- No more gates than the block's. -/
theorem ycompIns_len_le (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (cc : YC.Cache) (args : List (ℕ × ℕ)) (gs : List Gt)
    (os : List ℕ) : (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).1.length ≤ gs.length := by
  cases h : hitB cc (awR z0 R args) gs
  · rw [ycompIns_miss os h]; simp [YC.bcAt]
  · rw [ycompIns_hit os h]; simp

theorem ECtx.up {Z Z' v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St} (h : ECtx Z s v kr B tab e) (hZ : Z ≤ Z') :
    ECtx Z' s v kr B tab e := by
  have hp : 2 ^ Z ≤ 2 ^ Z' := Nat.pow_le_pow_right (by norm_num) hZ
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h0, h1, h2, h3, fun t ht => ⟨(h4 t ht).1, by have := (h4 t ht).2; omega⟩, by omega, by omega, by omega⟩

/-- **The block instruction with the cache at the base `c`.** -/
theorem coreP_spec {Z b a c v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St}
    {W z0 z1 k m : ℕ} {R : ℕ → List ℕ} {cc : YC.Cache} {args : List (ℕ × ℕ)} {gs : List Gt} {os : List ℕ}
    (hb4 : 4 ≤ b) (hc2 : 2 ≤ c) (hca5 : c + 5 ≤ a) (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hrd : YC.YIns.Reads m (.bc args gs os)) (hRk : ∀ l < m, ∀ x ∈ R l, x < k) (hz0k : z0 < k)
    (hosW : os.length ≤ W) (hngZ : args.length + gs.length < 2 ^ Z) (hkZ : k + gs.length < 2 ^ Z)
    (hmW : (m + 2) * (W + 1) < 2 ^ Z) (hco : CacheOK Z k cc)
    (hc : ECtx Z s v kr B tab e) (hk : s.reg b = k) (hW : s.reg (b + 1) = W) (hz0 : s.reg (b + 2) = z0)
    (hm : s.reg (b + 5) = m) (hna : s.reg (b + 9) = args.length) (hng : s.reg (b + 10) = gs.length)
    (hno : s.reg (b + 11) = os.length) (haw : LSt s a 0 (awR z0 R args)) (hg : GSt s (a + 1) args.length gs)
    (hos : LSt s (a + 4) 0 os) (hca : CacheB s c cc) :
    ∃ s', Step (coreP b a c) s s' (208 * (args.length + gs.length + W + 1) * U (Z + 1) v) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).1 ∧
      s'.reg b = ((k + (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).1.length : ℕ) : ℤ) ∧
      Word s' (m * W) (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).2.1 ∧
      (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).2.1.length = W ∧
      (∀ x ∈ (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).2.1,
        x < k + (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).1.length) ∧
      CacheB s' c (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).2.2 ∧
      CacheOK Z (k + (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).1.length)
        (YC.ycompIns W z0 z1 k R cc (.bc args gs os)).2.2 ∧
      (∀ i, (i < m * W ∨ m * W + W ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
      (∀ A, A ≠ 1 → (A < c ∨ c + 4 < A) → (A < a + 5 ∨ a + 9 < A) → s'.arr A = s.arr A) ∧
      ∀ r, r ≠ b → (r < b + 12 ∨ b + 25 ≤ r) → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have h8 : 8 ≤ 2 ^ Z := by omega
  have hkZ' : k < 2 ^ Z := by omega
  -- the cache read in
  obtain ⟨s5, cc', st5, ca5, co5, sh5, a5, o5, q5⟩ := cpIn_spec (Z := Z) (b := b) (a := a) (c := c) (v := v)
    (k := k) (s := s) (cc := cc) (na := args.length) (ng := gs.length) hbZ haZ (by omega) (by omega) hca hco hkZ'
    hna hng hngZ
  have hy := ycompIns_same (W := W) (z0 := z0) (z1 := z1) (k := k) (R := R) os sh5
  have kr5 : ∀ r, r < b + 14 → s5.reg r = s.reg r := fun r hr => q5 r (Or.inl hr)
  have hc5 : ECtx Z s5 v kr B tab e := ECtx.frame hc (fun j hj => kr5 j (by omega)) (a5 0 (by omega))
  obtain ⟨s6, st6, o6, k6, w6, l6, x6, ca6, co6, r6, a6, q6⟩ := bcP_spec_reads (z1 := z1) (R := R) (c := cc')
    (os := os) hb4 (by omega) hbZ haZ hrd hRk hz0k hosW hngZ hkZ hmW co5 hc5
    (by rw [kr5 _ (by omega), hk]) (by rw [kr5 _ (by omega), hW]) (by rw [kr5 _ (by omega), hz0])
    (by rw [kr5 _ (by omega), hm]) (by rw [kr5 _ (by omega), hna]) (by rw [kr5 _ (by omega), hng])
    (by rw [kr5 _ (by omega), hno]) (fun j hj => by rw [a5 a (by omega)]; exact haw j hj)
    (fun j hj => by
      obtain ⟨u1, u2, u3⟩ := hg j hj
      refine ⟨by rw [a5 _ (by omega)]; exact u1, by rw [a5 _ (by omega)]; exact u2, by rw [a5 _ (by omega)]; exact u3⟩)
    (fun j hj => by rw [a5 _ (by omega)]; exact hos j hj) ca5
  rw [hy] at o6 k6 w6 l6 x6 ca6 co6
  set r := YC.ycompIns W z0 z1 k R cc (.bc args gs os) with hr
  -- the cache written back
  obtain ⟨base, hbase⟩ := ycompIns_cache W z0 z1 k R cc args gs os
  have hlen := ycompIns_len_le W z0 z1 k R cc args gs os
  rw [← hr] at hbase hlen
  rw [hbase] at ca6 co6
  have hlaw : (awR z0 R args).length = args.length := awR_length z0 R args
  obtain ⟨cf1, cf2⟩ := (cacheOK_iff Z (k + r.1.length) _).1 co6
  have hb' : base < 2 ^ Z := by have := cf2 _ _ _ rfl; omega
  have cb6 : CacheB s6 (a + 5) (some (awR z0 R args, gs, base)) := (cacheAt_iff s6 a _).1 ca6
  obtain ⟨u1, u2, u3⟩ := CacheB.cells cb6 cf1 hb' h8
  have k9 : s6.reg (b + 9) = args.length := by rw [q6 _ (by omega) (Or.inl (by omega)), kr5 _ (by omega), hna]
  have k10 : s6.reg (b + 10) = gs.length := by rw [q6 _ (by omega) (Or.inl (by omega)), kr5 _ (by omega), hng]
  obtain ⟨s7, st7, h4c, h0c, hgc, f7, o7, q7⟩ := cpC_spec (Z := Z) (b := b) (src := a + 5) (dst := c) (v := v)
    (s := s6) (na := args.length) (ng := gs.length) hbZ (by omega) (by omega) (by omega) k9 k10 hngZ u1
    (by rw [← hlaw]; exact u2) (by rw [← hlaw]; exact u3)
  have cb7 : CacheB s7 c r.2.2 := by
    rw [hbase]; exact CacheB.of_copy cb6 hlaw rfl h4c h0c hgc
  have f7' : ∀ A, (A < c ∨ c + 4 < A) → s7.arr A = s6.arr A := f7
  refine ⟨s7, (st5.seq (st6.seq st7)).mono ?_, by rw [o7, o6, o5], ?_, fun j hj => ?_, l6, x6, cb7,
    by rw [hbase]; exact co6, fun i hi => ?_, fun A h1 h2 h3 => ?_, fun q h1 h2 => ?_⟩
  · have e1 : 208 * (args.length + gs.length + W + 1) * U (Z + 1) v = 60 * (args.length + gs.length + 1) * U (Z + 1) v +
        110 * (args.length + gs.length + W + 1) * U (Z + 1) v + 38 * (args.length + gs.length + 1) * U (Z + 1) v +
        98 * (W * U (Z + 1) v) := by ring
    omega
  · rw [q7 b (by omega) (by omega) (by omega) (by omega), k6]
  · rw [f7' 1 (Or.inl (by omega))]; exact w6 j hj
  · rw [f7' 1 (Or.inl (by omega)), r6 i hi, a5 1 (Or.inl (by omega))]
  · rw [f7' A h2, a6 A h1 h3, a5 A h3]
  · rw [q7 q (by omega) (by omega) (by omega) (by omega), q6 q h1 h2]
    rcases h2 with h2 | h2
    · exact kr5 q (by omega)
    · exact q5 q (Or.inr (by omega))

end BCYc

end D11G

end IBC

end LinearQuerySynthesis
