import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcCache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcCmp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcEmit
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcStep
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The block instruction of `ycompIns` in the machine

**`bcP_spec`**: from a state holding the compile registers (`k`, `W`, `z0`, the row `m`), the block buffered in
arrays (the argument wires `awR z0 R args` from `codeAT` at position `0` of array `a`, the gates as fields
from the gate store at the cells `|args| + j` of arrays `a + 1 … a + 3`, the outputs in array `a + 4`) and
the sharing cache (`CacheAt`), the program `bcP b a` ends in a state where

* the tape is `tapeOf e v kr B tab r.1` of `r = YC.ycompIns W z0 z1 k R c (.bc args gs os)` (nothing on a hit,
 the gates relocated by `bcAt` on a miss), the counter is `k + |r.1|`;
* row `m` of the word table holds `r.2.1` (`W` cells: the block has at most `W` outputs, `BcW`), its wires
 are below the new counter, and nothing else of array `1` changed;
* the cache in the machine is `r.2.2` and fits (`CacheOK` at the new counter);
* the registers below `b + 12` (except the counter) and the other arrays are kept;

within `110 (|args| + |gs| + W + 1) U (Z + 1) v` (see `bcP_spec` and `resetP_spec`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCY

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT

theorem CacheAt.congr {s s' : St} {a : ℕ} {c : YC.Cache} (h : CacheAt s a c)
    (he : ∀ A, a + 5 ≤ A → A ≤ a + 9 → s'.arr A = s.arr A) : CacheAt s' a c := by
  rcases c with _ | ⟨aw', gs', b'⟩
  · show s'.arr (a + 9) 0 = 0; rw [he _ (by omega) le_rfl]; exact h
  · obtain ⟨v1, v2, v3, v4, v5, v6⟩ := h
    refine ⟨by rw [he _ (by omega) le_rfl]; exact v1, by rw [he _ (by omega) le_rfl]; exact v2,
      by rw [he _ (by omega) le_rfl]; exact v3, by rw [he _ (by omega) le_rfl]; exact v4,
      fun j hj => by rw [he _ (by omega) (by omega)]; exact v5 j hj, fun j hj => ?_⟩
    obtain ⟨w1, w2, w3⟩ := v6 j hj
    exact ⟨by rw [he _ (by omega) (by omega)]; exact w1, by rw [he _ (by omega) (by omega)]; exact w2,
      by rw [he _ (by omega) (by omega)]; exact w3⟩

theorem awR_length (z0 : ℕ) (R : ℕ → List ℕ) (args : List (ℕ × ℕ)) : (awR z0 R args).length = args.length :=
  List.length_map _

theorem awR_lt {z0 k m : ℕ} {R : ℕ → List ℕ} {args : List (ℕ × ℕ)} (hargs : ∀ p ∈ args, p.1 < m)
    (hRk : ∀ l < m, ∀ x ∈ R l, x < k) (hz0k : z0 < k) : ∀ y ∈ awR z0 R args, y < k := by
  intro y hy
  simp only [awR, List.mem_map] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  rw [List.getD_eq_getElem?_getD]
  rcases h : (R p.1)[p.2]? with _ | x
  · simpa using hz0k
  · simp only [Option.getD_some]
    exact hRk _ (hargs p hp) x (List.mem_of_getElem? h)

/-- The block relocation of an output wire is below `bound` when the base leaves room for the gates. -/
theorem reloc_lt {aw : List ℕ} {z0 base ng k k' o : ℕ} (hawk : ∀ y ∈ aw, y < k) (ho : o < aw.length + ng)
    (hb : base + ng ≤ k') (hk : k ≤ k') : relocS (fun i => aw.getD i z0) aw.length base o < k' := by
  unfold relocS
  split
  · rename_i h
    show aw.getD o z0 < k'
    rw [getD_eq_get z0 h]; exact lt_of_lt_of_le (hawk _ (List.getElem_mem _)) hk
  · omega

theorem bcAt_snd_lt {W z0 base k k' : ℕ} {aw : List ℕ} {gs : List Gt} {os : List ℕ} (hawk : ∀ y ∈ aw, y < k)
    (hos : ∀ o ∈ os, o < aw.length + gs.length) (hb : base + gs.length ≤ k') (hk : k ≤ k') (hz0 : z0 < k) :
    ∀ x ∈ (YC.bcAt W z0 base aw gs os).2, x < k' := by
  intro x hx
  simp only [YC.bcAt, List.mem_append, List.mem_map, List.mem_replicate] at hx
  rcases hx with ⟨o, ho, rfl⟩ | ⟨_, rfl⟩
  · exact reloc_lt hawk (hos o ho) hb hk
  · omega

/-- **The block instruction specification (`bcP_spec`)**. -/
theorem bcP_spec {Z b a v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St}
    {W z0 z1 k m : ℕ} {R : ℕ → List ℕ} {c : YC.Cache} {args : List (ℕ × ℕ)} {gs : List Gt} {os : List ℕ}
    (hb4 : 4 ≤ b) (ha2 : 2 ≤ a) (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hargs : ∀ p ∈ args, p.1 < m) (hRk : ∀ l < m, ∀ x ∈ R l, x < k) (hz0k : z0 < k)
    (hrd : ∀ g ∈ gs, g.Reads (args.length + gs.length)) (hosr : ∀ o ∈ os, o < args.length + gs.length)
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
      ∀ r, r ≠ b → (r < b + 12 ∨ b + 25 ≤ r) → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hU := two_le_U (Z + 1) v
  have hc' := hc
  obtain ⟨h0, h1, h2, h3, htab, hv, hkr, hB⟩ := hc
  set aw := awR z0 R args with haws
  have hlen : aw.length = args.length := awR_length z0 R args
  have hawk : ∀ y ∈ aw, y < k := awR_lt hargs hRk hz0k
  have hawZ : ∀ y ∈ aw, y < 2 ^ Z := fun y hy => by have := hawk y hy; omega
  have hg' : GSt s (a + 1) aw.length gs := by rw [hlen]; exact hg
  have hrd' : ∀ g ∈ gs, g.Reads (aw.length + gs.length) := by rw [hlen]; exact hrd
  have e1 : 110 * (args.length + gs.length + W + 1) * U (Z + 1) v = 110 * (args.length * U (Z + 1) v) +
      110 * (gs.length * U (Z + 1) v) + 110 * (W * U (Z + 1) v) + 110 * U (Z + 1) v := by ring
  have e2 : 32 * (aw.length + gs.length + 1) * U (Z + 1) v = 32 * (args.length * U (Z + 1) v) +
      32 * (gs.length * U (Z + 1) v) + 32 * U (Z + 1) v := by rw [hlen]; ring
  have e3 : 60 * (aw.length + gs.length + 1) * U (Z + 1) v = 60 * (args.length * U (Z + 1) v) +
      60 * (gs.length * U (Z + 1) v) + 60 * U (Z + 1) v := by rw [hlen]; ring
  have e4 : 11 * (W + 1) * U (Z + 1) v = 11 * (W * U (Z + 1) v) + 11 * U (Z + 1) v := by ring
  -- the hit flag
  obtain ⟨s1, l1, r1, a1, o1, f1⟩ := cmpP_spec (Z := Z) (b := b) (a := a) (v := v) (k := k) (s := s) (c := c)
    (aw := aw) (gs := gs) hbZ haZ hca hco haw hawZ hg' hrd' (by omega) (by rw [hna, hlen]) hng
  have q1 : ∀ r, (r < b + 12 ∨ b + 17 ≤ r) → s1.reg r = s.reg r := fun r hr =>
    f1 r (by omega) (by omega) (by omega) (by omega)
  have ca1 : CacheAt s1 a c := hca.congr (fun A _ _ => by rw [a1])
  have hc1 : ECtx Z s1 v kr B tab e := ⟨by rw [q1 0 (by omega), h0], by rw [q1 1 (by omega), h1],
    by rw [q1 2 (by omega), h2], by rw [q1 3 (by omega), h3], by rw [a1]; exact htab, hv, hkr, hB⟩
  -- the branch: the base, the tape, the counter, the cache
  have branch : ∃ s2, Step (.ite (.reg (b + 12)) (hitP b a) (missP b a)) s1 s2
      (U (Z + 1) v + 60 * (aw.length + gs.length + 1) * U (Z + 1) v) ∧
      s2.reg (b + 13) = ((if hitB c aw gs then baseOf c else k : ℕ) : ℤ) ∧
      s2.out = s.out ++ tapeOf e v kr B tab (YC.ycompIns W z0 z1 k R c (.bc args gs os)).1 ∧
      s2.reg b = ((k + (YC.ycompIns W z0 z1 k R c (.bc args gs os)).1.length : ℕ) : ℤ) ∧
      CacheAt s2 a (YC.ycompIns W z0 z1 k R c (.bc args gs os)).2.2 ∧
      (∀ A, (A < a + 5 ∨ a + 9 < A) → s2.arr A = s.arr A) ∧
      ∀ r, r ≠ b → (r < b + 12 ∨ b + 23 ≤ r) → r ≠ b + 13 → s2.reg r = s.reg r := by
    by_cases hh : hitB c aw gs = true
    · rcases c with _ | ⟨aw', gs', b'⟩
      · simp [hitB] at hh
      obtain ⟨o1', o2', o3', o4'⟩ := hco
      have hf : s1.reg (b + 12) = 1 := by rw [r1, hh]; rfl
      obtain ⟨s2, l2, r2, a2, ot2, f2⟩ := hitP_spec (Z := Z) (b := b) (a := a) (v := v) (k := k) hbZ haZ ca1
        ⟨o1', o2', o3', o4'⟩ (by omega)
      have hy := ycompIns_hit (W := W) (z1 := z1) (k := k) (c := some (aw', gs', b')) os hh
      refine ⟨s2, (Step.ite_pos (q := missP b a) (by simp only [Arg.val]; rw [hf]; simp)
        (cost_reg (Y := Z + 1) (by omega) (by rw [hf, n1]; omega)) l2).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [r2]; simp [hh, baseOf]
      · rw [hy, ot2, o1, tapeOf_nil, List.append_nil]
      · rw [hy, f2 _ (by omega) (by omega), q1 _ (by omega), hk]; simp
      · rw [hy]; exact ca1.congr (fun A _ _ => by rw [a2])
      · intro A _; rw [a2, a1]
      · intro r a5 a6 a7; rw [f2 r a7 (by omega), q1 r (by omega)]
    · have hh' : hitB c aw gs = false := by simpa using hh
      have hf : s1.reg (b + 12) = 0 := by rw [r1, hh']; rfl
      obtain ⟨s2, l2, c2, ot2, k2, b2, a2, f2⟩ := missP_spec (Z := Z) (b := b) (a := a) (v := v) (kr := kr) (B := B)
        (tab := tab) (e := e) (s := s1) (k := k) (aw := aw) (gs := gs) z0 hc1 hb4 ha2 hbZ haZ
        (fun j hj => by rw [a1]; exact haw j hj) hawZ (fun j hj => by rw [a1]; exact hg' j hj) hrd' (by omega)
        (by rw [q1 _ (by omega), hna, hlen]) (by rw [q1 _ (by omega), hng]) (by rw [q1 _ (by omega), hk]) hkZ
      have hy := ycompIns_miss (W := W) (z1 := z1) (k := k) (c := c) os hh'
      refine ⟨s2, (Step.ite_neg (p := hitP b a) (by simp only [Arg.val]; rw [hf]; simp)
        (cost_reg (Y := Z + 1) (by omega) (by rw [hf, n0]; omega)) l2).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [b2]; simp [hh']
      · rw [hy, ot2, o1]; rfl
      · rw [hy, k2]; simp [YC.bcAt]
      · rw [hy]; exact c2
      · intro A hA; rw [a2 A hA, a1]
      · intro r a5 a6 a7; rw [f2 r a5 (by omega), q1 r (by omega)]
  obtain ⟨s2, l2, b2, ot2, k2, c2, a2, f2⟩ := branch
  -- the base and the output word
  have hitBase : hitB c aw gs = true → baseOf c + gs.length ≤ k := by
    intro hh
    rcases c with _ | ⟨aw', gs', b'⟩
    · simp [hitB] at hh
    · have hh2 := hh
      simp only [hitB, decide_eq_true_eq] at hh2
      obtain ⟨_, hgs⟩ := hh2
      rw [← hgs]; exact hco.2.2.2
  set base := if hitB c aw gs then baseOf c else k with hbase
  have hbsZ : base + gs.length < 2 ^ Z := by
    by_cases hh : hitB c aw gs = true
    · have h1 := hitBase hh
      have : base = baseOf c := by rw [hbase]; simp only [hh, ↓reduceIte]
      omega
    · have hh' : hitB c aw gs = false := by simpa using hh
      have : base = k := by rw [hbase]; simp only [hh', Bool.false_eq_true, ↓reduceIte]
      omega
  have hword : (YC.ycompIns W z0 z1 k R c (.bc args gs os)).2.1 = (YC.bcAt W z0 base aw gs os).2 := by
    by_cases hh : hitB c aw gs = true
    · rw [ycompIns_hit os hh, hbase]; simp only [hh, ↓reduceIte]; rfl
    · have hh' : hitB c aw gs = false := by simpa using hh
      rw [ycompIns_miss os hh', hbase]; simp only [hh', Bool.false_eq_true, ↓reduceIte]; rfl
  have q2 : ∀ r, (r < b + 12 ∨ b + 23 ≤ r) → r ≠ b → s2.reg r = s.reg r := fun r hr hb =>
    f2 r hb hr (by omega)
  obtain ⟨s3, l3, w3, k3, ar3, o3, f3⟩ := rowP_spec (Z := Z) (b := b) (a := a) (v := v) (s := s2) (W := W) (z0 := z0)
    (m := m) (na := aw.length) (ng := gs.length) (base := base) (aw := aw) (os := os) hb4 hbZ haZ ha2
    (by rw [q2 _ (by omega) (by omega), hW]) (by rw [q2 _ (by omega) (by omega), hz0])
    (by rw [q2 _ (by omega) (by omega), hm]) (by rw [q2 _ (by omega) (by omega), hna, hlen])
    (by rw [q2 _ (by omega) (by omega), hno]) b2
    (fun j hj => by rw [a2 a (by omega)]; exact haw j hj) rfl hawZ
    (fun j hj => by rw [a2 (a + 4) (by omega)]; exact hos j hj) (by rw [hlen]; exact hosr) hosW
    (by omega) hbsZ (by omega) hmW
  have hosr' : ∀ o ∈ os, o < aw.length + gs.length := by rw [hlen]; exact hosr
  have hT : 32 * (aw.length + gs.length + 1) * U (Z + 1) v +
      ((U (Z + 1) v + 60 * (aw.length + gs.length + 1) * U (Z + 1) v) + 11 * (W + 1) * U (Z + 1) v) ≤
      110 * (args.length + gs.length + W + 1) * U (Z + 1) v := by
    rw [hlen]
    nlinarith [Nat.zero_le (args.length * U (Z + 1) v), Nat.zero_le (gs.length * U (Z + 1) v),
      Nat.zero_le (W * U (Z + 1) v), Nat.zero_le (U (Z + 1) v)]
  refine ⟨s3, ((l1.seq (l2.seq l3)) : Step (bcP b a) s s3 _).mono hT, by rw [o3, ot2], ?_, ?_, ?_, ?_, ?_,
    ?_, fun i hi => ?_, fun A hA hA' => ?_, fun r a5 a6 => ?_⟩
  · rw [f3 b (by omega), k2]
  · rw [hword]; exact w3
  · rw [hword]; exact bcAt_snd_length W z0 base aw gs hosW
  · by_cases hh : hitB c aw gs = true
    · rw [ycompIns_hit os hh]
      intro x hx
      have := bcAt_snd_lt (W := W) (z0 := z0) (base := baseOf c) (k := k) (k' := k) (gs := gs) (os := os) hawk
        hosr' (hitBase hh) le_rfl hz0k x hx
      simp only [List.length_nil]; omega
    · have hh' : hitB c aw gs = false := by simpa using hh
      rw [ycompIns_miss os hh']
      intro x hx
      have := bcAt_snd_lt (W := W) (z0 := z0) (base := k) (k := k) (k' := k + gs.length) (gs := gs) (os := os)
        hawk hosr' le_rfl (by omega) hz0k x hx
      simpa [YC.bcAt] using this
  · exact c2.congr (fun A _ _ => ar3 A (by omega))
  · by_cases hh : hitB c aw gs = true
    · rw [ycompIns_hit os hh]
      rcases c with _ | ⟨aw', gs', b'⟩
      · trivial
      · simpa using hco
    · have hh' : hitB c aw gs = false := by simpa using hh
      rw [ycompIns_miss os hh']
      simp only [YC.bcAt, List.length_map]
      exact ⟨by rw [awR_length]; omega, fun y hy => hawZ y hy, by rw [awR_length]; exact hrd, le_rfl⟩
  · rw [k3 i hi, a2 1 (by omega)]
  · rw [ar3 A hA, a2 A hA']
  · rw [f3 r (by omega), q2 r (by omega) a5]


/-- **The cache reset** (`resetP`): `CacheAt s' a none`, nothing else changed but `b + 14`. -/
theorem resetP_spec {Z b a v : ℕ} {s : St} (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z) :
    ∃ s', Step (resetP b a) s s' (2 * U (Z + 1) v) ∧ CacheAt s' a none ∧
      (∀ A j, (A ≠ a + 9 ∨ j ≠ 0) → s'.arr A j = s.arr A j) ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 14 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have l1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := 0) (s := s) (by omega) (by rw [n0]; omega)
  set s1 := s.setReg (b + 14) 0 with hs1
  have hc0 : (Arg.imm 0).cost s1 ≤ 2 * (Z + 1) + 1 := cost_imm (by rw [n0]; omega)
  have l2 := Step.store (Y := Z + 1) (W := v) (A := a + 9) (r := b + 14) (x := .imm 0) (s := s1) (by omega)
    (by omega) (by rw [hs1, reg_set_self, n0]; omega) hc0 (by simp only [Arg.val]; rw [n0]; omega)
  have t1 : (s1.reg (b + 14)).toNat = 0 := by rw [hs1, reg_set_self]; rfl
  refine ⟨_, (l1.seq l2).mono (by omega), ?_, fun A j h => ?_, by simp [hs1], fun r hr => ?_⟩
  · show (s1.setArr (a + 9) (s1.reg (b + 14)).toNat ((Arg.imm 0).val s1)).arr (a + 9) 0 = 0
    rw [t1, arr_setArr_self]; rfl
  · rw [t1, arr_setArr_ne _ _ (by rcases h with h | h; exact Or.inl h; exact Or.inr h), hs1, arr_set]
  · rw [reg_setArr, hs1, reg_set_ne _ _ hr]

end BCY

end D11G

end IBC

end LinearQuerySynthesis
