import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcMiss
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcCmp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcEmit
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcStep
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The hit flag, the hit and the miss branches

* **`cmpP_spec`**: `reg (b + 12) = [hitB c aw gs]` from the cache in the machine (`CacheAt`, `CacheOK`), the
  block (`aw`, gates) in the input arrays; arrays and tape kept; within `32 (|aw| + |gs| + 1) U (Z + 1) v`;
* `hitP_spec`: the hit: `base:= b'` (the cached base);
* **`missP_spec`**: the miss: `base:= k`, the new cache `some (aw, gs, k)`, the relocated gates on the tape,
  the counter `k + |gs|`; within `60 (|aw| + |gs| + 1) U (Z + 1) v`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCY

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT

/-- The test after the valid bit (part of `cmpP`). -/
def cmpIn2 (b a : ℕ) : Prog :=
  .seq (mvi (b + 14) 2) (.seq (rdA (b + 15) (a + 9) (b + 14)) (.seq (opr .eq (b + 12) (b + 15) (b + 10))
    (.ite (.reg (b + 12)) (.seq (awCmp b a) (gCmp b a)) .skip)))

def cmpIn (b a : ℕ) : Prog :=
  .seq (mvi (b + 14) 1) (.seq (rdA (b + 15) (a + 9) (b + 14)) (.seq (opr .eq (b + 12) (b + 15) (b + 9))
    (.ite (.reg (b + 12)) (cmpIn2 b a) .skip)))

theorem cmpP_eq (b a : ℕ) :
    cmpP b a = .seq (mvi (b + 14) 0) (.seq (rdA (b + 12) (a + 9) (b + 14)) (.ite (.reg (b + 12)) (cmpIn b a) .skip)) :=
  rfl

theorem bv_true : bv true = 1 := rfl

/-- A header read and compared with a register, then a continuation `D`: `reg (b + 14) := q`,
`reg (b + 15) := A[q]`, `reg (b + 12) := [A[q] = reg y]`. -/
theorem hdrCmp_spec {Z b a v : ℕ} {s : St} (q : ℕ) {y : ℕ} {x n : ℕ} (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hq : q < 4) (hy : y < b + 12) (hcell : s.arr (a + 9) q = (x : ℤ)) (hx : x < 2 ^ Z) (hyv : s.reg y = (n : ℤ))
    (hn : n < 2 ^ Z) :
    ∃ s', (∀ (D : Prog) (s4 : St) (T : ℕ), Step D s' s4 T →
        Step (.seq (mvi (b + 14) (q : ℤ)) (.seq (rdA (b + 15) (a + 9) (b + 14)) (.seq (opr .eq (b + 12) (b + 15) y) D)))
          s s4 (3 * U (Z + 1) v + T)) ∧
      s'.reg (b + 12) = bv (decide (x = n)) ∧ s'.arr = s.arr ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have l1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := (q : ℤ)) (s := s) (by omega)
    (by rw [natAbs_nat]; omega)
  set s1 := s.setReg (b + 14) (q : ℤ) with hs1
  have t1 : (s1.reg (b + 14)).toNat = q := by rw [hs1, reg_set_self, Int.toNat_natCast]
  have l2 := st_rdA (Y := Z + 1) (W' := v) (d := b + 15) (A := a + 9) (r := b + 14) (s := s1) (by omega) (by omega)
    (by omega) (by rw [hs1, reg_set_self, natAbs_nat]; omega) (by rw [t1, hs1, arr_set, hcell, natAbs_nat]; omega)
  set s2 := s1.setReg (b + 15) (s1.arr (a + 9) (s1.reg (b + 14)).toNat) with hs2
  have x2 : s2.reg (b + 15) = (x : ℤ) := by rw [hs2, reg_set_self, t1, hs1, arr_set, hcell]
  have y2 : s2.reg y = (n : ℤ) := by rw [hs2, reg_set_ne _ _ (by omega), hs1, reg_set_ne _ _ (by omega), hyv]
  have l3 := st_opr (Y := Z + 1) (W' := v) .eq (d := b + 12) (x := b + 15) (y := y) (s := s2) (by omega) (by omega)
    (by omega) (by rw [x2, natAbs_nat]; omega) (by rw [y2, natAbs_nat]; omega)
    (by have := eq_natAbs_le (s2.reg (b + 15)) (s2.reg y); omega)
  refine ⟨_, fun D s4 T h => (l1.seq (l2.seq (l3.seq h))).mono (by omega), ?_, by simp [hs2, hs1],
    by simp [hs2, hs1], fun r a1 a2 a3 => ?_⟩
  · rw [reg_set_self, x2, y2, eq_bv]; simp
  · rw [reg_set_ne _ _ a1, hs2, reg_set_ne _ _ a3, hs1, reg_set_ne _ _ a2]

/-- **The hit flag.** -/
theorem cmpP_spec {Z b a v k : ℕ} {s : St} {c : YC.Cache} {aw : List ℕ} {gs : List Gt}
    (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z) (hca : CacheAt s a c) (hco : CacheOK Z k c)
    (haw : LSt s a 0 aw) (hawZ : ∀ y ∈ aw, y < 2 ^ Z) (hg : GSt s (a + 1) aw.length gs)
    (hrd : ∀ g ∈ gs, g.Reads (aw.length + gs.length)) (hngZ : aw.length + gs.length < 2 ^ Z)
    (hna : s.reg (b + 9) = aw.length) (hng : s.reg (b + 10) = gs.length) :
    ∃ s', Step (cmpP b a) s s' (32 * (aw.length + gs.length + 1) * U (Z + 1) v) ∧
      s'.reg (b + 12) = bv (hitB c aw gs) ∧ s'.arr = s.arr ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hU := two_le_U (Z + 1) v
  have e1 : 32 * (aw.length + gs.length + 1) * U (Z + 1) v =
      32 * (aw.length * U (Z + 1) v) + 32 * (gs.length * U (Z + 1) v) + 32 * U (Z + 1) v := by ring
  have e2 : 6 * (aw.length + 1) * U (Z + 1) v = 6 * (aw.length * U (Z + 1) v) + 6 * U (Z + 1) v := by ring
  have e3 : 14 * (gs.length + 1) * U (Z + 1) v = 14 * (gs.length * U (Z + 1) v) + 14 * U (Z + 1) v := by ring
  have e29 : 29 * (aw.length + gs.length + 1) * U (Z + 1) v =
      29 * (aw.length * U (Z + 1) v) + 29 * (gs.length * U (Z + 1) v) + 29 * U (Z + 1) v := by ring
  have e25 : 25 * (aw.length + gs.length + 1) * U (Z + 1) v =
      25 * (aw.length * U (Z + 1) v) + 25 * (gs.length * U (Z + 1) v) + 25 * U (Z + 1) v := by ring
  have st1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := 0) (s := s) (by omega) (by rw [n0]; omega)
  set s1 := s.setReg (b + 14) 0 with hs1
  have hv0 : s.arr (a + 9) 0 = bv c.isSome := by
    rcases c with _ | ⟨aw', gs', b'⟩
    · exact hca
    · exact hca.1
  have hin1 : (s1.reg (b + 14)).toNat = 0 := by rw [hs1, reg_set_self]; rfl
  have st2 := st_rdA (Y := Z + 1) (W' := v) (d := b + 12) (A := a + 9) (r := b + 14) (s := s1) (by omega)
    (by omega) (by omega) (by rw [hs1, reg_set_self, n0]; omega)
    (by rw [hin1, hs1, arr_set, hv0]; have := bv_natAbs c.isSome; omega)
  set s2 := s1.setReg (b + 12) (s1.arr (a + 9) (s1.reg (b + 14)).toNat) with hs2
  have f2 : s2.reg (b + 12) = bv c.isSome := by rw [hs2, reg_set_self, hin1, hs1, arr_set, hv0]
  have q2 : ∀ r, r ≠ b + 12 → r ≠ b + 14 → s2.reg r = s.reg r := fun r a1 a2 => by
    rw [hs2, reg_set_ne _ _ a1, hs1, reg_set_ne _ _ a2]
  have ar2 : s2.arr = s.arr := by simp [hs2, hs1]
  have ot2 : s2.out = s.out := by simp [hs2, hs1]
  rw [cmpP_eq]
  rcases c with _ | ⟨aw', gs', b'⟩
  · have hv1 : s2.reg (b + 12) = 0 := by rw [f2]; rfl
    refine ⟨s2, (st1.seq (st2.seq (Step.ite_neg (p := cmpIn b a) (by simp only [Arg.val]; rw [hv1]; simp)
      (cost_reg (Y := Z + 1) (by omega) (by rw [hv1, n0]; omega)) (Step.skip s2)))).mono (by omega),
      by rw [hv1]; rfl, ar2, ot2, fun r a1 a2 _ _ => q2 r a1 a2⟩
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hca
  obtain ⟨o1, o2, o3, o4⟩ := hco
  have hv1 : s2.reg (b + 12) = 1 := by rw [f2]; rfl
  -- the length of the cached wires
  obtain ⟨s5, l5, r5, a5, ot5, f5⟩ := hdrCmp_spec (Z := Z) (b := b) (a := a) (v := v) (s := s2) 1 (y := b + 9)
    (x := aw'.length) (n := aw.length) hbZ haZ (by omega) (by omega) (by rw [ar2, v2]) (by omega)
    (by rw [q2 _ (by omega) (by omega), hna]) (by omega)
  have g5 : ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → s5.reg r = s.reg r := fun r a1 a2 a3 => by
    rw [f5 r a1 a2 a3, q2 r a1 a2]
  have inner : ∃ s', Step (cmpIn b a) s2 s' (29 * (aw.length + gs.length + 1) * U (Z + 1) v) ∧
      s'.reg (b + 12) = bv (hitB (some (aw', gs', b')) aw gs) ∧ s'.arr = s.arr ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → s'.reg r = s.reg r := by
    by_cases hl1 : aw'.length = aw.length
    · have h5 : s5.reg (b + 12) = 1 := by rw [r5]; simp [hl1]; rfl
      obtain ⟨s8, l8, r8, a8, ot8, f8⟩ := hdrCmp_spec (Z := Z) (b := b) (a := a) (v := v) (s := s5) 2 (y := b + 10)
        (x := gs'.length) (n := gs.length) hbZ haZ (by omega) (by omega) (by rw [a5, ar2, v3]) (by omega)
        (by rw [g5 _ (by omega) (by omega) (by omega), hng]) (by omega)
      have g8 : ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → s8.reg r = s.reg r := fun r a1 a2 a3 => by
        rw [f8 r a1 a2 a3, g5 r a1 a2 a3]
      have in2 : ∃ s', Step (cmpIn2 b a) s5 s' (25 * (aw.length + gs.length + 1) * U (Z + 1) v) ∧
          s'.reg (b + 12) = bv (hitB (some (aw', gs', b')) aw gs) ∧ s'.arr = s.arr ∧ s'.out = s.out ∧
          ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → s'.reg r = s.reg r := by
        by_cases hl2 : gs'.length = gs.length
        · have h8 : s8.reg (b + 12) = bv true := by rw [r8]; simp [hl2]
          have ar8 : s8.arr = s.arr := by rw [a8, a5, ar2]
          obtain ⟨s9, l9, r9, a9, ot9, f9⟩ := awCmp_spec (Z := Z) (b := b) (a := a) (v := v) (s := s8)
            (n := aw.length) (p := true) hbZ haZ (by rw [g8 _ (by omega) (by omega) (by omega), hna]) (by omega)
            (fun j hj => by
              rw [ar8]
              have w1 := haw j hj
              have w2 := v5 j (by omega)
              rw [Nat.zero_add] at w1 w2
              rw [w1, w2, natAbs_nat, natAbs_nat]
              exact ⟨hawZ _ (List.getElem_mem _), o2 _ (List.getElem_mem _)⟩) h8
          have ar9 : s9.arr = s.arr := by rw [a9, ar8]
          have hg' : GSt s (a + 6) aw.length gs' := by rw [← hl1]; exact v6
          obtain ⟨s10, l10, r10, a10, ot10, f10⟩ := gCmp_spec (Z := Z) (b := b) (a := a) (v := v) (s := s9)
            (n0 := aw.length) (n := gs.length)
            (p := true && (List.range aw.length).all fun j => decide (s8.arr a j = s8.arr (a + 5) j)) hbZ haZ
            (by rw [f9 _ (by omega) (by omega) (by omega) (by omega), g8 _ (by omega) (by omega) (by omega), hna])
            (by rw [f9 _ (by omega) (by omega) (by omega) (by omega), g8 _ (by omega) (by omega) (by omega), hng])
            (by omega)
            (fun j hj q hq => by
              rw [ar9]
              exact ⟨gst_cells hg hrd hngZ (by omega) j hj q hq,
                gst_cells hg' (by rw [← hl1]; exact o3) (by omega) (by omega) j (by omega) q hq⟩) r9
          have hgE : gEqB s9 a aw.length = gEqB s a aw.length := by funext j; simp only [gEqB, ar9]
          refine ⟨s10, l8 _ _ _ ((Step.ite_pos (q := .skip) (by simp only [Arg.val]; rw [h8, bv_true]; simp)
            (cost_reg (Y := Z + 1) (by omega) (by rw [h8, bv_true, n1]; omega)) (l9.seq l10))) |>.mono (by omega),
            ?_, by rw [a10, ar9], by rw [ot10, ot9, ot8, ot5, ot2], fun r a1 a2 a3 a4 => ?_⟩
          · rw [r10, hgE, ar8, all_aw haw v5 hl1, all_gs hg hg' hl2]
            simp [hitB]
          · rw [f10 r a1 a2 a3 a4, f9 r a1 a2 a3 a4, g8 r a1 a2 a3]
        · have h8 : s8.reg (b + 12) = 0 := by rw [r8]; simp [hl2]; rfl
          refine ⟨s8, l8 _ _ _ (Step.ite_neg (p := .seq (awCmp b a) (gCmp b a)) (by simp only [Arg.val]; rw [h8]; simp)
            (cost_reg (Y := Z + 1) (by omega) (by rw [h8, n0]; omega)) (Step.skip s8)) |>.mono (by omega), ?_,
            by rw [a8, a5, ar2], by rw [ot8, ot5, ot2], fun r a1 a2 a3 _ => g8 r a1 a2 a3⟩
          rw [h8]
          have : gs' ≠ gs := fun h => hl2 (by rw [h])
          simp [hitB, this]; rfl
      obtain ⟨s9, l9, r9, a9, ot9, f9⟩ := in2
      exact ⟨s9, l5 _ _ _ (Step.ite_pos (q := .skip) (by simp only [Arg.val]; rw [h5]; simp)
        (cost_reg (Y := Z + 1) (by omega) (by rw [h5, n1]; omega)) l9) |>.mono (by omega), r9, a9, ot9, f9⟩
    · have h5 : s5.reg (b + 12) = 0 := by rw [r5]; simp [hl1]; rfl
      refine ⟨s5, l5 _ _ _ (Step.ite_neg (p := cmpIn2 b a) (by simp only [Arg.val]; rw [h5]; simp)
        (cost_reg (Y := Z + 1) (by omega) (by rw [h5, n0]; omega)) (Step.skip s5)) |>.mono (by omega), ?_,
        by rw [a5, ar2], by rw [ot5, ot2], fun r a1 a2 a3 _ => g5 r a1 a2 a3⟩
      rw [h5]
      have : aw' ≠ aw := fun h => hl1 (by rw [h])
      simp [hitB, this]; rfl
  obtain ⟨s', li, ri, ai, oi, fi⟩ := inner
  exact ⟨s', (st1.seq (st2.seq (Step.ite_pos (q := .skip) (by simp only [Arg.val]; rw [hv1]; simp)
    (cost_reg (Y := Z + 1) (by omega) (by rw [hv1, n1]; omega)) li))).mono (by omega), ri, ai, oi, fi⟩

/-- **The hit**: `base := b'`. -/
theorem hitP_spec {Z b a v k : ℕ} {s : St} {aw' : List ℕ} {gs' : List Gt} {b' : ℕ} (hbZ : b + 24 < 2 ^ Z)
    (haZ : a + 9 < 2 ^ Z) (hca : CacheAt s a (some (aw', gs', b'))) (hco : CacheOK Z k (some (aw', gs', b')))
    (hkZ : k < 2 ^ Z) :
    ∃ s', Step (hitP b a) s s' (2 * U (Z + 1) v) ∧ s'.reg (b + 13) = (b' : ℤ) ∧ s'.arr = s.arr ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 13 → r ≠ b + 14 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  obtain ⟨-, -, -, v4, -, -⟩ := hca
  obtain ⟨-, -, -, o4⟩ := hco
  have l1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := 3) (s := s) (by omega) (by simp; omega)
  set s1 := s.setReg (b + 14) 3 with hs1
  have t1 : (s1.reg (b + 14)).toNat = 3 := by rw [hs1, reg_set_self]; rfl
  have l2 := st_rdA (Y := Z + 1) (W' := v) (d := b + 13) (A := a + 9) (r := b + 14) (s := s1) (by omega) (by omega)
    (by omega) (by rw [hs1, reg_set_self]; simp; omega) (by rw [t1, hs1, arr_set, v4, natAbs_nat]; omega)
  refine ⟨_, (l1.seq l2).mono (by omega), by rw [reg_set_self, t1, hs1, arr_set, v4], by simp [hs1], by simp [hs1],
    fun r a1 a2 => by rw [reg_set_ne _ _ a1, hs1, reg_set_ne _ _ a2]⟩

/-- **The miss**: the base `k`, the new cache `some (aw, gs, k)`, the emission of the relocated gates. -/
theorem missP_spec {Z b a v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St} {k : ℕ} {aw : List ℕ} {gs : List Gt}
    (z : ℕ) (hc : ECtx Z s v kr B tab e) (hb4 : 4 ≤ b) (ha2 : 2 ≤ a) (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (haw : LSt s a 0 aw) (hawZ : ∀ y ∈ aw, y < 2 ^ Z) (hg : GSt s (a + 1) aw.length gs)
    (hrd : ∀ g ∈ gs, g.Reads (aw.length + gs.length)) (hngZ : aw.length + gs.length < 2 ^ Z)
    (hna : s.reg (b + 9) = aw.length) (hng : s.reg (b + 10) = gs.length) (hk : s.reg b = k)
    (hkZ : k + gs.length < 2 ^ Z) :
    ∃ s', Step (missP b a) s s' (60 * (aw.length + gs.length + 1) * U (Z + 1) v) ∧
      CacheAt s' a (some (aw, gs, k)) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (gs.map (Gt.reloc (relocS (fun i => aw.getD i z) aw.length k))) ∧
      s'.reg b = ((k + gs.length : ℕ) : ℤ) ∧ s'.reg (b + 13) = (k : ℤ) ∧
      (∀ A, (A < a + 5 ∨ a + 9 < A) → s'.arr A = s.arr A) ∧
      ∀ r, r ≠ b → (r < b + 13 ∨ b + 23 ≤ r) → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hU := two_le_U (Z + 1) v
  have hc' := hc
  obtain ⟨h0, h1, h2, h3, htab, hv, hkr, hB⟩ := hc
  have st1 := st_mv (Y := Z + 1) (W' := v) (d := b + 13) (x := b) (s := s) (by omega) (by omega)
    (by rw [hk, natAbs_nat]; omega)
  set s1 := s.setReg (b + 13) (s.reg b) with hs1
  have q1 : ∀ r, r ≠ b + 13 → s1.reg r = s.reg r := fun r hr => reg_set_ne _ _ hr
  obtain ⟨s2, l2, c0, c1, c2, c3, a2, o2, f2⟩ := hdr_spec (Z := Z) (b := b) (a := a) (v := v) (s := s1) (na := aw.length)
    (ng := gs.length) (k := k) hbZ haZ (by rw [q1 _ (by omega), hna]) (by rw [q1 _ (by omega), hng])
    (by rw [q1 _ (by omega), hk]) (by omega) (by omega) (by omega) hb4
  have g2 : ∀ r, r ≠ b + 13 → r ≠ b + 14 → r ≠ b + 15 → s2.reg r = s.reg r := fun r a1 a2 a3 => by
    rw [f2 r a2 a3, q1 r a1]
  have ar2 : ∀ A, A ≠ a + 9 → s2.arr A = s.arr A := fun A hA => by
    funext j; rw [a2 A j (Or.inl hA), hs1, arr_set]
  obtain ⟨s3, l3, w3, a3, o3, f3⟩ := cpAw_spec (Z := Z) (b := b) (a := a) (v := v) (s := s2) (aw := aw) hbZ haZ
    (by rw [g2 _ (by omega) (by omega) (by omega), hna]) (by omega)
    (fun j hj => by rw [ar2 a (by omega)]; exact haw j hj) hawZ
  have g3 : ∀ r, r ≠ b + 13 → r ≠ b + 14 → r ≠ b + 15 → s3.reg r = s.reg r := fun r a1 a2 a3 => by
    rw [f3 r a2 a3, g2 r a1 a2 a3]
  obtain ⟨s4, l4, w4, a4, o4, f4⟩ := cpG_spec (Z := Z) (b := b) (a := a) (v := v) (s := s3) (n0 := aw.length) (gs := gs)
    hbZ haZ (by rw [g3 _ (by omega) (by omega) (by omega), hna]) (by rw [g3 _ (by omega) (by omega) (by omega), hng])
    (by omega) (fun j hj => by
      have := hg j hj
      rw [a3 (a + 1) (by omega), ar2 (a + 1) (by omega), show a + 1 + 1 = a + 2 by omega,
        a3 (a + 2) (by omega), ar2 (a + 2) (by omega), show a + 1 + 2 = a + 3 by omega,
        a3 (a + 3) (by omega), ar2 (a + 3) (by omega)]
      rw [show a + 1 + 1 = a + 2 by omega, show a + 1 + 2 = a + 3 by omega] at this
      exact this) hrd
  have g4 : ∀ r, r ≠ b + 13 → r ≠ b + 14 → r ≠ b + 15 → s4.reg r = s.reg r := fun r a1 a2 a3 => by
    rw [f4 r a2 a3, g3 r a1 a2 a3]
  have ar4 : ∀ A, (A < a + 5 ∨ a + 9 < A) → s4.arr A = s.arr A := fun A hA => by
    rw [a4 A (by omega) (by omega) (by omega), a3 A (by omega), ar2 A (by omega)]
  have hc4 : ECtx Z s4 v kr B tab e := ⟨by rw [g4 0 (by omega) (by omega) (by omega), h0],
    by rw [g4 1 (by omega) (by omega) (by omega), h1], by rw [g4 2 (by omega) (by omega) (by omega), h2],
    by rw [g4 3 (by omega) (by omega) (by omega), h3], by rw [ar4 0 (by omega)]; exact htab, hv, hkr, hB⟩
  have b4 : s4.reg (b + 13) = (k : ℤ) := by
    rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), f2 _ (by omega) (by omega), hs1, reg_set_self, hk]
  obtain ⟨s5, l5, o5, a5, k5, f5⟩ := emitL_spec (Z := Z) (b := b) (a := a) (s := s4) (na := aw.length) (base := k) (k := k)
    (aw := aw) (gs := gs) z hc4 hb4 hbZ haZ
    (fun j hj => by
      have := hg j hj
      rw [ar4 (a + 1) (by omega), show a + 1 + 1 = a + 2 by omega, ar4 (a + 2) (by omega),
        show a + 1 + 2 = a + 3 by omega, ar4 (a + 3) (by omega)]
      rw [show a + 1 + 1 = a + 2 by omega, show a + 1 + 2 = a + 3 by omega] at this
      exact this) hrd hngZ hkZ (by rw [g4 _ (by omega) (by omega) (by omega), hna])
    (by rw [g4 _ (by omega) (by omega) (by omega), hng]) b4 (fun j hj => by rw [ar4 a (by omega)]; exact haw j hj)
    rfl hawZ (by rw [g4 _ (by omega) (by omega) (by omega), hk]) hkZ
  have e60 : 60 * (aw.length + gs.length + 1) * U (Z + 1) v =
      60 * (aw.length * U (Z + 1) v) + 60 * (gs.length * U (Z + 1) v) + 60 * U (Z + 1) v := by ring
  have e4 : 4 * (aw.length + 1) * U (Z + 1) v = 4 * (aw.length * U (Z + 1) v) + 4 * U (Z + 1) v := by ring
  have e8 : 8 * (gs.length + 1) * U (Z + 1) v = 8 * (gs.length * U (Z + 1) v) + 8 * U (Z + 1) v := by ring
  have e32 : 32 * (gs.length + 1) * U (Z + 1) v = 32 * (gs.length * U (Z + 1) v) + 32 * U (Z + 1) v := by ring
  rw [missP_eq]
  refine ⟨s5, (st1.seq (l2.seq (l3.seq (l4.seq l5)))).mono (by omega), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, k5, ?_, ?_, ?_⟩
  · rw [a5, a4 _ (by omega) (by omega) (by omega), a3 _ (by omega), c0]
  · rw [a5, a4 _ (by omega) (by omega) (by omega), a3 _ (by omega), c1]
  · rw [a5, a4 _ (by omega) (by omega) (by omega), a3 _ (by omega), c2]
  · rw [a5, a4 _ (by omega) (by omega) (by omega), a3 _ (by omega), c3]
  · intro j hj; rw [a5, a4 _ (by omega) (by omega) (by omega)]; exact w3 j hj
  · intro j hj; rw [a5]; exact w4 j hj
  · rw [o5, o4, o3, o2, hs1, out_set]
  · rw [f5 _ (by omega) (by omega), b4]
  · intro A hA; rw [a5]; exact ar4 A hA
  · intro r a1 a2
    rw [f5 r a1 (by omega), g4 r (by omega) (by omega) (by omega)]

end BCY

end D11G

end IBC

end LinearQuerySynthesis
