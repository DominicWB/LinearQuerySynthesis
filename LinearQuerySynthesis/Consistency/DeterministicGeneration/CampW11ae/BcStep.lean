import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.KillAddW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# Exact steps of the instructions, the block relocation, one stored gate emitted

* `st_mv`, `st_mvi`, `st_opr`, `st_opi`, `st_lei`, `st_rdA`, `st_wrA`: the instructions of `BcDefs` as exact steps
 (`Step`, budget `U Y W` per instruction);
* **`innerM_spec`**: `x:= relocS (aw.getD · z) |aw| base x` (the block's relocation of `bcAt`);
* **`fieldM_spec`**: one field of a stored gate, relocated by the block and by the stage;
* **`gateE_spec`**: one stored gate emitted: exactly the tape `tapeOf e v kr B tab [g.reloc σ]` of the relocated
 gate, the counter advanced by one, at most `30 U (Z + 1) v`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCY

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT

/-! ## Instructions -/

theorem le_natAbs_le (x y : ℤ) : (Op.app .le x y).natAbs ≤ 1 := by simp only [Op.app]; split <;> simp
theorem lt_natAbs_le (x y : ℤ) : (Op.app .lt x y).natAbs ≤ 1 := by simp only [Op.app]; split <;> simp
theorem eq_natAbs_le (x y : ℤ) : (Op.app .eq x y).natAbs ≤ 1 := by simp only [Op.app]; split <;> simp

section Ins

variable {Y W' : ℕ}

theorem st_mv {d x : ℕ} {s : St} (hd : d < 2 ^ Y) (hx : x < 2 ^ Y) (hv : (s.reg x).natAbs < 2 ^ Y) :
    Step (mv d x) s (s.setReg d (s.reg x)) (U Y W') :=
  Step.mov hd (by have := cost_reg (s := s) hx hv; omega) hv

theorem st_mvi {d : ℕ} {k : ℤ} {s : St} (hd : d < 2 ^ Y) (hk : k.natAbs < 2 ^ Y) :
    Step (mvi d k) s (s.setReg d k) (U Y W') :=
  Step.mov hd (by have := cost_imm (s := s) hk; omega) hk

theorem st_opr (o : Op) {d x y : ℕ} {s : St} (hd : d < 2 ^ Y) (hx : x < 2 ^ Y) (hy : y < 2 ^ Y)
    (hxv : (s.reg x).natAbs < 2 ^ Y) (hyv : (s.reg y).natAbs < 2 ^ Y)
    (hv : (o.app (s.reg x) (s.reg y)).natAbs < 2 ^ Y) :
    Step (opr o d x y) s (s.setReg d (o.app (s.reg x) (s.reg y))) (U Y W') :=
  Step.op o hd (cost_reg hx hxv) (cost_reg hy hyv) hxv hyv hv

theorem st_opi (o : Op) {d x : ℕ} {k : ℤ} {s : St} (hd : d < 2 ^ Y) (hx : x < 2 ^ Y)
    (hxv : (s.reg x).natAbs < 2 ^ Y) (hk : k.natAbs < 2 ^ Y) (hv : (o.app (s.reg x) k).natAbs < 2 ^ Y) :
    Step (opi o d x k) s (s.setReg d (o.app (s.reg x) k)) (U Y W') :=
  Step.op o hd (cost_reg hx hxv) (cost_imm hk) hxv hk hv

theorem st_lei {d : ℕ} (k : ℤ) {x : ℕ} {s : St} (hd : d < 2 ^ Y) (hx : x < 2 ^ Y)
    (hxv : (s.reg x).natAbs < 2 ^ Y) (hk : k.natAbs < 2 ^ Y) (hY : 1 ≤ Y) :
    Step (lei d k x) s (s.setReg d (Op.app .le k (s.reg x))) (U Y W') := by
  have h2 : (2 : ℕ) ≤ 2 ^ Y := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) hY
  exact Step.op .le hd (cost_imm hk) (cost_reg hx hxv) hk hxv
    (by have := le_natAbs_le k (s.reg x); simp only [Arg.val]; omega)

theorem st_rdA {d A r : ℕ} {s : St} (hd : d < 2 ^ Y) (hA : A < 2 ^ Y) (hr : r < 2 ^ Y)
    (hrv : (s.reg r).natAbs < 2 ^ Y) (hc : (s.arr A (s.reg r).toNat).natAbs < 2 ^ Y) :
    Step (rdA d A r) s (s.setReg d (s.arr A (s.reg r).toNat)) (U Y W') :=
  Step.mov hd (cost_idx hA hr hrv hc) hc

theorem st_wrA {A r x : ℕ} {s : St} (hA : A < 2 ^ Y) (hr : r < 2 ^ Y) (hx : x < 2 ^ Y)
    (hrv : (s.reg r).natAbs < 2 ^ Y) (hxv : (s.reg x).natAbs < 2 ^ Y) :
    Step (wrA A r x) s (s.setArr A (s.reg r).toNat (s.reg x)) (U Y W') :=
  Step.store hA hr hrv (cost_reg hx hxv) hxv

theorem two_le_U (Y W' : ℕ) : 2 * Y + 2 ≤ U Y W' := by simp only [U]; omega

end Ins

theorem n1 : ((1 : ℤ)).natAbs = 1 := rfl
theorem n0 : ((0 : ℤ)).natAbs = 0 := rfl

theorem natAbs_nat (n : ℕ) : ((n : ℤ)).natAbs = n := Int.natAbs_natCast n

/-! ## The block relocation -/

/-- **The block relocation in place** (`bcAt`'s `relocS (aw.getD · z) |aw| base`). -/
theorem innerM_spec {Y W' b a x na base tx : ℕ} {aw : List ℕ} {s : St} (z : ℕ)
    (hb : b + 22 < 2 ^ Y) (ha : a < 2 ^ Y) (hxY : x < 2 ^ Y)
    (hx22 : x ≠ b + 22) (hx13 : x ≠ b + 13)
    (hna : s.reg (b + 9) = na) (hbase : s.reg (b + 13) = base) (haw : LSt s a 0 aw) (hlen : aw.length = na)
    (hawY : ∀ y ∈ aw, y < 2 ^ Y) (hxv : s.reg x = tx) (htx : tx < 2 ^ Y) (hnaY : na < 2 ^ Y)
    (hbY : base < 2 ^ Y) (hres : relocS (fun i => aw.getD i z) na base tx < 2 ^ Y) :
    ∃ s', Step (innerM b a x) s s' (4 * U Y W') ∧ s'.reg x = relocS (fun i => aw.getD i z) na base tx ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ ∀ r, r ≠ x → r ≠ b + 22 → s'.reg r = s.reg r := by
  have hU := two_le_U Y W'
  have st1 := st_opr (W' := W') .lt (d := b + 22) (x := x) (y := b + 9) (s := s) hb hxY (by omega)
    (by rw [hxv]; simpa using htx) (by rw [hna]; simpa using hnaY)
    (by have := lt_natAbs_le (s.reg x) (s.reg (b + 9)); omega)
  set s1 := s.setReg (b + 22) (Op.app .lt (s.reg x) (s.reg (b + 9))) with hs1
  have q1 : ∀ r, r ≠ b + 22 → s1.reg r = s.reg r := fun r hr => reg_set_ne _ _ hr
  have hx1 : s1.reg x = tx := by rw [q1 x hx22, hxv]
  by_cases hlt : tx < na
  · have hv1 : s1.reg (b + 22) = 1 := by
      rw [hs1, reg_set_self]; simp only [Op.app, hxv, hna]; simp [hlt]
    have hcell : s1.arr a (s1.reg x).toNat = (aw[tx]'(by omega) : ℤ) := by
      rw [hx1]; simp only [hs1, arr_set, Int.toNat_natCast]
      have := haw tx (by omega); simpa using this
    have hawt : aw[tx]'(by omega) < 2 ^ Y := hawY _ (List.getElem_mem _)
    have st2 := st_rdA (W' := W') (d := x) (A := a) (r := x) (s := s1) hxY ha hxY (by rw [hx1]; simpa using htx)
      (by rw [hcell]; simpa using hawt)
    have st := st1.seq (Step.ite_pos (q := .seq (opr .sub x x (b + 9)) (opr .add x x (b + 13)))
      (by simp only [Arg.val]; rw [hv1]; simp) (cost_reg hb (by rw [hv1, n1]; omega)) st2)
    refine ⟨_, st.mono (by omega), ?_, by simp [hs1], by simp [hs1], fun r h1 h2 => ?_⟩
    · rw [reg_set_self, hcell, relocS_lt hlt]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show tx < aw.length by omega)]
    · rw [reg_set_ne _ _ h1, q1 r h2]
  · have hv1 : s1.reg (b + 22) = 0 := by
      rw [hs1, reg_set_self]; simp only [Op.app, hxv, hna]; simp [hlt]
    have hn1 : s1.reg (b + 9) = na := by rw [q1 _ (by omega), hna]
    have hb1 : s1.reg (b + 13) = base := by rw [q1 _ (by omega), hbase]
    have st2 := st_opr (W' := W') .sub (d := x) (x := x) (y := b + 9) (s := s1) hxY hxY (by omega)
      (by rw [hx1]; simpa using htx) (by rw [hn1]; simpa using hnaY) (by simp only [Op.app, hx1, hn1]; omega)
    set s2 := s1.setReg x (Op.app .sub (s1.reg x) (s1.reg (b + 9))) with hs2
    have hx2 : s2.reg x = (tx : ℤ) - na := by rw [hs2, reg_set_self]; simp only [Op.app, hx1, hn1]
    have hb2 : s2.reg (b + 13) = base := by rw [hs2, reg_set_ne _ _ (Ne.symm hx13), hb1]
    have hres' : tx - na + base < 2 ^ Y := by
      have : relocS (fun i => aw.getD i z) na base tx = tx - na + base := by
        unfold relocS; simp [hlt]
      omega
    have st3 := st_opr (W' := W') .add (d := x) (x := x) (y := b + 13) (s := s2) hxY hxY (by omega)
      (by rw [hx2]; omega) (by rw [hb2]; simpa using hbY) (by simp only [Op.app, hx2, hb2]; omega)
    have st := st1.seq (Step.ite_neg (p := rdA x a x) (by simp only [Arg.val]; rw [hv1]; simp)
      (cost_reg hb (by rw [hv1, n0]; omega)) (st2.seq st3))
    refine ⟨_, st.mono (by omega), ?_, by simp [hs1, hs2], by simp [hs1, hs2], fun r h1 h2 => ?_⟩
    · rw [reg_set_self]; simp only [Op.app, hx2, hb2]
      unfold relocS; simp only [hlt, ↓reduceIte]; omega
    · rw [reg_set_ne _ _ h1, hs2, reg_set_ne _ _ h1, q1 r h2]

/-! ## One field, one gate -/

/-- Relocations compose. -/
theorem reloc_reloc (σ τ : ℕ → ℕ) (g : Gt) : (g.reloc σ).reloc τ = g.reloc (τ ∘ σ) := by
  cases g <;> rfl

/-- **The bits of a gate relocated twice**, from its fields. -/
theorem gateBits_reloc2 (v : ℕ) (σ τ : ℕ → ℕ) (g : Gt) :
    Kill.gateBits v ((g.reloc σ).reloc τ) = bitsN 3 (fT g) ++
      (bitsN v (if 2 ≤ fT g then τ (σ (fX g)) else 0) ++ bitsN v (if 3 ≤ fT g then τ (σ (fY g)) else 0)) := by
  rw [reloc_reloc]
  simp only [Kill.gateBits, fields_reloc, Function.comp]

/-- **One field of a stored gate**: `d := relocS tab kr B (relocS (aw.getD · z) |aw| base fw)` if `thr ≤ tag`,
`d` kept (`0`) otherwise. -/
theorem fieldM_spec {Z b a A' w d : ℕ} (thr : ℕ) {v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St}
    {na base tg i fw : ℕ} {aw : List ℕ} (z : ℕ)
    (hc : ECtx Z s v kr B tab e) (hb4 : 4 ≤ b) (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z) (hA' : A' < 2 ^ Z)
    (hw1 : b + 17 ≤ w) (hw2 : w ≤ b + 20) (hd1 : b + 17 ≤ d) (hd2 : d ≤ b + 20)
    (htg : s.reg (b + 15) = tg) (htg4 : tg ≤ 4) (hthr : thr < 8) (hi : s.reg (b + 14) = i) (hiZ : i < 2 ^ Z)
    (hcell : thr ≤ tg → s.arr A' i = fw) (hfw : thr ≤ tg → fw < 2 ^ Z)
    (hrel : thr ≤ tg → relocS (fun j => aw.getD j z) na base fw < 2 ^ Z)
    (hna : s.reg (b + 9) = na) (hbase : s.reg (b + 13) = base) (haw : LSt s a 0 aw) (hlen : aw.length = na)
    (hawZ : ∀ y ∈ aw, y < 2 ^ Z) (hnaZ : na < 2 ^ Z) (hbsZ : base < 2 ^ Z) (hd0 : s.reg d = 0) :
    ∃ s', Step (fieldM b a A' w d thr) s s' (11 * U (Z + 1) v) ∧
      s'.reg d = (if thr ≤ tg then relocS tab kr B (relocS (fun j => aw.getD j z) na base fw) else 0) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ ∀ r, r ≠ d → r ≠ w → r ≠ b + 21 → r ≠ b + 22 → s'.reg r = s.reg r := by
  obtain ⟨h0, h1, h2, h3, htab, hv, hkr, hB⟩ := hc
  have hP := W11aeT.pow_succ' Z
  have hU := two_le_U (Z + 1) v
  have h8 : (8 : ℕ) ≤ 2 ^ Z := by omega
  have st1 := st_lei (Y := Z + 1) (W' := v) (d := b + 21) (thr : ℤ) (x := b + 15) (s := s) (by omega) (by omega)
    (by rw [htg]; simp; omega) (by simp; omega) (by omega)
  set s1 := s.setReg (b + 21) (Op.app .le (thr : ℤ) (s.reg (b + 15))) with hs1
  have q1 : ∀ r, r ≠ b + 21 → s1.reg r = s.reg r := fun r hr => reg_set_ne _ _ hr
  by_cases hle : thr ≤ tg
  · have hv1 : s1.reg (b + 21) = 1 := by
      rw [hs1, reg_set_self]; simp only [Op.app, htg]; simp [hle]
    have hi1 : s1.reg (b + 14) = i := by rw [q1 _ (by omega), hi]
    have hc1 : s1.arr A' (s1.reg (b + 14)).toNat = fw := by
      rw [hi1]; simp only [hs1, arr_set, Int.toNat_natCast]; exact hcell hle
    have st2 := st_rdA (Y := Z + 1) (W' := v) (d := w) (A := A') (r := b + 14) (s := s1) (by omega) (by omega) (by omega)
      (by rw [hi1]; simp; omega) (by rw [hc1]; have := hfw hle; simp; omega)
    set s2 := s1.setReg w (s1.arr A' (s1.reg (b + 14)).toNat) with hs2
    have q2 : ∀ r, r ≠ w → r ≠ b + 21 → s2.reg r = s.reg r := fun r a1 a2 => by
      rw [hs2, reg_set_ne _ _ a1, q1 r a2]
    obtain ⟨s3, st3, r3, a3, o3, f3⟩ := innerM_spec (Y := Z + 1) (W' := v) (b := b) (a := a) (x := w)
      (na := na) (base := base) (tx := fw) (aw := aw) (s := s2) z (by omega) (by omega) (by omega)
      (by omega) (by omega) (by rw [q2 _ (by omega) (by omega), hna])
      (by rw [q2 _ (by omega) (by omega), hbase]) (fun j hj => by rw [hs2, arr_set, hs1, arr_set]; exact haw j hj)
      hlen (fun y hy => by have := hawZ y hy; omega) (by rw [hs2, reg_set_self, hc1]) (by have := hfw hle; omega)
      (by omega) (by omega) (by have := hrel hle; omega)
    have q3 : ∀ r, r ≠ w → r ≠ b + 21 → r ≠ b + 22 → s3.reg r = s.reg r := fun r a1 a2 a4 => by
      rw [f3 r a1 a4, q2 r a1 a2]
    have htab3 : ∀ t' < kr, s3.arr 0 t' = tab t' ∧ tab t' < 2 ^ Z := by
      intro t' ht'; rw [a3, hs2, arr_set, hs1, arr_set]; exact htab t' ht'
    obtain ⟨s4, st4, r4, a4, o4, f4⟩ := relM_spec (W := v) (x := w) (d := d) (t := b + 21) (s := s3) r3
      (by rw [q3 1 (by omega) (by omega) (by omega), h1]) (by rw [q3 2 (by omega) (by omega) (by omega), h2])
      htab3 (hrel hle) hkr hB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have st := st1.seq (Step.ite_pos (q := .skip) (by simp only [Arg.val]; rw [hv1]; simp)
      (cost_reg (Y := Z + 1) (by omega) (by rw [hv1, n1]; omega)) (st2.seq (st3.seq st4)))
    refine ⟨s4, st.mono (by omega), by rw [r4]; simp [hle], by rw [a4, a3, hs2, arr_set, hs1, arr_set],
      by rw [o4, o3, hs2, out_set, hs1, out_set], fun r a1 a2 a5 a6 => ?_⟩
    rw [f4 r a1 a5, q3 r a2 a5 a6]
  · have hv1 : s1.reg (b + 21) = 0 := by
      rw [hs1, reg_set_self]; simp only [Op.app, htg]; simp [hle]
    have st := st1.seq (Step.ite_neg (p := .seq (rdA w A' (b + 14)) (.seq (innerM b a w) (relM w d (b + 21))))
      (by simp only [Arg.val]; rw [hv1]; simp) (cost_reg (Y := Z + 1) (by omega) (by rw [hv1, n0]; omega))
      (Step.skip s1))
    refine ⟨s1, st.mono (by omega), by rw [q1 d (by omega), hd0]; simp [hle], by simp [hs1],
      by simp [hs1], fun r a1 a2 a5 a6 => q1 r a5⟩

/-- **One stored gate emitted** (`gateE`): from the cell `reg (b + 14) = |aw| + j` of the gate store, the tape of
the gate `gs[j]` relocated by `relocS (aw.getD · z) |aw| base` (and by the stage, inside `tapeOf`), the counter
`b` advanced by one, the arrays kept, the registers outside `b` and the scratch `b + 15 … b + 22` kept. -/
theorem gateE_spec {Z b a : ℕ} {v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St} {na base kk j : ℕ}
    {aw : List ℕ} {gs : List Gt} (z : ℕ)
    (hc : ECtx Z s v kr B tab e) (hb4 : 4 ≤ b) (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hg : GSt s (a + 1) na gs) (hj : j < gs.length) (hi : s.reg (b + 14) = ((na + j : ℕ) : ℤ))
    (hrd : (gs[j]'hj).Reads (na + gs.length)) (hngZ : na + gs.length < 2 ^ Z) (hbsZ : base + gs.length < 2 ^ Z)
    (hna : s.reg (b + 9) = na) (hbase : s.reg (b + 13) = base) (haw : LSt s a 0 aw) (hlen : aw.length = na)
    (hawZ : ∀ y ∈ aw, y < 2 ^ Z) (hk : s.reg b = kk) (hk1 : kk + 1 < 2 ^ Z) :
    ∃ s', Step (gateE b a) s s' (30 * U (Z + 1) v) ∧
      s'.out = s.out ++ tapeOf e v kr B tab [(gs[j]'hj).reloc (relocS (fun i => aw.getD i z) na base)] ∧
      s'.arr = s.arr ∧ s'.reg b = ((kk + 1 : ℕ) : ℤ) ∧
      ∀ r, r ≠ b → (r < b + 15 ∨ b + 23 ≤ r) → s'.reg r = s.reg r := by
  have hc' := hc
  obtain ⟨h0, h1, h2, h3, htab, hv, hkr, hB⟩ := hc
  have hP := W11aeT.pow_succ' Z
  have hU := two_le_U (Z + 1) v
  have hZ1 : 1 ≤ Z := by
    rcases Nat.eq_zero_or_pos Z with h | h
    · subst h; simp at hbZ
    · exact h
  set g := gs[j]'hj with hgdef
  obtain ⟨c1, c2, c3⟩ := hg j hj
  have hpos : 0 < na + gs.length := by omega
  have hfx : fX g < na + gs.length := fX_le_of_reads hrd hpos
  have hfy : fY g < na + gs.length := fY_le_of_reads hrd hpos
  have htg4 := fT_le g
  have hσlt : ∀ t, t < na + gs.length → relocS (fun i => aw.getD i z) na base t < 2 ^ Z := by
    intro t ht
    unfold relocS
    split
    · rename_i h
      have : aw.getD t z = aw[t]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < aw.length by omega)]
      show aw.getD t z < 2 ^ Z
      rw [this]; exact hawZ _ (List.getElem_mem _)
    · omega
  -- the tag
  have hcell1 : s.arr (a + 1) (s.reg (b + 14)).toNat = (fT g : ℤ) := by
    rw [hi]; simp only [Int.toNat_natCast]; exact c1
  have st1 := st_rdA (Y := Z + 1) (W' := v) (d := b + 15) (A := a + 1) (r := b + 14) (s := s) (by omega) (by omega) (by omega)
    (by rw [hi]; simp; omega) (by rw [hcell1]; simp; omega)
  set s1 := s.setReg (b + 15) (s.arr (a + 1) (s.reg (b + 14)).toNat) with hs1
  have st2 := st_mvi (W' := v) (Y := Z + 1) (d := b + 19) (k := 0) (s := s1) (by omega) (by rw [n0]; omega)
  set s2 := s1.setReg (b + 19) 0 with hs2
  have st3 := st_mvi (W' := v) (Y := Z + 1) (d := b + 20) (k := 0) (s := s2) (by omega) (by rw [n0]; omega)
  set s3 := s2.setReg (b + 20) 0 with hs3
  have q3 : ∀ r, r ≠ b + 15 → r ≠ b + 19 → r ≠ b + 20 → s3.reg r = s.reg r := fun r a1 a2 a3 => by
    rw [hs3, reg_set_ne _ _ a3, hs2, reg_set_ne _ _ a2, hs1, reg_set_ne _ _ a1]
  have ar3 : s3.arr = s.arr := by simp [hs3, hs2, hs1]
  have ot3 : s3.out = s.out := by simp [hs3, hs2, hs1]
  have tg3 : s3.reg (b + 15) = (fT g : ℕ) := by
    rw [hs3, reg_set_ne _ _ (by omega), hs2, reg_set_ne _ _ (by omega), hs1, reg_set_self, hcell1]
  have hc3 : ECtx Z s3 v kr B tab e := ⟨by rw [q3 0 (by omega) (by omega) (by omega), h0],
    by rw [q3 1 (by omega) (by omega) (by omega), h1], by rw [q3 2 (by omega) (by omega) (by omega), h2],
    by rw [q3 3 (by omega) (by omega) (by omega), h3], by rw [ar3]; exact htab, hv, hkr, hB⟩
  have haw3 : LSt s3 a 0 aw := fun j' hj' => by rw [ar3]; exact haw j' hj'
  -- the first field
  obtain ⟨s4, st4, r4, a4, o4, f4⟩ := fieldM_spec (Z := Z) (b := b) (a := a) (A' := a + 2) (w := b + 17)
    (d := b + 19) 2 (s := s3) (na := na) (base := base) (tg := fT g) (i := na + j) (fw := fX g) (aw := aw) z
    hc3 hb4 hbZ haZ (by omega) (by omega) (by omega) (by omega) (by omega) tg3 htg4 (by omega)
    (by rw [q3 _ (by omega) (by omega) (by omega), hi]) (by omega)
    (fun _ => by rw [ar3]; exact c2) (fun _ => by omega) (fun _ => hσlt _ hfx)
    (by rw [q3 _ (by omega) (by omega) (by omega), hna]) (by rw [q3 _ (by omega) (by omega) (by omega), hbase])
    haw3 hlen hawZ (by omega) (by omega) (by rw [hs3, reg_set_ne _ _ (by omega), hs2, reg_set_self])
  have q4 : ∀ r, r ≠ b + 15 → r ≠ b + 17 → r ≠ b + 19 → r ≠ b + 20 → r ≠ b + 21 → r ≠ b + 22 →
      s4.reg r = s.reg r := fun r a1 a2 a3 a5 a6 a7 => by rw [f4 r a3 a2 a6 a7, q3 r a1 a3 a5]
  have hc4 : ECtx Z s4 v kr B tab e := ⟨by rw [q4 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), h0], by rw [q4 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1],
    by rw [q4 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2],
    by rw [q4 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h3],
    by rw [a4, ar3]; exact htab, hv, hkr, hB⟩
  -- the second field
  obtain ⟨s5, st5, r5, a5, o5, f5⟩ := fieldM_spec (Z := Z) (b := b) (a := a) (A' := a + 3) (w := b + 18)
    (d := b + 20) 3 (s := s4) (na := na) (base := base) (tg := fT g) (i := na + j) (fw := fY g) (aw := aw) z
    hc4 hb4 hbZ haZ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [f4 _ (by omega) (by omega) (by omega) (by omega), tg3]) htg4 (by omega)
    (by rw [q4 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hi]) (by omega)
    (fun _ => by rw [a4, ar3]; exact c3) (fun _ => by omega) (fun _ => hσlt _ hfy)
    (by rw [q4 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hna])
    (by rw [q4 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hbase])
    (fun j' hj' => by rw [a4, ar3]; exact haw j' hj') hlen hawZ (by omega) (by omega)
    (by rw [f4 _ (by omega) (by omega) (by omega) (by omega), hs3, reg_set_self])
  have q5 : ∀ r, r ≠ b + 15 → r ≠ b + 17 → r ≠ b + 18 → r ≠ b + 19 → r ≠ b + 20 → r ≠ b + 21 → r ≠ b + 22 →
      s5.reg r = s.reg r := fun r a1 a2 a3 a5 a6 a7 a8 => by
    rw [f5 r a6 a3 a7 a8, q4 r a1 a2 a5 a6 a7 a8]
  have tg5 : s5.reg (b + 15) = (fT g : ℕ) := by
    rw [f5 _ (by omega) (by omega) (by omega) (by omega), f4 _ (by omega) (by omega) (by omega) (by omega), tg3]
  have x5 : s5.reg (b + 19) = ((if 2 ≤ fT g then relocS tab kr B (relocS (fun i => aw.getD i z) na base (fX g)) else 0 : ℕ) : ℤ) := by
    rw [f5 _ (by omega) (by omega) (by omega) (by omega), r4]
  -- the emission
  have htab' : ∀ t' < kr, tab t' < 2 ^ Z := fun t' ht => (htab t' ht).2
  have hX : (if 2 ≤ fT g then relocS tab kr B (relocS (fun i => aw.getD i z) na base (fX g)) else 0) < 2 ^ (Z + 1) := by
    split
    · exact relocS_lt' hB (hσlt _ hfx) htab'
    · omega
  have hYv : (if 3 ≤ fT g then relocS tab kr B (relocS (fun i => aw.getD i z) na base (fY g)) else 0) < 2 ^ (Z + 1) := by
    split
    · exact relocS_lt' hB (hσlt _ hfy) htab'
    · omega
  have h05 : s5.reg 0 = v := by
    rw [q5 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h0]
  have h35 : s5.reg 3 = if e then 1 else 0 := by
    rw [q5 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h3]
  have e3 := Step.emit3 (Y := Z + 1) (W := v) (t := .reg (b + 15)) (x := .reg (b + 19)) (y := .reg (b + 20))
    (w := .reg 0) (s := s5) (cost_reg (by omega) (by rw [tg5]; simp; omega))
    (cost_reg (by omega) (by rw [x5]; simp only [natAbs_nat]; exact hX))
    (cost_reg (by omega) (by rw [r5]; simp only [natAbs_nat]; exact hYv))
    (cost_reg (by omega) (by rw [h05]; simp; omega)) (by simp only [Arg.val]; rw [h05]; simp)
  have eb : bitsN 3 ((Arg.reg (b + 15)).val s5).toNat ++ (bitsN ((Arg.reg 0).val s5).toNat
      ((Arg.reg (b + 19)).val s5).toNat ++ bitsN ((Arg.reg 0).val s5).toNat ((Arg.reg (b + 20)).val s5).toNat) =
      Kill.gateBits v ((g.reloc (relocS (fun i => aw.getD i z) na base)).reloc (relocS tab kr B)) := by
    rw [gateBits_reloc2]; simp only [Arg.val]; rw [tg5, x5, r5, h05]; simp only [Int.toNat_natCast]
  rw [eb] at e3
  have stm := Step.mode (Y := Z + 1) (W := v) (p := emitG (.reg (b + 15)) (.reg (b + 19)) (.reg (b + 20)) (.reg 0))
    (e := e) (by omega) h35 (fun _ => e3)
  have hk5 : s5.reg b = kk := by
    rw [q5 b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hk]
  have st6 := incM_spec (W := v) (s := { s5 with out := s5.out ++ (if e then Kill.gateBits v
    ((g.reloc (relocS (fun i => aw.getD i z) na base)).reloc (relocS tab kr B)) else []) }) (b := b) (k := kk) (by omega) hk5 hk1
  have st := st1.seq (st2.seq (st3.seq (st4.seq (st5.seq (stm.seq st6)))))
  refine ⟨_, st.mono (by omega), ?_, ?_, by rw [reg_set_self], fun r a1 a2 => ?_⟩
  · simp only [out_set]; rw [o5, o4, ot3, tapeOf_one]
  · simp only [arr_set]; rw [a5, a4, ar3]
  · rw [reg_set_ne _ _ a1]
    exact q5 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end BCY

end D11G

end IBC

end LinearQuerySynthesis
