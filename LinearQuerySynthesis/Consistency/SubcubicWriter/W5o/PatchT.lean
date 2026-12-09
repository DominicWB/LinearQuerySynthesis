import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.Chain

set_option autoImplicit false

/-!
`patchP` over `[W, npre, aG, nG, aB]`: given `encGtL gs` at `aG` (`gs.length = nG`) and `encL bt` at `aB`
(`bt.length = 3 W`, entries `< 2`), emits `encGtL (gs.take npre ++ ptail W bt (gs.drop npre))` in work
`40 (nG + 1)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP SLC TwinRC

/-! ## Pure facts about `encGtL`, `ptail`, `btab` -/

theorem encGt_len (g : Gt) : (encGt g).length = 3 := by cases g <;> rfl

theorem encGtL_len (gs : List Gt) : (encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [encGtL, List.flatMap_cons, List.length_append, encGt_len, List.length_cons] at ih ⊢; omega

theorem encGtL_triple : ∀ (gs : List Gt) (i : ℕ), i < gs.length →
    [(encGtL gs).getD (3 * i) 0, (encGtL gs).getD (3 * i + 1) 0, (encGtL gs).getD (3 * i + 2) 0] =
      encGt (gs.getD i (.const 0))
  | [], _, hi => by simp at hi
  | g :: gs, 0, _ => by cases g <;> simp [encGtL, encGt]
  | g :: gs, i + 1, hi => by
    have ih := encGtL_triple gs i (by simp at hi; omega)
    have h3 : (encGt g).length = 3 := encGt_len g
    have aux : ∀ r, (encGtL (g :: gs)).getD (3 * (i + 1) + r) 0 = (encGtL gs).getD (3 * i + r) 0 := fun r => by
      simp only [encGtL, List.flatMap_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), h3]
      congr 2; omega
    have a0 := aux 0; simp only [Nat.add_zero] at a0
    rw [a0, aux 1, aux 2, ih]
    simp

theorem take_eq_map_range {α : Type} (d : α) : ∀ (l : List α) (n : ℕ), n ≤ l.length →
    l.take n = (List.range n).map (fun i => l.getD i d)
  | _, 0, _ => by simp
  | [], n + 1, h => by simp at h
  | x :: l, n + 1, h => by
    rw [List.take_succ_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    simp only [Function.comp_def, List.getD_cons_succ]
    exact take_eq_map_range d l n (by simp at h; omega)

theorem drop_getD {α : Type} (d : α) (l : List α) (n i : ℕ) :
    (l.drop n).getD i d = l.getD (n + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem encGtL_patch_split (W : ℕ) (bt : List ℕ) (gs : List Gt) (npre : ℕ) (hn : npre ≤ gs.length) :
    encGtL (gs.take npre ++ ptail W bt (gs.drop npre)) =
      (List.range npre).flatMap (fun i => encGt (gs.getD i (.const 0))) ++
      (List.range (gs.length - npre)).flatMap (fun i => encGt (pgate W bt (gs.drop npre) i)) := by
  unfold encGtL ptail
  rw [List.flatMap_append, take_eq_map_range (.const 0) gs npre hn, List.flatMap_map, List.length_drop,
    List.flatMap_map]

theorem zmod2_val_cast {b : ℕ} (hb : b < 2) : (((b : ZMod 2).val : ℕ) : ℤ) = (b : ℤ) := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide

theorem btab_len (W d D : ℕ) : (btab W d D).length = 3 * W := by
  simp [btab]; ring

theorem btab_lt2 (W d D j : ℕ) : (btab W d D).getD j 0 < 2 := by
  by_cases hj : j < (btab W d D).length
  · rw [List.getD_eq_getElem _ _ hj]
    have hmem : (btab W d D)[j] ∈ btab W d D := List.getElem_mem hj
    have hall : ∀ x ∈ btab W d D, x < 2 := by
      intro x hx
      simp only [btab, List.mem_append, List.mem_map, List.mem_range] at hx
      rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> exact Nat.mod_lt _ (by norm_num)
    exact hall _ hmem
  · rw [List.getD_eq_default _ _ (by omega)]; norm_num

/-! ## Patch program -/

/-- Copy gate `i` (`var 13`) from `aG` (`var 2`) at depth 14. -/
def copyPreB : LProg :=
  .bind .mul (.lit 3) (.var 13) <|
  .bind .add (.var 2) (.var 14) <|
  .bind .add (.var 15) (.lit 1) <|
  .bind .add (.var 15) (.lit 2) <|
  .hget (.var 15) <|
  .hget (.var 16) <|
  .hget (.var 17) <|
  TW5.outs [.var 18, .var 19, .var 20]

/-- Copy gate `npre + i` (`var 1 + var 13`) from `aG` (`var 2`) at depth `d`. -/
def copyTailAt (d : ℕ) : LProg :=
  .bind .add (.var 1) (.var 13) <|
  .bind .mul (.lit 3) (.var d) <|
  .bind .add (.var 2) (.var (d + 1)) <|
  .bind .add (.var (d + 2)) (.lit 1) <|
  .bind .add (.var (d + 2)) (.lit 2) <|
  .hget (.var (d + 2)) <|
  .hget (.var (d + 3)) <|
  .hget (.var (d + 4)) <|
  TW5.outs [.var (d + 5), .var (d + 6), .var (d + 7)]

/-- Emit `[0, heap[aB + off], 0]` (`aB = var 4`) at depth `d`. -/
def emitBitAt (d : ℕ) (off : Atom) : LProg :=
  .bind .add (.var 4) off <|
  .hget (.var d) <|
  TW5.outs [.lit 0, .var (d + 1), .lit 0]

/-- Patch one tail gate `i` (`var 13`) over `env13 = [W, npre, aG, nG, aB, ntail, blk, w5, w6, w7, w7m, w8m, w5m]`. -/
def patchTailB : LProg :=
  .bind .mod (.var 13) (.var 6) <|
  .bind .lt (.var 14) (.var 0) <|
  .ite (.var 15) (emitBitAt 16 (.var 14)) <|
  .bind .lt (.var 14) (.var 8) <|
  .ite (.var 16) (copyTailAt 17) <|
  .bind .lt (.var 14) (.var 9) <|
  .ite (.var 17) (.bind .sub (.var 14) (.var 7) (emitBitAt 19 (.var 18))) <|
  .bind .lt (.var 14) (.var 10) <|
  .ite (.var 18) (copyTailAt 19) <|
  .bind .lt (.var 14) (.var 11) <|
  .ite (.var 19) (.bind .sub (.var 14) (.var 12) (emitBitAt 21 (.var 20))) <|
  copyTailAt 20

/-- Core patch program at depth 13. -/
def patchCore : LProg := .seq (.loop (.var 1) copyPreB) (.loop (.var 5) patchTailB)

/-- Full patch program at depth 5 over `[W, npre, aG, nG, aB]`. -/
def patchP : LProg :=
  chain [(.sub, .var 3, .var 1), (.add, .var 0, .lit 1), (.mul, .var 0, .var 6), (.div, .var 7, .lit 2),
    (.mul, .var 0, .var 0), (.mul, .lit 5, .var 9), (.add, .var 8, .var 10), (.mul, .lit 14, .var 0),
    (.add, .var 12, .var 11), (.mul, .lit 5, .var 0), (.mul, .lit 6, .var 0), (.mul, .lit 7, .var 0),
    (.add, .var 16, .var 11), (.mul, .lit 8, .var 0), (.add, .var 18, .var 11), (.add, .var 14, .var 11)] <|
  patchCore.call 13 21 [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 13, .var 14, .var 15, .var 16,
    .var 17, .var 19, .var 20]

def patchEnv13 (W npre aG nG aB : ℕ) : List ℤ :=
  [(W : ℤ), (npre : ℤ), (aG : ℤ), (nG : ℤ), (aB : ℤ), ((nG - npre : ℕ) : ℤ), ((blk W : ℕ) : ℤ),
    ((5 * W : ℕ) : ℤ), ((6 * W : ℕ) : ℤ), ((7 * W : ℕ) : ℤ), ((7 * W + mulLen W : ℕ) : ℤ),
    ((8 * W + mulLen W : ℕ) : ℤ), ((5 * W + mulLen W : ℕ) : ℤ)]

def patchB (W nG : ℕ) : ℕ := (25 * (W + 1) ^ 2 + 3 * nG + 30).size + 25

/-! ## Helper runs and fits -/

theorem copyTailAt_ws (d : ℕ) (hd : 14 ≤ d) : (copyTailAt d).WS d := by
  simp [copyTailAt, LProg.WS, Atom.WS, TW5.outs]; omega

theorem emitBitAt_ws (d : ℕ) (off : Atom) (hd : 5 ≤ d) (ho : off.WS d) : (emitBitAt d off).WS d := by
  refine ⟨by simp [Atom.WS]; omega, ho, by simp [Atom.WS], by simp [TW5.outs, LProg.WS, Atom.WS]⟩

theorem copyTailAt_lmax (d : ℕ) : (copyTailAt d).lmax ≤ 3 := by
  simp [copyTailAt, LProg.lmax, Atom.lmax, TW5.outs]

theorem emitBitAt_lmax (d : ℕ) (off : Atom) (ho : off.lmax ≤ 3) : (emitBitAt d off).lmax ≤ 3 := by
  simp only [emitBitAt, LProg.lmax, TW5.outs, max_le_iff]
  exact ⟨⟨by simp [Atom.lmax], ho⟩, by simp [Atom.lmax], by simp [Atom.lmax], by simp [Atom.lmax],
    by simp [Atom.lmax], by omega⟩

theorem copyTailAt_work (d : ℕ) (env : List ℤ) (m : Mem) : (copyTailAt d).work env m = 17 := by
  simp [copyTailAt, LProg.work, TW5.outs_work]

theorem emitBitAt_work (d : ℕ) (off : Atom) (env : List ℤ) (m : Mem) : (emitBitAt d off).work env m = 9 := by
  simp [emitBitAt, LProg.work, TW5.outs_work]

private theorem snoc_getD_eq (l : List ℤ) (x : ℤ) {k : ℕ} (h : l.length = k) : (l ++ [x]).getD k 0 = x := by
  subst h; simp

private theorem snoc_getD_lt (l : List ℤ) (x : ℤ) {j : ℕ} (hj : j < l.length) : (l ++ [x]).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]

theorem copyTailAt_run {d : ℕ} (env : List ℤ) (hd : env.length = d) (npre aG i : ℕ) (gs : List Gt) (m : Mem)
    (h1 : env.getD 1 0 = (npre : ℤ)) (h2 : env.getD 2 0 = (aG : ℤ)) (h13 : env.getD 13 0 = (i : ℤ))
    (hd14 : 14 ≤ d) (hG : HeapAt m aG (encGtL gs)) (hi : npre + i < gs.length) :
    ((copyTailAt d).run env m).buf = m.buf ++ encGt (gs.getD (npre + i) (.const 0)) := by
  have hL : (encGtL gs).length = 3 * gs.length := encGtL_len gs
  have r0 := hG.2 (3 * (npre + i)) (by omega)
  have r1 := hG.2 (3 * (npre + i) + 1) (by omega)
  have r2 := hG.2 (3 * (npre + i) + 2) (by omega)
  have tr := encGtL_triple gs (npre + i) hi
  set v0 : ℤ := ((npre + i : ℕ) : ℤ)
  set v1 : ℤ := ((3 * (npre + i) : ℕ) : ℤ)
  set v2 : ℤ := ((aG + 3 * (npre + i) : ℕ) : ℤ)
  set v3 : ℤ := ((aG + (3 * (npre + i) + 1) : ℕ) : ℤ)
  set v4 : ℤ := ((aG + (3 * (npre + i) + 2) : ℕ) : ℤ)
  set e1 := env ++ [v0]
  set e2 := e1 ++ [v1]
  set e3 := e2 ++ [v2]
  set e4 := e3 ++ [v3]
  set e5 := e4 ++ [v4]
  set g0 := (encGtL gs).getD (3 * (npre + i)) 0
  set g1 := (encGtL gs).getD (3 * (npre + i) + 1) 0
  set g2 := (encGtL gs).getD (3 * (npre + i) + 2) 0
  set e6 := e5 ++ [g0]
  set e7 := e6 ++ [g1]
  set e8 := e7 ++ [g2]
  have l1 : e1.length = d + 1 := by simp [e1, hd]
  have l2 : e2.length = d + 2 := by simp [e2, l1]
  have l3 : e3.length = d + 3 := by simp [e3, l2]
  have l4 : e4.length = d + 4 := by simp [e4, l3]
  have l5 : e5.length = d + 5 := by simp [e5, l4]
  have l6 : e6.length = d + 6 := by simp [e6, l5]
  have l7 : e7.length = d + 7 := by simp [e7, l6]
  have s0 : (npre : ℤ) + (i : ℤ) = v0 := by simp [v0]
  have s1 : 3 * v0 = v1 := by simp [v0, v1]
  have s2 : (aG : ℤ) + v1 = v2 := by simp [v1, v2]
  have s3 : v2 + 1 = v3 := by simp [v2, v3]; ring
  have s4 : v2 + 2 = v4 := by simp [v2, v4]; ring
  have q0 : e1.getD d 0 = v0 := snoc_getD_eq _ _ hd
  have q1 : e2.getD 2 0 = (aG : ℤ) := by rw [snoc_getD_lt _ _ (by omega), snoc_getD_lt _ _ (by omega), h2]
  have q2 : e2.getD (d + 1) 0 = v1 := snoc_getD_eq _ _ l1
  have q3 : e3.getD (d + 2) 0 = v2 := snoc_getD_eq _ _ l2
  have q4 : e4.getD (d + 2) 0 = v2 := by rw [snoc_getD_lt _ _ (by omega), q3]
  have q5 : e5.getD (d + 2) 0 = v2 := by rw [snoc_getD_lt _ _ (by omega), q4]
  have q6 : e6.getD (d + 3) 0 = v3 := by rw [snoc_getD_lt _ _ (by omega), snoc_getD_lt _ _ (by omega), snoc_getD_eq _ _ l3]
  have q7 : e7.getD (d + 4) 0 = v4 := by rw [snoc_getD_lt _ _ (by omega), snoc_getD_lt _ _ (by omega), snoc_getD_eq _ _ l4]
  have q8 : e8.getD (d + 5) 0 = g0 := by rw [snoc_getD_lt _ _ (by omega), snoc_getD_lt _ _ (by omega), snoc_getD_eq _ _ l5]
  have q9 : e8.getD (d + 6) 0 = g1 := by rw [snoc_getD_lt _ _ (by omega), snoc_getD_eq _ _ l6]
  have q10 : e8.getD (d + 7) 0 = g2 := snoc_getD_eq _ _ l7
  have t2 : v2.toNat = aG + 3 * (npre + i) := by simp only [v2]; omega
  have t3 : v3.toNat = aG + (3 * (npre + i) + 1) := by simp only [v3]; omega
  have t4 : v4.toNat = aG + (3 * (npre + i) + 2) := by simp only [v4]; omega
  rw [copyTailAt]
  rw [LProg.run]; simp only [Atom.ev, Op.app, h1, h13, s0]
  rw [LProg.run]; simp only [Atom.ev, Op.app, show env ++ [v0] = e1 from rfl, q0, s1]
  rw [LProg.run]; simp only [Atom.ev, Op.app, show e1 ++ [v1] = e2 from rfl, q1, q2, s2]
  rw [LProg.run]; simp only [Atom.ev, Op.app, show e2 ++ [v2] = e3 from rfl, q3, s3]
  rw [LProg.run]; simp only [Atom.ev, Op.app, show e3 ++ [v3] = e4 from rfl, q4, s4]
  rw [LProg.run]; simp only [Atom.ev, show e4 ++ [v4] = e5 from rfl, q5, t2, r0]
  rw [LProg.run]; simp only [Atom.ev, show e5 ++ [g0] = e6 from rfl, q6, t3, r1]
  rw [LProg.run]; simp only [Atom.ev, show e6 ++ [g1] = e7 from rfl, q7, t4, r2]
  rw [show e7 ++ [g2] = e8 from rfl, TW5.outs_run]
  simp only [List.map_cons, List.map_nil, Atom.ev, q8, q9, q10, g0, g1, g2, tr]

theorem copyTailAt_fits {d : ℕ} (env : List ℤ) (hd : env.length = d) (npre aG i : ℕ) (gs : List Gt) (m : Mem) (Z : ℕ)
    (h1 : env.getD 1 0 = (npre : ℤ)) (h2 : env.getD 2 0 = (aG : ℤ)) (h13 : env.getD 13 0 = (i : ℤ))
    (hd14 : 14 ≤ d) (hG : HeapAt m aG (encGtL gs)) (hi : npre + i < gs.length)
    (h3n : 3 * gs.length < 2 ^ Z) (hH : m.heap.length < 2 ^ Z) (hB : m.buf.length + 3 < 2 ^ Z) :
    (copyTailAt d).Fits Z env m := by
  have hGl := hG.1; rw [encGtL_len] at hGl
  set v0 : ℤ := ((npre + i : ℕ) : ℤ)
  set v1 : ℤ := ((3 * (npre + i) : ℕ) : ℤ)
  set v2 : ℤ := ((aG + 3 * (npre + i) : ℕ) : ℤ)
  set v3 : ℤ := ((aG + (3 * (npre + i) + 1) : ℕ) : ℤ)
  set v4 : ℤ := ((aG + (3 * (npre + i) + 2) : ℕ) : ℤ)
  set e1 := env ++ [v0]
  set e2 := e1 ++ [v1]
  set e3 := e2 ++ [v2]
  set e4 := e3 ++ [v3]
  set e5 := e4 ++ [v4]
  have l1 : e1.length = d + 1 := by simp [e1, hd]
  have l2 : e2.length = d + 2 := by simp [e2, l1]
  have l3 : e3.length = d + 3 := by simp [e3, l2]
  have l4 : e4.length = d + 4 := by simp [e4, l3]
  have l5 : e5.length = d + 5 := by simp [e5, l4]
  have s0 : (npre : ℤ) + (i : ℤ) = v0 := by simp [v0]
  have s1 : 3 * v0 = v1 := by simp [v0, v1]
  have s2 : (aG : ℤ) + v1 = v2 := by simp [v1, v2]
  have s3 : v2 + 1 = v3 := by simp [v2, v3]; ring
  have s4 : v2 + 2 = v4 := by simp [v2, v4]; ring
  have q0 : e1.getD d 0 = v0 := snoc_getD_eq _ _ hd
  have q1 : e2.getD 2 0 = (aG : ℤ) := by rw [snoc_getD_lt _ _ (by omega), snoc_getD_lt _ _ (by omega), h2]
  have q2 : e2.getD (d + 1) 0 = v1 := snoc_getD_eq _ _ l1
  have q3 : e3.getD (d + 2) 0 = v2 := snoc_getD_eq _ _ l2
  have q4 : e4.getD (d + 2) 0 = v2 := by rw [snoc_getD_lt _ _ (by omega), q3]
  have q5 : e5.getD (d + 2) 0 = v2 := by rw [snoc_getD_lt _ _ (by omega), q4]
  unfold copyTailAt
  refine ⟨?_, ?_⟩
  · simp only [Atom.ev, Op.app, h1, h13, s0, v0, Int.natAbs_natCast]; omega
  · simp only [Atom.ev, Op.app, h1, h13, s0]
    change (LProg.bind .mul (.lit 3) (.var d) _).Fits Z e1 m
    refine ⟨by simp only [Atom.ev, Op.app, q0, s1, v1, Int.natAbs_natCast]; omega, ?_⟩
    simp only [Atom.ev, Op.app, q0, s1]
    change (LProg.bind .add (.var 2) (.var (d + 1)) _).Fits Z e2 m
    refine ⟨by simp only [Atom.ev, Op.app, q1, q2, s2, v2, Int.natAbs_natCast]; omega, ?_⟩
    simp only [Atom.ev, Op.app, q1, q2, s2]
    change (LProg.bind .add (.var (d + 2)) (.lit 1) _).Fits Z e3 m
    refine ⟨by simp only [Atom.ev, Op.app, q3, s3, v3, Int.natAbs_natCast]; omega, ?_⟩
    simp only [Atom.ev, Op.app, q3, s3]
    change (LProg.bind .add (.var (d + 2)) (.lit 2) _).Fits Z e4 m
    refine ⟨by simp only [Atom.ev, Op.app, q4, s4, v4, Int.natAbs_natCast]; omega, ?_⟩
    simp only [Atom.ev, Op.app, q4, s4]
    change (LProg.hget (.var (d + 2)) _).Fits Z e5 m
    refine ⟨by simp only [Atom.ev, q5, v2, Int.toNat_natCast]; omega, ?_⟩
    set e6 := e5 ++ [m.heap.getD ((Atom.ev e5 (.var (d + 2))).toNat) 0]
    have l6 : e6.length = d + 6 := by simp [e6, l5]
    have q6 : e6.getD (d + 3) 0 = v3 := by
      rw [snoc_getD_lt _ _ (by omega), snoc_getD_lt _ _ (by omega), snoc_getD_eq _ _ l3]
    change (LProg.hget (.var (d + 3)) _).Fits Z e6 m
    refine ⟨by simp only [Atom.ev, q6, v3, Int.toNat_natCast]; omega, ?_⟩
    set e7 := e6 ++ [m.heap.getD ((Atom.ev e6 (.var (d + 3))).toNat) 0]
    have q7 : e7.getD (d + 4) 0 = v4 := by
      rw [snoc_getD_lt _ _ (by omega), snoc_getD_lt _ _ (by omega), snoc_getD_eq _ _ l4]
    change (LProg.hget (.var (d + 4)) _).Fits Z e7 m
    refine ⟨by simp only [Atom.ev, q7, v4, Int.toNat_natCast]; omega, TW5.outs_fits _ _ _ (by simp; omega)⟩

theorem emitBitAt_run {d : ℕ} (env : List ℤ) (hd : env.length = d) (aB j : ℕ) (off : Atom)
    (bt : List ℕ) (m : Mem) (h4 : env.getD 4 0 = (aB : ℤ)) (ho : off.ev env = (j : ℤ))
    (hB : HeapAt m aB (encL bt)) (hj : j < bt.length) (hbit : bt.getD j 0 < 2) :
    ((emitBitAt d off).run env m).buf = m.buf ++ encGt (.const ((bt.getD j 0 : ℕ) : ZMod 2)) := by
  have hget := TW5.heapAt_encL hB hj
  have h4' : Atom.ev env (.var 4) = (aB : ℤ) := h4
  set e1 := env ++ [((aB + j : ℕ) : ℤ)]
  have l1 : e1.length = d + 1 := by simp [e1, hd]
  have q0 : e1.getD d 0 = ((aB + j : ℕ) : ℤ) := snoc_getD_eq _ _ hd
  set e2 := e1 ++ [((bt.getD j 0 : ℕ) : ℤ)]
  have q1 : e2.getD (d + 1) 0 = ((bt.getD j 0 : ℕ) : ℤ) := snoc_getD_eq _ _ l1
  rw [emitBitAt, LProg.run]
  simp only [h4', ho, Op.app]
  rw [show (aB : ℤ) + (j : ℤ) = ((aB + j : ℕ) : ℤ) by push_cast; ring]
  rw [show env ++ [((aB + j : ℕ) : ℤ)] = e1 from rfl, LProg.run]
  simp only [Atom.ev, q0, Int.toNat_natCast, hget]
  rw [show e1 ++ [((bt.getD j 0 : ℕ) : ℤ)] = e2 from rfl, TW5.outs_run]
  simp only [List.map_cons, List.map_nil, Atom.ev, q1, encGt, zmod2_val_cast hbit]

theorem emitBitAt_fits {d : ℕ} (env : List ℤ) (hd : env.length = d) (aB j : ℕ) (off : Atom)
    (bt : List ℕ) (m : Mem) (Z : ℕ) (h4 : env.getD 4 0 = (aB : ℤ)) (ho : off.ev env = (j : ℤ))
    (hB : HeapAt m aB (encL bt)) (hj : j < bt.length) (hH : m.heap.length < 2 ^ Z) (hBuf : m.buf.length + 3 < 2 ^ Z) :
    (emitBitAt d off).Fits Z env m := by
  have hlt := TW5.heapAt_encL_lt hB hj
  have h4' : Atom.ev env (.var 4) = (aB : ℤ) := h4
  set e1 := env ++ [((aB + j : ℕ) : ℤ)]
  have q0 : e1.getD d 0 = ((aB + j : ℕ) : ℤ) := snoc_getD_eq _ _ hd
  unfold emitBitAt
  refine ⟨?_, ?_⟩
  · simp only [h4', ho, Op.app]
    rw [show (aB : ℤ) + (j : ℤ) = ((aB + j : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
  · simp only [h4', ho, Op.app]
    rw [show (aB : ℤ) + (j : ℤ) = ((aB + j : ℕ) : ℤ) by push_cast; ring]
    change (LProg.hget (.var d) _).Fits Z e1 m
    exact ⟨by simp only [Atom.ev, q0, Int.toNat_natCast]; exact hlt, TW5.outs_fits _ _ _ (by simp; omega)⟩

/-! ## Core patch twin -/

theorem patchCore_twin (W npre aG nG aB : ℕ) (gs : List Gt) (bt : List ℕ)
    (hW : 1 ≤ W) (hgl : gs.length = nG) (hn : npre ≤ nG)
    (hbl : bt.length = 3 * W) (hbt : ∀ j, bt.getD j 0 < 2) :
    IsTwin patchCore 13
      (fun xs m => xs = patchEnv13 W npre aG nG aB ∧ HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bt))
      (fun _ _ => encGtL (gs.take npre ++ ptail W bt (gs.drop npre)))
      (fun _ => 2 + npre * (16 + 2) + (2 + (nG - npre) * (30 + 2)))
      (fun _ => patchB W nG) := by
  have hblk_pos : 0 < blk W := by simp only [blk]; omega
  have hblk_le : blk W ≤ 25 * (W + 1) ^ 2 := by
    have : W * (W + 1) / 2 ≤ W * (W + 1) := Nat.div_le_self _ _
    simp only [blk, mulLen]; nlinarith
  have hBZ : ∀ Z, patchB W nG ≤ Z → 25 * (W + 1) ^ 2 + 3 * nG + 30 < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold patchB at hZ; omega))
  let P13 : List ℤ → Mem → Prop := fun xs m =>
    xs = patchEnv13 W npre aG nG aB ∧ HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bt)
  have hS : TW5.Stable P13 := fun _ _ P env ⟨h1, h2, h3⟩ => ⟨h1, TW5.heapAt_run h2 P env, TW5.heapAt_run h3 P env⟩
  -- Loop 1: copy prefix gates
  let f1 : ℕ → List ℤ := fun i => encGt (gs.getD i (.const 0))
  have hb1 : IsTwin copyPreB 14
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 13 ∧ i < npre ∧ P13 xs m)
      (fun ys _ => f1 (ys.getD 13 0).toNat) (fun _ => 16) (fun _ => patchB W nG) := by
    refine TW5.ofFits (by simp [copyPreB, LProg.WS, Atom.WS, TW5.outs]) ?_ ?_ ?_
      (fun _ => by simp [copyPreB, LProg.lmax, Atom.lmax, TW5.outs, patchB])
    · rintro ys m - ⟨xs, i, rfl, -, hi, rfl, hG, -⟩
      have hL : (encGtL gs).length = 3 * gs.length := encGtL_len gs
      have r0 := hG.2 (3 * i) (by omega)
      have r1 := hG.2 (3 * i + 1) (by omega)
      have r2 := hG.2 (3 * i + 2) (by omega)
      have tr := encGtL_triple gs i (by omega)
      simp only [copyPreB, patchEnv13, LProg.run, Atom.ev, Op.app, TW5.outs_run, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil, Int.toNat_natCast, f1]
      have e1 : (aG : ℤ) + 3 * (i : ℤ) = ((aG + 3 * i : ℕ) : ℤ) := by push_cast; ring
      have e2 : ((aG + 3 * i : ℕ) : ℤ) + 1 = ((aG + (3 * i + 1) : ℕ) : ℤ) := by push_cast; ring
      have e3 : ((aG + 3 * i : ℕ) : ℤ) + 2 = ((aG + (3 * i + 2) : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2, e3]
      simp only [Int.toNat_natCast, r0, r1, r2, tr]
    · rintro ys m - -; simp [copyPreB, LProg.work, TW5.outs_work]
    · rintro Z ys m - ⟨xs, i, rfl, -, hi, rfl, hG, -⟩ hB _ hM hbuf _
      have hZ := hBZ Z hB
      have hGl := hG.1; rw [encGtL_len] at hGl
      have hH := hM.2.2.2
      simp only [copyPreB, patchEnv13, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      have e0 : 3 * (i : ℤ) = ((3 * i : ℕ) : ℤ) := by push_cast; ring
      have e1 : (aG : ℤ) + ((3 * i : ℕ) : ℤ) = ((aG + 3 * i : ℕ) : ℤ) := by push_cast; ring
      have e2 : ((aG + 3 * i : ℕ) : ℤ) + 1 = ((aG + 3 * i + 1 : ℕ) : ℤ) := by push_cast; ring
      have e3 : ((aG + 3 * i : ℕ) : ℤ) + 2 = ((aG + 3 * i + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [e0, e1, e2, e3]
      simp only [Int.natAbs_natCast, Int.toNat_natCast]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        TW5.outs_fits _ _ _ (by simp; omega)⟩
  have hL1 := loopG hS npre (.var 1) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [patchEnv13, Atom.ev]) f1 16 (patchB W nG) hb1
  -- Loop 2: patch tail gates
  let f2 : ℕ → List ℤ := fun i => encGt (pgate W bt (gs.drop npre) i)
  have hb2 : IsTwin patchTailB 14
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 13 ∧ i < nG - npre ∧ P13 xs m)
      (fun ys _ => f2 (ys.getD 13 0).toNat) (fun _ => 30) (fun _ => patchB W nG) := by
    refine TW5.ofFits ?_ ?_ ?_ ?_ ?_
    · simp only [patchTailB, LProg.WS, Atom.WS]
      refine ⟨by omega, by omega, by omega, by omega, by omega,
        emitBitAt_ws 16 (.var 14) (by omega) (by simp [Atom.WS]),
        by omega, by omega, by omega, copyTailAt_ws 17 (by omega),
        by omega, by omega, by omega,
        ⟨by simp, by simp, emitBitAt_ws 19 (.var 18) (by omega) (by simp [Atom.WS])⟩,
        by omega, by omega, by omega, copyTailAt_ws 19 (by omega),
        by omega, by omega, by omega,
        ⟨by simp, by simp, emitBitAt_ws 21 (.var 20) (by omega) (by simp [Atom.WS])⟩,
        copyTailAt_ws 20 (by omega)⟩
    · rintro ys m - ⟨xs, i, rfl, -, hi, rfl, hG, hBt⟩
      set o := i % blk W with ho_def
      have hoz : (i : ℤ) % ((blk W : ℕ) : ℤ) = (o : ℤ) := by rw [ho_def]; push_cast; rfl
      have hdrop : (gs.drop npre).getD i (.const 0) = gs.getD (npre + i) (.const 0) := drop_getD _ _ _ _
      simp only [patchTailB, patchEnv13, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, f2, pgate, cIdx, hdrop]
      rw [hoz, ← ho_def]
      by_cases c1 : o < W
      · simp only [c1, Nat.cast_lt, ↓reduceIte]
        exact emitBitAt_run (d := 16) _ rfl aB o (.var 14) bt m rfl rfl hBt (by omega) (hbt o)
      · simp only [c1, Nat.cast_lt, ↓reduceIte, ne_eq, not_true_eq_false]
        by_cases c2 : o < 6 * W
        · have nc2 : ¬ (6 * W ≤ o ∧ o < 7 * W) := by omega
          have nc3 : ¬ (7 * W + mulLen W ≤ o ∧ o < 8 * W + mulLen W) := by omega
          simp only [c2, nc2, nc3, ↓reduceIte, one_ne_zero, not_false_eq_true]
          exact copyTailAt_run (d := 17) _ rfl npre aG i gs m rfl rfl rfl (by omega) hG (by omega)
        · simp only [c2, ↓reduceIte, not_true_eq_false]
          by_cases c3 : o < 7 * W
          · have hc3 : 6 * W ≤ o ∧ o < 7 * W := ⟨by omega, c3⟩
            simp only [c3, hc3, ↓reduceIte, one_ne_zero, not_false_eq_true]
            have hsub : (o : ℤ) - ((5 * W : ℕ) : ℤ) = ((o - 5 * W : ℕ) : ℤ) := by omega
            exact emitBitAt_run (d := 19) _ rfl aB (o - 5 * W) (.var 18) bt m rfl
              (by simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero]; exact hsub)
              hBt (by omega) (hbt _)
          · simp only [c3, and_false, ↓reduceIte, not_true_eq_false]
            by_cases c4 : o < 7 * W + mulLen W
            · have nc4 : ¬ (7 * W + mulLen W ≤ o ∧ o < 8 * W + mulLen W) := by omega
              simp only [nc4, c4, ↓reduceIte, one_ne_zero, not_false_eq_true]
              exact copyTailAt_run (d := 19) _ rfl npre aG i gs m rfl rfl rfl (by omega) hG (by omega)
            · simp only [c4, ↓reduceIte, not_true_eq_false]
              by_cases c5 : o < 8 * W + mulLen W
              · have hc5 : 7 * W + mulLen W ≤ o ∧ o < 8 * W + mulLen W := ⟨by omega, c5⟩
                simp only [hc5, ↓reduceIte, one_ne_zero, not_false_eq_true]
                have hsub : (o : ℤ) - ((5 * W + mulLen W : ℕ) : ℤ) = ((o - 5 * W - mulLen W : ℕ) : ℤ) := by omega
                exact emitBitAt_run (d := 21) _ rfl aB (o - 5 * W - mulLen W) (.var 20) bt m rfl
                  (by simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero]; exact hsub) hBt (by omega) (hbt _)
              · simp only [c5, and_false, ↓reduceIte, not_true_eq_false]
                exact copyTailAt_run (d := 20) _ rfl npre aG i gs m rfl rfl rfl (by omega) hG (by omega)
    · rintro ys m - -
      simp only [patchTailB, LProg.work, copyTailAt_work, emitBitAt_work]
      split_ifs <;> omega
    · rintro Z ys m - ⟨xs, i, rfl, -, hi, rfl, hG, hBt⟩ hB _ hM hbuf _
      have hZ := hBZ Z hB
      have hH := hM.2.2.2
      set o := i % blk W with ho_def
      have ho_lt : o < blk W := Nat.mod_lt i hblk_pos
      have hoz : (i : ℤ) % ((blk W : ℕ) : ℤ) = (o : ℤ) := by rw [ho_def]; push_cast; rfl
      have h1Z : 1 < 2 ^ Z := by omega
      have h01 : ∀ b : Prop, [Decidable b] → (if b then (1 : ℤ) else 0).natAbs < 2 ^ Z := fun b _ => by
        split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega
      simp only [patchTailB, patchEnv13, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      rw [hoz]
      refine ⟨by rw [Int.natAbs_natCast]; omega, h01 _, ?_⟩
      by_cases c1 : o < W
      · simp only [c1, Nat.cast_lt, ↓reduceIte]
        exact emitBitAt_fits (d := 16) _ rfl aB o (.var 14) bt m Z rfl rfl hBt (by omega) hH (by omega)
      · simp only [c1, Nat.cast_lt, ↓reduceIte]
        refine ⟨h01 _, ?_⟩
        by_cases c2 : o < 6 * W
        · simp only [c2, ↓reduceIte]
          exact copyTailAt_fits (d := 17) _ rfl npre aG i gs m Z rfl rfl rfl (by omega) hG (by omega) (by omega) hH (by omega)
        · simp only [c2, ↓reduceIte]
          refine ⟨h01 _, ?_⟩
          by_cases c3 : o < 7 * W
          · simp only [c3, ↓reduceIte]
            have hsub : (o : ℤ) - ((5 * W : ℕ) : ℤ) = ((o - 5 * W : ℕ) : ℤ) := by omega
            refine ⟨by rw [hsub, Int.natAbs_natCast]; omega, ?_⟩
            exact emitBitAt_fits (d := 19) _ rfl aB (o - 5 * W) (.var 18) bt m Z rfl
              (by simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero]; exact hsub) hBt (by omega) hH (by omega)
          · simp only [c3, ↓reduceIte]
            refine ⟨h01 _, ?_⟩
            by_cases c4 : o < 7 * W + mulLen W
            · simp only [c4, ↓reduceIte]
              exact copyTailAt_fits (d := 19) _ rfl npre aG i gs m Z rfl rfl rfl (by omega) hG (by omega) (by omega) hH (by omega)
            · simp only [c4, ↓reduceIte]
              refine ⟨h01 _, ?_⟩
              by_cases c5 : o < 8 * W + mulLen W
              · simp only [c5, ↓reduceIte]
                have hsub : (o : ℤ) - ((5 * W + mulLen W : ℕ) : ℤ) = ((o - 5 * W - mulLen W : ℕ) : ℤ) := by omega
                refine ⟨by rw [hsub, Int.natAbs_natCast]; omega, ?_⟩
                exact emitBitAt_fits (d := 21) _ rfl aB (o - 5 * W - mulLen W) (.var 20) bt m Z rfl
                  (by simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero]; exact hsub) hBt (by omega) hH (by omega)
              · simp only [c5, ↓reduceIte]
                exact copyTailAt_fits (d := 20) _ rfl npre aG i gs m Z rfl rfl rfl (by omega) hG (by omega) (by omega) hH (by omega)
    · intro _
      simp only [patchTailB, LProg.lmax, Atom.lmax, max_le_iff]
      have hB3 : 3 ≤ patchB W nG := by unfold patchB; omega
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega,
        (emitBitAt_lmax _ _ (by simp [Atom.lmax])).trans hB3,
        ⟨by omega, by omega⟩, by omega, (copyTailAt_lmax _).trans hB3,
        ⟨by omega, by omega⟩, by omega,
        ⟨⟨by omega, by omega⟩, (emitBitAt_lmax _ _ (by simp [Atom.lmax])).trans hB3⟩,
        ⟨by omega, by omega⟩, by omega, (copyTailAt_lmax _).trans hB3,
        ⟨by omega, by omega⟩, by omega,
        ⟨⟨by omega, by omega⟩, (emitBitAt_lmax _ _ (by simp [Atom.lmax])).trans hB3⟩,
        (copyTailAt_lmax _).trans hB3⟩
  have hL2 := loopG hS (nG - npre) (.var 5) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [patchEnv13, Atom.ev]) f2 30 (patchB W nG) hb2
  have hseq := TW5.seqS hS hL1 hL2
  refine hseq.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => le_refl _) (fun _ => by simp)
  rw [encGtL_patch_split W bt gs npre (by omega), hgl]

/-! ## Full patch twin -/

theorem patch_twin (W npre aG nG aB : ℕ) (gs : List Gt) (bt : List ℕ)
    (hW : 1 ≤ W) (hgl : gs.length = nG) (hn : npre ≤ nG)
    (hbl : bt.length = 3 * W) (hbt : ∀ j, bt.getD j 0 < 2) :
    IsTwin patchP 5
      (fun xs m => xs = [(W : ℤ), (npre : ℤ), (aG : ℤ), (nG : ℤ), (aB : ℤ)] ∧
        HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bt))
      (fun _ _ => encGtL (gs.take npre ++ ptail W bt (gs.drop npre)))
      (fun _ => 40 * (nG + 1)) (fun _ => patchB W nG) := by
  set ops : List (IBC.Op × Atom × Atom) :=
    [(.sub, .var 3, .var 1), (.add, .var 0, .lit 1), (.mul, .var 0, .var 6), (.div, .var 7, .lit 2),
     (.mul, .var 0, .var 0), (.mul, .lit 5, .var 9), (.add, .var 8, .var 10), (.mul, .lit 14, .var 0),
     (.add, .var 12, .var 11), (.mul, .lit 5, .var 0), (.mul, .lit 6, .var 0), (.mul, .lit 7, .var 0),
     (.add, .var 16, .var 11), (.mul, .lit 8, .var 0), (.add, .var 18, .var 11), (.add, .var 14, .var 11)] with hops
  have hlen : ops.length = 16 := by rw [hops]; rfl
  have hcore := patchCore_twin W npre aG nG aB gs bt hW hgl hn hbl hbt
  have hdiv : ((W : ℤ) * ((W : ℤ) + 1)) / 2 = ((W * (W + 1) / 2 : ℕ) : ℤ) := by
    rw [show (W : ℤ) * ((W : ℤ) + 1) = ((W * (W + 1) : ℕ) : ℤ) by push_cast; ring]; push_cast; rfl
  have hsub : (nG : ℤ) - (npre : ℤ) = ((nG - npre : ℕ) : ℤ) := by omega
  have hargs : argVals ([(W : ℤ), (npre : ℤ), (aG : ℤ), (nG : ℤ), (aB : ℤ)] ++
      chainVals ops [(W : ℤ), (npre : ℤ), (aG : ℤ), (nG : ℤ), (aB : ℤ)])
      [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 13, .var 14, .var 15, .var 16, .var 17, .var 19, .var 20] =
      patchEnv13 W npre aG nG aB := by
    simp only [argVals, chainVals, Atom.ev, Op.app, hops, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil, patchEnv13, hdiv, hsub]
    simp only [blk, mulLen, List.cons.injEq, and_true, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals push_cast; ring
  have hC := TW5.callS (k := 5 + ops.length)
    (pre := fun ys m => ys = [(W : ℤ), (npre : ℤ), (aG : ℤ), (nG : ℤ), (aB : ℤ)] ++
      chainVals ops [(W : ℤ), (npre : ℤ), (aG : ℤ), (nG : ℤ), (aB : ℤ)] ∧
      HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bt))
    hcore [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 13, .var 14, .var 15, .var 16, .var 17, .var 19, .var 20]
    rfl (by rw [hlen]; simp [Atom.WS])
    (by rintro ys m - ⟨rfl, hG, hBt⟩; rw [hargs]; exact ⟨rfl, hG, hBt⟩)
  have hch := chain_twin ops (k := 5)
    (pre := fun xs m => xs = [(W : ℤ), (npre : ℤ), (aG : ℤ), (nG : ℤ), (aB : ℤ)] ∧
      HeapAt m aG (encGtL gs) ∧ HeapAt m aB (encL bt))
    (B := fun _ => patchB W nG) (by rw [hops]; simp [ChainWS, Atom.WS]) hC
    (by rintro xs m - ⟨rfl, hG, hBt⟩; exact ⟨rfl, hG, hBt⟩)
    (by rintro xs m - -; simp [TW5.argsLmax, Atom.lmax])
    (by
      rintro Z xs m - ⟨rfl, -⟩ hBZ _ v hv
      have hcap : 25 * (W + 1) ^ 2 + 3 * nG + 30 < 2 ^ Z :=
        lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold patchB at hBZ; omega))
      have hdiv_le : W * (W + 1) / 2 ≤ W * (W + 1) := Nat.div_le_self _ _
      simp only [chainVals, Atom.ev, Op.app, hops, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false, hdiv, hsub] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | (rw [Int.natAbs_natCast]; nlinarith)
        | (norm_cast; nlinarith))
  refine hch.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => le_refl _)
  rw [hlen]; omega

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
