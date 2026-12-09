/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenChild
import LinearQuerySynthesis.Refined.LevelProg
import LinearQuerySynthesis.Refined.ChainProg

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: stages, levels and the chain of levels

* `stC`: the counted program of one stage (`StageC.stProg`): the phases at `c + nW`, the adapter,
  and the feedback update at `c + oA`; `stC_val`, `stC_cost_le`.
* `lvC`: the counted program of one level (`LevelC.lvProg`): the selection at `c + nZ`, the adapter,
  and the stage at `c + oB`; `lvC_val`, `lvC_cost_le`.
* `chC`: the counted chain of levels (`ChainC.chP`): level `i`, the adapter `adCh`, and the chain
  below, shifted by the offsets of `ChainC.seqProg`; `chC_val`, `chC_cost_le`.

Every environment and offset is an argument; the hypotheses say that they hold the intended
numbers.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Exec SLC SLC.WExp Gen RT XC

namespace LvT

/-! ### The adapter of a stage -/

abbrev kN : NE := .prm 0
abbrev sN : NE := .prm 1
abbrev nZN : NE := .prm 2
abbrev KN : NE := .prm 3
abbrev nWN : NE := .prm 4
def ksN : NE := .add kN sN
def xIN (j t r : NE) : NE :=
  .add (.add (.add nZN sN) (.mul sN KN)) (.add (.mul j (.mul (.lit 2) (.add KN (.lit 1)))) (.add (.mul (.lit 2) t) r))

/-- The adapter of a stage: the matrix words, then the diagonal phases. -/
def stAdX : XP :=
  let p : NE := .lv 0
  let p1 : NE := .sub p nWN
  let p2 : NE := .sub (.sub p nWN) (.mul sN sN)
  .ofFn (.add (.mul (.lit 2) (.mul ksN ksN)) (.mul (.lit 2) (.mul sN sN))) <|
    .ite .lt p nWN (.e (.var p)) <|
    .ite .lt p (.add nWN (.mul sN sN))
      (.ite .eq (.div p1 sN) (.mod p1 sN) (.e (.var (.add nWN (xIN (.div p1 sN) KN (.lit 0)))))
        (.e (.cst (SelT.zc 0)))) <|
    .ite .eq (.div p2 sN) (.mod p2 sN) (.e (.var (.add nWN (xIN (.div p2 sN) KN (.lit 1)))))
      (.e (.cst (SelT.zc 0)))

/-- The environment fits the adapter of a stage. -/
structure StAdOK (k s nZ K : ℕ) (E : Env) : Prop where
  hk : E.en 0 = k
  hs : E.en 1 = s
  hnZ : E.en 2 = nZ
  hK : E.en 3 = K
  hnW : E.en 4 = StageC.nW k s

theorem stAdX_eval {k s nZ K : ℕ} {E : Env} (hE : StAdOK k s nZ K E) :
    stAdX.eval E [] = List.ofFn (fun p : Fin (ChildC.nI k s) => StageC.adEnt k s nZ K p) := by
  simp only [stAdX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq, ksN, xIN,
    List.getD_cons_zero, List.nil_append, hE.hk, hE.hs, hE.hnZ, hE.hK, hE.hnW, SelT.zc, Nat.cast_zero]
  refine range_map_eq_ofFn fun p => ?_
  simp only [StageC.adEnt, PhaseC.xI]

/-! ### The adapter of a level -/

/-- The adapter of a level: the permuted matrix words, then the grid words. -/
def lvAdX : XP :=
  .ofFn (.add (.prm 0) (.prm 1)) (.ite .lt (.lv 0) (.prm 0)
    (.e (.var (.add (.add (.prm 1) (.prm 2)) (.lv 0)))) (.e (.var (.sub (.lv 0) (.prm 0)))))

/-- The environment fits the adapter of a level. -/
structure LvAdOK (k s nZ : ℕ) (E : Env) : Prop where
  hnW : E.en 0 = StageC.nW k s
  hnZ : E.en 1 = nZ
  hoO : E.en 2 = SelC.oO k s

theorem lvAdX_eval {k s nZ : ℕ} {E : Env} (hE : LvAdOK k s nZ E) :
    lvAdX.eval E [] = List.ofFn (fun p : Fin (StageC.nIn0 k s nZ) => LevelC.adEnt k s nZ p) := by
  simp only [lvAdX, XP.eval, XT.eval, RE.eval, NE.eval, Cmp.sel_lt, List.getD_cons_zero,
    List.nil_append, hE.hnW, hE.hnZ, hE.hoO]
  exact range_map_eq_ofFn fun p => rfl

/-! ### The adapter of the chain -/

/-- The adapter `adapt (inCh i) (adCh i)`: the grid words of the levels below, then the child words
of level `i + 1`. -/
def chAdX : XP :=
  .ofFn (.prm 0) (.e (.var (.ite .lt (.lv 0) (.prm 1) (.lv 0)
    (.add (.prm 1) (.add (.prm 2) (.add (.prm 3) (.add (.prm 4) (.sub (.lv 0) (.prm 1)))))))))

/-- The environment fits the adapter of the chain below level `i + 1`. -/
structure ChAdOK (L m d₀ : ℕ) (s : ℕ → ℕ) (i : ℕ) (E : Env) : Prop where
  hn : E.en 0 = ChainC.inCh L m d₀ s i
  hsh : E.en 1 = i * (1 + L * m)
  hoB : E.en 2 = LevelC.oB (dimR d₀ s i) (s (i + 1)) (1 + L * m)
  hoA : E.en 3 = StageC.oA (dimR d₀ s i) (s (i + 1)) (1 + L * m) (estar L)
  hoF : E.en 4 = ChildC.oF (dimR d₀ s i) (s (i + 1))

theorem chAdX_eval {L m d₀ : ℕ} {s : ℕ → ℕ} {i : ℕ} {E : Env} (hE : ChAdOK L m d₀ s i E) :
    chAdX.eval E [] = ChainC.adapt (ChainC.inCh L m d₀ s i) (ChainC.adCh L m d₀ s i) := by
  simp only [chAdX, XP.eval, XT.eval, RE.eval, NE.eval, Cmp.sel_lt, List.getD_cons_zero,
    List.nil_append, hE.hn, hE.hsh, hE.hoB, hE.hoA, hE.hoF, ChainC.adapt]
  exact range_map_eq_ofFn fun p => rfl

/-! ### The counted stage -/

/-- The environments and offsets of one stage. -/
structure StEnvs where
  Eph : Env
  Ead : Env
  Ech : Env
  Ecl : Env
  nW : ℕ
  oA : ℕ
  oG : ℕ

/-- **The counted program of one stage**, shifted by `c`. -/
def stC (S : StEnvs) (c : ℕ) : Cnt (List XE) := do
  let c1 ← addN c S.nW
  let P ← PhT.phX.evalC S.Eph c1 []
  let A ← stAdX.evalC S.Ead c []
  let c2 ← addN c S.oA
  let X ← ChT.childC S.Ech S.Ecl S.oG c2
  pure (P ++ (A ++ X))

/-- The environments and offsets of a stage hold the intended numbers. -/
structure StOK (k s nZ K q : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (e f b w : ℕ) (S : StEnvs) : Prop where
  ph : PhT.PhOK nZ s K q a wr wi S.Eph
  ad : StAdOK k s nZ K S.Ead
  ch : ChT.ChildOK k s e q f b S.Ech
  cl : CholT.CholOK s k f w S.Ecl
  hnW : S.nW = StageC.nW k s
  hoA : S.oA = StageC.oA k s nZ K
  hoG : S.oG = ChildC.oG k s

theorem stC_val {k s nZ K q : ℕ} {a : ℕ → ℕ → ℕ} {wr wi : ℤ} {e f b w : ℕ} {S : StEnvs}
    (h : StOK k s nZ K q a wr wi e f b w S) (c : ℕ) :
    (stC S c).val = (StageC.stProg k s nZ K q a wr wi e f b w).map (XE.shift c) := by
  simp only [stC, val_bind, val_pure, addN_val, XP.evalC_val, PhT.phX_eval h.ph, stAdX_eval h.ad, h.hnW,
    h.hoA, h.hoG, ChT.childC_val h.ch h.cl, StageC.stProg, List.map_append, map_xshift_shift,
    Nat.add_comm c]

/-! ### The counted level -/

/-- The environments and offsets of one level. -/
structure LvEnvs where
  Esel : Env
  Elad : Env
  st : StEnvs
  nZ : ℕ
  oB : ℕ

/-- **The counted program of one level**, shifted by `c`. -/
def lvC (V : LvEnvs) (c : ℕ) : Cnt (List XE) := do
  let c1 ← addN c V.nZ
  let S ← SelT.selX.evalC V.Esel c1 []
  let A ← lvAdX.evalC V.Elad c []
  let c2 ← addN c V.oB
  let T ← stC V.st c2
  pure (S ++ (A ++ T))

/-- The environments and offsets of a level hold the intended numbers. -/
structure LvOK (k s nZ e bs bm W B K q : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (f b w : ℕ) (V : LvEnvs) :
    Prop where
  sel : SelT.SelOK k s e bs bm W B V.Esel
  ad : LvAdOK k s nZ V.Elad
  st : StOK k s nZ K q a wr wi e f b w V.st
  hnZ : V.nZ = nZ
  hoB : V.oB = LevelC.oB k s nZ

theorem lvC_val {k s nZ e bs bm W B K q : ℕ} {a : ℕ → ℕ → ℕ} {wr wi : ℤ} {f b w : ℕ} {V : LvEnvs}
    (h : LvOK k s nZ e bs bm W B K q a wr wi f b w V) (c : ℕ) :
    (lvC V c).val = (LevelC.lvProg k s nZ (SelC.selProg k s e bs bm W B)
      (StageC.stProg k s nZ K q a wr wi e f b w)).map (XE.shift c) := by
  simp only [lvC, val_bind, val_pure, addN_val, XP.evalC_val, SelT.selX_eval h.sel, lvAdX_eval h.ad,
    h.hnZ, h.hoB, stC_val h.st, LevelC.lvProg, List.map_append, map_xshift_shift, Nat.add_comm c]

/-! ### The counted chain -/

/-- The environments and offsets of the chain: level `i`, the adapter below it, the shift
`i (1 + L m)` of level `i`, the numbers `inCh i` of inputs and the lengths of the programs of the
levels. -/
structure ChEnvs where
  lv : ℕ → LvEnvs
  Ead : ℕ → Env
  sh : ℕ → ℕ
  inC : ℕ → ℕ
  len : ℕ → ℕ

/-- **The counted chain** of the levels `i, …, 1`, shifted by `c`. -/
def chC (C : ChEnvs) : ℕ → ℕ → Cnt (List XE)
  | 0, _ => pure []
  | i + 1, c => do
    let c1 ← addN c (C.sh i)
    let A ← lvC (C.lv i) c1
    let D ← chAdX.evalC (C.Ead i) c []
    let c2 ← addN c (C.inC (i + 1))
    let c3 ← addN c2 (C.len i)
    let B ← chC C i c3
    pure (A ++ (D ++ B))

theorem chC_val {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {L m d₀ W Dτ : ℕ} {s : ℕ → ℕ}
    {Kf : (s : ℕ) → Bin.Code 𝔽 s m} {eS : ℕ → ℕ} {C : ChEnvs} :
    ∀ i, (∀ l < i, ∀ c, (lvC (C.lv l) c).val = (ChainC.PL L m d₀ W Dτ s Kf eS l).map (XE.shift c)) →
      (∀ l < i, ChAdOK L m d₀ s l (C.Ead l)) → (∀ l < i, C.sh l = l * (1 + L * m)) →
      (∀ l < i, C.inC (l + 1) = ChainC.inCh L m d₀ s (l + 1)) →
      (∀ l < i, C.len l = (ChainC.PL L m d₀ W Dτ s Kf eS l).length) →
      ∀ c, (chC C i c).val = (ChainC.chP L m d₀ W Dτ s Kf eS i).map (XE.shift c)
  | 0, _, _, _, _, _, c => by simp [chC, ChainC.chP]
  | i + 1, hlv, had, hsh, hin, hlen, c => by
    have ih := chC_val i (fun l hl => hlv l (by omega)) (fun l hl => had l (by omega))
      (fun l hl => hsh l (by omega)) (fun l hl => hin l (by omega)) (fun l hl => hlen l (by omega))
    simp only [chC, val_bind, val_pure, addN_val, XP.evalC_val, hlv i (by omega), chAdX_eval (had i (by omega)),
      hsh i (by omega), hin i (by omega), hlen i (by omega), ih, ChainC.chP, ChainC.seqProg, List.map_append,
      map_xshift_shift, List.length_map, Nat.add_comm c, Nat.add_assoc]

/-! ### The costs -/

theorem stAdX_cdA : stAdX.cdA [] = (47, 3) := by decide
theorem lvAdX_cdA : lvAdX.cdA [] = (4, 1) := by decide
theorem chAdX_cdA : chAdX.cdA [] = (5, 1) := by decide

theorem stAdX_ob_le (E : Env) : stAdX.ob E [] ≤ 200 * (E.en 0 + E.en 1 + 1) ^ 2 := by
  have h : stAdX.ob E [] = 7 + 200 * (E.en 0 * E.en 1) + 100 * E.en 0 ^ 2 + 200 * E.en 1 ^ 2 := by
    simp only [stAdX, ksN, xIN, SelT.zc, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
    ring
  rw [h]
  generalize E.en 0 = k
  generalize E.en 1 = s
  nlinarith [Nat.zero_le (k * s), Nat.zero_le k, Nat.zero_le s]

theorem lvAdX_ob (E : Env) : lvAdX.ob E [] = 1 + 7 * E.en 0 + 7 * E.en 1 := by
  simp only [lvAdX, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb]
  ring

theorem chAdX_ob (E : Env) : chAdX.ob E [] = 8 * E.en 0 := by
  simp only [chAdX, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb]
  ring

/-- The operations charged to one stage. -/
def stOps (S : StEnvs) : ℕ :=
  1239 * ((S.Eph.en 1 + 1) * (S.Eph.en 0 + S.Eph.en 2 + 1)) + 200 * (S.Ead.en 0 + S.Ead.en 1 + 1) ^ 2 +
    (1256 * (S.Ech.en 0 + S.Ech.en 1 + 1) ^ 3 +
      30000 * ((S.Ecl.en 0 + 1) ^ 2 * (S.Ecl.en 4 + S.Ecl.en 1 + 1)) + 1) + 2

/-- The environments of a stage are bounded by `M`, and its offsets at `c` are below `2^Z`. -/
structure StFit (S : StEnvs) (c M Z : ℕ) : Prop where
  bph : EnvB S.Eph M
  bad : EnvB S.Ead M
  bch : EnvB S.Ech M
  bcl : EnvB S.Ecl M
  tph : S.Eph.TabOK
  tad : S.Ead.TabOK
  tch : S.Ech.TabOK
  tcl : S.Ecl.TabOK
  hnW : c + S.nW < 2 ^ Z
  hoG : c + S.oA + S.oG < 2 ^ Z

theorem stC_cost_le {S : StEnvs} {c M Z : ℕ} (hM : 1 ≤ M) (hZ : 1 ≤ Z) (hf : StFit S c M Z)
    (h : 431 * M ^ 3 < 2 ^ Z) : (stC S c).cost ≤ stOps S * cB Z := by
  have hM3 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  have hc : c < 2 ^ Z := by have := hf.hnW; omega
  have hW : S.nW < 2 ^ Z := by have := hf.hnW; omega
  have hA : S.oA < 2 ^ Z := by have := hf.hoG; omega
  have hcA : c + S.oA < 2 ^ Z := by have := hf.hoG; omega
  have h1 := PhT.phX_cost_le hM hf.bph hf.tph hZ hf.hnW (by omega)
  have h2 := XP.cost_le_of_cdA stAdX hM hf.bad hf.tad hZ hc
    (by rw [stAdX_cdA]; show 47 * M ^ 3 < 2 ^ Z; omega)
  have h2' := Nat.mul_le_mul_right (cB Z) (stAdX_ob_le S.Ead)
  have h3 := ChT.childC_cost_le hM hf.bch hf.bcl hf.tch hf.tcl hZ hf.hoG h
  have a1 := cN_le_cB hc hW
  have a2 := cN_le_cB hc hA
  simp only [stC, cost_bind, cost_pure, add_zero, addN_cost, addN_val]
  unfold stOps
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

/-- The operations charged to one level. -/
def lvOps (V : LvEnvs) : ℕ :=
  11285 * (V.Esel.en 0 + V.Esel.en 1 + 1) ^ 3 + (1 + 7 * V.Elad.en 0 + 7 * V.Elad.en 1) + stOps V.st + 2

/-- The environments of a level are bounded by `M`, and its offsets at `c` are below `2^Z`. -/
structure LvFit (V : LvEnvs) (c M Z : ℕ) : Prop where
  bsel : EnvB V.Esel M
  bad : EnvB V.Elad M
  tsel : V.Esel.TabOK
  tad : V.Elad.TabOK
  hnZ : c + V.nZ < 2 ^ Z
  hoB : c + V.oB < 2 ^ Z
  st : StFit V.st (c + V.oB) M Z

theorem lvC_cost_le {V : LvEnvs} {c M Z : ℕ} (hM : 1 ≤ M) (hZ : 1 ≤ Z) (hf : LvFit V c M Z)
    (h : 431 * M ^ 3 < 2 ^ Z) : (lvC V c).cost ≤ lvOps V * cB Z := by
  have hM3 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  have hc : c < 2 ^ Z := by have := hf.hnZ; omega
  have hz : V.nZ < 2 ^ Z := by have := hf.hnZ; omega
  have hb : V.oB < 2 ^ Z := by have := hf.hoB; omega
  have h1 := SelT.selX_cost_le hM hf.bsel hf.tsel hZ hf.hnZ (by omega)
  have h2 := XP.cost_le_of_cdA lvAdX hM hf.bad hf.tad hZ hc
    (by rw [lvAdX_cdA]; show 4 * M ^ 1 < 2 ^ Z; rw [pow_one]
        have := Nat.le_self_pow (by norm_num : 3 ≠ 0) M; omega)
  rw [lvAdX_ob] at h2
  have h3 := stC_cost_le hM hZ hf.st h
  have a1 := cN_le_cB hc hz
  have a2 := cN_le_cB hc hb
  simp only [lvC, cost_bind, cost_pure, add_zero, addN_cost, addN_val]
  unfold lvOps
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

/-- The environments of the chain below `i` are bounded by `M`, and its offsets at `c` below
`2^Z`. -/
def ChFit (C : ChEnvs) (M Z : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | i + 1, c => LvFit (C.lv i) (c + C.sh i) M Z ∧ EnvB (C.Ead i) M ∧ (C.Ead i).TabOK ∧
      c + C.sh i < 2 ^ Z ∧ c + C.inC (i + 1) + C.len i < 2 ^ Z ∧
      ChFit C M Z i (c + C.inC (i + 1) + C.len i)

/-- The operations charged to the chain below `i`. -/
def chOps (C : ChEnvs) : ℕ → ℕ
  | 0 => 0
  | i + 1 => lvOps (C.lv i) + 8 * (C.Ead i).en 0 + 3 + chOps C i

theorem chC_cost_le {C : ChEnvs} {M Z : ℕ} (hM : 1 ≤ M) (hZ : 1 ≤ Z) (h : 431 * M ^ 3 < 2 ^ Z) :
    ∀ i c, ChFit C M Z i c → (chC C i c).cost ≤ chOps C i * cB Z
  | 0, c, _ => by simp [chC, chOps]
  | i + 1, c, hf => by
    obtain ⟨hl, hb, ht, hsh, hc3, hrest⟩ := hf
    have hc : c < 2 ^ Z := by omega
    have hs : C.sh i < 2 ^ Z := by omega
    have hi : C.inC (i + 1) < 2 ^ Z := by omega
    have hci : c + C.inC (i + 1) < 2 ^ Z := by omega
    have hn : C.len i < 2 ^ Z := by omega
    have h1 := lvC_cost_le hM hZ hl h
    have h2 := XP.cost_le_of_cdA chAdX hM hb ht hZ hc
      (by rw [chAdX_cdA]; show 5 * M ^ 1 < 2 ^ Z; rw [pow_one]
          have := Nat.le_self_pow (by norm_num : 3 ≠ 0) M; omega)
    rw [chAdX_ob] at h2
    have h3 := chC_cost_le hM hZ h i _ hrest
    have a1 := cN_le_cB hc hs
    have a2 := cN_le_cB hc hi
    have a3 := cN_le_cB hci hn
    simp only [chC, cost_bind, cost_pure, add_zero, addN_cost, addN_val]
    unfold chOps
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega

end LvT

end GenS

end Refined

end LinearQuerySynthesis
