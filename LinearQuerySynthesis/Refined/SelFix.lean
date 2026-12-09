/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.SelProg

set_option autoImplicit false

/-!
# The values of the selection program

* `selCopy`, `stAt u`: the selection copy and the state of the scan after `u` rows;
  `stAt_succ`.
* `RrT`, `RiT`, `YrT`, `YiT`, `accT`: the numerators of the stored inverse, of the copy, and the
  acceptance bit of step `u`; `rnum_stAt`, `ynum_row`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace SelC

open SLC XC Exec Exec.OnePass

section Scan

variable {k s : ℕ}

theorem allRows_length : (allRows k s).length = k + s := by simp [allRows]

theorem allRows_getElem {u : ℕ} (hu : u < (allRows k s).length) :
    (allRows k s)[u] = ChildC.toIx u (by rwa [allRows_length] at hu) := by
  unfold ChildC.toIx
  by_cases h : u < k
  · simp only [h, ↓reduceDIte]
    simp [allRows, h]
  · simp only [h, ↓reduceDIte]
    simp [allRows, List.getElem_append, h]

variable (k s)

/-- The selection copy `(7/8) rnd_{bs}(V'_{:,S})`. -/
def selCopy (bs : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    Matrix (Fin k ⊕ Fin s) (Fin s) QC :=
  QC.ofQ (7 / 8) • rndM bs (V'.submatrix id Sum.inr)

/-- The state of the scan after the first `u` rows. -/
def stAt (bs b : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (u : ℕ) :
    OPState (Fin k ⊕ Fin s) s :=
  opScan b (selCopy k s bs V') ((allRows k s).take u)

variable {k s}

theorem stAt_succ {bs b : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {u : ℕ}
    (hu : u < k + s) :
    stAt k s bs b V' (u + 1) = opStep b (selCopy k s bs V') (stAt k s bs b V' u) (ChildC.toIx u hu) := by
  have hl : u < (allRows k s).length := by rw [allRows_length]; exact hu
  rw [stAt, stAt, List.take_succ_eq_append_getElem hl, opScan, List.foldl_append, allRows_getElem hl]
  rfl

theorem onePassCopy_eq (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    onePassCopy V' = selCopy k s (onePassSelBits (k + s)) V' := rfl

end Scan

section Truth

variable (k s e bs b : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (vr vi : ℕ → ℕ → ℤ)

/-- The numerators of the stored inverse after `u` rows, at scale `2^b`. -/
def RrT (u a j : ℕ) : ℤ :=
  if h : a < s ∧ j < s then numQ b ((stAt k s bs b V' u).R ⟨a, h.1⟩ ⟨j, h.2⟩).re else 0
def RiT (u a j : ℕ) : ℤ :=
  if h : a < s ∧ j < s then numQ b ((stAt k s bs b V' u).R ⟨a, h.1⟩ ⟨j, h.2⟩).im else 0

/-- The numerators of the selection copy of row `u`, at scale `2^{bs+3}`. -/
def YrT (u j : ℕ) : ℤ := 7 * (vr u (k + j) * 2 ^ bs / 2 ^ e)
def YiT (u j : ℕ) : ℤ := 7 * (vi u (k + j) * 2 ^ bs / 2 ^ e)

/-- The acceptance bit of step `u`. -/
def accT (u : ℕ) : ℤ :=
  if 0 ≤ xaN s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u)
    (YiT k e bs vi u) then 1 else 0

end Truth

section TruthLemmas

variable {k s e bs b : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

theorem rnum_stAt (u : ℕ) : RNum s b (stAt k s bs b V' u).R (RrT k s bs b V' u) (RiT k s bs b V' u) := by
  intro a j
  obtain ⟨m, n, hm, hn⟩ := opScan_onGrid b (selCopy k s bs V') ((allRows k s).take u) a j
  have hp : (2 : ℚ) ^ b ≠ 0 := by positivity
  have hm' : numQ b ((stAt k s bs b V' u).R a j).re = m := by
    rw [stAt, hm]; exact StageC.numQ_div b m
  have hn' : numQ b ((stAt k s bs b V' u).R a j).im = n := by
    rw [stAt, hn]; exact StageC.numQ_div b n
  simp only [RrT, RiT, dite_eq_left (show (a : ℕ) < s ∧ (j : ℕ) < s from ⟨a.2, j.2⟩), Fin.eta,
    hm', hn']
  exact QC.ext hm hn

/-- The row of the selection copy has the numerators `YrT`, `YiT` at scale `2^{bs+3}`. -/
theorem ynum_row (hV : ChildC.VNum (k := k) e V' vr vi) {u : ℕ} (hu : u < k + s) :
    YNum s (bs + 3) (qrow (selCopy k s bs V') (ChildC.toIx u hu)) (YrT k e bs vr u)
      (YiT k e bs vi u) := by
  intro j
  have hix : ChildC.ix (ChildC.toIx u hu) = u := ChildC.ix_toIx u hu
  have hy : ChildC.ix (Sum.inr j : Fin k ⊕ Fin s) = k + j := rfl
  have hp : (2 : ℚ) ^ bs ≠ 0 := by positivity
  have he : (2 : ℚ) ^ e ≠ 0 := by positivity
  have key : ∀ n : ℤ, (7 / 8 : ℚ) * rndQ bs ((n : ℚ) / 2 ^ e) =
      ((7 * (n * 2 ^ bs / 2 ^ e) : ℤ) : ℚ) / 2 ^ (bs + 3) := by
    intro n
    rw [rndQ, show (n : ℚ) / 2 ^ e * 2 ^ bs = ((n * 2 ^ bs : ℤ) : ℚ) / ((2 ^ e : ℕ) : ℚ) by
      push_cast; ring]
    rw [Rat.floor_intCast_div_natCast]
    push_cast
    rw [pow_add]; field_simp; ring
  simp only [qrow, selCopy, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, rndM,
    Matrix.submatrix_apply, id, rndC, QC.ofQ_mul]
  rw [hV (ChildC.toIx u hu) (Sum.inr j), hix, hy]
  exact QC.ext (key (vr u (k + j))) (key (vi u (k + j)))

end TruthLemmas

/-! ### The values of the program -/

section Values

variable (k s e bs b B : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (vr vi : ℕ → ℕ → ℤ)

/-- The denominator of step `u`. -/
def dU (u : ℕ) : ℤ :=
  dN s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)
    (accT k s e bs b V' vr vi u)

def pU (u lo hi : ℕ) : ℤ :=
  pN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) lo hi

def qU (u lo hi : ℕ) : ℤ :=
  qiN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) lo hi

/-- The values of the pair `(a, j)` of step `u`. -/
def pairV (u a j t : ℕ) : ℤ :=
  if t = 0 then pU k s e bs b V' vr vi u (min a j) (max a j)
  else if t = 1 then qU k s e bs b V' vr vi u (min a j) (max a j)
  else if t = 2 then
    B * dU k s e bs b V' vr vi u - (1 - 16 * accT k s e bs b V' vr vi u) *
      pU k s e bs b V' vr vi u (min a j) (max a j)
  else if t = 3 then
    (B * dU k s e bs b V' vr vi u - (1 - 16 * accT k s e bs b V' vr vi u) *
      pU k s e bs b V' vr vi u (min a j) (max a j)) / dU k s e bs b V' vr vi u
  else if t = 4 then
    B * dU k s e bs b V' vr vi u - (1 - 16 * accT k s e bs b V' vr vi u) *
      qU k s e bs b V' vr vi u (min a j) (max a j)
  else if t = 5 then
    (B * dU k s e bs b V' vr vi u - (1 - 16 * accT k s e bs b V' vr vi u) *
      qU k s e bs b V' vr vi u (min a j) (max a j)) / dU k s e bs b V' vr vi u
  else if t = 6 then RrT k s bs b V' (u + 1) a j
  else RiT k s bs b V' (u + 1) a j

/-- The values of step `u` at slot `q`. -/
def stepV (u q : ℕ) : ℤ :=
  if q < s then vrN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) q
  else if q < 2 * s then
    viN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) (q - s)
  else if q < 3 * s then
    prN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) (q - 2 * s)
  else if q < 4 * s then
    piN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) (q - 3 * s)
  else if q = 4 * s then
    lN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)
  else if q = 4 * s + 1 then
    qN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)
  else if q = 4 * s + 2 then
    xaN s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)
  else if q = 4 * s + 3 then accT k s e bs b V' vr vi u
  else if q = 4 * s + 4 then 1 - 16 * accT k s e bs b V' vr vi u
  else if q = 4 * s + 5 then dU k s e bs b V' vr vi u
  else pairV k s e bs b B V' vr vi u ((q - (4 * s + 6)) / 8 / s) ((q - (4 * s + 6)) / 8 % s)
    ((q - (4 * s + 6)) % 8)

/-- The counts. -/
def CT (u : ℕ) : ℤ := ∑ v ∈ Finset.range u, accT k s e bs b V' vr vi v
def ltT (u : ℕ) : ℤ := if CT k s e bs b V' vr vi u < s then 1 else 0
def selT (u : ℕ) : ℤ := accT k s e bs b V' vr vi u * ltT k s e bs b V' vr vi u
def ST (u : ℕ) : ℤ := ∑ v ∈ Finset.range u, selT k s e bs b V' vr vi v
def posT (u : ℕ) : ℤ :=
  selT k s e bs b V' vr vi u * (k + ST k s e bs b V' vr vi u) +
    (1 - selT k s e bs b V' vr vi u) * (u - ST k s e bs b V' vr vi u)

def cntV (u t : ℕ) : ℤ :=
  if t = 0 then CT k s e bs b V' vr vi u
  else if t = 1 then ltT k s e bs b V' vr vi u
  else if t = 2 then selT k s e bs b V' vr vi u
  else if t = 3 then ST k s e bs b V' vr vi u
  else posT k s e bs b V' vr vi u

def indV (p u : ℕ) : ℤ := if posT k s e bs b V' vr vi u = p then 1 else 0

def outV (q : ℕ) : ℤ :=
  if q < (k + s) * (k + s) then
    ∑ u ∈ Finset.range (k + s), indV k s e bs b V' vr vi (q / (k + s)) u * vr u (q % (k + s))
  else
    ∑ u ∈ Finset.range (k + s), indV k s e bs b V' vr vi ((q - (k + s) * (k + s)) / (k + s)) u *
      vi u ((q - (k + s) * (k + s)) % (k + s))

def yV (p : ℕ) : ℤ :=
  if p < (k + s) * s then YrT k e bs vr (p / s) (p % s)
  else YiT k e bs vi ((p - (k + s) * s) / s) ((p - (k + s) * s) % s)

def r0V (p : ℕ) : ℤ := if p < s * s then (if p / s = p % s then 16 * 2 ^ b else 0) else 0

/-- **The values of the selection program.** -/
def selV (u : ℕ) : ℤ :=
  if u < StageC.nW k s then ChildC.inpC k s vr vi (fun _ _ => 0) (fun _ _ => 0) u
  else if u < oR0 k s then yV k s e bs vr vi (u - StageC.nW k s)
  else if u < oS k s then r0V s b (u - oR0 k s)
  else if u < oC k s then stepV k s e bs b B V' vr vi ((u - oS k s) / SS s) ((u - oS k s) % SS s)
  else if u < oI k s then cntV k s e bs b V' vr vi ((u - oC k s) / 5) ((u - oC k s) % 5)
  else if u < oO k s then indV k s e bs b V' vr vi ((u - oI k s) / (k + s)) ((u - oI k s) % (k + s))
  else outV k s e bs b V' vr vi (u - oO k s)

end Values

/-! ### Reading the values -/

section Lookup

variable {k s e bs b B : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

theorem nW_eq : StageC.nW k s = 2 * ((k + s) * (k + s)) := rfl

theorem selV_vr {x y : ℕ} (hx : x < k + s) (hy : y < k + s) :
    selV k s e bs b B V' vr vi (ChildC.vrI k s x y) = vr x y := by
  have h1 := CholC.lt_block hx hy
  have hn : ChildC.vrI k s x y < StageC.nW k s := by unfold ChildC.vrI StageC.nW; omega
  rw [selV, ite_eq_left hn, ChildC.inpC, ChildC.vrI, ite_eq_left h1, (CholC.div_mod_block hy).1,
    (CholC.div_mod_block hy).2]

theorem selV_vi {x y : ℕ} (hx : x < k + s) (hy : y < k + s) :
    selV k s e bs b B V' vr vi (ChildC.viI k s x y) = vi x y := by
  have h1 := CholC.lt_block hx hy
  have hn : ChildC.viI k s x y < StageC.nW k s := by unfold ChildC.viI StageC.nW; omega
  rw [selV, ite_eq_left hn, ChildC.inpC, ChildC.viI, ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, (CholC.div_mod_block hy).1, (CholC.div_mod_block hy).2]

theorem selV_yr {u j : ℕ} (hu : u < k + s) (hj : j < s) :
    selV k s e bs b B V' vr vi (yrI k s u j) = YrT k e bs vr u j := by
  have h1 := CholC.lt_block hu hj
  rw [selV, ite_eq_right (by unfold yrI oY; omega), ite_eq_left (by unfold yrI oR0 oY; omega),
    show yrI k s u j - StageC.nW k s = u * s + j by unfold yrI oY; omega, yV, ite_eq_left h1,
    (CholC.div_mod_block hj).1, (CholC.div_mod_block hj).2]

theorem selV_yi {u j : ℕ} (hu : u < k + s) (hj : j < s) :
    selV k s e bs b B V' vr vi (yiI k s u j) = YiT k e bs vi u j := by
  have h1 := CholC.lt_block hu hj
  rw [selV, ite_eq_right (by unfold yiI oY; omega), ite_eq_left (by unfold yiI oR0 oY; omega),
    show yiI k s u j - StageC.nW k s = (k + s) * s + (u * s + j) by unfold yiI oY; omega, yV,
    ite_eq_right (by omega), Nat.add_sub_cancel_left, (CholC.div_mod_block hj).1,
    (CholC.div_mod_block hj).2]

theorem selV_r0r {a j : ℕ} (ha : a < s) (hj : j < s) :
    selV k s e bs b B V' vr vi (r0rI k s a j) = if a = j then 16 * 2 ^ b else 0 := by
  have h1 := CholC.lt_block ha hj
  rw [selV, ite_eq_right (by unfold r0rI oR0 oY; omega), ite_eq_right (by unfold r0rI; omega),
    ite_eq_left (by unfold r0rI oS; omega), show r0rI k s a j - oR0 k s = a * s + j by
      unfold r0rI; omega, r0V, ite_eq_left h1, (CholC.div_mod_block hj).1,
    (CholC.div_mod_block hj).2]

theorem selV_r0i {a j : ℕ} (ha : a < s) (hj : j < s) :
    selV k s e bs b B V' vr vi (r0iI k s a j) = 0 := by
  have h1 := CholC.lt_block ha hj
  rw [selV, ite_eq_right (by unfold r0iI oR0 oY; omega), ite_eq_right (by unfold r0iI; omega),
    ite_eq_left (by unfold r0iI oS; omega), r0V, ite_eq_right (by unfold r0iI; omega)]

theorem selV_step {u q : ℕ} (hu : u < k + s) (hq : q < SS s) :
    selV k s e bs b B V' vr vi (stB k s u + q) = stepV k s e bs b B V' vr vi u q := by
  have h1 := CholC.lt_block hu hq
  have h0 := oS_le_stB (k := k) (s := s) u
  rw [selV, ite_eq_right (by unfold oS oR0 oY at h0; omega),
    ite_eq_right (by unfold oS at h0; omega), ite_eq_right (by omega),
    ite_eq_left (by unfold stB oC; omega),
    show stB k s u + q - oS k s = u * SS s + q by unfold stB; omega,
    (CholC.div_mod_block hq).1, (CholC.div_mod_block hq).2]

theorem oC_le_cI (u : ℕ) : oC k s ≤ cI k s u := by unfold cI; omega

theorem selV_cnt {u t : ℕ} (hu : u < k + s) (ht : t < 5) :
    selV k s e bs b B V' vr vi (oC k s + (u * 5 + t)) = cntV k s e bs b V' vr vi u t := by
  have h1 := CholC.lt_block hu ht
  rw [selV, ite_eq_right (by unfold oC oS oR0 oY; omega), ite_eq_right (by unfold oC oS; omega),
    ite_eq_right (by unfold oC; omega), ite_eq_right (by omega),
    ite_eq_left (by unfold oI; omega), Nat.add_sub_cancel_left,
    (CholC.div_mod_block ht).1, (CholC.div_mod_block ht).2]

theorem selV_ind {p u : ℕ} (hp : p < k + s) (hu : u < k + s) :
    selV k s e bs b B V' vr vi (indI k s p u) = indV k s e bs b V' vr vi p u := by
  have h1 := CholC.lt_block hp hu
  rw [selV, ite_eq_right (by unfold indI oI oC oS oR0 oY; omega),
    ite_eq_right (by unfold indI oI oC oS; omega), ite_eq_right (by unfold indI oI oC; omega),
    ite_eq_right (by unfold indI oI; omega), ite_eq_right (by unfold indI; omega),
    ite_eq_left (by unfold indI oO; omega), show indI k s p u - oI k s = p * (k + s) + u by
      unfold indI; omega, (CholC.div_mod_block hu).1, (CholC.div_mod_block hu).2]

theorem selV_out (q : ℕ) :
    selV k s e bs b B V' vr vi (oO k s + q) = outV k s e bs b V' vr vi q := by
  rw [selV, ite_eq_right (by unfold oO oI oC oS oR0 oY; omega),
    ite_eq_right (by unfold oO oI oC oS; omega), ite_eq_right (by unfold oO oI oC; omega),
    ite_eq_right (by unfold oO oI; omega), ite_eq_right (by unfold oO; omega),
    ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! #### The slots of a step -/

variable {u : ℕ}

theorem selV_v (hu : u < k + s) {a : ℕ} (ha : a < s) :
    selV k s e bs b B V' vr vi (vI k s u a) =
      vrN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) a := by
  rw [vI, selV_step hu (by unfold SS; omega), stepV, ite_eq_left ha]

theorem selV_w (hu : u < k + s) {a : ℕ} (ha : a < s) :
    selV k s e bs b B V' vr vi (wI k s u a) =
      viN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) a := by
  rw [wI, Nat.add_assoc, selV_step hu (by unfold SS; omega), stepV, ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem selV_pr (hu : u < k + s) {a : ℕ} (ha : a < s) :
    selV k s e bs b B V' vr vi (prI k s u a) =
      prN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) a := by
  rw [prI, Nat.add_assoc, selV_step hu (by unfold SS; omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem selV_pi (hu : u < k + s) {a : ℕ} (ha : a < s) :
    selV k s e bs b B V' vr vi (piI k s u a) =
      piN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) a := by
  rw [piI, Nat.add_assoc, selV_step hu (by unfold SS; omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem selV_l (hu : u < k + s) :
    selV k s e bs b B V' vr vi (lI k s u) =
      lN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) := by
  rw [lI, selV_step hu (by unfold SS; omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem selV_q (hu : u < k + s) :
    selV k s e bs b B V' vr vi (qI k s u) =
      qN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) := by
  rw [qI, Nat.add_assoc, selV_step hu (by unfold SS; omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem selV_xa (hu : u < k + s) :
    selV k s e bs b B V' vr vi (xaI k s u) =
      xaN s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u)
        (YiT k e bs vi u) := by
  rw [xaI, Nat.add_assoc, selV_step hu (by unfold SS; omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem selV_acc (hu : u < k + s) :
    selV k s e bs b B V' vr vi (accI k s u) = accT k s e bs b V' vr vi u := by
  rw [accI, Nat.add_assoc, selV_step hu (by unfold SS; omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem selV_sg (hu : u < k + s) :
    selV k s e bs b B V' vr vi (sgI k s u) = 1 - 16 * accT k s e bs b V' vr vi u := by
  rw [sgI, Nat.add_assoc, selV_step hu (by unfold SS; omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem selV_d (hu : u < k + s) :
    selV k s e bs b B V' vr vi (dI k s u) = dU k s e bs b V' vr vi u := by
  rw [dI, Nat.add_assoc, selV_step hu (by unfold SS; omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem pair_dec {a j t : ℕ} (_ha : a < s) (hj : j < s) (ht : t < 8) :
    (4 * s + 6 + (8 * (a * s + j) + t) - (4 * s + 6)) / 8 / s = a ∧
      (4 * s + 6 + (8 * (a * s + j) + t) - (4 * s + 6)) / 8 % s = j ∧
      (4 * s + 6 + (8 * (a * s + j) + t) - (4 * s + 6)) % 8 = t := by
  rw [Nat.add_sub_cancel_left, show 8 * (a * s + j) + t = (a * s + j) * 8 + t by ring,
    (CholC.div_mod_block ht).1, (CholC.div_mod_block ht).2, (CholC.div_mod_block hj).1,
    (CholC.div_mod_block hj).2]
  exact ⟨rfl, rfl, rfl⟩

theorem selV_pair (hu : u < k + s) {a j t : ℕ} (ha : a < s) (hj : j < s) (ht : t < 8) :
    selV k s e bs b B V' vr vi (pairI k s u a j t) = pairV k s e bs b B V' vr vi u a j t := by
  have h1 := CholC.lt_block ha hj
  obtain ⟨d1, d2, d3⟩ := pair_dec ha hj ht
  rw [pairI, show stB k s u + 4 * s + 6 + (8 * (a * s + j) + t) =
      stB k s u + (4 * s + 6 + (8 * (a * s + j) + t)) by ring,
    selV_step hu (by unfold SS; omega), stepV]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), d1, d2, d3]

end Lookup

/-! ### Facts used by the fixed point -/

section Facts

theorem sign_div {W : ℕ} {x : ℤ} (h1 : -2 ^ (W - 1) ≤ x) (h2 : x < 2 ^ (W - 1)) :
    x / 2 ^ (W - 1) = if 0 ≤ x then 0 else -1 := by
  have hp : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  split_ifs with h
  · exact Int.ediv_eq_zero_of_lt h h2
  · apply le_antisymm
    · have := (Int.ediv_lt_iff_lt_mul hp).2 (show x < 0 * 2 ^ (W - 1) by
        rw [zero_mul]; exact lt_of_not_ge h)
      omega
    · exact (Int.le_ediv_iff_mul_le hp).2 (by linarith)

theorem off_div (B D x : ℤ) (hD : D ≠ 0) : (B * D - x) / D = -x / D + B := by
  rw [show B * D - x = -x + B * D by ring, Int.add_mul_ediv_right _ _ hD]

variable {s b : ℕ}

theorem rnum_unique {R : Matrix (Fin s) (Fin s) QC} {f g f' g' : ℕ → ℕ → ℤ}
    (h1 : RNum s b R f g) (h2 : RNum s b R f' g') (a j : Fin s) :
    f a j = f' a j ∧ g a j = g' a j := by
  have e := (h1 a j).symm.trans (h2 a j)
  have hp : (2 : ℚ) ^ b ≠ 0 := by positivity
  have e1 := congrArg QC.re e
  have e2 := congrArg QC.im e
  simp only at e1 e2
  rw [div_left_inj' hp] at e1 e2
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

end Facts

section Truth2

variable {k s e bs b : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

theorem RrT_zero {a j : ℕ} (ha : a < s) (hj : j < s) :
    RrT k s bs b V' 0 a j = if a = j then 16 * 2 ^ b else 0 := by
  have hst : stAt k s bs b V' 0 = opInit := by simp [stAt, opScan]
  rw [RrT, dite_eq_left (show a < s ∧ j < s from ⟨ha, hj⟩), hst]
  simp only [opInit, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = j
  · subst h
    rw [Matrix.one_apply_eq, ite_eq_left rfl]
    simp only [QC.ofQ, numQ, mul_one]
    have e : ((16 * 2 ^ b : ℤ) : ℚ) = 16 * 2 ^ b := by push_cast; ring
    rw [← e, Int.floor_intCast]
  · rw [Matrix.one_apply_ne (fun e => h (congrArg Fin.val e)), ite_eq_right h]
    simp [numQ]

theorem RiT_zero {a j : ℕ} (ha : a < s) (hj : j < s) : RiT k s bs b V' 0 a j = 0 := by
  have hst : stAt k s bs b V' 0 = opInit := by simp [stAt, opScan]
  rw [RiT, dite_eq_left (show a < s ∧ j < s from ⟨ha, hj⟩), hst]
  simp only [opInit, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = j
  · subst h
    rw [Matrix.one_apply_eq]
    simp [QC.ofQ, numQ]
  · rw [Matrix.one_apply_ne (fun e => h (congrArg Fin.val e))]
    simp [numQ]

/-- **The next stored inverse**: under a positive denominator, the numerators after step `u` are
those of `opStep_num`. -/
theorem RrT_succ (hV : ChildC.VNum (k := k) e V' vr vi) {u : ℕ} (hu : u < k + s)
    (hD : 0 < dU k s e bs b V' vr vi u) {a j : ℕ} (ha : a < s) (hj : j < s) :
    RrT k s bs b V' (u + 1) a j = nRe s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u)
        (YrT k e bs vr u) (YiT k e bs vi u) (accT k s e bs b V' vr vi u) a j ∧
      RiT k s bs b V' (u + 1) a j = nIm s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u)
        (YrT k e bs vr u) (YiT k e bs vi u) (accT k s e bs b V' vr vi u) a j := by
  have h1 := rnum_stAt (k := k) (s := s) (bs := bs) (b := b) (V' := V') (u + 1)
  rw [stAt_succ hu] at h1
  have h2 := opStep_num (rnum_stAt (k := k) (s := s) (bs := bs) (b := b) (V' := V') u)
    (ynum_row (bs := bs) hV hu) (acc := accT k s e bs b V' vr vi u) rfl hD
  exact rnum_unique h1 h2 ⟨a, ha⟩ ⟨j, hj⟩

end Truth2

/-! ### The fixed point -/

section Fix

variable {k s e bs b W B : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}
  {u : ℕ}

theorem selV_rr (hu : u < k + s) {a j : ℕ} (ha : a < s) (hj : j < s) :
    selV k s e bs b B V' vr vi (rrI k s u a j) = RrT k s bs b V' u a j := by
  unfold rrI
  split_ifs with h0
  · subst h0; rw [selV_r0r ha hj, RrT_zero ha hj]
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [Nat.add_sub_cancel, selV_pair (by omega) ha hj (by norm_num)]
    rfl

theorem selV_ri (hu : u < k + s) {a j : ℕ} (ha : a < s) (hj : j < s) :
    selV k s e bs b B V' vr vi (riI k s u a j) = RiT k s bs b V' u a j := by
  unfold riI
  split_ifs with h0
  · subst h0; rw [selV_r0i ha hj, RiT_zero ha hj]
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [Nat.add_sub_cancel, selV_pair (by omega) ha hj (by norm_num)]
    rfl

theorem pair_fix (hV : ChildC.VNum (k := k) e V' vr vi) (hu : u < k + s)
    (hD : 0 < dU k s e bs b V' vr vi u) {a j t : ℕ} (ha : a < s) (hj : j < s) (_ht : t < 8) :
    pairV k s e bs b B V' vr vi u a j t =
      (pairE k s B u a j t).eval (selV k s e bs b B V' vr vi) := by
  have hmin : min a j < s := lt_of_le_of_lt (min_le_left _ _) ha
  have hmax : max a j < s := max_lt ha hj
  have hD0 : dU k s e bs b V' vr vi u ≠ 0 := hD.ne'
  obtain ⟨hR, hI⟩ := RrT_succ (bs := bs) (b := b) hV hu hD ha hj
  unfold pairV pairE
  split_ifs with g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  · show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_v hu hmin, selV_v hu hmax, selV_w hu hmin, selV_w hu hmax]
    rfl
  · show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_v hu hmin, selV_v hu hmax, selV_w hu hmin, selV_w hu hmax]
    rfl
  · show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_d hu, selV_sg hu, selV_pair hu ha hj (by norm_num)]
    rfl
  · show _ = selV k s e bs b B V' vr vi (pairI k s u a j 2) / selV k s e bs b B V' vr vi (dI k s u)
    rw [selV_d hu, selV_pair hu ha hj (by norm_num)]
    rfl
  · show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_d hu, selV_sg hu, selV_pair hu ha hj (by norm_num)]
    rfl
  · show _ = selV k s e bs b B V' vr vi (pairI k s u a j 4) / selV k s e bs b B V' vr vi (dI k s u)
    rw [selV_d hu, selV_pair hu ha hj (by norm_num)]
    rfl
  · -- the real part, `a < j`
    show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_rr hu ha hj, selV_pair hu ha hj (by norm_num), hR, nRe, ite_eq_left g7]
    simp only [pairV, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte, min_eq_left g7.le, max_eq_right g7.le]
    rw [off_div _ _ _ hD0]
    simp only [dU, pU, neg_mul]
    ring
  · show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_rr hu hj ha, selV_pair hu ha hj (by norm_num), hR, nRe, ite_eq_right g7,
      ite_eq_left g8]
    simp only [pairV, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte, min_eq_right g8.le, max_eq_left g8.le]
    rw [off_div _ _ _ hD0]
    simp only [dU, pU, neg_mul]
    ring
  · have haj : a = j := by omega
    subst haj
    show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_rr hu ha ha, selV_pair hu ha ha (by norm_num), hR, nRe, ite_eq_right g7,
      ite_eq_right g8]
    simp only [pairV, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte, min_self, max_self]
    rw [off_div _ _ _ hD0]
    simp only [dU, pU, neg_mul]
    ring
  · show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_ri hu ha hj, selV_pair hu ha hj (by norm_num), hI, nIm, ite_eq_left g9]
    simp only [pairV, show (5 : ℕ) ≠ 0 by norm_num, show (5 : ℕ) ≠ 1 by norm_num,
      show (5 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 3 by norm_num, show (5 : ℕ) ≠ 4 by norm_num,
      ↓reduceIte, min_eq_left g9.le, max_eq_right g9.le]
    rw [off_div _ _ _ hD0]
    simp only [dU, qU, neg_mul]
    ring
  · show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_ri hu hj ha, selV_pair hu ha hj (by norm_num), hI, nIm, ite_eq_right g9,
      ite_eq_left g10]
    simp only [pairV, show (5 : ℕ) ≠ 0 by norm_num, show (5 : ℕ) ≠ 1 by norm_num,
      show (5 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 3 by norm_num, show (5 : ℕ) ≠ 4 by norm_num,
      ↓reduceIte, min_eq_right g10.le, max_eq_left g10.le]
    rw [off_div _ _ _ hD0]
    simp only [dU, qU, neg_mul]
    ring
  · rw [hI, nIm, ite_eq_right g9, ite_eq_right g10]
    rfl

theorem slot_fix (hV : ChildC.VNum (k := k) e V' vr vi) (hu : u < k + s) {q : ℕ} (hq : q < SS s)
    (hxa : InRange W (xaN s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u)
      (YrT k e bs vr u) (YiT k e bs vi u)))
    (hD : 0 < dU k s e bs b V' vr vi u) :
    stepV k s e bs b B V' vr vi u q = (slotE k s bs b W B u q).eval (selV k s e bs b B V' vr vi) := by
  unfold stepV slotE
  by_cases h1 : q < s
  · rw [ite_eq_left h1, ite_eq_left h1]
    show _ = WExp.eval _ _
    rw [ChildC.eval_sumE, vrN]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [selV_rr hu h1 hj', selV_yr hu hj', selV_ri hu h1 hj', selV_yi hu hj']
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : q < 2 * s
  · rw [ite_eq_left h2, ite_eq_left h2]
    show _ = WExp.eval _ _
    rw [ChildC.eval_sumE, viN]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [selV_rr hu (by omega) hj', selV_yr hu hj', selV_ri hu (by omega) hj', selV_yi hu hj']
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : q < 3 * s
  · rw [ite_eq_left h3, ite_eq_left h3]
    show _ = WExp.eval _ _
    rw [ChildC.eval_sumE, prN]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [selV_rr hu hj' (by omega), selV_yr hu hj', selV_ri hu hj' (by omega), selV_yi hu hj']
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : q < 4 * s
  · rw [ite_eq_left h4, ite_eq_left h4]
    show _ = WExp.eval _ _
    rw [ChildC.eval_sumE, piN]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [selV_rr hu hj' (by omega), selV_yr hu hj', selV_ri hu hj' (by omega), selV_yi hu hj']
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : q = 4 * s
  · rw [ite_eq_left h5, ite_eq_left h5]
    show _ = WExp.eval _ _
    rw [ChildC.eval_sumE, lN]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    simp only [WExp.eval]
    rw [selV_pr hu ha', selV_yr hu ha', selV_pi hu ha', selV_yi hu ha']
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h6 : q = 4 * s + 1
  · rw [ite_eq_left h6, ite_eq_left h6]
    show _ = WExp.eval _ _
    rw [ChildC.eval_sumE, qN]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    simp only [WExp.eval]
    rw [selV_pr hu ha', selV_v hu ha', selV_pi hu ha', selV_w hu ha']
  rw [ite_eq_right h6, ite_eq_right h6]
  by_cases h7 : q = 4 * s + 2
  · rw [ite_eq_left h7, ite_eq_left h7]
    show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_l hu, selV_q hu, xaN]
  rw [ite_eq_right h7, ite_eq_right h7]
  by_cases h8 : q = 4 * s + 3
  · rw [ite_eq_left h8, ite_eq_left h8]
    show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_xa hu, sign_div hxa.1 hxa.2, accT]
    split_ifs <;> norm_num
  rw [ite_eq_right h8, ite_eq_right h8]
  by_cases h9 : q = 4 * s + 4
  · rw [ite_eq_left h9, ite_eq_left h9]
    show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_acc hu]
  rw [ite_eq_right h9, ite_eq_right h9]
  by_cases h10 : q = 4 * s + 5
  · rw [ite_eq_left h10, ite_eq_left h10]
    show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_sg hu, selV_l hu, dU, dN]
  rw [ite_eq_right h10, ite_eq_right h10]
  obtain ⟨ha, hj, -⟩ := slot_pair hq (by omega)
  exact pair_fix hV hu hD ha hj (Nat.mod_lt _ (by norm_num))

/-! #### The counts, indicators and outputs -/

theorem accT_01 (u : ℕ) : 0 ≤ accT k s e bs b V' vr vi u ∧ accT k s e bs b V' vr vi u ≤ 1 := by
  unfold accT; split_ifs <;> norm_num

theorem CT_bounds (u : ℕ) : 0 ≤ CT k s e bs b V' vr vi u ∧ CT k s e bs b V' vr vi u ≤ u := by
  unfold CT
  constructor
  · exact Finset.sum_nonneg fun v _ => (accT_01 v).1
  · calc ∑ v ∈ Finset.range u, accT k s e bs b V' vr vi v ≤ ∑ _v ∈ Finset.range u, (1 : ℤ) :=
          Finset.sum_le_sum fun v _ => (accT_01 v).2
      _ = u := by simp

theorem selT_01 (u : ℕ) : 0 ≤ selT k s e bs b V' vr vi u ∧ selT k s e bs b V' vr vi u ≤ 1 := by
  have := accT_01 (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr) (vi := vi) u
  unfold selT ltT
  split_ifs <;> constructor <;> nlinarith

theorem ST_bounds (u : ℕ) : 0 ≤ ST k s e bs b V' vr vi u ∧ ST k s e bs b V' vr vi u ≤ u := by
  unfold ST
  constructor
  · exact Finset.sum_nonneg fun v _ => (selT_01 v).1
  · calc ∑ v ∈ Finset.range u, selT k s e bs b V' vr vi v ≤ ∑ _v ∈ Finset.range u, (1 : ℤ) :=
          Finset.sum_le_sum fun v _ => (selT_01 v).2
      _ = u := by simp

theorem posT_bounds (u : ℕ) :
    0 ≤ posT k s e bs b V' vr vi u ∧ posT k s e bs b V' vr vi u ≤ k + u := by
  have h1 := selT_01 (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr) (vi := vi) u
  have h2 := ST_bounds (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr) (vi := vi) u
  unfold posT
  rcases (show selT k s e bs b V' vr vi u = 0 ∨ selT k s e bs b V' vr vi u = 1 by omega) with h | h <;>
    rw [h] <;> constructor <;> nlinarith

theorem selV_cI (hu : u < k + s) : selV k s e bs b B V' vr vi (cI k s u) = CT k s e bs b V' vr vi u := by
  rw [show cI k s u = oC k s + (u * 5 + 0) by unfold cI; ring, selV_cnt hu (by norm_num)]; rfl
theorem selV_ltI (hu : u < k + s) :
    selV k s e bs b B V' vr vi (ltI k s u) = ltT k s e bs b V' vr vi u := by
  rw [show ltI k s u = oC k s + (u * 5 + 1) by unfold ltI; ring, selV_cnt hu (by norm_num)]; rfl
theorem selV_selI (hu : u < k + s) :
    selV k s e bs b B V' vr vi (selI k s u) = selT k s e bs b V' vr vi u := by
  rw [show selI k s u = oC k s + (u * 5 + 2) by unfold selI; ring, selV_cnt hu (by norm_num)]; rfl
theorem selV_sI (hu : u < k + s) : selV k s e bs b B V' vr vi (sI k s u) = ST k s e bs b V' vr vi u := by
  rw [show sI k s u = oC k s + (u * 5 + 3) by unfold sI; ring, selV_cnt hu (by norm_num)]; rfl
theorem selV_posI (hu : u < k + s) :
    selV k s e bs b B V' vr vi (posI k s u) = posT k s e bs b V' vr vi u := by
  rw [show posI k s u = oC k s + (u * 5 + 4) by unfold posI; ring, selV_cnt hu (by norm_num)]; rfl

theorem cnt_fix (hu : u < k + s) {t : ℕ} (ht : t < 5) (hW : 4 * (k + s) < 2 ^ (W - 1)) :
    cntV k s e bs b V' vr vi u t = (cntE k s W u t).eval (selV k s e bs b B V' vr vi) := by
  have hPW : 4 * ((k : ℤ) + s) < (2 : ℤ) ^ (W - 1) := by exact_mod_cast hW
  unfold cntV cntE
  by_cases h0 : t = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hu0 : u = 0
    · subst hu0
      rw [ite_eq_left rfl]
      simp [CT, XE.eval, WExp.eval]
    · rw [ite_eq_right hu0]
      obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
      show _ = WExp.eval _ _
      simp only [WExp.eval, Nat.add_sub_cancel]
      rw [selV_cI (by omega), selV_acc (by omega), CT, CT, Finset.sum_range_succ]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : t = 1
  · subst h1
    rw [ite_eq_left rfl, ite_eq_left rfl]
    show _ = WExp.eval _ _
    simp only [WExp.eval]
    have hb := CT_bounds (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
      (vi := vi) u
    rw [selV_cI hu, sign_div (by omega) (by omega), ltT]
    split_ifs <;> first | rfl | omega
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : t = 2
  · subst h2
    rw [ite_eq_left rfl, ite_eq_left rfl]
    show _ = WExp.eval _ _
    simp only [WExp.eval]
    rw [selV_acc hu, selV_ltI hu]
    rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : t = 3
  · subst h3
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hu0 : u = 0
    · subst hu0
      rw [ite_eq_left rfl]
      simp [ST, XE.eval, WExp.eval]
    · rw [ite_eq_right hu0]
      obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
      show _ = WExp.eval _ _
      simp only [WExp.eval, Nat.add_sub_cancel]
      rw [selV_sI (by omega), selV_selI (by omega), ST, ST, Finset.sum_range_succ]
  rw [ite_eq_right h3, ite_eq_right h3]
  show _ = WExp.eval _ _
  simp only [WExp.eval]
  rw [selV_selI hu, selV_sI hu, posT]

theorem ind_fix {q : ℕ} (hq : q < (k + s) * (k + s)) (hW : 4 * (k + s) < 2 ^ (W - 1)) :
    indV k s e bs b V' vr vi (q / (k + s)) (q % (k + s)) =
      (indEnt k s W q).eval (selV k s e bs b B V' vr vi) := by
  have hd : 0 < k + s := by
    rcases Nat.eq_zero_or_pos (k + s) with h | h
    · rw [h] at hq; simp at hq
    · exact h
  have hp : q / (k + s) < k + s := Nat.div_lt_of_lt_mul hq
  have hu : q % (k + s) < k + s := Nat.mod_lt _ hd
  have hPW : 4 * ((k : ℤ) + s) < (2 : ℤ) ^ (W - 1) := by exact_mod_cast hW
  have hb := posT_bounds (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
    (vi := vi) (q % (k + s))
  show _ = WExp.eval _ _
  simp only [WExp.eval]
  rw [selV_posI hu]
  have hm : (q : ℤ) / ((k : ℤ) + s) = ((q / (k + s) : ℕ) : ℤ) := by
    rw [Int.natCast_div, Nat.cast_add]
  have hl0 : 0 ≤ (q : ℤ) / ((k : ℤ) + s) := Int.ediv_nonneg (by positivity) (by positivity)
  have hl1 : (q : ℤ) / ((k : ℤ) + s) < (k : ℤ) + s := by rw [hm]; exact_mod_cast hp
  have hm' : ((q % (k + s) : ℕ) : ℤ) < (k : ℤ) + s := by exact_mod_cast hu
  rw [sign_div (by omega) (by omega), sign_div (by omega) (by omega), indV, ← hm]
  split_ifs <;> omega

theorem out_fix {q : ℕ} (hq : q < 2 * ((k + s) * (k + s))) :
    outV k s e bs b V' vr vi q = (outEnt k s q).eval (selV k s e bs b B V' vr vi) := by
  have hd : 0 < k + s := by
    rcases Nat.eq_zero_or_pos (k + s) with h | h
    · rw [h] at hq; simp at hq
    · exact h
  unfold outV outEnt
  split_ifs with h
  · show _ = WExp.eval _ _
    rw [ChildC.eval_sumE]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_range.1 hu
    simp only [WExp.eval]
    rw [selV_ind (Nat.div_lt_of_lt_mul h) hu', selV_vr hu' (Nat.mod_lt _ hd)]
  · show _ = WExp.eval _ _
    rw [ChildC.eval_sumE]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_range.1 hu
    simp only [WExp.eval]
    rw [selV_ind (Nat.div_lt_of_lt_mul (by omega)) hu', selV_vi hu' (Nat.mod_lt _ hd)]

/-- **The values are a fixed point of the selection program**, given at every step an acceptance
quantity in range and a positive denominator, and words wider than `log₂(4d) + 1` bits. -/
theorem selProg_fix (hV : ChildC.VNum (k := k) e V' vr vi)
    (hxa : ∀ u < k + s, InRange W (xaN s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u)
      (YrT k e bs vr u) (YiT k e bs vi u)))
    (hD : ∀ u < k + s, 0 < dU k s e bs b V' vr vi u) (hW : 4 * (k + s) < 2 ^ (W - 1)) :
    XIsFix (selProg k s e bs b W B) (selV k s e bs b B V' vr vi) (StageC.nW k s) := by
  unfold selProg
  refine xIsFix_append.2 ⟨xIsFix_ofFn.2 fun p => ?_, xIsFix_append.2 ⟨?_,
    xIsFix_append.2 ⟨?_, xIsFix_append.2 ⟨?_, xIsFix_append.2 ⟨?_, ?_⟩⟩⟩⟩⟩
  · -- the selection copy
    have hp := p.2
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp at hp
      · exact h
    rw [selV, ite_eq_right (by omega), ite_eq_left (by unfold oR0 oY; omega), Nat.add_sub_cancel_left]
    unfold yV yEnt
    split_ifs with h
    · show _ = WExp.eval _ _
      simp only [yE, WExp.eval]
      rw [selV_vr (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm _ _)))
        (by have := Nat.mod_lt (p : ℕ) hs; omega)]
      rfl
    · show _ = WExp.eval _ _
      simp only [yE, WExp.eval]
      rw [selV_vi (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (show (p : ℕ) - (k + s) * s < (k + s) * s by
          omega) (Nat.mul_comm _ _))) (by have := Nat.mod_lt ((p : ℕ) - (k + s) * s) hs; omega)]
      rfl
  · rw [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    have hp := p.2
    rw [selV, ite_eq_right (by omega), ite_eq_right (by unfold oR0 oY; omega),
      ite_eq_left (by unfold oS oR0 oY; omega),
      show StageC.nW k s + 2 * ((k + s) * s) + (p : ℕ) - oR0 k s = p by unfold oR0 oY; omega]
    unfold r0V r0Ent
    split_ifs <;> rfl
  · simp only [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    have hp := p.2
    have hSS : 0 < SS s := by unfold SS; omega
    have hu : (p : ℕ) / SS s < k + s := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hp (Nat.mul_comm _ _))
    have hq : (p : ℕ) % SS s < SS s := Nat.mod_lt _ hSS
    have e1 : StageC.nW k s + 2 * ((k + s) * s) + 2 * (s * s) + (p : ℕ) =
        stB k s ((p : ℕ) / SS s) + (p : ℕ) % SS s := by
      have := Nat.div_add_mod (p : ℕ) (SS s)
      unfold stB oS oR0 oY
      rw [Nat.mul_comm ((p : ℕ) / SS s)]
      omega
    rw [e1, selV_step hu hq]
    exact slot_fix hV hu hq (hxa _ hu) (hD _ hu)
  · simp only [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    have hp := p.2
    have hu : (p : ℕ) / 5 < k + s := by omega
    have e1 : StageC.nW k s + 2 * ((k + s) * s) + 2 * (s * s) + (k + s) * SS s + (p : ℕ) =
        oC k s + ((p : ℕ) / 5 * 5 + (p : ℕ) % 5) := by
      have := Nat.div_add_mod (p : ℕ) 5
      unfold oC oS oR0 oY; omega
    rw [e1, selV_cnt hu (Nat.mod_lt _ (by norm_num))]
    exact cnt_fix hu (Nat.mod_lt _ (by norm_num)) hW
  · simp only [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    have hp := p.2
    have hd : 0 < k + s := by
      have h0 : 0 < (k + s) * (k + s) := lt_of_le_of_lt (Nat.zero_le _) hp
      exact Nat.pos_of_ne_zero (fun h => by simp [h] at h0)
    have e1 : StageC.nW k s + 2 * ((k + s) * s) + 2 * (s * s) + (k + s) * SS s + 5 * (k + s) +
        (p : ℕ) = indI k s ((p : ℕ) / (k + s)) ((p : ℕ) % (k + s)) := by
      have := Nat.div_add_mod (p : ℕ) (k + s)
      unfold indI oI oC oS oR0 oY
      rw [Nat.mul_comm ((p : ℕ) / (k + s))]
      omega
    rw [e1, selV_ind (Nat.div_lt_of_lt_mul hp) (Nat.mod_lt _ hd)]
    exact ind_fix hp hW
  · simp only [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    have e1 : StageC.nW k s + 2 * ((k + s) * s) + 2 * (s * s) + (k + s) * SS s + 5 * (k + s) +
        (k + s) * (k + s) + (p : ℕ) = oO k s + p := by
      unfold oO oI oC oS oR0 oY; omega
    rw [e1, selV_out]
    exact out_fix p.2

end Fix

end SelC

end Refined

end LinearQuerySynthesis
