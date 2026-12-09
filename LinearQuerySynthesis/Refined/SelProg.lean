/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.SelVal

set_option autoImplicit false

/-!
# The one-pass row selection and the row permutation as one program

The program `selProg` reads the numerators of the supplied matrix `V'` (scale `2^e`, in the input
layout of the feedback program) and computes

* block Y: the numerators of the selection copy `(7/8) rnd_{bs}(V'_{:,S})` at scale `2^{bs+3}`;
* block R0: the initial stored inverse `16 I` at scale `2^b`;
* one block per row `u` of the scan: `R r†`, `r R`, `l`, `q`, the acceptance test (a sign), the
  denominator `D`, and for every pair `(a, j)` the Sherman–Morrison update rounded Hermitian with
  floor quotients by `D` (offset by `B·D`) — the numerators of the next stored inverse;
* the counts: accepted rows before `u`, selection of the first `s` accepted rows, and the new
  position `pos(u)` of row `u` under `permOfList`;
* the indicators `[pos(u) = p]` (two signs) and the permuted matrix `Σ_u [pos(u) = p] V'_{u,y}`.

This file gives the layout, the entries and `selProg_ok`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace SelC

open SLC XC

section Layout

variable (k s : ℕ)

/-- The start of the selection copy. -/
def oY : ℕ := StageC.nW k s
def yrI (u j : ℕ) : ℕ := oY k s + (u * s + j)
def yiI (u j : ℕ) : ℕ := oY k s + (k + s) * s + (u * s + j)

/-- The start of the initial stored inverse. -/
def oR0 : ℕ := oY k s + 2 * ((k + s) * s)
def r0rI (a j : ℕ) : ℕ := oR0 k s + (a * s + j)
def r0iI (a j : ℕ) : ℕ := oR0 k s + s * s + (a * s + j)

/-- The size of one step of the scan. -/
def SS : ℕ := 4 * s + 6 + 8 * (s * s)

/-- The start of the steps, and of step `u`. -/
def oS : ℕ := oR0 k s + 2 * (s * s)
def stB (u : ℕ) : ℕ := oS k s + u * SS s

def vI (u a : ℕ) : ℕ := stB k s u + a
def wI (u a : ℕ) : ℕ := stB k s u + s + a
def prI (u a : ℕ) : ℕ := stB k s u + 2 * s + a
def piI (u a : ℕ) : ℕ := stB k s u + 3 * s + a
def lI (u : ℕ) : ℕ := stB k s u + 4 * s
def qI (u : ℕ) : ℕ := stB k s u + 4 * s + 1
def xaI (u : ℕ) : ℕ := stB k s u + 4 * s + 2
def accI (u : ℕ) : ℕ := stB k s u + 4 * s + 3
def sgI (u : ℕ) : ℕ := stB k s u + 4 * s + 4
def dI (u : ℕ) : ℕ := stB k s u + 4 * s + 5
def pairI (u a j t : ℕ) : ℕ := stB k s u + 4 * s + 6 + (8 * (a * s + j) + t)

/-- The stored inverse read by step `u`. -/
def rrI (u a j : ℕ) : ℕ := if u = 0 then r0rI k s a j else pairI k s (u - 1) a j 6
def riI (u a j : ℕ) : ℕ := if u = 0 then r0iI k s a j else pairI k s (u - 1) a j 7

/-- The counts. -/
def oC : ℕ := oS k s + (k + s) * SS s
def cI (u : ℕ) : ℕ := oC k s + 5 * u
def ltI (u : ℕ) : ℕ := oC k s + 5 * u + 1
def selI (u : ℕ) : ℕ := oC k s + 5 * u + 2
def sI (u : ℕ) : ℕ := oC k s + 5 * u + 3
def posI (u : ℕ) : ℕ := oC k s + 5 * u + 4

/-- The indicators. -/
def oI : ℕ := oC k s + 5 * (k + s)
def indI (p u : ℕ) : ℕ := oI k s + (p * (k + s) + u)

/-- The permuted matrix. -/
def oO : ℕ := oI k s + (k + s) * (k + s)
def outRI (p y : ℕ) : ℕ := oO k s + (p * (k + s) + y)
def outII (p y : ℕ) : ℕ := oO k s + (k + s) * (k + s) + (p * (k + s) + y)

end Layout

/-! ### The entries -/

section Entries

variable (k s e bs b W B : ℕ)

/-- An entry of the selection copy: `7 ⌊V'·2^{bs}/2^e⌋`. -/
def yE (src : ℕ) : WExp := .mul (.cst 7) (.sar (.mul (.var src) (.cst (2 ^ bs))) e)

def yEnt (p : ℕ) : XE :=
  if p < (k + s) * s then .e (yE e bs (ChildC.vrI k s (p / s) (k + p % s)))
  else .e (yE e bs (ChildC.viI k s ((p - (k + s) * s) / s) (k + (p - (k + s) * s) % s)))

def r0Ent (p : ℕ) : XE :=
  if p < s * s then (if p / s = p % s then .e (.cst (16 * 2 ^ b)) else .e (.cst 0)) else .e (.cst 0)

/-- The entries of the pair `(a, j)` of step `u` at slot `t`: `Re`, `Im` of `v_lo v̄_hi`, the
offset numerators `B·D - σ·P`, their quotients by `D`, and the next stored inverse. -/
def pairE (u a j t : ℕ) : XE :=
  if t = 0 then
    .e (.add (.mul (.var (vI k s u (min a j))) (.var (vI k s u (max a j))))
      (.mul (.var (wI k s u (min a j))) (.var (wI k s u (max a j)))))
  else if t = 1 then
    .e (.sub (.mul (.var (wI k s u (min a j))) (.var (vI k s u (max a j))))
      (.mul (.var (vI k s u (min a j))) (.var (wI k s u (max a j)))))
  else if t = 2 then
    .e (.sub (.mul (.cst B) (.var (dI k s u))) (.mul (.var (sgI k s u)) (.var (pairI k s u a j 0))))
  else if t = 3 then .div (pairI k s u a j 2) (dI k s u)
  else if t = 4 then
    .e (.sub (.mul (.cst B) (.var (dI k s u))) (.mul (.var (sgI k s u)) (.var (pairI k s u a j 1))))
  else if t = 5 then .div (pairI k s u a j 4) (dI k s u)
  else if t = 6 then
    (if a < j then .e (.sub (.add (.var (rrI k s u a j)) (.var (pairI k s u a j 3))) (.cst B))
     else if j < a then
      .e (.sub (.add (.var (rrI k s u j a)) (.var (pairI k s u a j 3))) (.cst B))
     else .e (.sub (.add (.var (rrI k s u a a)) (.var (pairI k s u a j 3))) (.cst (B + 2 * s))))
  else
    (if a < j then .e (.sub (.add (.var (riI k s u a j)) (.var (pairI k s u a j 5))) (.cst B))
     else if j < a then
      .e (.sub (.cst B) (.add (.var (riI k s u j a)) (.var (pairI k s u a j 5))))
     else .e (.cst 0))

/-- The entries of step `u` at slot `q`. -/
def slotE (u q : ℕ) : XE :=
  if q < s then
    .e (ChildC.sumE (fun j => .add (.mul (.var (rrI k s u q j)) (.var (yrI k s u j)))
      (.mul (.var (riI k s u q j)) (.var (yiI k s u j)))) s)
  else if q < 2 * s then
    .e (ChildC.sumE (fun j => .sub (.mul (.var (riI k s u (q - s) j)) (.var (yrI k s u j)))
      (.mul (.var (rrI k s u (q - s) j)) (.var (yiI k s u j)))) s)
  else if q < 3 * s then
    .e (ChildC.sumE (fun j => .sub (.mul (.var (yrI k s u j)) (.var (rrI k s u j (q - 2 * s))))
      (.mul (.var (yiI k s u j)) (.var (riI k s u j (q - 2 * s))))) s)
  else if q < 4 * s then
    .e (ChildC.sumE (fun j => .add (.mul (.var (yrI k s u j)) (.var (riI k s u j (q - 3 * s))))
      (.mul (.var (yiI k s u j)) (.var (rrI k s u j (q - 3 * s))))) s)
  else if q = 4 * s then
    .e (ChildC.sumE (fun a => .add (.mul (.var (prI k s u a)) (.var (yrI k s u a)))
      (.mul (.var (piI k s u a)) (.var (yiI k s u a)))) s)
  else if q = 4 * s + 1 then
    .e (ChildC.sumE (fun a => .sub (.mul (.var (prI k s u a)) (.var (vI k s u a)))
      (.mul (.var (piI k s u a)) (.var (wI k s u a)))) s)
  else if q = 4 * s + 2 then
    .e (.sub (.sub (.cst (2 ^ (2 * b + 2 * (bs + 3) + 7)))
      (.mul (.cst (2 ^ (b + 8))) (.var (lI k s u)))) (.var (qI k s u)))
  else if q = 4 * s + 3 then .e (.add (.cst 1) (.sar (.var (xaI k s u)) (W - 1)))
  else if q = 4 * s + 4 then .e (.sub (.cst 1) (.mul (.cst 16) (.var (accI k s u))))
  else if q = 4 * s + 5 then
    .e (.add (.cst (16 * 2 ^ (b + 2 * (bs + 3)))) (.mul (.var (sgI k s u)) (.var (lI k s u))))
  else pairE k s B u ((q - (4 * s + 6)) / 8 / s) ((q - (4 * s + 6)) / 8 % s) ((q - (4 * s + 6)) % 8)

def stepEnt (p : ℕ) : XE := slotE k s bs b W B (p / SS s) (p % SS s)

/-- The counts: accepted rows before `u`, `[C_u < s]`, the selection bit, selected rows before
`u`, and the position `pos(u)`. -/
def cntE (u t : ℕ) : XE :=
  if t = 0 then
    (if u = 0 then .e (.cst 0) else .e (.add (.var (cI k s (u - 1))) (.var (accI k s (u - 1)))))
  else if t = 1 then .e (.sub (.cst 0) (.sar (.sub (.var (cI k s u)) (.cst s)) (W - 1)))
  else if t = 2 then .e (.mul (.var (accI k s u)) (.var (ltI k s u)))
  else if t = 3 then
    (if u = 0 then .e (.cst 0) else .e (.add (.var (sI k s (u - 1))) (.var (selI k s (u - 1)))))
  else .e (.add (.mul (.var (selI k s u)) (.add (.cst k) (.var (sI k s u))))
    (.mul (.sub (.cst 1) (.var (selI k s u))) (.sub (.cst u) (.var (sI k s u)))))

def cntEnt (p : ℕ) : XE := cntE k s W (p / 5) (p % 5)

/-- The indicator `[pos(u) = p]` at `q = p·d + u`. -/
def indEnt (q : ℕ) : XE :=
  .e (.add (.add (.cst 1) (.sar (.sub (.var (posI k s (q % (k + s)))) (.cst (q / (k + s)))) (W - 1)))
    (.sar (.sub (.cst (q / (k + s))) (.var (posI k s (q % (k + s))))) (W - 1)))

/-- The permuted matrix. -/
def outEnt (q : ℕ) : XE :=
  if q < (k + s) * (k + s) then
    .e (ChildC.sumE (fun u => .mul (.var (indI k s (q / (k + s)) u))
      (.var (ChildC.vrI k s u (q % (k + s))))) (k + s))
  else
    .e (ChildC.sumE (fun u => .mul (.var (indI k s ((q - (k + s) * (k + s)) / (k + s)) u))
      (.var (ChildC.viI k s u ((q - (k + s) * (k + s)) % (k + s))))) (k + s))

/-- **The program of the one-pass selection and the row permutation.** -/
def selProg : List XE :=
  List.ofFn (fun p : Fin (2 * ((k + s) * s)) => yEnt k s e bs p) ++
    (List.ofFn (fun p : Fin (2 * (s * s)) => r0Ent s b p) ++
      (List.ofFn (fun p : Fin ((k + s) * SS s) => stepEnt k s bs b W B p) ++
        (List.ofFn (fun p : Fin (5 * (k + s)) => cntEnt k s W p) ++
          (List.ofFn (fun p : Fin ((k + s) * (k + s)) => indEnt k s W p) ++
            List.ofFn (fun p : Fin (2 * ((k + s) * (k + s))) => outEnt k s p)))))

theorem selProg_length :
    (selProg k s e bs b W B).length = oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s := by
  simp [selProg, oO, oI, oC, oS, oR0, oY]
  omega

end Entries

/-! ### Every entry reads earlier variables -/

section OK

variable {k s e bs b W B : ℕ}

theorem stB_succ (u : ℕ) : stB k s (u + 1) = stB k s u + SS s := by unfold stB; ring

theorem oS_le_stB (u : ℕ) : oS k s ≤ stB k s u := by unfold stB; omega

theorem rrI_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : rrI k s u a j < stB k s u := by
  have h := CholC.lt_block ha hj
  unfold rrI
  split_ifs with hu
  · subst hu; simp only [stB, zero_mul, add_zero]; unfold r0rI oS; omega
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [stB_succ, Nat.add_sub_cancel]; unfold pairI SS; omega

theorem riI_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : riI k s u a j < stB k s u := by
  have h := CholC.lt_block ha hj
  unfold riI
  split_ifs with hu
  · subst hu; simp only [stB, zero_mul, add_zero]; unfold r0iI oS; omega
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [stB_succ, Nat.add_sub_cancel]; unfold pairI SS; omega

theorem yrI_lt {u j : ℕ} (hu : u < k + s) (hj : j < s) : yrI k s u j < stB k s u := by
  have h := CholC.lt_block hu hj
  have := oS_le_stB (k := k) (s := s) u
  unfold yrI oS oR0 at *; omega

theorem yiI_lt {u j : ℕ} (hu : u < k + s) (hj : j < s) : yiI k s u j < stB k s u := by
  have h := CholC.lt_block hu hj
  have := oS_le_stB (k := k) (s := s) u
  unfold yiI oS oR0 at *; omega

theorem pairI_lt {u a j t : ℕ} (ha : a < s) (hj : j < s) (ht : t < 8) :
    pairI k s u a j t < stB k s u + SS s := by
  have h := CholC.lt_block ha hj
  unfold pairI SS; omega

/-- The pair slot of `(a, j)` at `t` is position `4s + 6 + 8 (a s + j) + t` of the step. -/
theorem slot_pair {q : ℕ} (hq : q < SS s) (h6 : 4 * s + 6 ≤ q) :
    (q - (4 * s + 6)) / 8 / s < s ∧ (q - (4 * s + 6)) / 8 % s < s ∧
      q = 4 * s + 6 + (8 * ((q - (4 * s + 6)) / 8 / s * s + (q - (4 * s + 6)) / 8 % s) +
        (q - (4 * s + 6)) % 8) := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; unfold SS at hq; omega
    · exact h
  have hpp : (q - (4 * s + 6)) / 8 < s * s := by unfold SS at hq; omega
  refine ⟨Nat.div_lt_of_lt_mul hpp, Nat.mod_lt _ hs, ?_⟩
  have e1 := Nat.div_add_mod ((q - (4 * s + 6)) / 8) s
  have e2 := Nat.div_add_mod (q - (4 * s + 6)) 8
  have e3 : (q - (4 * s + 6)) / 8 / s * s = s * ((q - (4 * s + 6)) / 8 / s) := Nat.mul_comm _ _
  omega

theorem pair_varsLt {u a j t : ℕ} (ha : a < s) (hj : j < s) (ht : t < 8) :
    (pairE k s B u a j t).VarsLt (stB k s u + (4 * s + 6 + (8 * (a * s + j) + t))) := by
  have hR : ∀ {x y : ℕ}, x < s → y < s → rrI k s u x y < stB k s u + (4 * s + 6 + (8 * (a * s + j) + t)) :=
    fun hx hy => lt_of_lt_of_le (rrI_lt hx hy) (Nat.le_add_right _ _)
  have hI : ∀ {x y : ℕ}, x < s → y < s → riI k s u x y < stB k s u + (4 * s + 6 + (8 * (a * s + j) + t)) :=
    fun hx hy => lt_of_lt_of_le (riI_lt hx hy) (Nat.le_add_right _ _)
  have hP : ∀ {t' : ℕ}, t' < t → pairI k s u a j t' < stB k s u + (4 * s + 6 + (8 * (a * s + j) + t)) :=
    fun h => by unfold pairI; omega
  have hv : ∀ {x : ℕ}, x < s → vI k s u x < stB k s u + (4 * s + 6 + (8 * (a * s + j) + t)) :=
    fun h => by unfold vI; omega
  have hw : ∀ {x : ℕ}, x < s → wI k s u x < stB k s u + (4 * s + 6 + (8 * (a * s + j) + t)) :=
    fun h => by unfold wI; omega
  have hD : dI k s u < stB k s u + (4 * s + 6 + (8 * (a * s + j) + t)) := by unfold dI; omega
  have hsg : sgI k s u < stB k s u + (4 * s + 6 + (8 * (a * s + j) + t)) := by unfold sgI; omega
  have hmin : min a j < s := lt_of_le_of_lt (min_le_left _ _) ha
  have hmax : max a j < s := max_lt ha hj
  unfold pairE
  split_ifs with g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  · exact ⟨⟨hv hmin, hv hmax⟩, ⟨hw hmin, hw hmax⟩⟩
  · exact ⟨⟨hw hmin, hv hmax⟩, ⟨hv hmin, hw hmax⟩⟩
  · exact ⟨⟨trivial, hD⟩, ⟨hsg, hP (by omega)⟩⟩
  · exact ⟨hP (by omega), hD⟩
  · exact ⟨⟨trivial, hD⟩, ⟨hsg, hP (by omega)⟩⟩
  · exact ⟨hP (by omega), hD⟩
  · exact ⟨⟨hR ha hj, hP (by omega)⟩, trivial⟩
  · exact ⟨⟨hR hj ha, hP (by omega)⟩, trivial⟩
  · exact ⟨⟨hR ha ha, hP (by omega)⟩, trivial⟩
  · exact ⟨⟨hI ha hj, hP (by omega)⟩, trivial⟩
  · exact ⟨trivial, hI hj ha, hP (by omega)⟩
  · trivial

theorem slot_varsLt {u q : ℕ} (hu : u < k + s) (hq : q < SS s) :
    (slotE k s bs b W B u q).VarsLt (stB k s u + q) := by
  have hR : ∀ {a j : ℕ}, a < s → j < s → rrI k s u a j < stB k s u + q := fun ha hj =>
    lt_of_lt_of_le (rrI_lt ha hj) (Nat.le_add_right _ _)
  have hI : ∀ {a j : ℕ}, a < s → j < s → riI k s u a j < stB k s u + q := fun ha hj =>
    lt_of_lt_of_le (riI_lt ha hj) (Nat.le_add_right _ _)
  have hYr : ∀ {j : ℕ}, j < s → yrI k s u j < stB k s u + q := fun hj =>
    lt_of_lt_of_le (yrI_lt hu hj) (Nat.le_add_right _ _)
  have hYi : ∀ {j : ℕ}, j < s → yiI k s u j < stB k s u + q := fun hj =>
    lt_of_lt_of_le (yiI_lt hu hj) (Nat.le_add_right _ _)
  unfold slotE
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact ChildC.varsLt_sumE s fun j hj => ⟨⟨hR h1 hj, hYr hj⟩, ⟨hI h1 hj, hYi hj⟩⟩
  · exact ChildC.varsLt_sumE s fun j hj => ⟨⟨hI (by omega) hj, hYr hj⟩, ⟨hR (by omega) hj, hYi hj⟩⟩
  · exact ChildC.varsLt_sumE s fun j hj => ⟨⟨hYr hj, hR hj (by omega)⟩, ⟨hYi hj, hI hj (by omega)⟩⟩
  · exact ChildC.varsLt_sumE s fun j hj => ⟨⟨hYr hj, hI hj (by omega)⟩, ⟨hYi hj, hR hj (by omega)⟩⟩
  · subst h5
    exact ChildC.varsLt_sumE s fun a ha =>
      ⟨⟨show prI k s u a < _ by unfold prI; omega, hYr ha⟩,
        ⟨show piI k s u a < _ by unfold piI; omega, hYi ha⟩⟩
  · subst h6
    exact ChildC.varsLt_sumE s fun a ha =>
      ⟨⟨show prI k s u a < _ by unfold prI; omega, show vI k s u a < _ by unfold vI; omega⟩,
        ⟨show piI k s u a < _ by unfold piI; omega, show wI k s u a < _ by unfold wI; omega⟩⟩
  · subst h7
    exact ⟨⟨trivial, trivial, show lI k s u < _ by unfold lI; omega⟩,
      show qI k s u < _ by unfold qI; omega⟩
  · subst h8
    exact ⟨trivial, show xaI k s u < _ by unfold xaI; omega⟩
  · subst h9
    exact ⟨trivial, trivial, show accI k s u < _ by unfold accI; omega⟩
  · subst h10
    exact ⟨trivial, show sgI k s u < _ by unfold sgI; omega, show lI k s u < _ by unfold lI; omega⟩
  · obtain ⟨ha, hj, hqe⟩ := slot_pair hq (by omega)
    have := pair_varsLt (k := k) (B := B) (u := u) ha hj (Nat.mod_lt (q - (4 * s + 6)) (by norm_num))
    rwa [← hqe] at this

theorem selProg_ok : XLetsOK (selProg k s e bs b W B) (StageC.nW k s) := by
  have hks : ∀ {u y : ℕ}, u < k + s → y < k + s → ChildC.vrI k s u y < StageC.nW k s ∧
      ChildC.viI k s u y < StageC.nW k s := fun hu hy => by
    have := CholC.lt_block hu hy
    unfold ChildC.vrI ChildC.viI StageC.nW; constructor <;> omega
  unfold selProg
  refine xLetsOK_append.2 ⟨xLetsOK_ofFn_of_lt fun p => ?_, xLetsOK_append.2 ⟨?_,
    xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩⟩⟩⟩
  · have hp := p.2
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp at hp
      · exact h
    unfold yEnt
    split_ifs with h
    · have hu : (p : ℕ) / s < k + s := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm _ _))
      exact ⟨trivial, ⟨(hks hu (show k + (p : ℕ) % s < k + s by
        have := Nat.mod_lt (p : ℕ) hs; omega)).1, trivial⟩⟩
    · have hu : ((p : ℕ) - (k + s) * s) / s < k + s :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (show (p : ℕ) - (k + s) * s < (k + s) * s by omega) (Nat.mul_comm _ _))
      exact ⟨trivial, ⟨(hks hu (show k + ((p : ℕ) - (k + s) * s) % s < k + s by
        have := Nat.mod_lt ((p : ℕ) - (k + s) * s) hs; omega)).2, trivial⟩⟩
  · refine xLetsOK_ofFn_of_lt fun p => ?_
    unfold r0Ent
    split_ifs <;> trivial
  · simp only [List.length_ofFn]
    rw [xLetsOK_ofFn]
    intro p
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
    rw [e1]
    exact slot_varsLt hu hq
  · simp only [List.length_ofFn]
    rw [xLetsOK_ofFn]
    intro p
    have hp := p.2
    have hu : (p : ℕ) / 5 < k + s := by omega
    have e1 : StageC.nW k s + 2 * ((k + s) * s) + 2 * (s * s) + (k + s) * SS s + (p : ℕ) =
        oC k s + (p : ℕ) := by unfold oC oS oR0 oY; omega
    rw [e1]
    have hacc : ∀ {v : ℕ}, v < k + s → accI k s v < oC k s := fun {v} hv => by
      have := pairI_lt (k := k) (s := s) (u := v) (a := 0) (j := 0) (t := 0)
      have h2 := CholC.lt_block hv (show SS s - 1 < SS s by unfold SS; omega)
      unfold accI stB oC SS at *; nlinarith
    unfold cntEnt cntE
    split_ifs with h0 h1 h2 h3 h4 h5
    · trivial
    · exact ⟨show cI k s ((p : ℕ) / 5 - 1) < _ by unfold cI; omega,
        lt_of_lt_of_le (hacc (by omega)) (Nat.le_add_right _ _)⟩
    · exact ⟨trivial, ⟨show cI k s ((p : ℕ) / 5) < _ by unfold cI; omega, trivial⟩⟩
    · exact ⟨lt_of_lt_of_le (hacc hu) (Nat.le_add_right _ _),
        show ltI k s ((p : ℕ) / 5) < _ by unfold ltI; omega⟩
    · trivial
    · exact ⟨show sI k s ((p : ℕ) / 5 - 1) < _ by unfold sI; omega,
        show selI k s ((p : ℕ) / 5 - 1) < _ by unfold selI; omega⟩
    · have hs1 : selI k s ((p : ℕ) / 5) < oC k s + (p : ℕ) := by unfold selI; omega
      have hs2 : sI k s ((p : ℕ) / 5) < oC k s + (p : ℕ) := by unfold sI; omega
      exact ⟨⟨hs1, trivial, hs2⟩, ⟨trivial, hs1⟩, trivial, hs2⟩
  · simp only [List.length_ofFn]
    refine xLetsOK_ofFn_of_lt fun p => ?_
    have hd : 0 < k + s := by
      have h0 : 0 < (k + s) * (k + s) := lt_of_le_of_lt (Nat.zero_le _) p.2
      exact Nat.pos_of_ne_zero (fun h => by simp [h] at h0)
    have hpos : posI k s ((p : ℕ) % (k + s)) <
        StageC.nW k s + 2 * ((k + s) * s) + 2 * (s * s) + (k + s) * SS s + 5 * (k + s) := by
      have := Nat.mod_lt (p : ℕ) hd
      unfold posI oC oS oR0 oY; omega
    exact ⟨⟨trivial, ⟨hpos, trivial⟩⟩, ⟨trivial, hpos⟩⟩
  · simp only [List.length_ofFn]
    refine xLetsOK_ofFn_of_lt fun p => ?_
    have hp := p.2
    have hd : 0 < k + s := by
      have h0 : 0 < 2 * ((k + s) * (k + s)) := lt_of_le_of_lt (Nat.zero_le _) hp
      exact Nat.pos_of_ne_zero (fun h => by simp [h] at h0)
    have hind : ∀ {pp u : ℕ}, pp < k + s → u < k + s → indI k s pp u <
        StageC.nW k s + 2 * ((k + s) * s) + 2 * (s * s) + (k + s) * SS s + 5 * (k + s) +
          (k + s) * (k + s) := fun hpp hu => by
      have := CholC.lt_block hpp hu
      unfold indI oI oC oS oR0 oY; omega
    unfold outEnt
    split_ifs with h
    · have hpp : (p : ℕ) / (k + s) < k + s := Nat.div_lt_of_lt_mul h
      exact ChildC.varsLt_sumE (k + s) fun u hu => ⟨hind hpp hu,
        lt_of_lt_of_le (hks hu (Nat.mod_lt _ hd)).1 (by omega)⟩
    · have hpp : ((p : ℕ) - (k + s) * (k + s)) / (k + s) < k + s := Nat.div_lt_of_lt_mul (by omega)
      exact ChildC.varsLt_sumE (k + s) fun u hu => ⟨hind hpp hu,
        lt_of_lt_of_le (hks hu (Nat.mod_lt _ hd)).2 (by omega)⟩

end OK

end SelC

end Refined

end LinearQuerySynthesis
