/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.XCompose
import LinearQuerySynthesis.Refined.CholChild

/-!
# The let-program of one feedback update

The program computing the child matrix `F̃ = rnd_b(A' + B'Z̃X)` of a reduction step from the
numerators of the stored matrix `V` (scale `2^e`, on `Fin k ⊕ Fin s`, numbered `i` and `k + j`) and
of the rounded phases `Z̃` (scale `2^q`), as in `CholE.feedbackC`:

* block `P`: the numerators of `2^f(I - M̂)`, `M̂ = rnd_f(D'Z̃)`, each an exact sum of products
  shifted right by `e + q` (`pReE`, `pImE`);
* block `C`: the numerators of `Ĉ = rnd_f(C')` (`cReE`, `cImE`);
* block `G`: the normal equations `(I - M̂)†(I - M̂)` and `(I - M̂)†Ĉ` at scale `4^f`, in the input
  order of the Cholesky program;
* the Cholesky program `CholC.prog s k f w`, shifted to read block `G`;
* block `Z`: the numerators of `B'Z̃` (scale `2^{e+q}`);
* block `F`: the numerators of `F̃` at scale `2^b`.

`childProg_ok`: every entry reads earlier variables only. `cv` lists the intended values and
**`childProg_fix`** proves that they are a fixed point of the program whenever the Cholesky values
are (`CholC.Good`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace ChildC

open SLC XC CholC

/-! ### Sums -/

/-- `∑_{l < n} t l` as an expression. -/
def sumE (t : ℕ → WExp) : ℕ → WExp
  | 0 => .cst 0
  | n + 1 => .add (sumE t n) (t n)

theorem eval_sumE (t : ℕ → WExp) (v : ℕ → ℤ) (n : ℕ) :
    (sumE t n).eval v = ∑ l ∈ Finset.range n, (t l).eval v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumE, WExp.eval, ih, Finset.sum_range_succ]

theorem varsLt_sumE {t : ℕ → WExp} {T : ℕ} (n : ℕ) (h : ∀ l < n, (t l).VarsLt T) :
    (sumE t n).VarsLt T := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih fun l hl => h l (by omega), h n (by omega)⟩

theorem size_sumE (t : ℕ → WExp) (n : ℕ) :
    (sumE t n).size = 1 + ∑ l ∈ Finset.range n, ((t l).size + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumE, WExp.size, ih, Finset.sum_range_succ]; ring

/-- A sum whose partial sums are in range, of terms in range. -/
theorem allIn_sumE {t : ℕ → WExp} {W : ℕ} {v : ℕ → ℤ} (n : ℕ) (ht : ∀ l < n, (t l).AllIn W v)
    (hp : ∀ m ≤ n, InRange W (∑ l ∈ Finset.range m, (t l).eval v)) : (sumE t n).AllIn W v := by
  induction n with
  | zero => exact hp 0 le_rfl
  | succ n ih =>
    refine ⟨ih (fun l hl => ht l (by omega)) (fun m hm => hp m (by omega)), ht n (by omega), ?_⟩
    rw [eval_sumE, ← Finset.sum_range_succ]
    exact hp (n + 1) le_rfl

/-! ### The layout -/

section Layout

variable (k s : ℕ)

/-- Input positions: the stored matrix (rows and columns numbered `i` and `k + j`) and the
phases. -/
def vrI (x y : ℕ) : ℕ := x * (k + s) + y
def viI (x y : ℕ) : ℕ := (k + s) * (k + s) + (x * (k + s) + y)
def zrI (l m : ℕ) : ℕ := 2 * ((k + s) * (k + s)) + (l * s + m)
def ziI (l m : ℕ) : ℕ := 2 * ((k + s) * (k + s)) + s * s + (l * s + m)

/-- The number of inputs. -/
def nI : ℕ := 2 * ((k + s) * (k + s)) + 2 * (s * s)

/-- The starts of the blocks. -/
def oP : ℕ := nI k s
def oC : ℕ := oP k s + 2 * (s * s)
def oG : ℕ := oC k s + 2 * (s * k)
def oZ : ℕ := oG k s + nIn s k + nEnt s k
def oF : ℕ := oZ k s + 2 * (k * s)

/-- The positions of the entries of the blocks. -/
def pRI (i j : ℕ) : ℕ := oP k s + (i * s + j)
def pII (i j : ℕ) : ℕ := oP k s + s * s + (i * s + j)
def cRI (i c : ℕ) : ℕ := oC k s + (i * k + c)
def cII (i c : ℕ) : ℕ := oC k s + s * k + (i * k + c)
def zRI (i l : ℕ) : ℕ := oZ k s + (i * s + l)
def zII (i l : ℕ) : ℕ := oZ k s + k * s + (i * s + l)
def fRI (i c : ℕ) : ℕ := oF k s + (i * k + c)
def fII (i c : ℕ) : ℕ := oF k s + k * k + (i * k + c)

/-- The positions of the solution of the Cholesky program. -/
def xRP (l c : ℕ) : ℕ := oG k s + xrV s k l c
def xIP (l c : ℕ) : ℕ := oG k s + xiV s k l c

end Layout

/-! ### The entries -/

section Entries

variable (k s e q f b w : ℕ)

/-- The numerators of `M = D'Z̃` (scale `2^{e+q}`). -/
def mReE (i j : ℕ) : WExp :=
  sumE (fun l => .sub (.mul (.var (vrI k s (k + i) (k + l))) (.var (zrI k s l j)))
    (.mul (.var (viI k s (k + i) (k + l))) (.var (ziI k s l j)))) s
def mImE (i j : ℕ) : WExp :=
  sumE (fun l => .add (.mul (.var (vrI k s (k + i) (k + l))) (.var (ziI k s l j)))
    (.mul (.var (viI k s (k + i) (k + l))) (.var (zrI k s l j)))) s

/-- `2^f δ_ij - ⌊2^f M_ij⌋`. -/
def pReE (i j : ℕ) : WExp :=
  .sub (.cst (if i = j then 2 ^ f else 0)) (.sar (.mul (mReE k s i j) (.cst (2 ^ f))) (e + q))
def pImE (i j : ℕ) : WExp :=
  .sub (.cst 0) (.sar (.mul (mImE k s i j) (.cst (2 ^ f))) (e + q))

/-- `⌊2^f C'_ic⌋`. -/
def cReE (i c : ℕ) : WExp := .sar (.mul (.var (vrI k s (k + i) c)) (.cst (2 ^ f))) e
def cImE (i c : ℕ) : WExp := .sar (.mul (.var (viI k s (k + i) c)) (.cst (2 ^ f))) e

/-- The normal equations at scale `4^f`. -/
def grE (i j : ℕ) : WExp :=
  sumE (fun m => .add (.mul (.var (pRI k s m i)) (.var (pRI k s m j)))
    (.mul (.var (pII k s m i)) (.var (pII k s m j)))) s
def giE (i j : ℕ) : WExp :=
  sumE (fun m => .sub (.mul (.var (pRI k s m i)) (.var (pII k s m j)))
    (.mul (.var (pII k s m i)) (.var (pRI k s m j)))) s
def brE (i c : ℕ) : WExp :=
  sumE (fun m => .add (.mul (.var (pRI k s m i)) (.var (cRI k s m c)))
    (.mul (.var (pII k s m i)) (.var (cII k s m c)))) s
def biE (i c : ℕ) : WExp :=
  sumE (fun m => .sub (.mul (.var (pRI k s m i)) (.var (cII k s m c)))
    (.mul (.var (pII k s m i)) (.var (cRI k s m c)))) s

/-- The entry of block `G` at relative position `p`, in the input order of the Cholesky program. -/
def gEnt (p : ℕ) : WExp :=
  if p < s * s then grE k s (p / s) (p % s)
  else if p < 2 * (s * s) then giE k s ((p - s * s) / s) ((p - s * s) % s)
  else if p < 2 * (s * s) + s * k then brE k s ((p - 2 * (s * s)) / k) ((p - 2 * (s * s)) % k)
  else biE k s ((p - 2 * (s * s) - s * k) / k) ((p - 2 * (s * s) - s * k) % k)

/-- The numerators of `B'Z̃` (scale `2^{e+q}`). -/
def bzRE (i l : ℕ) : WExp :=
  sumE (fun m => .sub (.mul (.var (vrI k s i (k + m))) (.var (zrI k s m l)))
    (.mul (.var (viI k s i (k + m))) (.var (ziI k s m l)))) s
def bzIE (i l : ℕ) : WExp :=
  sumE (fun m => .add (.mul (.var (vrI k s i (k + m))) (.var (ziI k s m l)))
    (.mul (.var (viI k s i (k + m))) (.var (zrI k s m l)))) s

/-- The numerators of `F̃ = rnd_b(A' + B'Z̃X)` at scale `2^b`. -/
def fReE (i c : ℕ) : WExp :=
  .sar (.mul (.add (.mul (.var (vrI k s i c)) (.cst (2 ^ (q + f))))
      (sumE (fun l => .sub (.mul (.var (zRI k s i l)) (.var (xRP k s l c)))
        (.mul (.var (zII k s i l)) (.var (xIP k s l c)))) s)) (.cst (2 ^ b))) (e + q + f)
def fImE (i c : ℕ) : WExp :=
  .sar (.mul (.add (.mul (.var (viI k s i c)) (.cst (2 ^ (q + f))))
      (sumE (fun l => .add (.mul (.var (zRI k s i l)) (.var (xIP k s l c)))
        (.mul (.var (zII k s i l)) (.var (xRP k s l c)))) s)) (.cst (2 ^ b))) (e + q + f)

/-- The blocks. -/
def blkP : List XE := List.ofFn fun p : Fin (2 * (s * s)) =>
  .e (if (p : ℕ) < s * s then pReE k s e q f (p / s) (p % s)
    else pImE k s e q f ((p - s * s) / s) ((p - s * s) % s))
def blkC : List XE := List.ofFn fun p : Fin (2 * (s * k)) =>
  .e (if (p : ℕ) < s * k then cReE k s e f (p / k) (p % k)
    else cImE k s e f ((p - s * k) / k) ((p - s * k) % k))
def blkG : List XE := List.ofFn fun p : Fin (nIn s k) => .e (gEnt k s p)
def blkX : List XE := (prog s k f w).map (XE.shift (oG k s))
def blkZ : List XE := List.ofFn fun p : Fin (2 * (k * s)) =>
  .e (if (p : ℕ) < k * s then bzRE k s (p / s) (p % s)
    else bzIE k s ((p - k * s) / s) ((p - k * s) % s))
def blkF : List XE := List.ofFn fun p : Fin (2 * (k * k)) =>
  .e (if (p : ℕ) < k * k then fReE k s e q f b (p / k) (p % k)
    else fImE k s e q f b ((p - k * k) / k) ((p - k * k) % k))

/-- **The program of one feedback update.** -/
def childProg : List XE :=
  blkP k s e q f ++ (blkC k s e f ++ (blkG k s ++ (blkX k s f w ++ (blkZ k s ++ blkF k s e q f b))))

theorem childProg_length :
    (childProg k s e q f b w).length = oF k s + 2 * (k * k) - nI k s := by
  simp [childProg, blkP, blkC, blkG, blkX, blkZ, blkF, prog_length, oF, oZ, oG, oC, oP]
  omega

end Entries

/-! ### Every entry reads earlier variables -/

section OK

variable {k s : ℕ}

theorem vrI_lt {x y : ℕ} (hx : x < k + s) (hy : y < k + s) : vrI k s x y < nI k s := by
  have := lt_block hx hy; unfold vrI nI; omega
theorem viI_lt {x y : ℕ} (hx : x < k + s) (hy : y < k + s) : viI k s x y < nI k s := by
  have := lt_block hx hy; unfold viI nI; omega
theorem zrI_lt {l m : ℕ} (hl : l < s) (hm : m < s) : zrI k s l m < nI k s := by
  have := lt_block hl hm; unfold zrI nI; omega
theorem ziI_lt {l m : ℕ} (hl : l < s) (hm : m < s) : ziI k s l m < nI k s := by
  have := lt_block hl hm; unfold ziI nI; omega
theorem pRI_lt {i j : ℕ} (hi : i < s) (hj : j < s) : pRI k s i j < oC k s := by
  have := lt_block hi hj; unfold pRI oC; omega
theorem pII_lt {i j : ℕ} (hi : i < s) (hj : j < s) : pII k s i j < oC k s := by
  have := lt_block hi hj; unfold pII oC; omega
theorem cRI_lt {i c : ℕ} (hi : i < s) (hc : c < k) : cRI k s i c < oG k s := by
  have := lt_block hi hc; unfold cRI oG; omega
theorem cII_lt {i c : ℕ} (hi : i < s) (hc : c < k) : cII k s i c < oG k s := by
  have := lt_block hi hc; unfold cII oG; omega
theorem zRI_lt {i l : ℕ} (hi : i < k) (hl : l < s) : zRI k s i l < oF k s := by
  have := lt_block hi hl; unfold zRI oF; omega
theorem zII_lt {i l : ℕ} (hi : i < k) (hl : l < s) : zII k s i l < oF k s := by
  have := lt_block hi hl; unfold zII oF; omega

theorem xrV_lt {l c : ℕ} (hl : l < s) (hc : c < k) : xrV s k l c < nIn s k + nEnt s k := by
  have h1 : (s - 1 - l) * k + c < s * k := lt_block (by omega) hc
  unfold xrV zI nEnt bc at *
  omega
theorem xiV_lt {l c : ℕ} (hl : l < s) (hc : c < k) : xiV s k l c < nIn s k + nEnt s k := by
  have h1 : (s - 1 - l) * k + c < s * k := lt_block (by omega) hc
  unfold xiV zI nEnt bc at *
  omega
theorem xRP_lt {l c : ℕ} (hl : l < s) (hc : c < k) : xRP k s l c < oZ k s := by
  have := xrV_lt hl hc; unfold xRP oZ; omega
theorem xIP_lt {l c : ℕ} (hl : l < s) (hc : c < k) : xIP k s l c < oZ k s := by
  have := xiV_lt hl hc; unfold xIP oZ; omega

theorem nI_le_oC : nI k s ≤ oC k s := by unfold oC oP; omega
theorem oC_le_oG : oC k s ≤ oG k s := by unfold oG; omega
theorem oG_le_oZ : oG k s ≤ oZ k s := by unfold oZ; omega
theorem oZ_le_oF : oZ k s ≤ oF k s := by unfold oF; omega

variable (e q f b w : ℕ)

theorem blkP_ok : XLetsOK (blkP k s e q f) (nI k s) := by
  refine xLetsOK_ofFn_of_lt fun p => ?_
  have hp := p.2
  show WExp.VarsLt _ _
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  split_ifs with h
  · have hi : (p : ℕ) / s < s := Nat.div_lt_of_lt_mul h
    have hj : (p : ℕ) % s < s := Nat.mod_lt _ hs
    refine ⟨trivial, varsLt_sumE _ fun l hl => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, trivial⟩
    · exact vrI_lt (by omega) (by omega)
    · exact zrI_lt hl hj
    · exact viI_lt (by omega) (by omega)
    · exact ziI_lt hl hj
  · have hi : ((p : ℕ) - s * s) / s < s := Nat.div_lt_of_lt_mul (by omega)
    have hj : ((p : ℕ) - s * s) % s < s := Nat.mod_lt _ hs
    refine ⟨trivial, varsLt_sumE _ fun l hl => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, trivial⟩
    · exact vrI_lt (by omega) (by omega)
    · exact ziI_lt hl hj
    · exact viI_lt (by omega) (by omega)
    · exact zrI_lt hl hj

theorem blkC_ok : XLetsOK (blkC k s e f) (oC k s) := by
  refine xLetsOK_ofFn_of_lt fun p => ?_
  have hp := p.2
  show WExp.VarsLt _ _
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have h0 := (nI_le_oC (k := k) (s := s))
  split_ifs with h
  · have h' : (p : ℕ) < k * s := h.trans_eq (Nat.mul_comm s k)
    have hi : (p : ℕ) / k < s := Nat.div_lt_of_lt_mul h'
    have hj : (p : ℕ) % k < k := Nat.mod_lt _ hk
    exact ⟨lt_of_lt_of_le (vrI_lt (k := k) (s := s) (x := k + (p : ℕ) / k) (y := (p : ℕ) % k)
      (by omega) (by omega)) h0, trivial⟩
  · have h' : (p : ℕ) - s * k < k * s := by have := Nat.mul_comm k s; omega
    have hi : ((p : ℕ) - s * k) / k < s := Nat.div_lt_of_lt_mul h'
    have hj : ((p : ℕ) - s * k) % k < k := Nat.mod_lt _ hk
    exact ⟨lt_of_lt_of_le (viI_lt (k := k) (s := s) (x := k + ((p : ℕ) - s * k) / k)
      (y := ((p : ℕ) - s * k) % k) (by omega) (by omega)) h0, trivial⟩

theorem gEnt_varsLt (p : ℕ) (hp : p < nIn s k) : (gEnt k s p).VarsLt (oG k s) := by
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp [nIn] at hp)
  have h1 := oC_le_oG (k := k) (s := s)
  unfold gEnt
  split_ifs with h2 h3 h4
  · have hi : p / s < s := Nat.div_lt_of_lt_mul h2
    have hj : p % s < s := Nat.mod_lt _ hs
    refine varsLt_sumE _ fun m hm => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact lt_of_lt_of_le (pRI_lt (k := k) hm hi) h1
    · exact lt_of_lt_of_le (pRI_lt (k := k) hm hj) h1
    · exact lt_of_lt_of_le (pII_lt (k := k) hm hi) h1
    · exact lt_of_lt_of_le (pII_lt (k := k) hm hj) h1
  · have hi : (p - s * s) / s < s := Nat.div_lt_of_lt_mul (by omega)
    have hj : (p - s * s) % s < s := Nat.mod_lt _ hs
    refine varsLt_sumE _ fun m hm => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact lt_of_lt_of_le (pRI_lt (k := k) hm hi) h1
    · exact lt_of_lt_of_le (pII_lt (k := k) hm hj) h1
    · exact lt_of_lt_of_le (pII_lt (k := k) hm hi) h1
    · exact lt_of_lt_of_le (pRI_lt (k := k) hm hj) h1
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h3 h4; omega)
    have hi : (p - 2 * (s * s)) / k < s :=
      Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; omega)
    have hj : (p - 2 * (s * s)) % k < k := Nat.mod_lt _ hk
    refine varsLt_sumE _ fun m hm => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact lt_of_lt_of_le (pRI_lt (k := k) hm hi) h1
    · exact cRI_lt hm hj
    · exact lt_of_lt_of_le (pII_lt (k := k) hm hi) h1
    · exact cII_lt hm hj
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp [nIn] at hp h4; omega)
    have hi : (p - 2 * (s * s) - s * k) / k < s :=
      Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; unfold nIn at hp; omega)
    have hj : (p - 2 * (s * s) - s * k) % k < k := Nat.mod_lt _ hk
    refine varsLt_sumE _ fun m hm => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact lt_of_lt_of_le (pRI_lt (k := k) hm hi) h1
    · exact cII_lt hm hj
    · exact lt_of_lt_of_le (pII_lt (k := k) hm hi) h1
    · exact cRI_lt hm hj

theorem blkG_ok : XLetsOK (blkG k s) (oG k s) :=
  xLetsOK_ofFn_of_lt fun p => gEnt_varsLt (p : ℕ) p.2

theorem blkX_ok : XLetsOK (blkX k s f w) (oG k s + nIn s k) := by
  have := xLetsOK_map_shift (b := oG k s) (prog_ok (d := s) (k := k) (f := f) (W := w))
  rwa [Nat.add_comm] at this

theorem blkZ_ok : XLetsOK (blkZ k s) (oZ k s) := by
  refine xLetsOK_ofFn_of_lt fun p => ?_
  have hp := p.2
  show WExp.VarsLt _ _
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have h0 : nI k s ≤ oZ k s := le_trans nI_le_oC (le_trans oC_le_oG oG_le_oZ)
  split_ifs with h
  · have hi : (p : ℕ) / s < k := Nat.div_lt_of_lt_mul (h.trans_eq (Nat.mul_comm k s))
    have hj : (p : ℕ) % s < s := Nat.mod_lt _ hs
    refine varsLt_sumE _ fun m hm => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact lt_of_lt_of_le (vrI_lt (k := k) (s := s) (x := (p : ℕ) / s) (y := k + m) (by omega)
        (by omega)) h0
    · exact lt_of_lt_of_le (zrI_lt (k := k) hm hj) h0
    · exact lt_of_lt_of_le (viI_lt (k := k) (s := s) (x := (p : ℕ) / s) (y := k + m) (by omega)
        (by omega)) h0
    · exact lt_of_lt_of_le (ziI_lt (k := k) hm hj) h0
  · have hi : ((p : ℕ) - k * s) / s < k :=
      Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; omega)
    have hj : ((p : ℕ) - k * s) % s < s := Nat.mod_lt _ hs
    refine varsLt_sumE _ fun m hm => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact lt_of_lt_of_le (vrI_lt (k := k) (s := s) (x := ((p : ℕ) - k * s) / s) (y := k + m)
        (by omega) (by omega)) h0
    · exact lt_of_lt_of_le (ziI_lt (k := k) hm hj) h0
    · exact lt_of_lt_of_le (viI_lt (k := k) (s := s) (x := ((p : ℕ) - k * s) / s) (y := k + m)
        (by omega) (by omega)) h0
    · exact lt_of_lt_of_le (zrI_lt (k := k) hm hj) h0

theorem blkF_ok : XLetsOK (blkF k s e q f b) (oF k s) := by
  refine xLetsOK_ofFn_of_lt fun p => ?_
  have hp := p.2
  show WExp.VarsLt _ _
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have h0 : nI k s ≤ oF k s :=
    le_trans nI_le_oC (le_trans oC_le_oG (le_trans oG_le_oZ oZ_le_oF))
  have h1 := oZ_le_oF (k := k) (s := s)
  split_ifs with h
  · have hi : (p : ℕ) / k < k := Nat.div_lt_of_lt_mul h
    have hj : (p : ℕ) % k < k := Nat.mod_lt _ hk
    refine ⟨⟨⟨?_, trivial⟩, varsLt_sumE _ fun l hl => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, trivial⟩
    · exact lt_of_lt_of_le (vrI_lt (k := k) (s := s) (x := (p : ℕ) / k) (y := (p : ℕ) % k)
        (by omega) (by omega)) h0
    · exact zRI_lt hi hl
    · exact lt_of_lt_of_le (xRP_lt (k := k) hl hj) h1
    · exact zII_lt hi hl
    · exact lt_of_lt_of_le (xIP_lt (k := k) hl hj) h1
  · have hi : ((p : ℕ) - k * k) / k < k := Nat.div_lt_of_lt_mul (by omega)
    have hj : ((p : ℕ) - k * k) % k < k := Nat.mod_lt _ hk
    refine ⟨⟨⟨?_, trivial⟩, varsLt_sumE _ fun l hl => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, trivial⟩
    · exact lt_of_lt_of_le (viI_lt (k := k) (s := s) (x := ((p : ℕ) - k * k) / k)
        (y := ((p : ℕ) - k * k) % k) (by omega) (by omega)) h0
    · exact zRI_lt hi hl
    · exact lt_of_lt_of_le (xIP_lt (k := k) hl hj) h1
    · exact zII_lt hi hl
    · exact lt_of_lt_of_le (xRP_lt (k := k) hl hj) h1

/-- **Every entry of the program reads earlier variables only.** -/
theorem childProg_ok : XLetsOK (childProg k s e q f b w) (nI k s) := by
  unfold childProg
  refine xLetsOK_append.2 ⟨blkP_ok e q f, xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_,
    xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩⟩⟩⟩
  · have : nI k s + (blkP k s e q f).length = oC k s := by simp [blkP, oC, oP]
    rw [this]; exact blkC_ok e f
  · have : nI k s + (blkP k s e q f).length + (blkC k s e f).length = oG k s := by
      simp [blkP, blkC, oG, oC, oP]
    rw [this]; exact blkG_ok
  · have : nI k s + (blkP k s e q f).length + (blkC k s e f).length + (blkG k s).length =
        oG k s + nIn s k := by simp [blkP, blkC, blkG, oG, oC, oP]
    rw [this]; exact blkX_ok f w
  · have : nI k s + (blkP k s e q f).length + (blkC k s e f).length + (blkG k s).length +
        (blkX k s f w).length = oZ k s := by
      simp [blkP, blkC, blkG, blkX, prog_length, oZ, oG, oC, oP]
    rw [this]; exact blkZ_ok
  · have : nI k s + (blkP k s e q f).length + (blkC k s e f).length + (blkG k s).length +
        (blkX k s f w).length + (blkZ k s).length = oF k s := by
      simp [blkP, blkC, blkG, blkX, blkZ, prog_length, oF, oZ, oG, oC, oP]
    rw [this]; exact blkF_ok e q f b

end OK

/-! ### The intended values -/

section Values

variable (k s e q f b w : ℕ) (vr vi zr zi : ℕ → ℕ → ℤ)

/-- The inputs: the numerators of the stored matrix and of the phases. -/
def inpC (u : ℕ) : ℤ :=
  if u < (k + s) * (k + s) then vr (u / (k + s)) (u % (k + s))
  else if u < 2 * ((k + s) * (k + s)) then
    vi ((u - (k + s) * (k + s)) / (k + s)) ((u - (k + s) * (k + s)) % (k + s))
  else if u < 2 * ((k + s) * (k + s)) + s * s then
    zr ((u - 2 * ((k + s) * (k + s))) / s) ((u - 2 * ((k + s) * (k + s))) % s)
  else zi ((u - 2 * ((k + s) * (k + s)) - s * s) / s) ((u - 2 * ((k + s) * (k + s)) - s * s) % s)

/-- The numerators of `M = D'Z̃` at scale `2^{e+q}`. -/
def mRv (i j : ℕ) : ℤ :=
  ∑ l ∈ Finset.range s, (vr (k + i) (k + l) * zr l j - vi (k + i) (k + l) * zi l j)
def mIv (i j : ℕ) : ℤ :=
  ∑ l ∈ Finset.range s, (vr (k + i) (k + l) * zi l j + vi (k + i) (k + l) * zr l j)

/-- The numerators of `2^f(I - M̂)`. -/
def pRv (i j : ℕ) : ℤ := (if i = j then 2 ^ f else 0) - mRv k s vr vi zr zi i j * 2 ^ f / 2 ^ (e + q)
def pIv (i j : ℕ) : ℤ := 0 - mIv k s vr vi zr zi i j * 2 ^ f / 2 ^ (e + q)

/-- The numerators of `2^f Ĉ`. -/
def cRv (i c : ℕ) : ℤ := vr (k + i) c * 2 ^ f / 2 ^ e
def cIv (i c : ℕ) : ℤ := vi (k + i) c * 2 ^ f / 2 ^ e

/-- The numerators of the normal equations at scale `4^f`. -/
def gRv (i j : ℕ) : ℤ :=
  ∑ m ∈ Finset.range s, (pRv k s e q f vr vi zr zi m i * pRv k s e q f vr vi zr zi m j +
    pIv k s e q f vr vi zr zi m i * pIv k s e q f vr vi zr zi m j)
def gIv (i j : ℕ) : ℤ :=
  ∑ m ∈ Finset.range s, (pRv k s e q f vr vi zr zi m i * pIv k s e q f vr vi zr zi m j -
    pIv k s e q f vr vi zr zi m i * pRv k s e q f vr vi zr zi m j)
def bRv (i c : ℕ) : ℤ :=
  ∑ m ∈ Finset.range s, (pRv k s e q f vr vi zr zi m i * cRv k e f vr m c +
    pIv k s e q f vr vi zr zi m i * cIv k e f vi m c)
def bIv (i c : ℕ) : ℤ :=
  ∑ m ∈ Finset.range s, (pRv k s e q f vr vi zr zi m i * cIv k e f vi m c -
    pIv k s e q f vr vi zr zi m i * cRv k e f vr m c)

/-- The numerators of `B'Z̃` at scale `2^{e+q}`. -/
def zRv (i l : ℕ) : ℤ := ∑ m ∈ Finset.range s, (vr i (k + m) * zr m l - vi i (k + m) * zi m l)
def zIv (i l : ℕ) : ℤ := ∑ m ∈ Finset.range s, (vr i (k + m) * zi m l + vi i (k + m) * zr m l)

/-- The integer parts of the solution at scale `2^f`. -/
noncomputable abbrev xRe (l c : ℕ) : ℤ :=
  Xre s k f (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi) (bRv k s e q f vr vi zr zi)
    (bIv k s e q f vr vi zr zi) l c
noncomputable abbrev xIm (l c : ℕ) : ℤ :=
  Xim s k f (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi) (bRv k s e q f vr vi zr zi)
    (bIv k s e q f vr vi zr zi) l c

/-- The numerators of `F̃` at scale `2^b`. -/
noncomputable def fRv (i c : ℕ) : ℤ :=
  (vr i c * 2 ^ (q + f) + ∑ l ∈ Finset.range s,
    (zRv k s vr vi zr zi i l * xRe k s e q f vr vi zr zi l c -
      zIv k s vr vi zr zi i l * xIm k s e q f vr vi zr zi l c)) * 2 ^ b / 2 ^ (e + q + f)
noncomputable def fIv (i c : ℕ) : ℤ :=
  (vi i c * 2 ^ (q + f) + ∑ l ∈ Finset.range s,
    (zRv k s vr vi zr zi i l * xIm k s e q f vr vi zr zi l c +
      zIv k s vr vi zr zi i l * xRe k s e q f vr vi zr zi l c)) * 2 ^ b / 2 ^ (e + q + f)

/-- **The values of the program.** -/
noncomputable def cv (u : ℕ) : ℤ :=
  if u < nI k s then inpC k s vr vi zr zi u
  else if u < oC k s then
    (if u - oP k s < s * s then pRv k s e q f vr vi zr zi ((u - oP k s) / s) ((u - oP k s) % s)
     else pIv k s e q f vr vi zr zi ((u - oP k s - s * s) / s) ((u - oP k s - s * s) % s))
  else if u < oG k s then
    (if u - oC k s < s * k then cRv k e f vr ((u - oC k s) / k) ((u - oC k s) % k)
     else cIv k e f vi ((u - oC k s - s * k) / k) ((u - oC k s - s * k) % k))
  else if u < oZ k s then
    Fv s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi) (bRv k s e q f vr vi zr zi)
      (bIv k s e q f vr vi zr zi) (u - oG k s)
  else if u < oF k s then
    (if u - oZ k s < k * s then zRv k s vr vi zr zi ((u - oZ k s) / s) ((u - oZ k s) % s)
     else zIv k s vr vi zr zi ((u - oZ k s - k * s) / s) ((u - oZ k s - k * s) % s))
  else
    (if u - oF k s < k * k then fRv k s e q f b vr vi zr zi ((u - oF k s) / k) ((u - oF k s) % k)
     else fIv k s e q f b vr vi zr zi ((u - oF k s - k * k) / k) ((u - oF k s - k * k) % k))

end Values

/-! ### Reading the values -/

section Lookup

variable {k s : ℕ} {e q f b w : ℕ} {vr vi zr zi : ℕ → ℕ → ℤ}

theorem cv_vr {x y : ℕ} (hx : x < k + s) (hy : y < k + s) :
    cv k s e q f b w vr vi zr zi (vrI k s x y) = vr x y := by
  have h1 := lt_block hx hy
  rw [cv, ite_eq_left (vrI_lt hx hy), inpC, vrI, ite_eq_left h1, (div_mod_block hy).1,
    (div_mod_block hy).2]

theorem cv_vi {x y : ℕ} (hx : x < k + s) (hy : y < k + s) :
    cv k s e q f b w vr vi zr zi (viI k s x y) = vi x y := by
  have h1 := lt_block hx hy
  rw [cv, ite_eq_left (viI_lt hx hy), inpC, viI, ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, (div_mod_block hy).1, (div_mod_block hy).2]

theorem cv_zr {l m : ℕ} (hl : l < s) (hm : m < s) :
    cv k s e q f b w vr vi zr zi (zrI k s l m) = zr l m := by
  have h1 := lt_block hl hm
  rw [cv, ite_eq_left (zrI_lt hl hm), inpC, zrI, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left, (div_mod_block hm).1, (div_mod_block hm).2]

theorem cv_zi {l m : ℕ} (hl : l < s) (hm : m < s) :
    cv k s e q f b w vr vi zr zi (ziI k s l m) = zi l m := by
  have h1 := lt_block hl hm
  rw [cv, ite_eq_left (ziI_lt hl hm), inpC, ziI, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    show 2 * ((k + s) * (k + s)) + s * s + (l * s + m) - 2 * ((k + s) * (k + s)) - s * s =
      l * s + m by omega, (div_mod_block hm).1, (div_mod_block hm).2]

theorem cv_pR {i j : ℕ} (hi : i < s) (hj : j < s) :
    cv k s e q f b w vr vi zr zi (pRI k s i j) = pRv k s e q f vr vi zr zi i j := by
  have h1 := lt_block hi hj
  rw [cv, ite_eq_right (by unfold pRI oP; omega), ite_eq_left (pRI_lt hi hj), pRI,
    Nat.add_sub_cancel_left, ite_eq_left h1, (div_mod_block hj).1, (div_mod_block hj).2]

theorem cv_pI {i j : ℕ} (hi : i < s) (hj : j < s) :
    cv k s e q f b w vr vi zr zi (pII k s i j) = pIv k s e q f vr vi zr zi i j := by
  have h1 := lt_block hi hj
  rw [cv, ite_eq_right (by unfold pII oP; omega), ite_eq_left (pII_lt hi hj), pII,
    show oP k s + s * s + (i * s + j) - oP k s = s * s + (i * s + j) by omega,
    ite_eq_right (by omega), show s * s + (i * s + j) - s * s = i * s + j by omega,
    (div_mod_block hj).1, (div_mod_block hj).2]

theorem cv_cR {i c : ℕ} (hi : i < s) (hc : c < k) :
    cv k s e q f b w vr vi zr zi (cRI k s i c) = cRv k e f vr i c := by
  have h1 := lt_block hi hc
  have h2 := nI_le_oC (k := k) (s := s)
  rw [cv, ite_eq_right (by unfold cRI; omega), ite_eq_right (by unfold cRI; omega),
    ite_eq_left (cRI_lt hi hc), cRI, Nat.add_sub_cancel_left, ite_eq_left h1,
    (div_mod_block hc).1, (div_mod_block hc).2]

theorem cv_cI {i c : ℕ} (hi : i < s) (hc : c < k) :
    cv k s e q f b w vr vi zr zi (cII k s i c) = cIv k e f vi i c := by
  have h1 := lt_block hi hc
  have h2 := nI_le_oC (k := k) (s := s)
  rw [cv, ite_eq_right (by unfold cII; omega), ite_eq_right (by unfold cII; omega),
    ite_eq_left (cII_lt hi hc), cII,
    show oC k s + s * k + (i * k + c) - oC k s = s * k + (i * k + c) by omega,
    ite_eq_right (by omega), show s * k + (i * k + c) - s * k = i * k + c by omega,
    (div_mod_block hc).1, (div_mod_block hc).2]

theorem cv_G {u : ℕ} (hu : u < nIn s k + nEnt s k) :
    cv k s e q f b w vr vi zr zi (oG k s + u) =
      Fv s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
        (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi) u := by
  have h2 := nI_le_oC (k := k) (s := s)
  have h3 := oC_le_oG (k := k) (s := s)
  rw [cv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by unfold oZ; omega), Nat.add_sub_cancel_left]

theorem cv_zR {i l : ℕ} (hi : i < k) (hl : l < s) :
    cv k s e q f b w vr vi zr zi (zRI k s i l) = zRv k s vr vi zr zi i l := by
  have h1 := lt_block hi hl
  have h2 := nI_le_oC (k := k) (s := s)
  have h3 := oC_le_oG (k := k) (s := s)
  have h4 := oG_le_oZ (k := k) (s := s)
  rw [cv, ite_eq_right (by unfold zRI; omega), ite_eq_right (by unfold zRI; omega),
    ite_eq_right (by unfold zRI; omega), ite_eq_right (by unfold zRI; omega),
    ite_eq_left (zRI_lt hi hl), zRI, Nat.add_sub_cancel_left, ite_eq_left h1,
    (div_mod_block hl).1, (div_mod_block hl).2]

theorem cv_zI {i l : ℕ} (hi : i < k) (hl : l < s) :
    cv k s e q f b w vr vi zr zi (zII k s i l) = zIv k s vr vi zr zi i l := by
  have h1 := lt_block hi hl
  have h2 := nI_le_oC (k := k) (s := s)
  have h3 := oC_le_oG (k := k) (s := s)
  have h4 := oG_le_oZ (k := k) (s := s)
  rw [cv, ite_eq_right (by unfold zII; omega), ite_eq_right (by unfold zII; omega),
    ite_eq_right (by unfold zII; omega), ite_eq_right (by unfold zII; omega),
    ite_eq_left (zII_lt hi hl), zII,
    show oZ k s + k * s + (i * s + l) - oZ k s = k * s + (i * s + l) by omega,
    ite_eq_right (by omega), show k * s + (i * s + l) - k * s = i * s + l by omega,
    (div_mod_block hl).1, (div_mod_block hl).2]

end Lookup

/-! ### The values are a fixed point -/

section Fix

variable {k s e q f b w : ℕ} {vr vi zr zi : ℕ → ℕ → ℤ}

theorem eval_mReE {i j : ℕ} (hi : i < s) (hj : j < s) :
    (mReE k s i j).eval (cv k s e q f b w vr vi zr zi) = mRv k s vr vi zr zi i j := by
  rw [mReE, eval_sumE, mRv]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  simp only [WExp.eval]
  rw [cv_vr (by omega) (by omega), cv_zr hl' hj, cv_vi (by omega) (by omega), cv_zi hl' hj]

theorem eval_mImE {i j : ℕ} (hi : i < s) (hj : j < s) :
    (mImE k s i j).eval (cv k s e q f b w vr vi zr zi) = mIv k s vr vi zr zi i j := by
  rw [mImE, eval_sumE, mIv]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  simp only [WExp.eval]
  rw [cv_vr (by omega) (by omega), cv_zi hl' hj, cv_vi (by omega) (by omega), cv_zr hl' hj]

theorem eval_pReE {i j : ℕ} (hi : i < s) (hj : j < s) :
    (pReE k s e q f i j).eval (cv k s e q f b w vr vi zr zi) = pRv k s e q f vr vi zr zi i j := by
  simp only [pReE, WExp.eval, eval_mReE hi hj, pRv]

theorem eval_pImE {i j : ℕ} (hi : i < s) (hj : j < s) :
    (pImE k s e q f i j).eval (cv k s e q f b w vr vi zr zi) = pIv k s e q f vr vi zr zi i j := by
  simp only [pImE, WExp.eval, eval_mImE hi hj, pIv]

theorem eval_grE {i j : ℕ} (hi : i < s) (hj : j < s) :
    (grE k s i j).eval (cv k s e q f b w vr vi zr zi) = gRv k s e q f vr vi zr zi i j := by
  rw [grE, eval_sumE, gRv]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  simp only [WExp.eval]
  rw [cv_pR hm' hi, cv_pR hm' hj, cv_pI hm' hi, cv_pI hm' hj]

theorem eval_giE {i j : ℕ} (hi : i < s) (hj : j < s) :
    (giE k s i j).eval (cv k s e q f b w vr vi zr zi) = gIv k s e q f vr vi zr zi i j := by
  rw [giE, eval_sumE, gIv]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  simp only [WExp.eval]
  rw [cv_pR hm' hi, cv_pR hm' hj, cv_pI hm' hi, cv_pI hm' hj]

theorem eval_brE {i c : ℕ} (hi : i < s) (hc : c < k) :
    (brE k s i c).eval (cv k s e q f b w vr vi zr zi) = bRv k s e q f vr vi zr zi i c := by
  rw [brE, eval_sumE, bRv]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  simp only [WExp.eval]
  rw [cv_pR hm' hi, cv_pI hm' hi, cv_cR hm' hc, cv_cI hm' hc]

theorem eval_biE {i c : ℕ} (hi : i < s) (hc : c < k) :
    (biE k s i c).eval (cv k s e q f b w vr vi zr zi) = bIv k s e q f vr vi zr zi i c := by
  rw [biE, eval_sumE, bIv]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  simp only [WExp.eval]
  rw [cv_pR hm' hi, cv_pI hm' hi, cv_cR hm' hc, cv_cI hm' hc]

theorem eval_bzRE {i l : ℕ} (hi : i < k) (hl : l < s) :
    (bzRE k s i l).eval (cv k s e q f b w vr vi zr zi) = zRv k s vr vi zr zi i l := by
  rw [bzRE, eval_sumE, zRv]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  simp only [WExp.eval]
  rw [cv_vr (by omega) (by omega), cv_zr hm' hl, cv_vi (by omega) (by omega), cv_zi hm' hl]

theorem eval_bzIE {i l : ℕ} (hi : i < k) (hl : l < s) :
    (bzIE k s i l).eval (cv k s e q f b w vr vi zr zi) = zIv k s vr vi zr zi i l := by
  rw [bzIE, eval_sumE, zIv]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  simp only [WExp.eval]
  rw [cv_vr (by omega) (by omega), cv_zi hm' hl, cv_vi (by omega) (by omega), cv_zr hm' hl]

theorem blkP_fix : XIsFix (blkP k s e q f) (cv k s e q f b w vr vi zr zi) (nI k s) := by
  refine xIsFix_ofFn.2 fun p => ?_
  have hp := p.2
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have h1 : nI k s + p < oC k s := by unfold oC oP; omega
  rw [cv, ite_eq_right (by omega), ite_eq_left h1,
    show nI k s + (p : ℕ) - oP k s = p by unfold oP; omega]
  show _ = WExp.eval _ _
  split_ifs with h
  · rw [eval_pReE (Nat.div_lt_of_lt_mul h) (Nat.mod_lt _ hs)]
  · rw [eval_pImE (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hs)]

theorem blkC_fix : XIsFix (blkC k s e f) (cv k s e q f b w vr vi zr zi) (oC k s) := by
  refine xIsFix_ofFn.2 fun p => ?_
  have hp := p.2
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have h0 := nI_le_oC (k := k) (s := s)
  have h1 : oC k s + p < oG k s := by unfold oG; omega
  rw [cv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1, Nat.add_sub_cancel_left]
  show _ = WExp.eval _ _
  split_ifs with h
  · have hi : (p : ℕ) / k < s := Nat.div_lt_of_lt_mul (h.trans_eq (Nat.mul_comm s k))
    simp only [cReE, WExp.eval, cRv]
    rw [cv_vr (by omega) (by have := Nat.mod_lt (p : ℕ) hk; omega)]
  · have hi : ((p : ℕ) - s * k) / k < s :=
      Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; omega)
    simp only [cImE, WExp.eval, cIv]
    rw [cv_vi (by omega) (by have := Nat.mod_lt ((p : ℕ) - s * k) hk; omega)]

theorem blkG_fix : XIsFix (blkG k s) (cv k s e q f b w vr vi zr zi) (oG k s) := by
  refine xIsFix_ofFn.2 fun p => ?_
  have hp := p.2
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp [nIn] at hp)
  rw [cv_G (by omega), Fv, ite_eq_left hp, inp]
  show _ = WExp.eval _ (gEnt k s p)
  unfold gEnt
  split_ifs with h2 h3 h4
  · rw [eval_grE (Nat.div_lt_of_lt_mul h2) (Nat.mod_lt _ hs)]
  · rw [eval_giE (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hs)]
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h3 h4; omega)
    rw [eval_brE (Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; omega)) (Nat.mod_lt _ hk)]
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp [nIn] at hp h4; omega)
    rw [eval_biE (Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; unfold nIn at hp; omega))
      (Nat.mod_lt _ hk)]

theorem blkX_fix (G : CholC.Good s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
    (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi)) :
    XIsFix (blkX k s f w) (cv k s e q f b w vr vi zr zi) (oG k s + nIn s k) := by
  have h2 : XIsFix (prog s k f w) (fun u => cv k s e q f b w vr vi zr zi (u + oG k s)) (nIn s k) :=
    xIsFix_congr prog_ok (fun u hu => by
      rw [prog_length] at hu
      rw [Nat.add_comm u, cv_G hu]) (prog_fix G)
  have h3 := xIsFix_map_shift h2
  rwa [Nat.add_comm] at h3

theorem blkZ_fix : XIsFix (blkZ k s) (cv k s e q f b w vr vi zr zi) (oZ k s) := by
  refine xIsFix_ofFn.2 fun p => ?_
  have hp := p.2
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have h0a := nI_le_oC (k := k) (s := s)
  have h0b := oC_le_oG (k := k) (s := s)
  have h0c := oG_le_oZ (k := k) (s := s)
  have h1 : oZ k s + p < oF k s := by unfold oF; omega
  rw [cv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h1, Nat.add_sub_cancel_left]
  show _ = WExp.eval _ _
  split_ifs with h
  · rw [eval_bzRE (Nat.div_lt_of_lt_mul (h.trans_eq (Nat.mul_comm k s))) (Nat.mod_lt _ hs)]
  · rw [eval_bzIE (Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; omega)) (Nat.mod_lt _ hs)]

theorem cv_xR (G : CholC.Good s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
    (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi)) {l c : ℕ} (hl : l < s) (hc : c < k) :
    cv k s e q f b w vr vi zr zi (xRP k s l c) = xRe k s e q f vr vi zr zi l c := by
  rw [xRP, cv_G (xrV_lt hl hc), (Fv_xr G hl hc).1, xRe, Xre, dite_eq_left ⟨hl, hc⟩]

theorem cv_xI (G : CholC.Good s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
    (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi)) {l c : ℕ} (hl : l < s) (hc : c < k) :
    cv k s e q f b w vr vi zr zi (xIP k s l c) = xIm k s e q f vr vi zr zi l c := by
  rw [xIP, cv_G (xiV_lt hl hc), (Fv_xr G hl hc).2, xIm, Xim, dite_eq_left ⟨hl, hc⟩]

theorem blkF_fix (G : CholC.Good s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
    (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi)) :
    XIsFix (blkF k s e q f b) (cv k s e q f b w vr vi zr zi) (oF k s) := by
  refine xIsFix_ofFn.2 fun p => ?_
  have hp := p.2
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have h0a := nI_le_oC (k := k) (s := s)
  have h0b := oC_le_oG (k := k) (s := s)
  have h0c := oG_le_oZ (k := k) (s := s)
  have h0d := oZ_le_oF (k := k) (s := s)
  rw [cv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  show _ = WExp.eval _ _
  split_ifs with h
  · have hi : (p : ℕ) / k < k := Nat.div_lt_of_lt_mul h
    have hj : (p : ℕ) % k < k := Nat.mod_lt _ hk
    simp only [fReE, WExp.eval, eval_sumE, fRv]
    rw [cv_vr (by omega) (by omega)]
    congr 3
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [cv_zR hi hl', cv_zI hi hl', cv_xR G hl' hj, cv_xI G hl' hj]
  · have hi : ((p : ℕ) - k * k) / k < k := Nat.div_lt_of_lt_mul (by omega)
    have hj : ((p : ℕ) - k * k) % k < k := Nat.mod_lt _ hk
    simp only [fImE, WExp.eval, eval_sumE, fIv]
    rw [cv_vi (by omega) (by omega)]
    congr 3
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [cv_zR hi hl', cv_zI hi hl', cv_xR G hl' hj, cv_xI G hl' hj]

/-- **The intended values are a fixed point of the program**, whenever the values of the Cholesky
program on the normal equations `gRv`, `gIv`, `bRv`, `bIv` are (`CholC.Good`). -/
theorem childProg_fix (G : CholC.Good s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
    (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi)) :
    XIsFix (childProg k s e q f b w) (cv k s e q f b w vr vi zr zi) (nI k s) := by
  unfold childProg
  refine xIsFix_append.2 ⟨blkP_fix, xIsFix_append.2 ⟨?_, xIsFix_append.2 ⟨?_,
    xIsFix_append.2 ⟨?_, xIsFix_append.2 ⟨?_, ?_⟩⟩⟩⟩⟩
  · have : nI k s + (blkP k s e q f).length = oC k s := by simp [blkP, oC, oP]
    rw [this]; exact blkC_fix
  · have : nI k s + (blkP k s e q f).length + (blkC k s e f).length = oG k s := by
      simp [blkP, blkC, oG, oC, oP]
    rw [this]; exact blkG_fix
  · have : nI k s + (blkP k s e q f).length + (blkC k s e f).length + (blkG k s).length =
        oG k s + nIn s k := by simp [blkP, blkC, blkG, oG, oC, oP]
    rw [this]; exact blkX_fix G
  · have : nI k s + (blkP k s e q f).length + (blkC k s e f).length + (blkG k s).length +
        (blkX k s f w).length = oZ k s := by
      simp [blkP, blkC, blkG, blkX, prog_length, oZ, oG, oC, oP]
    rw [this]; exact blkZ_fix
  · have : nI k s + (blkP k s e q f).length + (blkC k s e f).length + (blkG k s).length +
        (blkX k s f w).length + (blkZ k s).length = oF k s := by
      simp [blkP, blkC, blkG, blkX, blkZ, prog_length, oF, oZ, oG, oC, oP]
    rw [this]; exact blkF_fix G

end Fix

end ChildC

end Refined

end LinearQuerySynthesis
