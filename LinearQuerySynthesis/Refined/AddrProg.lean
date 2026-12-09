/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LetTools

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The let-program of the refined oracle bit on raw addresses

The program reads one word per address bit: the `K₁ + K_W` bits of the mask, then the `A` bits of
the number `v`. It

1. decodes `v` in the radices of the registers of all levels, the data index, the tag digit `k`
   and the level digit `j` (`decP`, by `DivC.mixP`, short words only);
2. tests that the last quotient is `0`, i.e. that the tag is a lookup site (`valP`);
3. lays out the grid words of the encoder registers of the levels `1, …, J` and the words of the
   top matrix (hard-wired constants) as the inputs of the chain of levels (`adP`), and runs the
   chain (`ChainC.chP`), which computes the matrices of all levels along the history of `v`;
4. computes for every level the parities of the mask with the words of its permutation sites
   (`permP`);
5. selects the parity of the tag of the address (`finP`).

The value of the program at the address is its run `xletsEval`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrP

open SLC XC Exec Bin ChainC

section Layout

variable (n p : ℕ)

/-- The width of the mask. -/
abbrev KM : ℕ := Prm.K₁ n p + Prm.KW n p

/-- The width of the number. -/
abbrev AN : ℕ := addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p)

/-- The number of input words, one per address bit. -/
abbrev nIn : ℕ := KM n p + AN n p

/-- The register radices of all levels. -/
abbrev regR : List ℕ :=
  Dig.regRads (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n)
    (Prm.J n)

/-- The radices of the address number: the registers, the data index, the tag digit, the level. -/
def rads : List ℕ := regR n p ++ [2 ^ n, 8, Prm.J n + 1]

/-- The number of digits. -/
abbrev FD : ℕ := (rads n p).length

/-- The position of digit `f`. -/
def dg (f : ℕ) : ℕ := nIn n p + 3 * AN n p * f + 3 * (AN n p - 1) + 2

/-- The position of bit `k` of the last quotient. -/
def qb (k : ℕ) : ℕ := DivC.qpos (AN n p) (nIn n p) (fun k => KM n p + k) (FD n p) k

/-- The start of the validity test. -/
def oV : ℕ := nIn n p + 3 * AN n p * FD n p

/-- The start of the inputs of the chain. -/
def oA : ℕ := oV n p + AN n p + 1

/-- The number of inputs of the chain. -/
abbrev nCh : ℕ := inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n)

/-- The program of the chain of levels. -/
abbrev chainP : List XE :=
  chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
    (PrmB.eS n p) (Prm.J n)

/-- The start of the permutation blocks. -/
def oP : ℕ := oA n p + nCh n p + (chainP n p).length

/-- The largest number of labels of a level. -/
def Nm : ℕ := 2 ^ n

/-- The size of a permutation block. -/
def Bsz : ℕ := 2 * Nm n + 5

/-- The start of the selection. -/
def oR : ℕ := oP n p + Prm.J n * Bsz n

/-- The first digit of the encoder register of level `l ≥ 1`. -/
def lbase (l : ℕ) : ℕ := 9 + (l - 1) * (Prm.L n p * fieldDeg n + 16)

/-- The digit of grid word `q` within an encoder register. -/
def gq (q : ℕ) : ℕ :=
  if q = 0 then 14 + Prm.L n p * fieldDeg n
  else 14 + ((Prm.L n p - 1 - (q - 1) / fieldDeg n) * fieldDeg n +
    (fieldDeg n - 1 - (q - 1) % fieldDeg n))

/-- The digit of the data index (followed by the tag digit and the level digit). -/
def fU : ℕ := (regR n p).length

/-- The position of the label `ρ` of the encoder register of level `l`. -/
def pρ (l : ℕ) : ℕ := dg n p (lbase n p l + (Prm.L n p * fieldDeg n + 15))

/-- The position of the position word `pos(u)` of the selection of level `i + 1`. -/
def pPos (i u : ℕ) : ℕ :=
  oA n p + (AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
    (i * (1 + Prm.L n p * fieldDeg n) + ((1 + Prm.L n p * fieldDeg n) +
      SelC.posI (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1)) u)))

end Layout

section Entries

open WExp

variable (n p : ℕ)

/-- **The decoder.** -/
def decP : List XE :=
  DivC.mixP (PrmB.Wh n p) (AN n p) (nIn n p) (Dig.radF (rads n p)) (fun k => KM n p + k) (FD n p)

/-- Entry `k` of the validity test: the disjunction of the quotient bits `0, …, k`, then the
validity bit `1 - (disjunction of all)`. -/
def valEnt (k : ℕ) : XE :=
  if k = 0 then .e (.var (qb n p 0))
  else if k < AN n p then .e (orV (oV n p + (k - 1)) (qb n p k))
  else .e (.sub (.cst 1) (.var (oV n p + (AN n p - 1))))

/-- **The validity test.** -/
def valP : List XE := List.ofFn fun k : Fin (AN n p + 1) => valEnt n p k

/-- Entry `q` of the inputs of the chain: grid word `q mod (1 + L m)` of the level
`⌊q / (1 + L m)⌋ + 1`, then the words of the top matrix. -/
def adEnt (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) (q : ℕ) : XE :=
  if q < Prm.J n * (1 + Prm.L n p * fieldDeg n) then
    .e (.var (dg n p (lbase n p (q / (1 + Prm.L n p * fieldDeg n) + 1) +
      gq n p (q % (1 + Prm.L n p * fieldDeg n)))))
  else .e (.cst (matIn (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)) (PrmB.eS n p (Prm.J n)) M
    (q - Prm.J n * (1 + Prm.L n p * fieldDeg n))))

/-- **The inputs of the chain.** -/
def adP (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) : List XE :=
  List.ofFn fun q : Fin (nCh n p) => adEnt n p M q

/-- Entry `r` of the permutation block of level `i + 1` (block start `ob`): the indicators
`[ρ = u]`, `[pos(u) = ρ]`, the indicator `[ρ < k + s]`, the indices of `π(ρ)` and `π⁻¹(ρ)`, and the
two parities with the mask. -/
def pbEnt (i r : ℕ) : XE :=
  let W := PrmB.Wh n p
  let ob := oP n p + i * Bsz n
  let nl := dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)
  let pr := pρ n p (i + 1)
  if r < Nm n then
    (if r < nl then .e (eqE W (.var pr) (.cst r)) else .e (.cst 0))
  else if r < 2 * Nm n then
    (if r - Nm n < nl then .e (eqE W (.var (pPos n p i (r - Nm n))) (.var pr)) else .e (.cst 0))
  else if r = 2 * Nm n then .e (sumF nl fun u => .var (ob + u))
  else if r = 2 * Nm n + 1 then
    .e (.add (sumF nl fun u => .mul (.cst u) (.var (ob + Nm n + u)))
      (.mul (.sub (.cst 1) (.var (ob + 2 * Nm n))) (.var pr)))
  else if r = 2 * Nm n + 2 then
    .e (.add (sumF nl fun u => .mul (.var (ob + u)) (.var (pPos n p i u)))
      (.mul (.sub (.cst 1) (.var (ob + 2 * Nm n))) (.var pr)))
  else if r = 2 * Nm n + 3 then
    .e (sumF (Prm.K₁ n p) fun b => .mul (bitE (.var (ob + 2 * Nm n + 1)) b) (.var b))
  else .e (sumF (Prm.K₁ n p) fun b => .mul (bitE (.var (ob + 2 * Nm n + 2)) b) (.var b))

/-- **The permutation blocks** of the levels `1, …, J`. -/
def permP : List XE :=
  List.ofFn fun q : Fin (Prm.J n * Bsz n) => pbEnt n p (q / Bsz n) (q % Bsz n)

/-- Entry `q` of the selection: the indicators `[j = l]` (`l ≤ J`), `[k = c]` (`c < 8`), and the
selected parity. -/
def finEnt (q : ℕ) : XE :=
  let W := PrmB.Wh n p
  if q ≤ Prm.J n then .e (eqE W (.var (dg n p (fU n p + 2))) (.cst q))
  else if q < Prm.J n + 9 then .e (eqE W (.var (dg n p (fU n p + 1))) (.cst (q - (Prm.J n + 1))))
  else .e (.mul (.var (oV n p + AN n p)) (sumF (Prm.J n) fun i =>
    .mul (.var (oR n p + (i + 1)))
      (.add (.mul (.var (oR n p + (Prm.J n + 1 + 6)))
          (.var (oP n p + i * Bsz n + (2 * Nm n + 3))))
        (.mul (.var (oR n p + (Prm.J n + 1 + 7)))
          (.var (oP n p + i * Bsz n + (2 * Nm n + 4)))))))

/-- **The selection.** -/
def finP : List XE := List.ofFn fun q : Fin (Prm.J n + 10) => finEnt n p q

/-- **The program of the refined oracle bit** for the top matrix `M`. -/
def prog (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) : List XE :=
  decP n p ++ (valP n p ++ (adP n p M ++ ((chainP n p).map (XE.shift (oA n p)) ++
    (permP n p ++ finP n p))))

/-- The position of the output. -/
def outPos : ℕ := oR n p + (Prm.J n + 9)

end Entries

section Facts

variable (n p : ℕ)

theorem AN_pos : 1 ≤ AN n p := by
  unfold AN addrW
  apply Nat.succ_le_of_lt
  apply Nat.clog_pos (by norm_num)
  have h1 : 1 ≤ 2 ^ n * PrmB.cRTop n p := Nat.mul_pos (Nat.two_pow_pos n) (AddrS.cRTop_pos n p)
  nlinarith

theorem fU_eq : fU n p = 9 + Prm.J n * (Prm.L n p * fieldDeg n + 16) := Dig.regRads_length _ _ _ _ _ _ _ _

theorem FD_eq : FD n p = fU n p + 3 := by
  simp [FD, rads, fU, List.length_append]

theorem dg_lt {f : ℕ} (hf : f < FD n p) : dg n p f < oV n p := by
  have hA := AN_pos n p
  unfold dg oV
  have : 3 * AN n p * f + 3 * AN n p ≤ 3 * AN n p * FD n p := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hf
  omega

theorem dg_ge (f : ℕ) : nIn n p ≤ dg n p f := by unfold dg; omega

theorem qb_lt {k : ℕ} (hk : k < AN n p) : qb n p k < oV n p := by
  have hF : 1 ≤ FD n p := by rw [FD_eq]; omega
  obtain ⟨F, hFe⟩ : ∃ F, FD n p = F + 1 := ⟨FD n p - 1, by omega⟩
  unfold qb oV
  rw [hFe]
  simp only [DivC.qpos]
  rw [show 3 * AN n p * (F + 1) = 3 * AN n p * F + 3 * AN n p by ring]
  omega

theorem oV_lt_oA : oV n p < oA n p := by unfold oA; omega

theorem oA_le_oP : oA n p + nCh n p ≤ oP n p := by unfold oP; omega

theorem oP_le_oR : oP n p ≤ oR n p := by unfold oR; omega

theorem dimR_le_Nm {i : ℕ} (hi : i ≤ Prm.J n) : dimR (Prm.d₀ n) (Prm.s n) i ≤ Nm n :=
  (Prm.ok n 0).hDmax i hi

theorem lbase_add {l : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ Prm.J n) {j : ℕ}
    (hj : j < Prm.L n p * fieldDeg n + 16) : lbase n p l + j < fU n p := by
  rw [fU_eq]
  unfold lbase
  have : (l - 1) * (Prm.L n p * fieldDeg n + 16) + (Prm.L n p * fieldDeg n + 16) ≤
      Prm.J n * (Prm.L n p * fieldDeg n + 16) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem gq_lt (q : ℕ) : gq n p q < Prm.L n p * fieldDeg n + 16 := by
  unfold gq
  split_ifs with h
  · omega
  · have hL := (Prm.ok n p).hL1
    rcases Nat.eq_zero_or_pos (fieldDeg n) with hm | hm
    · rw [hm]; simp
    · obtain ⟨u, hu⟩ : ∃ u, u = (q - 1) / fieldDeg n := ⟨_, rfl⟩
      obtain ⟨r, hr⟩ : ∃ r, r = (q - 1) % fieldDeg n := ⟨_, rfl⟩
      rw [← hu, ← hr]
      have hrm : r < fieldDeg n := hr ▸ Nat.mod_lt _ hm
      have h1 : (Prm.L n p - 1 - u) * fieldDeg n ≤ (Prm.L n p - 1) * fieldDeg n :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (Prm.L n p - 1) * fieldDeg n + fieldDeg n = Prm.L n p * fieldDeg n := by
        rw [← Nat.succ_mul]; congr 1; omega
      generalize (Prm.L n p - 1 - u) * fieldDeg n = P1 at h1 ⊢
      generalize (Prm.L n p - 1) * fieldDeg n = P2 at h1 h2
      generalize Prm.L n p * fieldDeg n = P3 at h2 ⊢
      omega

end Facts

section OK

variable (n p : ℕ)

open WExp

theorem mixP_ok {W A o : ℕ} {Rs bp : ℕ → ℕ} (hbp : ∀ k < A, bp k < o) :
    ∀ F, XLetsOK (DivC.mixP W A o Rs bp F) o
  | 0 => fun j hj => absurd hj (by simp [DivC.mixP])
  | F + 1 => by
    rw [DivC.mixP]
    refine xLetsOK_append.2 ⟨mixP_ok hbp F, ?_⟩
    rw [DivC.mixP_length]
    apply DivC.div_ok
    intro k hk
    cases F with
    | zero => simp only [DivC.qpos]; have := hbp k hk; omega
    | succ F =>
      simp only [DivC.qpos]
      rw [show 3 * A * (F + 1) = 3 * A * F + 3 * A by ring]
      generalize 3 * A * F = X
      omega

theorem valP_ok : XLetsOK (valP n p) (oV n p) := by
  have hA := AN_pos n p
  refine xLetsOK_ofFn.2 fun k => ?_
  have hk := k.2
  unfold valEnt
  split_ifs with h0 h1
  · show qb n p 0 < oV n p + k
    have := qb_lt n p (k := 0) (by omega); omega
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> first
      | (show oV n p + ((k : ℕ) - 1) < oV n p + k; omega)
      | (show qb n p k < oV n p + k; have := qb_lt n p h1; omega)
  · exact ⟨trivial, by show oV n p + (AN n p - 1) < oV n p + k; omega⟩

theorem adP_ok (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) : XLetsOK (adP n p M) (oA n p) := by
  refine xLetsOK_ofFn_of_lt fun q => ?_
  have hq := q.2
  unfold adEnt
  split_ifs with h
  · show dg n p _ < oA n p
    have h0 : 0 < 1 + Prm.L n p * fieldDeg n := by omega
    have hl : (q : ℕ) / (1 + Prm.L n p * fieldDeg n) < Prm.J n :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    have := lbase_add n p (l := (q : ℕ) / (1 + Prm.L n p * fieldDeg n) + 1) (Nat.le_add_left 1 _)
      (Nat.succ_le_of_lt hl) (gq_lt n p ((q : ℕ) % (1 + Prm.L n p * fieldDeg n)))
    have h2 := dg_lt n p (f := lbase n p ((q : ℕ) / (1 + Prm.L n p * fieldDeg n) + 1) +
      gq n p ((q : ℕ) % (1 + Prm.L n p * fieldDeg n))) (by rw [FD_eq]; omega)
    have := oV_lt_oA n p
    omega
  · trivial

end OK


section ChainFacts

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
variable (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (eS : ℕ → ℕ)

omit [DecidableEq 𝔽] in
theorem chP_succ_length (i : ℕ) :
    (chP L m d₀ W Dτ s Kf eS (i + 1)).length =
      (PL L m d₀ W Dτ s Kf eS i).length + (inCh L m d₀ s i + (chP L m d₀ W Dτ s Kf eS i).length) := by
  rw [chP, seqProg_length, List.length_map]

omit [DecidableEq 𝔽] in
/-- **The frame of a level fits in the chain.** -/
theorem bL_frame : ∀ (i l : ℕ), l ≤ i →
    AddrS.bL L m d₀ W Dτ s Kf eS i l + (inCh L m d₀ s l + (chP L m d₀ W Dτ s Kf eS l).length) ≤
      inCh L m d₀ s i + (chP L m d₀ W Dτ s Kf eS i).length
  | 0, l, hl => by
    obtain rfl : l = 0 := by omega
    simp [AddrS.bL]
  | i + 1, l, hl => by
    rcases Nat.lt_or_ge i l with h | h
    · obtain rfl : l = i + 1 := by omega
      simp [AddrS.bL]
    · rw [AddrS.bL, ite_eq_right (by omega), chP_succ_length]
      have := bL_frame i l h
      omega

omit [DecidableEq 𝔽] in
/-- The position words of the selection of level `i + 1` lie in the frame of its program. -/
theorem selPos_lt (i : ℕ) {u : ℕ} (hu : u < dimR d₀ s i + s (i + 1)) :
    i * (1 + L * m) + ((1 + L * m) + SelC.posI (dimR d₀ s i) (s (i + 1)) u) <
      inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length := by
  have hdim : dimR d₀ s (i + 1) = dimR d₀ s i + s (i + 1) := rfl
  have hsel := SelC.selProg_length (k := dimR d₀ s i) (s := s (i + 1)) (e := eS (i + 1))
    (bs := onePassSelBits (dimR d₀ s i + s (i + 1)))
    (b := onePassMeshBits (dimR d₀ s i + s (i + 1)) (s (i + 1))) (W := W)
    (B := SelC.selB (dimR d₀ s i) (s (i + 1)))
  have hPL : (PL L m d₀ W Dτ s Kf eS i).length =
      (LevelC.selPL (dimR d₀ s i) (s (i + 1)) (eS (i + 1)) W).length +
        (StageC.nIn0 (dimR d₀ s i) (s (i + 1)) (1 + L * m) +
        (LevelC.stPL (dimR d₀ s i) (s (i + 1)) L m (Dτ + 5 * (i + 1)) (eS (i + 1)) W
          (Kf (s (i + 1)))).length) := by
    show (LevelC.lvP (dimR d₀ s i) (s (i + 1)) L m (Dτ + 5 * (i + 1)) (eS (i + 1)) W
      (Kf (s (i + 1)))).length = _
    simp [LevelC.lvP, LevelC.lvProg]
  have hposI : SelC.posI (dimR d₀ s i) (s (i + 1)) u < SelC.oO (dimR d₀ s i) (s (i + 1)) := by
    unfold SelC.posI SelC.oO SelC.oI; omega
  have hnW := LevelC.nW_le_oO (k := dimR d₀ s i) (s := s (i + 1))
  have hin : inCh L m d₀ s (i + 1) =
      (i + 1) * (1 + L * m) + 2 * ((dimR d₀ s i + s (i + 1)) * (dimR d₀ s i + s (i + 1))) := by
    unfold inCh; rw [hdim]
  have hnW' : StageC.nW (dimR d₀ s i) (s (i + 1)) =
      2 * ((dimR d₀ s i + s (i + 1)) * (dimR d₀ s i + s (i + 1))) := rfl
  rw [hin, hPL]
  have : (LevelC.selPL (dimR d₀ s i) (s (i + 1)) (eS (i + 1)) W).length =
      SelC.oO (dimR d₀ s i) (s (i + 1)) +
        2 * ((dimR d₀ s i + s (i + 1)) * (dimR d₀ s i + s (i + 1))) -
        StageC.nW (dimR d₀ s i) (s (i + 1)) := hsel
  rw [this, Nat.succ_mul]
  omega

end ChainFacts

section OK2

variable (n p : ℕ)

open WExp

theorem pPos_lt {i u : ℕ} (hi : i < Prm.J n)
    (hu : u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) : pPos n p i u < oP n p := by
  have h1 := selPos_lt (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) i hu
  have h2 := bL_frame (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) (by omega)
  have h3 := chP_succ_length (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
    (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) i
  unfold pPos oP nCh chainP
  omega

theorem pρ_lt {i : ℕ} (hi : i < Prm.J n) : pρ n p (i + 1) < oV n p := by
  unfold pρ
  apply dg_lt
  have := lbase_add n p (l := i + 1) (by omega) (by omega)
    (j := Prm.L n p * fieldDeg n + 15) (by omega)
  rw [FD_eq]; omega

theorem nl_le {i : ℕ} (hi : i < Prm.J n) :
    dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) ≤ Nm n :=
  dimR_le_Nm n (i := i + 1) (by omega)

theorem permP_ok : XLetsOK (permP n p) (oP n p) := by
  refine xLetsOK_ofFn.2 fun q => ?_
  have hq := q.2
  have hB : 0 < Bsz n := by unfold Bsz; omega
  set i := (q : ℕ) / Bsz n with hi
  set r := (q : ℕ) % Bsz n with hr
  have hqe : (q : ℕ) = i * Bsz n + r := by rw [hi, hr]; exact (Nat.div_add_mod' _ _).symm
  have hiJ : i < Prm.J n := by
    rw [hi]; exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm _ _))
  have hrB : r < Bsz n := Nat.mod_lt _ hB
  have hnl := nl_le n hiJ
  have hpr := pρ_lt n p hiJ
  have hVP : oV n p < oP n p := lt_of_lt_of_le (oV_lt_oA n p) (by have := oA_le_oP n p; omega)
  have hpos : ∀ u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1), pPos n p i u < oP n p :=
    fun u hu => pPos_lt n p hiJ hu
  have hK : Prm.K₁ n p ≤ KM n p := Nat.le_add_right _ _
  have hKn : KM n p ≤ oP n p := by
    have : nIn n p = KM n p + AN n p := rfl
    have := dg_ge n p 0; have := dg_lt n p (f := 0) (by rw [FD_eq]; omega); omega
  rw [hqe]
  unfold pbEnt Bsz at *
  simp only []
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact eqE_varsLt (show pρ n p (i + 1) < _ by omega) trivial
  · trivial
  · exact eqE_varsLt (show pPos n p i (r - Nm n) < _ from by have := hpos _ h4; omega)
      (show pρ n p (i + 1) < _ by omega)
  · trivial
  · exact sumF_varsLt _ _ fun u hu => show oP n p + i * (2 * Nm n + 5) + u < _ by omega
  · refine ⟨sumF_varsLt _ _ fun u hu => ⟨trivial, show _ < _ by omega⟩,
      ⟨trivial, show _ < _ by omega⟩, show _ < _ by omega⟩
  · refine ⟨sumF_varsLt _ _ fun u hu => ⟨show _ < _ by omega, show _ < _ by have := hpos u hu; omega⟩,
      ⟨trivial, show _ < _ by omega⟩, show _ < _ by omega⟩
  · exact sumF_varsLt _ _ fun b hb => ⟨bitE_varsLt (show _ < _ by omega) b, show b < _ by omega⟩
  · exact sumF_varsLt _ _ fun b hb => ⟨bitE_varsLt (show _ < _ by omega) b, show b < _ by omega⟩

theorem finP_ok : XLetsOK (finP n p) (oR n p) := by
  refine xLetsOK_ofFn.2 fun q => ?_
  have hq := q.2
  have hd1 := dg_lt n p (f := fU n p + 1) (by rw [FD_eq]; omega)
  have hd2 := dg_lt n p (f := fU n p + 2) (by rw [FD_eq]; omega)
  have hVA := oV_lt_oA n p
  have hAP := oA_le_oP n p
  have hPR := oP_le_oR n p
  have hR : oR n p = oP n p + Prm.J n * Bsz n := rfl
  unfold finEnt
  simp only []
  split_ifs with h1 h2
  · exact eqE_varsLt (show _ < _ by omega) trivial
  · exact eqE_varsLt (show _ < _ by omega) trivial
  · have hA' : oA n p = oV n p + AN n p + 1 := rfl
    refine ⟨show _ < _ by omega, sumF_varsLt _ _ fun i hi => ?_⟩
    have : (i + 1) * Bsz n ≤ Prm.J n * Bsz n := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    unfold Bsz at *
    exact ⟨show _ < _ by omega, ⟨⟨show _ < _ by omega, show _ < _ by omega⟩,
      ⟨show _ < _ by omega, show _ < _ by omega⟩⟩⟩

end OK2

section Prog

variable (n p : ℕ)

theorem decP_length : (decP n p).length = 3 * AN n p * FD n p := DivC.mixP_length _ _ _ _ _ _

theorem valP_length : (valP n p).length = AN n p + 1 := List.length_ofFn

theorem adP_length (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) : (adP n p M).length = nCh n p :=
  List.length_ofFn

theorem permP_length : (permP n p).length = Prm.J n * Bsz n := List.length_ofFn

theorem finP_length : (finP n p).length = Prm.J n + 10 := List.length_ofFn

/-- **The program reads earlier variables only.** -/
theorem prog_ok (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) (hch : XLetsOK (chainP n p) (nCh n p)) :
    XLetsOK (prog n p M) (nIn n p) := by
  have e1 : nIn n p + (decP n p).length = oV n p := by rw [decP_length]; rfl
  have e2 : oV n p + (valP n p).length = oA n p := by rw [valP_length]; rfl
  have e3 : oA n p + (adP n p M).length = oA n p + nCh n p := by rw [adP_length]
  have e4 : oA n p + nCh n p + ((chainP n p).map (XE.shift (oA n p))).length = oP n p := by
    rw [List.length_map]; rfl
  have e5 : oP n p + (permP n p).length = oR n p := by rw [permP_length]; rfl
  unfold prog
  refine xLetsOK_append.2 ⟨mixP_ok (fun k hk => show KM n p + k < KM n p + AN n p by omega) _, ?_⟩
  rw [e1]
  refine xLetsOK_append.2 ⟨valP_ok n p, ?_⟩
  rw [e2]
  refine xLetsOK_append.2 ⟨adP_ok n p M, ?_⟩
  rw [e3]
  refine xLetsOK_append.2 ⟨?_, ?_⟩
  · have := xLetsOK_map_shift (b := oA n p) hch
    rwa [Nat.add_comm] at this
  · rw [e4]
    refine xLetsOK_append.2 ⟨permP_ok n p, ?_⟩
    rw [e5]
    exact finP_ok n p

end Prog

section ChainAt

variable (n p : ℕ)

/-- The top matrix of the input. -/
noncomputable abbrev Mtop (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    Mat (Prm.d₀ n) (Prm.s n) (Prm.J n) :=
  Prm.toTopQ n (Prm.inQC n p Uin)

/-- **The chain of the refined evaluator at its parameters**, for an admissible input and any
history: the conclusions of `chain_parts`. -/
theorem chain_at (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (zs : ℕ → BGrid (Prm.L n p) (fieldDeg n)) :
    XLetsOK (chainP n p) (nCh n p) ∧
      XIsFix (chainP n p) (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
        (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (Mtop n p Uin) zs) (nCh n p) ∧
      (∀ y ∈ chainP n p, y.AllIn (PrmB.Wh n p) (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n)
          (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (Mtop n p Uin) zs) ∧
        y.Pre (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
          (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (Mtop n p Uin) zs)) ∧
      (∀ u < nCh n p, chIn (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (PrmB.eS n p) (Prm.J n)
          (Mtop n p Uin) zs u = chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
          (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (Mtop n p Uin) zs u) ∧
      AddrS.Inv (PrmB.eS n p) (Prm.τ₀ n p) (Prm.J n) (Mtop n p Uin) := by
  have h := Prm.ok n p
  have hτ₀ : Prm.τ₀ n p = (1 / 2 : ℝ) ^ Prm.Dτ n p := rfl
  have heS : ∀ l < Prm.J n, PrmB.eS n p l = stepBits (dimR (Prm.d₀ n) (Prm.s n) l) (Prm.s n (l + 1))
      (Prm.Dτ n p + 5 * (l + 1)) := fun l hl => by unfold PrmB.eS; rw [ite_eq_left hl]
  have hden : ∀ x y, DenC (2 ^ PrmB.eS n p (Prm.J n)) (Prm.toTopQ n (Prm.inQC n p Uin) x y) := by
    intro x y
    unfold PrmB.eS
    rw [ite_eq_right (lt_irrefl _)]
    exact DyC.denC_toQC _
  have hUc : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      Matrix.unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have hnorm : ‖cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU i j
  have htop : cm (Prm.toTopQ n (Prm.inQC n p Uin)) -
      Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix
        (Prm.topEquiv n) (Prm.topEquiv n) := by
    ext i j; rfl
  have hUe : ‖cm (Prm.toTopQ n (Prm.inQC n p Uin)) -
      Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.τ₀ n p * (1 / 17) ^ Prm.J n := by
    rw [htop]
    exact ((norm_submatrix_le _ (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans
      hnorm).trans h.htol17
  obtain ⟨c1, c2, c3, c4, -, -, -⟩ := chain_parts (Kf := PrmB.Kf n) hτ₀ h.hτ1 zs (Prm.J n) h.hstep
    heS (fun l hl => PrmB.lvW_all n p hl) _ hden _ hUc hUe
  exact ⟨c1, c2, c3, c4, hden, _, hUc, hUe⟩

end ChainAt

end AddrP

end Refined

end LinearQuerySynthesis
