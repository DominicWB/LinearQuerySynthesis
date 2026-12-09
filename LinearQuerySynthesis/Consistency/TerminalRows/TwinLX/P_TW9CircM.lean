import LinearQuerySynthesis.Refined.Compose
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit
set_option autoImplicit false

/-!
* `lcomp_append`, `lcG_take_succ`: `lcomp` over `p ++ q`; the program prefix `take (j + 1)`.
* `kk`, `RR`: the first free wire and the register words before instruction `j` of `lwcirc`;
  `lcG_eq`: the gates of `lwcirc` are the gates of the instructions, each at `kk j` with `RR j`.
* `RRf`: the final words (`lwout`); `RR_eq_RRf`: the words below register `nIn + j` are final
  before instruction `j`.
* Explicit forms of the gates and words of each instruction (`natG_eq`, `addW_eq`, `addSum_eq`,
  `notW_eq`, `selG_eq`, `selO_eq`, `sarW_getD`, `shl_getD`, `mulG_eq`), the gate counts (`lenF`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

/-! ### `lcomp` over a program prefix -/

theorem lcomp_append (W z0 z1 : ℕ) : ∀ (p q : List LIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    lcomp W z0 z1 k R n (p ++ q) =
      ((lcomp W z0 z1 k R n p).1 ++ (lcomp W z0 z1 (k + (lcomp W z0 z1 k R n p).1.length)
          (lcomp W z0 z1 k R n p).2 (n + p.length) q).1,
        (lcomp W z0 z1 (k + (lcomp W z0 z1 k R n p).1.length) (lcomp W z0 z1 k R n p).2
          (n + p.length) q).2)
  | [], q, k, R, n => by simp [lcomp]
  | ins :: p, q, k, R, n => by
    rw [List.cons_append, lcomp, lcomp, lcomp_append W z0 z1 p q]
    simp only [List.append_assoc, List.length_append, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1 p.length]

theorem lcomp_R_lt (W z0 z1 : ℕ) : ∀ (p : List LIns) (k : ℕ) (R : ℕ → List ℕ) (n r : ℕ), r < n →
    (lcomp W z0 z1 k R n p).2 r = R r
  | [], k, R, n, r, _ => rfl
  | ins :: p, k, R, n, r, h => by
    rw [lcomp]
    simp only
    rw [lcomp_R_lt W z0 z1 p _ _ (n + 1) r (by omega), Function.update_of_ne (by omega)]

theorem lcomp_single (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (ins : LIns) :
    lcomp W z0 z1 k R n [ins] =
      ((lcompIns W z0 z1 k R ins).1, Function.update R n (lcompIns W z0 z1 k R ins).2) := by
  simp [lcomp]

section Prog

variable (W nIn : ℕ) (prog : List LIns)

/-- The compiler of `lwcirc` on a program. -/
abbrev lcG (p : List LIns) : List Gt × (ℕ → List ℕ) :=
  lcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn p

/-- **The first free wire before instruction `j`.** -/
def kk (j : ℕ) : ℕ := nIn * W + 2 + (lcG W nIn (prog.take j)).1.length

/-- **The register words before instruction `j`.** -/
def RR (j : ℕ) : ℕ → List ℕ := (lcG W nIn (prog.take j)).2

/-- **The final register words** (`lwout`). -/
def RRf : ℕ → List ℕ := (lcG W nIn prog).2

/-- A default instruction. -/
def dI : LIns := .w (.cst 0)

theorem lcG_take_succ {j : ℕ} (hj : j < prog.length) :
    lcG W nIn (prog.take (j + 1)) =
      ((lcG W nIn (prog.take j)).1 ++ (lcompIns W (nIn * W) (nIn * W + 1) (kk W nIn prog j)
          (RR W nIn prog j) (prog.getD j dI)).1,
        Function.update (RR W nIn prog j) (nIn + j)
          (lcompIns W (nIn * W) (nIn * W + 1) (kk W nIn prog j) (RR W nIn prog j) (prog.getD j dI)).2) := by
  have ht : prog.take (j + 1) = prog.take j ++ [prog.getD j dI] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj]
    rfl
  rw [ht, lcG, lcomp_append, lcomp_single]
  simp only [List.length_take, Nat.min_eq_left hj.le, kk, RR, lcG, Nat.add_assoc]

theorem kk_succ {j : ℕ} (hj : j < prog.length) :
    kk W nIn prog (j + 1) = kk W nIn prog j + (lcompIns W (nIn * W) (nIn * W + 1) (kk W nIn prog j)
      (RR W nIn prog j) (prog.getD j dI)).1.length := by
  rw [kk, lcG_take_succ W nIn prog hj, kk]
  simp only [List.length_append]
  omega

theorem RR_succ {j : ℕ} (hj : j < prog.length) :
    RR W nIn prog (j + 1) = Function.update (RR W nIn prog j) (nIn + j)
      (lcompIns W (nIn * W) (nIn * W + 1) (kk W nIn prog j) (RR W nIn prog j) (prog.getD j dI)).2 := by
  rw [RR, lcG_take_succ W nIn prog hj]

theorem kk_zero : kk W nIn prog 0 = nIn * W + 2 := by simp [kk, lcG, lcomp]

theorem RR_zero : RR W nIn prog 0 = inWords W := by simp [RR, lcG, lcomp]

/-- **The gates of the program prefix**, instruction by instruction. -/
theorem lcG_take_eq : ∀ j, j ≤ prog.length → (lcG W nIn (prog.take j)).1 =
    (List.range j).flatMap fun i => (lcompIns W (nIn * W) (nIn * W + 1) (kk W nIn prog i)
      (RR W nIn prog i) (prog.getD i dI)).1
  | 0, _ => by simp [lcG, lcomp]
  | j + 1, hj => by
    rw [lcG_take_succ W nIn prog (by omega), lcG_take_eq j (by omega), List.range_succ,
      List.flatMap_append, List.flatMap_singleton]

/-- **The gates of `lwcirc`**, instruction by instruction. -/
theorem lcG_eq : (lcG W nIn prog).1 =
    (List.range prog.length).flatMap fun i => (lcompIns W (nIn * W) (nIn * W + 1) (kk W nIn prog i)
      (RR W nIn prog i) (prog.getD i dI)).1 := by
  rw [← lcG_take_eq W nIn prog prog.length le_rfl, List.take_length]

theorem lwcirc_eq : lwcirc W nIn prog = Gt.const 0 :: Gt.const 1 :: (lcG W nIn prog).1 := rfl

theorem lwout_eq : lwout W nIn prog = RRf W nIn prog := rfl

/-- **The words below register `nIn + j` are final before instruction `j`.** -/
theorem RR_eq_RRf {j : ℕ} (hj : j ≤ prog.length) {r : ℕ} (hr : r < nIn + j) :
    RR W nIn prog j r = RRf W nIn prog r := by
  have h := lcomp_append W (nIn * W) (nIn * W + 1) (prog.take j) (prog.drop j) (nIn * W + 2) (inWords W) nIn
  rw [List.take_append_drop] at h
  rw [RRf, lcG, h]
  simp only
  rw [lcomp_R_lt _ _ _ _ _ _ _ r (by simp [Nat.min_eq_left hj]; omega)]
  rfl

theorem RRf_lt {r : ℕ} (hr : r < nIn) : RRf W nIn prog r = inWords W r := by
  rw [← RR_eq_RRf W nIn prog (Nat.zero_le _) (by omega), RR_zero]

theorem RRf_ins {j : ℕ} (hj : j < prog.length) :
    RRf W nIn prog (nIn + j) = (lcompIns W (nIn * W) (nIn * W + 1) (kk W nIn prog j) (RR W nIn prog j)
      (prog.getD j dI)).2 := by
  rw [← RR_eq_RRf W nIn prog (j := j + 1) (by omega) (by omega), RR_succ W nIn prog hj,
    Function.update_self]

/-- **Every word has `W` wires.** -/
theorem length_RR : ∀ j, j ≤ prog.length → ∀ r, (RR W nIn prog j r).length = W
  | 0, _, r => by simp [RR_zero, inWords]
  | j + 1, hj, r => by
    rw [RR_succ W nIn prog (by omega)]
    by_cases h : r = nIn + j
    · subst h
      rw [Function.update_self]
      exact (lcompIns_len (length_RR j (by omega)) _).2
    · rw [Function.update_of_ne h]; exact length_RR j (by omega) r

theorem length_RRf (r : ℕ) : (RRf W nIn prog r).length = W := by
  rw [RRf, ← List.take_length (l := prog)]
  exact length_RR W nIn prog prog.length le_rfl r

end Prog

/-! ### Explicit forms of the gates and words of an instruction -/

theorem natG_eq : ∀ (W m : ℕ), natG W m = (List.range W).map fun t => Gt.const ((m / 2 ^ t % 2 : ℕ) : ZMod 2)
  | 0, _ => rfl
  | W + 1, m => by
    rw [natG, natG_eq W (m / 2), List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by simp) (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.div_div_eq_div_mul, ← pow_succ']

/-- Bit `t` of the low `W` bits of `c`. -/
theorem cst_bit (c : ℤ) {W t : ℕ} (ht : t < W) :
    (((c % 2 ^ W).toNat / 2 ^ t % 2 : ℕ) : ℤ) = c / 2 ^ t % 2 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.SLC.bit_emod, *]

theorem addW_eq : ∀ (as bs : List ℕ) (k c : ℕ), as.length = bs.length →
    addW k as bs c = (List.range as.length).flatMap fun b =>
      fullAdd (k + 5 * b) (as.getD b 0) (bs.getD b 0) (if b = 0 then c else k + 5 * b - 1)
  | [], _, k, c, _ => by simp [addW]
  | a :: as, [], k, c, h => by simp at h
  | a :: as, b :: bs, k, c, h => by
    rw [addW, addW_eq as bs (k + 5) (k + 4) (by simpa using h), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    refine congrArg₂ (· ++ ·) (by simp) (List.flatMap_congr fun x _ => ?_)
    simp only [Nat.succ_eq_add_one, List.getD_cons_succ]
    have e1 : k + 5 + 5 * x = k + 5 * (x + 1) := by ring
    have e2 : (if x = 0 then k + 4 else k + 5 + 5 * x - 1) =
        (if x + 1 = 0 then c else k + 5 * (x + 1) - 1) := by
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      split_ifs <;> omega
    rw [e2, e1]

theorem addSum_eq : ∀ (as bs : List ℕ) (k c : ℕ), as.length = bs.length →
    addSum k as bs c = (List.range as.length).map fun b => k + 5 * b + 1
  | [], _, k, c, _ => by simp [addSum]
  | a :: as, [], k, c, h => by simp at h
  | a :: as, b :: bs, k, c, h => by
    rw [addSum, addSum_eq as bs (k + 5) (k + 4) (by simpa using h), List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by ring) (List.map_congr_left fun x _ => ?_)
    simp only [Function.comp_apply, Nat.succ_eq_add_one]; ring

theorem notW_eq : ∀ (k : ℕ) (as : List ℕ), notW k as = as.map Gt.not
  | _, [] => rfl
  | k, a :: as => by rw [notW, notW_eq (k + 1) as, List.map_cons]

theorem selG_eq : ∀ (as bs : List ℕ) (k c : ℕ), as.length = bs.length →
    selG k c as bs = (List.range as.length).flatMap fun b =>
      [Gt.xor (as.getD b 0) (bs.getD b 0), Gt.and c (k + 3 * b), Gt.xor (bs.getD b 0) (k + 3 * b + 1)]
  | [], _, k, c, _ => by simp [selG]
  | a :: as, [], k, c, h => by simp at h
  | a :: as, b :: bs, k, c, h => by
    rw [selG, selG_eq as bs (k + 3) c (by simpa using h), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    refine congrArg₂ (· ++ ·) (by simp) (List.flatMap_congr fun x _ => ?_)
    simp only [Nat.succ_eq_add_one, List.getD_cons_succ]
    rw [show k + 3 + 3 * x = k + 3 * (x + 1) by ring]

theorem selO_eq : ∀ (as bs : List ℕ) (k : ℕ), as.length = bs.length →
    selO k as bs = (List.range as.length).map fun b => k + 3 * b + 2
  | [], _, k, _ => by simp [selO]
  | a :: as, [], k, h => by simp at h
  | a :: as, b :: bs, k, h => by
    rw [selO, selO_eq as bs (k + 3) (by simpa using h), List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by ring) (List.map_congr_left fun x _ => ?_)
    simp only [Function.comp_apply, Nat.succ_eq_add_one]; ring

theorem sarW_getD {as : List ℕ} {W : ℕ} (h : as.length = W) (c : ℕ) {b : ℕ} (hb : b < W) :
    (sarW as c).getD b 0 = if c < W - b then as.getD (b + c) 0 else as.getD (W - 1) 0 := by
  simp only [sarW, List.getD_eq_getElem?_getD, List.getElem?_drop]
  split_ifs with h1
  · rw [List.getElem?_append_left (by omega), Nat.add_comm c b]
  · rw [List.getElem?_append_right (by omega)]
    simp [show c + b - W < c by omega, topW, h, List.getD_eq_getElem?_getD]

theorem shl_getD (as : List ℕ) {W : ℕ} (s z : ℕ) {b : ℕ} (hb : b < W) :
    ((List.replicate s z ++ as).take W).getD b 0 = if b < s then z else as.getD (b - s) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hb, ↓reduceIte]
  split_ifs with h1
  · rw [List.getElem?_append_left (by simp; omega)]; simp [h1]
  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]

/-! ### The multiplier -/

/-- The first wire of step `j` of the multiplier started at `k`. -/
def mst (W k : ℕ) : ℕ → ℕ
  | 0 => k
  | j + 1 => mst W k j + (6 * W - j)

theorem mst_succ (W k j : ℕ) : mst W k (j + 1) = mst W k j + (6 * W - j) := rfl

theorem mst_add (W k : ℕ) : ∀ j, mst W k j = k + mst W 0 j
  | 0 => by simp [mst]
  | j + 1 => by rw [mst_succ, mst_succ, mst_add W k j]; ring

/-- `2 mst + j (j - 1) = 2 k + 12 W j`. -/
theorem mst_closed (W k : ℕ) : ∀ j, j ≤ W → 2 * (mst W k j : ℤ) + (j : ℤ) * ((j : ℤ) - 1) = 2 * k + 12 * W * j
  | 0, _ => by simp [mst]
  | j + 1, h => by
    have ih := mst_closed W k j (by omega)
    rw [mst_succ]
    push_cast [show j ≤ 6 * W by omega]
    linarith

/-- The accumulator word before step `j`. -/
def macc (W z0 k j : ℕ) : List ℕ :=
  if j = 0 then List.replicate W z0 else (List.range W).map fun b => mst W k j - 5 * W + 5 * b + 1

/-- The gates of step `j`. -/
def mstep (W z0 : ℕ) (as bs : List ℕ) (k j : ℕ) : List Gt :=
  (List.range (W - j)).map (fun t => Gt.and (as.getD t 0) (bs.getD j 0)) ++
    addW (mst W k j + (W - j)) (macc W z0 k j)
      ((List.range W).map fun b => if b < j then z0 else mst W k j + b - j) z0

theorem length_macc (W z0 k j : ℕ) : (macc W z0 k j).length = W := by
  unfold macc; split_ifs <;> simp

theorem take_map_eq {α : Type*} (as : List ℕ) (f : ℕ → α) {m : ℕ} (hm : m ≤ as.length) :
    (as.take m).map f = (List.range m).map fun t => f (as.getD t 0) := by
  refine List.ext_getElem (by simp; omega) fun t h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_take, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp at h2; omega)]
  rfl

theorem rep_range_eq (z s : ℕ) {j W : ℕ} (hj : j ≤ W) :
    List.replicate j z ++ List.range' s (W - j) = (List.range W).map fun b => if b < j then z else s + b - j := by
  refine List.ext_getElem (by simp; omega) fun t h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  split_ifs with ht
  · rw [List.getElem_append_left (by simp; omega)]; simp
  · rw [List.getElem_append_right (by simp; omega)]; simp; omega

theorem mulAux_eq {W z0 : ℕ} {as bs : List ℕ} (k : ℕ) (has : as.length = W) :
    ∀ (n j : ℕ) (bs' : List ℕ), j + n = W → bs'.length = n → (∀ i < n, bs'.getD i 0 = bs.getD (j + i) 0) →
      mulAux W z0 as (mst W k j) (macc W z0 k j) j bs' =
        ((List.range' j n).flatMap (mstep W z0 as bs k), macc W z0 k W) ∧
      (mulAux W z0 as (mst W k j) (macc W z0 k j) j bs').1.length + mst W k j = mst W k W
  | 0, j, bs', h, hl, _ => by
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp only [Nat.add_zero] at h
    subst h
    simp [mulAux]
  | n + 1, j, [], _, hl, _ => by simp at hl
  | n + 1, j, b0 :: bs'', h, hl, hb => by
    have hb0 : b0 = bs.getD j 0 := by simpa using hb 0 (by omega)
    subst hb0
    have hst : (SLC.mulStep W z0 as (mst W k j) (macc W z0 k j) j (bs.getD j 0)).1 = mstep W z0 as bs k j := by
      simp only [SLC.mulStep, andG, mstep]
      rw [take_map_eq _ _ (by omega), rep_range_eq _ _ (by omega)]
    have hlen : (SLC.mulStep W z0 as (mst W k j) (macc W z0 k j) j (bs.getD j 0)).1.length = 6 * W - j := by
      rw [mulStep_length _ has (length_macc W z0 k j) (by omega)]; omega
    have hacc : (SLC.mulStep W z0 as (mst W k j) (macc W z0 k j) j (bs.getD j 0)).2 = macc W z0 k (j + 1) := by
      rw [show (SLC.mulStep W z0 as (mst W k j) (macc W z0 k j) j (bs.getD j 0)).2 =
          addSum (mst W k j + (W - j)) (macc W z0 k j)
            (List.replicate j z0 ++ List.range' (mst W k j) (W - j)) z0 from rfl,
        addSum_eq _ _ _ _ (by rw [length_macc]; simp; omega), length_macc]
      simp only [macc, Nat.succ_ne_zero, ↓reduceIte]
      refine List.map_congr_left fun x _ => ?_
      rw [mst_succ]; omega
    have ih := mulAux_eq (z0 := z0) (bs := bs) k has n (j + 1) bs'' (by omega) (by simpa using hl) (fun i hi => by
      have := hb (i + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    rw [mulAux]
    simp only
    rw [hlen, hacc, ← mst_succ]
    refine ⟨?_, ?_⟩
    · rw [ih.1, hst, List.range'_succ, List.flatMap_cons]
    · rw [List.length_append, hlen]
      have := ih.2
      have e := mst_succ W k j
      omega

theorem mulG_eq {W z0 : ℕ} (k : ℕ) {as bs : List ℕ} (has : as.length = W) (hbs : bs.length = W) :
    mulG W z0 k as bs = ((List.range W).flatMap (mstep W z0 as bs k), macc W z0 k W) ∧
      (mulG W z0 k as bs).1.length + k = mst W k W := by
  have h := mulAux_eq (z0 := z0) (bs := bs) k has W 0 bs (by omega) hbs (fun i _ => by simp)
  have e0 : macc W z0 k 0 = List.replicate W z0 := by simp [macc]
  rw [show mst W k 0 = k from rfl, e0] at h
  rw [List.range_eq_range']
  exact h

/-! ### Gate counts and words -/

/-- **The gates of an instruction** on `W`-bit words. -/
def lenF (W : ℕ) : LIns → ℕ
  | .w (.cst _) => W
  | .w (.add _ _) => 5 * W
  | .w (.sub _ _) => 6 * W
  | .w (.mul _ _) => mst W 0 W
  | .w (.sar _ _) => 0
  | .sel _ _ _ => 3 * W
  | .shl _ _ => 0

theorem length_lcompIns {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W) (ins : LIns) :
    (lcompIns W z0 z1 k R ins).1.length = lenF W ins := by
  rcases ins with (c | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, c⟩) | ⟨c, i, j⟩ | ⟨i, s⟩
  · simp [lcompIns, compIns, natG_length, lenF]
  · simp only [lcompIns, compIns, lenF]; rw [addW_length _ _ _ _ (by rw [hR, hR]), hR]
  · simp only [lcompIns, compIns, lenF]; rw [subG_length _ _ _ _ (by rw [hR, hR]), hR]
  · simp only [lcompIns, compIns, lenF]
    have := (mulG_eq (z0 := z0) k (hR i) (hR j)).2
    rw [mst_add] at this
    show (mulG W z0 k (R i) (R j)).1.length = mst W 0 W
    omega
  · simp [lcompIns, compIns, lenF]
  · simp only [lcompIns, lenF]; rw [selG_length _ _ _ _ (by rw [hR, hR]), hR]
  · simp [lcompIns, lenF]

/-! ### One instruction, explicitly -/

/-- Step `j` of the multiplier on the bit functions `ra`, `rb`. -/
def mstepF (W z0 : ℕ) (ra rb : ℕ → ℕ) (k j : ℕ) : List Gt :=
  (List.range (W - j)).map (fun t => Gt.and (ra t) (rb j)) ++
    addW (mst W k j + (W - j)) (macc W z0 k j)
      ((List.range W).map fun b => if b < j then z0 else mst W k j + b - j) z0

/-- **The gates of an instruction** at the first free wire `k`, bit `b` of register `i` being `rd i b`. -/
def gateF (W z0 z1 k : ℕ) (rd : ℕ → ℕ → ℕ) : LIns → List Gt
  | .w (.cst c) => natG W (c % 2 ^ W).toNat
  | .w (.add i j) => (List.range W).flatMap fun b =>
      fullAdd (k + 5 * b) (rd i b) (rd j b) (if b = 0 then z0 else k + 5 * b - 1)
  | .w (.sub i j) => (List.range W).map (fun b => Gt.not (rd j b)) ++ (List.range W).flatMap fun b =>
      fullAdd (k + W + 5 * b) (rd i b) (k + b) (if b = 0 then z1 else k + W + 5 * b - 1)
  | .w (.mul i j) => (List.range W).flatMap (mstepF W z0 (rd i) (rd j) k)
  | .w (.sar _ _) => []
  | .sel c i j => (List.range W).flatMap fun b =>
      [Gt.xor (rd i b) (rd j b), Gt.and (rd c 0) (k + 3 * b), Gt.xor (rd j b) (k + 3 * b + 1)]
  | .shl _ _ => []

/-- **Bit `b` of the word of an instruction** (`k'` the first wire after its gates). -/
def cellF (W z0 k k' : ℕ) (rd : ℕ → ℕ → ℕ) : LIns → ℕ → ℕ
  | .w (.cst _), b => k + b
  | .w (.add _ _), b => k + 5 * b + 1
  | .w (.sub _ _), b => k + W + 5 * b + 1
  | .w (.mul _ _), b => k' - 5 * W + 5 * b + 1
  | .w (.sar i c), b => if c < W - b then rd i (b + c) else rd i (W - 1)
  | .sel _ _ _, b => k + 3 * b + 2
  | .shl i s, b => if b < s then z0 else rd i (b - s)

theorem map_getD_eq {as : List ℕ} {W : ℕ} (h : as.length = W) :
    as = (List.range W).map fun b => as.getD b 0 := by
  refine List.ext_getElem (by simp [h]) fun t h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem gate_eq {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W) (hW : 1 ≤ W) (ins : LIns) :
    (lcompIns W z0 z1 k R ins).1 = gateF W z0 z1 k (fun i b => (R i).getD b 0) ins := by
  rcases ins with (c | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, c⟩) | ⟨c, i, j⟩ | ⟨i, s⟩
  · rfl
  · simp only [lcompIns, compIns, gateF]; rw [addW_eq _ _ _ _ (by rw [hR, hR]), hR]
  · simp only [lcompIns, compIns, gateF, SLC.subG]
    rw [notW_eq, hR j, addW_eq _ _ _ _ (by simp [hR]), hR i]
    congr 1
    · conv_lhs => rw [map_getD_eq (hR j), List.map_map]
      rfl
    · refine List.flatMap_congr fun b hb => ?_
      rw [List.mem_range] at hb
      simp [List.getD_eq_getElem?_getD, List.getElem?_range' hb]
  · simp only [lcompIns, compIns, gateF]
    rw [(mulG_eq k (hR i) (hR j)).1]
    rfl
  · rfl
  · simp only [lcompIns, gateF]
    rw [selG_eq _ _ _ _ (by rw [hR, hR]), hR i]
    have : (R c).getD 0 z0 = (R c).getD 0 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < (R c).length by rw [hR]; omega)]
    rw [this]
  · rfl

theorem cell_eq {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W) (ins : LIns) {b : ℕ}
    (hb : b < W) :
    (lcompIns W z0 z1 k R ins).2.getD b 0 =
      cellF W z0 k (k + lenF W ins) (fun i b => (R i).getD b 0) ins b := by
  rcases ins with (c | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, c⟩) | ⟨c, i, j⟩ | ⟨i, s⟩
  · simp [lcompIns, compIns, cellF, List.getD_eq_getElem?_getD, List.getElem?_range' hb]
  · simp only [lcompIns, compIns, cellF]
    rw [addSum_eq _ _ _ _ (by rw [hR, hR]), hR]
    simp [List.getD_eq_getElem?_getD, hb]
  · simp only [lcompIns, compIns, cellF, subOut]
    rw [addSum_eq _ _ _ _ (by simp [hR]), hR, hR]
    simp [List.getD_eq_getElem?_getD, hb]
  · simp only [lcompIns, compIns, cellF, lenF]
    rw [(mulG_eq k (hR i) (hR j)).1, ← mst_add]
    simp [macc, show W ≠ 0 by omega, List.getD_eq_getElem?_getD, hb]
  · simp only [lcompIns, compIns, cellF]
    rw [sarW_getD (hR i) c hb]
  · simp only [lcompIns, cellF]
    rw [selO_eq _ _ _ (by rw [hR, hR]), hR]
    simp [List.getD_eq_getElem?_getD, hb]
  · simp only [lcompIns, cellF]
    rw [shl_getD (R i) s z0 hb]

/-- `lcompIns` reads only its operand registers. -/
theorem lcompIns_congr {W z0 z1 k n : ℕ} {R R' : ℕ → List ℕ} {ins : LIns} (h : ins.Reads n)
    (hR : ∀ i < n, R i = R' i) : lcompIns W z0 z1 k R ins = lcompIns W z0 z1 k R' ins := by
  rcases ins with (c | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, c⟩) | ⟨c, i, j⟩ | ⟨i, s⟩
  · rfl
  · simp only [LIns.Reads, WIns.Reads] at h; simp only [lcompIns, compIns, hR _ h.1, hR _ h.2]
  · simp only [LIns.Reads, WIns.Reads] at h; simp only [lcompIns, compIns, hR _ h.1, hR _ h.2]
  · simp only [LIns.Reads, WIns.Reads] at h; simp only [lcompIns, compIns, hR _ h.1, hR _ h.2]
  · simp only [LIns.Reads, WIns.Reads] at h; simp only [lcompIns, compIns, hR _ h]
  · simp only [LIns.Reads] at h; simp only [lcompIns, hR _ h.1, hR _ h.2.1, hR _ h.2.2]
  · simp only [LIns.Reads] at h; simp only [lcompIns, hR _ h]

/-! ### The compiled program, instruction by instruction, on the final words -/

section ProgF

variable (W nIn : ℕ) (prog : List LIns)

/-- The final bit `b` of register `i`. -/
def rdf (i b : ℕ) : ℕ := (RRf W nIn prog i).getD b 0

theorem gates_j (hW : 1 ≤ W) (hwf : LWWF nIn prog) {j : ℕ} (hj : j < prog.length) :
    (lcompIns W (nIn * W) (nIn * W + 1) (kk W nIn prog j) (RR W nIn prog j) (prog.getD j dI)).1 =
      gateF W (nIn * W) (nIn * W + 1) (kk W nIn prog j) (rdf W nIn prog) (prog.getD j dI) := by
  have hr : (prog.getD j dI).Reads (nIn + j) := by
    have := hwf j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [lcompIns_congr hr (fun i hi => RR_eq_RRf W nIn prog hj.le hi),
    gate_eq (length_RRf W nIn prog) hW]
  rfl

theorem kk_succ' {j : ℕ} (hj : j < prog.length) :
    kk W nIn prog (j + 1) = kk W nIn prog j + lenF W (prog.getD j dI) := by
  rw [kk_succ W nIn prog hj, length_lcompIns (length_RR W nIn prog j hj.le)]

theorem cell_j (hwf : LWWF nIn prog) {j b : ℕ} (hj : j < prog.length) (hb : b < W) :
    rdf W nIn prog (nIn + j) b =
      cellF W (nIn * W) (kk W nIn prog j) (kk W nIn prog (j + 1)) (rdf W nIn prog) (prog.getD j dI) b := by
  have hr : (prog.getD j dI).Reads (nIn + j) := by
    have := hwf j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [rdf, RRf_ins W nIn prog hj, lcompIns_congr hr (fun i hi => RR_eq_RRf W nIn prog hj.le hi),
    cell_eq (length_RRf W nIn prog) _ hb, kk_succ' W nIn prog hj]
  rfl

theorem cell_in {r b : ℕ} (hr : r < nIn) (hb : b < W) : rdf W nIn prog r b = r * W + b := by
  rw [rdf, RRf_lt W nIn prog hr]
  simp [inWords, List.getD_eq_getElem?_getD, List.getElem?_range' hb]

theorem mst_le (j : ℕ) : mst W 0 j ≤ 6 * W * j := by
  induction j with
  | zero => simp [mst]
  | succ j ih => rw [mst_succ, Nat.mul_succ]; have := Nat.sub_le (6 * W) j; omega

theorem lenF_le (ins : LIns) : lenF W ins ≤ 6 * (W * W) := by
  have hw : W ≤ W * W := Nat.le_mul_self W
  have hm : mst W 0 W ≤ 6 * (W * W) := by have := mst_le W W; rwa [Nat.mul_assoc] at this
  rcases ins with (c | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, c⟩) | ⟨c, i, j⟩ | ⟨i, s⟩ <;> simp only [lenF] <;> omega

theorem kk_le : ∀ j, j ≤ prog.length → kk W nIn prog j ≤ nIn * W + 2 + j * (6 * (W * W))
  | 0, _ => by rw [kk_zero]; omega
  | j + 1, hj => by
    rw [kk_succ' W nIn prog (by omega), Nat.succ_mul]
    have := kk_le j (by omega)
    have := lenF_le W (prog.getD j dI)
    omega

end ProgF

end TW9

end TwinLX

end LinearQuerySynthesis
