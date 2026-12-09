import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11g.ColD
import LinearQuerySynthesis.Refined.DecLev
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.BldNF
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.AllInDW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.Gd
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadArg
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadBlk
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11e.F

/-!
# The rounds of `LevD` have the values of the rounds of `Lev`

The squares of the power sums use `DecC.DPar.bc1_fsqL_val` (`CampW11e.F`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC YC Gauss GaussO Decoder

/-!  ### Blocks and words with the same values (`EqEvD`) -/

theorem EqEvD.nil (G : ℕ → ℤ) : EqEvD G [] [] := rfl

theorem EqEvD.cons {G : ℕ → ℤ} {y : YE} {e : WExp} {l' : List YE} {l : List WExp}
    (h : y.eval G = e.eval G) (hl : EqEvD G l' l) : EqEvD G (y :: l') (e :: l) := by
  unfold EqEvD at *
  rw [List.map_cons, List.map_cons, h, hl]

/-- Word by word against a fixed point of the words: every block has the value at its position. -/
theorem EqEvD.ofFn_fix {G : ℕ → ℤ} {N t : ℕ} {f' : Fin N → YE} {f : Fin N → WExp}
    (hf : IsFix (List.ofFn f) G t) (h : ∀ u, (f' u).eval G = G (t + u)) :
    EqEvD G (List.ofFn f') (List.ofFn f) :=
  EqEvD.ofFn fun u => by rw [h u, hf.ofFn u]

/-! ### Bits in `𝔽₂` and sums -/

/-- Bit `0` of `v` is `v` in `𝔽₂`. -/
theorem bitZ_zero_eq (v : ℤ) : bitZ v 0 = (v : ZMod 2) := by
  unfold bitZ
  rw [pow_zero, Int.ediv_one, ZMod.intCast_eq_intCast_iff']
  simp

/-- The value of an integer in `𝔽₂`. -/
theorem val_intCast_two (x : ℤ) : (((x : ZMod 2)).val : ℤ) = x % 2 := by
  rw [ZMod.val_intCast]
  norm_num

theorem val_intCast_of01 {x : ℤ} (h : x = 0 ∨ x = 1) : (((x : ZMod 2)).val : ℤ) = x := by
  rw [val_intCast_two]
  rcases h with rfl | rfl <;> rfl

theorem bit01_mul {x y : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) : x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- A sum over a filter of `range N`. -/
theorem sum_map_filter_range {M : Type*} [AddCommMonoid M] (N : ℕ) (p : ℕ → Bool) (g : ℕ → M) :
    (((List.range N).filter p).map g).sum = ∑ i ∈ Finset.range N, if p i then g i else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases h : p N <;> simp [h]

/-- The sum over the indices with coefficient `1` of a `0/1` coefficient. -/
theorem sum_filter_eq_mul (N : ℕ) (c : ℕ → ℤ) (hc : ∀ i, c i = 0 ∨ c i = 1) (g : ℕ → ℤ) :
    (((List.range N).filter fun i => decide (c i = 1)).map g).sum = ∑ i ∈ Finset.range N, c i * g i := by
  rw [sum_map_filter_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hc i with h | h <;> simp [h]

/-- A list sum over `range T`. -/
theorem list_sum_range {M : Type*} [AddCommMonoid M] (T : ℕ) (f : ℕ → M) :
    ((List.range T).map f).sum = ∑ k ∈ Finset.range T, f k := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A sum over `range (K m)` by quotient and remainder. -/
theorem sum_range_mul_div_mod {M : Type*} [AddCommMonoid M] (K m : ℕ) (f : ℕ → ℕ → M) :
    ∑ q ∈ Finset.range (K * m), f (q / m) (q % m) =
      ∑ b ∈ Finset.range K, ∑ v ∈ Finset.range m, f b v := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨d1, d2⟩ := dec2 (y := K) (Finset.mem_range.1 hv)
    rw [d1, d2]

/-! ### Argument layouts -/

theorem flatMap_varsA_length (m : ℕ) (P : ℕ → ℕ → ℕ) (K : ℕ) :
    ((List.range K).flatMap fun b => varsA m (P b)).length = K * m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, varsA_length]
    ring

theorem getElem?_flatMap_varsA (m : ℕ) (P : ℕ → ℕ → ℕ) : ∀ (K : ℕ) {b v : ℕ}, b < K → v < m →
    ((List.range K).flatMap fun b => varsA m (P b))[b * m + v]? = some (P b v, 0)
  | 0, _, _, hb, _ => absurd hb (Nat.not_lt_zero _)
  | K + 1, b, v, hb, hv => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb' | hb'
    · have h1 : b * m + v < K * m := by
        have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hb')
        rw [Nat.succ_mul] at this
        omega
      rw [List.getElem?_append_left (by rw [flatMap_varsA_length]; exact h1)]
      exact getElem?_flatMap_varsA m P K hb' hv
    · subst hb'
      rw [List.getElem?_append_right (by rw [flatMap_varsA_length]; omega), flatMap_varsA_length,
        show b * m + v - b * m = v by omega]
      exact getElem?_varsA hv

theorem argW_flatMap_varsA (G : ℕ → ℤ) (m : ℕ) (P : ℕ → ℕ → ℕ) {K q : ℕ} (hq : q < K * m) :
    argW G ((List.range K).flatMap fun b => varsA m (P b)) q = (G (P (q / m) (q % m)) : ZMod 2) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hq; exact Nat.not_lt_zero _ hq
  have hb : q / m < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
  have h := getElem?_flatMap_varsA m P K hb (Nat.mod_lt q hm)
  rw [Nat.div_add_mod'] at h
  rw [argW_of_getElem? G h, bitZ_zero_eq]

/-- The empty block against the word `0`. -/
theorem eqEvD_nil0 (G : ℕ → ℤ) : EqEvD G [bcE [] (pure [])] [cst 0] := by
  unfold EqEvD; rfl

/-- An index `q m + x` with `q = i T + k`. -/
theorem idx_qm (q T m x : ℕ) : q * m + x = q / T * (T * m) + q % T * m + x := by
  conv_lhs => rw [← Nat.div_add_mod' q T]
  ring

/-! ### Values of the blocks of a round -/

/-- **Bit `j` of a subtraction of low bits** (the odd power sums of `sBD`): bit `j` of
`x - ∑_{i ∈ F} d_i`, from bits `0, …, j` of `x` and of the `d_i`. -/
theorem bc1_subsBit_val (G : ℕ → ℤ) (X pd j : ℕ) (F : List ℕ) :
    (bc1 (bitsA X (j + 1) ++ F.flatMap fun i => bitsA (pd + i) (j + 1))
      (do
        let r ← subsL (List.range (j + 1))
          ((List.range F.length).map fun l => List.range' ((j + 1) * (l + 1)) (j + 1))
        pure (r.getD j 0))).eval G =
      (G X - (F.map fun i => G (pd + i)).sum) / 2 ^ j % 2 := by
  rw [bc1_subsL_eval G X (j + 1) _ F (Nat.lt_succ_self j), emod_div_two_pow,
    Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- The constant block `1`. -/
theorem bc1_cst1_val (G : ℕ → ℤ) : (bc1 [] cst1).eval G = 1 := by
  rw [comp1_cst1.bc1_eval (args := []) (fun i hi => absurd hi (by simp)) G]
  rfl


/-- **The product of two bits.** -/
theorem bc1_and2_val {G : ℕ → ℤ} {a b : ℕ} (ha : G a = 0 ∨ G a = 1) (hb : G b = 0 ∨ G b = 1) :
    (bc1 [(a, 0), (b, 0)] (andG 0 1)).eval G = G a * G b := by
  rw [(comp1_andG 0 1).bc1_eval (args := [(a, 0), (b, 0)]) (by intro i hi; simp at hi; simp; omega) G]
  have h0 : argW G [(a, 0), (b, 0)] 0 = ((G a : ℤ) : ZMod 2) := by simp [argW, bitZ_zero_eq]
  have h1 : argW G [(a, 0), (b, 0)] 1 = ((G b : ℤ) : ZMod 2) := by simp [argW, bitZ_zero_eq]
  have e : argW G [(a, 0), (b, 0)] 0 * argW G [(a, 0), (b, 0)] 1 = ((G a * G b : ℤ) : ZMod 2) := by
    rw [h0, h1]; push_cast; rfl
  rw [e, val_intCast_of01 (bit01_mul ha hb)]

/-- **`a ∧ ¬ b` on two bits.** -/
theorem bc1_andNot_val {G : ℕ → ℤ} {a b : ℕ} (ha : G a = 0 ∨ G a = 1) (hb : G b = 0 ∨ G b = 1) :
    (bc1 [(a, 0), (b, 0)] (do let nf ← notG 1; andG 0 nf)).eval G = G a * (1 - G b) := by
  rw [(comp1_andNot 0 1).bc1_eval (args := [(a, 0), (b, 0)]) (by intro i hi; simp at hi; simp; omega) G]
  have hb' : 1 - G b = 0 ∨ 1 - G b = 1 := by rcases hb with h | h <;> rw [h] <;> simp
  have h0 : argW G [(a, 0), (b, 0)] 0 = ((G a : ℤ) : ZMod 2) := by simp [argW, bitZ_zero_eq]
  have h1 : argW G [(a, 0), (b, 0)] 1 = ((G b : ℤ) : ZMod 2) := by simp [argW, bitZ_zero_eq]
  have e : argW G [(a, 0), (b, 0)] 0 * (1 + argW G [(a, 0), (b, 0)] 1) =
      ((G a * (1 - G b) : ℤ) : ZMod 2) := by
    rw [h0, h1]
    push_cast
    rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  rw [e, val_intCast_of01 (bit01_mul ha hb')]

/-- **An affine form on the bits of variables** (the locator values of `e2BD`). -/
theorem bc1_linL_val (G : ℕ → ℤ) (K m : ℕ) (P : ℕ → ℕ → ℕ) (c : ℤ) (cm : ℕ → ℕ → ℤ)
    (hc : c = 0 ∨ c = 1) (hcm : ∀ b v, cm b v = 0 ∨ cm b v = 1) :
    (bc1 ((List.range K).flatMap fun b => varsA m fun v => P b v)
      (linL c ((List.range (K * m)).filter fun q => decide (cm (q / m) (q % m) = 1)))).eval G =
    (c + ∑ b ∈ Finset.range K, ∑ v ∈ Finset.range m, cm b v * G (P b v)) % 2 := by
  have hbel : Below ((List.range K).flatMap fun b => varsA m fun v => P b v).length
      ((List.range (K * m)).filter fun q => decide (cm (q / m) (q % m) = 1)) := by
    intro i hi
    rw [flatMap_varsA_length m P K]
    exact List.mem_range.1 (List.mem_of_mem_filter hi)
  rw [(comp1_linL _ _).bc1_eval hbel G]
  have hval : ((if c = 1 then 1 else 0 : ZMod 2) +
      (((List.range (K * m)).filter fun q => decide (cm (q / m) (q % m) = 1)).map
        (argW G ((List.range K).flatMap fun b => varsA m fun v => P b v))).sum) =
      ((c + ∑ b ∈ Finset.range K, ∑ v ∈ Finset.range m, cm b v * G (P b v) : ℤ) : ZMod 2) := by
    have h1 : (((List.range (K * m)).filter fun q => decide (cm (q / m) (q % m) = 1)).map
        (argW G ((List.range K).flatMap fun b => varsA m fun v => P b v))) =
        (((List.range (K * m)).filter fun q => decide (cm (q / m) (q % m) = 1)).map
          fun q => ((G (P (q / m) (q % m)) : ℤ) : ZMod 2)) := by
      refine List.map_congr_left fun q hq => ?_
      exact argW_flatMap_varsA G m P (List.mem_range.1 (List.mem_of_mem_filter hq))
    rw [h1, sum_map_filter_range]
    have h2 : ∀ q ∈ Finset.range (K * m),
        (if decide (cm (q / m) (q % m) = 1) = true then ((G (P (q / m) (q % m)) : ℤ) : ZMod 2) else 0) =
          ((cm (q / m) (q % m) : ℤ) : ZMod 2) * ((G (P (q / m) (q % m)) : ℤ) : ZMod 2) := by
      intro q _
      rcases hcm (q / m) (q % m) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl h2,
      sum_range_mul_div_mod K m (fun b v => ((cm b v : ℤ) : ZMod 2) * ((G (P b v) : ℤ) : ZMod 2))]
    push_cast
    congr 1
    rcases hc with h | h <;> simp [h]
  rw [hval, val_intCast_two]

end DecC

/-! ### The round of `LevD` -/

namespace DecC

namespace DPar

open SLC SLC.WExp XC YC Gauss GaussO Decoder

variable {D : DPar} {n : ℕ}

theorem LOK.bn01 (hL : D.LOK n) (u h i : ℕ) : D.bn u h i = 0 ∨ D.bn u h i = 1 := by
  rw [hL.hbn]; exact GFB.bz01 _ _

theorem LOK.ca01 (hL : D.LOK n) (i k h : ℕ) : D.ca i k h = 0 ∨ D.ca i k h = 1 := by
  rw [hL.hca]; exact GFB.bz01 _ _

theorem LOK.cm01 (hL : D.LOK n) (i b v h : ℕ) : D.cm i b v h = 0 ∨ D.cm i b v h = 1 := by
  rw [hL.hcm]; exact GFB.bz01 _ _

namespace RIn

variable {j pw pd o : ℕ} {G : ℕ → ℤ} {w : BGrid D.L (fieldDeg n)} {d : VArr D.s}
  (S : D.RIn n j pw pd o G w d)
include S

/-- **The power-sum bits.** -/
theorem sBD_eq : EqEvD G (D.sBD j pw pd o) (D.sB j pw pd o) := by
  unfold sBD sB
  refine EqEvD.ofFn fun q => ?_
  split_ifs with h0
  · rw [bc1_subsBit_val, bitE_val]
    simp only [WExp.eval, sumF_eval]
    rw [sum_filter_eq_mul _ _ (S.lok.bn01 _ _)]
  · have hq : (q : ℕ) < 2 * D.tt j * D.m := q.2
    have hm : 0 < D.m := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.mul_zero] at hq; exact Nat.not_lt_zero _ hq
    have h1 : (q : ℕ) / D.m < 2 * D.tt j := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm _ _))
    obtain ⟨a, ha⟩ : ∃ a, (q : ℕ) / D.m = a := ⟨_, rfl⟩
    rw [ha] at h0 h1
    have hk1 : 1 ≤ (a + 1) / 2 := by omega
    have hk2 : (a + 1) / 2 ≤ 2 * D.tt j := by omega
    have hp : ∀ v < D.m, G (o + (((q : ℕ) / D.m + 1) / 2 - 1) * D.m + v) =
        GFB.bz n (psum (D.soR n w d j) (((q : ℕ) / D.m + 1) / 2)) v := fun v hv => by
      rw [Nat.add_assoc, ha]; exact S.s_val _ hk1 hk2 v hv
    exact (bc1_fsqL_val S.lok.fok hp (Nat.mod_lt _ hm)).trans (mulE_val S.lok.fok hp hp _).symm

/-- The column blocks. -/
theorem colsBD_eq : ∀ c, c ≤ D.tt j + 1 → EqEvD G (D.colsBD j o c) (D.colsB j o c)
  | 0, _ => by rw [colsBD, colsB]; exact EqEvD.nil G
  | c + 1, hc => by
    obtain ⟨hM, hr⟩ := S.col_val c (by omega)
    have C : D.CIn n (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c) G (stc (D.HR n w d j) c) :=
      { fok := S.lok.fok
        fix := S.fCol (by omega)
        hc := by omega
        hM := hM
        hr := hr
        hrt := stc_len _ c
        hW := S.hW }
    rw [colsBD, colsB]
    exact EqEvD.append (colsBD_eq c (by omega)) C.colBD_eq

/-- `∏_{k' < k} [k' is a pivot column]`. -/
theorem apBD_eq : EqEvD G (D.apBD j o) (D.apB j o) := by
  unfold apBD apB
  refine EqEvD.ofFn fun k => ?_
  split_ifs with hk
  · rw [bc1_cst1_val]; rfl
  · have hk2 : (k : ℕ) < D.tt j + 2 := k.2
    have ha : G (D.oT j o + k - 1) = 0 ∨ G (D.oT j o + k - 1) = 1 := by
      rw [show D.oT j o + (k : ℕ) - 1 = D.oT j o + ((k : ℕ) - 1) by omega, S.ap_val _ (by omega)]
      exact ite01 _
    have hb : G (oFd (D.tt j) (D.oCl j o ((k : ℕ) - 1))) = 0 ∨
        G (oFd (D.tt j) (D.oCl j o ((k : ℕ) - 1))) = 1 := by
      rw [S.fd_val (show (k : ℕ) - 1 < D.tt j + 1 by omega)]; exact ite01 _
    rw [bc1_and2_val ha hb]
    rfl

/-- The first column without a pivot. -/
theorem fnBD_eq : EqEvD G (D.fnBD j o) (D.fnB j o) := by
  unfold fnBD fnB
  refine EqEvD.ofFn fun k => ?_
  have ha : G (D.oT j o + k) = 0 ∨ G (D.oT j o + k) = 1 := by
    rw [S.ap_val _ (by have := k.2; omega)]; exact ite01 _
  have hb : G (oFd (D.tt j) (D.oCl j o k)) = 0 ∨ G (oFd (D.tt j) (D.oCl j o k)) = 1 := by
    rw [S.fd_val k.2]; exact ite01 _
  rw [bc1_andNot_val ha hb]
  rfl

/-- **The locator values** (affine in the bits of the final matrix). -/
theorem e2BD_eq : EqEvD G (D.e2BD j o) (D.e2B j o) := by
  unfold e2BD e2B
  refine EqEvD.ofFn fun q => ?_
  have h := bc1_linL_val G ((q : ℕ) / D.m % (D.tt j + 1)) D.m
    (fun b v => D.pMc j o (D.tt j + 1) b ((q : ℕ) / D.m % (D.tt j + 1)) v)
    (D.ca ((q : ℕ) / D.nM (D.tt j)) ((q : ℕ) / D.m % (D.tt j + 1)) ((q : ℕ) % D.m))
    (fun b v => D.cm ((q : ℕ) / D.nM (D.tt j)) b v ((q : ℕ) % D.m))
    (S.lok.ca01 _ _ _) (fun b v => S.lok.cm01 _ _ _ _)
  beta_reduce at h
  rw [h, bitE_val]
  simp only [WExp.eval, sumF_eval, pow_zero, Int.ediv_one]

/-- **The zero tests of the locator values.** -/
theorem zBD_eq : EqEvD G (D.zBD j o) (D.zB j o) := by
  unfold zBD zB
  refine EqEvD.ofFn_fix S.fZ fun q => ?_
  have hq : (q : ℕ) < D.s * (D.tt j + 1) := q.2
  have hi : (q : ℕ) / (D.tt j + 1) < D.s := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm _ _))
  have hk : (q : ℕ) % (D.tt j + 1) < D.tt j + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hz := S.z_val hi ⟨_, hk⟩
  simp only at hz
  rw [Nat.div_add_mod'] at hz
  rw [hz, (comp1_norL (List.range D.m)).bc1_eval
    (args := varsA D.m fun h => D.oE2 j o + (q : ℕ) * D.m + h)
    (by rw [varsA_length]; exact fun i hi => List.mem_range.1 hi) G]
  rw [val_ite01]
  have hb : ∀ x < D.m, G (D.oE2 j o + (q : ℕ) * D.m + x) =
      GFB.bz n (locEval (rref (D.HR n w d j)).M ⟨_, hk⟩ (label n D.s ⟨_, hi⟩)) x := fun x hx => by
    rw [Nat.add_assoc, idx_qm (q : ℕ) (D.tt j + 1) D.m x]
    exact S.e2_val hi ⟨_, hk⟩ hx
  have hiff : (∀ x ∈ List.range D.m, argW G (varsA D.m fun h => D.oE2 j o + (q : ℕ) * D.m + h) x = 0) ↔
      locEval (rref (D.HR n w d j)).M ⟨_, hk⟩ (label n D.s ⟨_, hi⟩) = 0 := by
    constructor
    · intro H
      apply GFB.ext_bz
      intro x hx
      rw [GFB.bz_zero]
      have hxm : x < D.m := by rw [S.hmn]; exact hx
      have h1 := H x (List.mem_range.2 hxm)
      rw [argW_varsA_eval G hxm, bitZ_zero_eq, hb x hxm] at h1
      rcases GFB.bz01 (locEval (rref (D.HR n w d j)).M ⟨_, hk⟩ (label n D.s ⟨_, hi⟩)) x with e | e
      · exact e
      · rw [e] at h1; simp at h1
    · intro H x hx
      have hxm := List.mem_range.1 hx
      rw [argW_varsA_eval G hxm, bitZ_zero_eq, hb x hxm, H]
      simp [GFB.bz_zero]
  by_cases h0 : locEval (rref (D.HR n w d j)).M ⟨_, hk⟩ (label n D.s ⟨_, hi⟩) = 0
  · rw [ite_eq_left h0, ite_eq_left (hiff.2 h0)]
  · rw [ite_eq_right h0, ite_eq_right (mt hiff.1 h0)]

/-- **The labels hit.** -/
theorem hBD_eq : EqEvD G (D.hBD j o) (D.hB j o) := by
  unfold hBD
  refine EqEvD.ofFn_fix S.fH fun i => ?_
  have hbel : Below (varsA (D.tt j + 1) (D.oFn j o + ·) ++
      varsA (D.tt j + 1) fun k => D.oZ j o + (i : ℕ) * (D.tt j + 1) + k).length
      (List.range (D.tt j + 1) ++ List.range' (D.tt j + 1) (D.tt j + 1)) := by
    intro x hx
    rw [List.length_append, varsA_length, varsA_length]
    rcases List.mem_append.1 hx with hx | hx
    · have := List.mem_range.1 hx; omega
    · rw [List.mem_range'_1] at hx; omega
  rw [(comp1_selSum _ _).bc1_eval hbel G]
  have h01 : G (D.oH j o + i) = 0 ∨ G (D.oH j o + i) = 1 := by
    rw [S.h_val i.2]
    split
    · exact Or.inl rfl
    · exact ite01 _
  have hfix := S.fH.ofFn i
  have hv : (((List.range (D.tt j + 1)).zip (List.range' (D.tt j + 1) (D.tt j + 1))).map fun q =>
      argW G (varsA (D.tt j + 1) (D.oFn j o + ·) ++
        varsA (D.tt j + 1) fun k => D.oZ j o + (i : ℕ) * (D.tt j + 1) + k) q.1 *
      argW G (varsA (D.tt j + 1) (D.oFn j o + ·) ++
        varsA (D.tt j + 1) fun k => D.oZ j o + (i : ℕ) * (D.tt j + 1) + k) q.2).sum =
      ((G (D.oH j o + i) : ℤ) : ZMod 2) := by
    rw [hfix, zip_range_range', List.map_map, list_sum_range]
    simp only [WExp.eval, sumF_eval, Function.comp_apply]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have hk'' : k < (varsA (D.tt j + 1) (D.oFn j o + ·)).length := by rw [varsA_length]; exact hk'
    have e1 := argW_append_right G (varsA (D.tt j + 1) (D.oFn j o + ·))
      (varsA (D.tt j + 1) fun k => D.oZ j o + (i : ℕ) * (D.tt j + 1) + k) k
    rw [varsA_length] at e1
    rw [argW_append_left G _ hk'', e1, argW_varsA_eval G hk', argW_varsA_eval G hk', bitZ_zero_eq, bitZ_zero_eq]
  rw [hv, val_intCast_of01 h01]

/-- **The new multiplicities** `d_i + 2^j h_i` (the wires of `d_i < 2^j` and of `h_i`). -/
theorem dBD_eq (hdlt : ∀ i < D.s, G (pd + i) < 2 ^ j) : EqEvD G (D.dBD j pd o) (D.dB j pd o) := by
  unfold dBD dB
  refine EqEvD.ofFn fun i => ?_
  have h0 : 0 ≤ G (pd + i) := by rw [S.hd i i.2]; positivity
  have h01 : G (D.oH j o + i) = 0 ∨ G (D.oH j o + i) = 1 := by
    rw [S.h_val i.2]
    split
    · exact Or.inl rfl
    · exact ite01 _
  simp only [YE.eval, bcVal, run_nil, WExp.eval]
  rw [List.range_succ, SLC.numW_append]
  push_cast
  rw [numW_argW_bitsA, Int.emod_eq_of_lt h0 (hdlt i i.2), List.length_range]
  have e1 := argW_append_right G (bitsA (pd + i) j) [(D.oH j o + i, 0)] 0
  rw [bitsA_length, Nat.add_zero] at e1
  have hv : (((argW G (bitsA (pd + i) j ++ [(D.oH j o + i, 0)]) j).val : ℕ) : ℤ) = G (D.oH j o + i) := by
    rw [e1]; simp only [argW, List.getElem?_cons_zero]; exact bitZ_val_of01 h01
  simp only [numW, mul_zero, add_zero]
  rw [hv]

/-- **A round of `LevD` has the values of `rdB`.** -/
theorem rdBD_eq (hdlt : ∀ i < D.s, G (pd + i) < 2 ^ j) :
    EqEvD G (D.rdBD j pw pd o) (D.rdB j pw pd o) := by
  unfold rdBD rdB
  exact EqEvD.append (EqEvD.append (EqEvD.append (EqEvD.append (EqEvD.append (EqEvD.append
    (EqEvD.append (EqEvD.append S.sBD_eq (eqEvD_nil0 G)) (S.colsBD_eq _ le_rfl)) S.apBD_eq) S.fnBD_eq)
    S.e2BD_eq) S.zBD_eq) S.hBD_eq) (S.dBD_eq hdlt)

end RIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
