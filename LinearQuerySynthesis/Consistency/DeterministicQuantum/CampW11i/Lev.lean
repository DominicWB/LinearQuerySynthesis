import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10a.FixB
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11i.Rnd
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.AllInDW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.Gd
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadArg
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadBlk
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadCmp
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11g.ColD

/-!
# The decoder `LevD` has the values of `Lev`

At the decoder inputs `LIn` of the package (a fixed point of `Lev`):

The integer blocks use the block lemmas imported from `DeterministicQuantum/CampW11b/GadBlk.lean`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC YC Gauss GaussO Decoder

/-- `finBD`'s size block (`bcE_sumExtL_eval'`) when `B ≤ C` for every present operand `i < s`. -/
theorem bcE_sumExtL_eval' (v : ℕ → ℤ) (f : ℕ → ℕ) (B C s : ℕ) (hBC : ∀ i < s, B ≤ C) :
    (bcE ((List.range s).flatMap fun i => bitsA (f i) B)
      (sumExtL C ((List.range s).map fun i => List.range' (B * i) B))).eval v =
      ((List.range s).map fun i => v (f i) % 2 ^ B).sum % 2 ^ C := by
  have hc := compN_sumExtL C ((List.range s).map fun i => List.range' (B * i) B)
    (fun op hop => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hop
      simpa using hBC i (List.mem_range.1 hi))
  have hins : Below ((List.range s).flatMap fun i => bitsA (f i) B).length
      ((List.range s).map fun i => List.range' (B * i) B).flatten := by
    intro x hx
    simp only [flatMap_bitsA_length, List.length_range, List.mem_flatten, List.mem_map,
      List.mem_range] at hx ⊢
    obtain ⟨y, ⟨i, hi, rfl⟩, hx⟩ := hx
    rw [List.mem_range'_1] at hx
    have : B * i + B ≤ s * B := by
      have : i + 1 ≤ s := hi
      nlinarith
    omega
  rw [hc.bcE_eval hins, numW_groups0]

/-- The value of `-a` in `ZMod N`, as an integer. -/
theorem zmod_neg_val_int {N : ℕ} [NeZero N] (a : ZMod N) : (((-a).val : ℕ) : ℤ) = (-(a.val : ℤ)) % N := by
  have h : -a = ((-(a.val : ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast]

/-- A bit is `1` in `𝔽₂` exactly when it is `1`. -/
theorem cast_eq_one_iff_of01 {x : ℤ} (h : x = 0 ∨ x = 1) : ((x : ZMod 2) = 1 ↔ x = 1) := by
  rcases h with rfl | rfl <;> simp

namespace DPar

variable {D : DPar} {n : ℕ}

/-- The multiplicities `0`. -/
theorem d0BD_eq (G : ℕ → ℤ) : EqEvD G D.d0BD D.d0B := by
  unfold d0BD d0B
  exact EqEvD.ofFn fun _ => rfl

namespace LIn

variable {pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)} (S : D.LIn n pg o G z)
include S

/-- **The registers of the frequency** `w_{u,h} = (-z_{u,h}) mod 2^{e_{u+1}}`. -/
theorem wvBD_eq : EqEvD G (D.wvBD pg) (D.wvB pg) := by
  unfold wvBD
  refine EqEvD.ofFn_fix S.fWv fun q => ?_
  have : ∀ k : ℕ, NeZero (2 ^ k) := fun k => ⟨by positivity⟩
  have hm : 0 < D.m := by rw [S.hmn]; exact one_le_fieldDeg n
  have hq : (q : ℕ) < D.L * D.m := q.2
  have hu : (q : ℕ) / D.m < D.L := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm _ _))
  have hh : (q : ℕ) % D.m < fieldDeg n := by rw [← S.hmn]; exact Nat.mod_lt _ hm
  have hwv := S.wv_val ⟨_, hu⟩ ⟨_, hh⟩
  have hz := S.hz ⟨_, hu⟩ ⟨_, hh⟩
  simp only [Nat.div_add_mod'] at hwv hz
  rw [bcE_negL_eval, hwv, hz, S.heu]
  unfold wv
  rw [dite_eq_left hu, Prod.snd_neg, Pi.neg_apply, Pi.neg_apply, zmod_neg_val_int]
  simp

/-- The inputs of round `j` (as in the package's `LIn.pd_val`). -/
theorem rInD {j : ℕ} (hj : j < D.L + 1) :
    D.RIn n j o (D.pdR o j) (D.oR0 o + D.oRd j) G (-z) (D.Dj n (-z) j) :=
  S.rInB hj

/-- **The rounds.** -/
theorem rdsBD_eq : ∀ j, j ≤ D.L + 1 → EqEvD G (D.rdsBD o j) (D.rdsB o j)
  | 0, _ => by rw [rdsBD, rdsB]; exact EqEvD.nil G
  | j + 1, hj => by
    rw [rdsBD, rdsB]
    refine EqEvD.append (rdsBD_eq j (by omega)) ((S.rInD (by omega)).rdBD_eq fun i hi => ?_)
    rw [S.pd_val j (by omega) i hi]
    exact_mod_cast Dj_lt (D := D) n (-z) j ⟨i, hi⟩

/-- **The register checks** `[(z_{u,h} + ∑_{i : [α_i^{2u+1}]_h = 1} d_i) ≡ 0 (mod 2^{e_{u+1}})]`. -/
theorem cuBD_eq : EqEvD G (D.cuBD pg o) (D.cuB pg o) := by
  unfold cuBD cuB
  refine EqEvD.ofFn fun q => ?_
  have hm : 0 < D.m := by rw [S.hmn]; exact one_le_fieldDeg n
  have hq : (q : ℕ) < D.L * D.m := q.2
  have hu : (q : ℕ) / D.m < D.L := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm _ _))
  have hh : (q : ℕ) % D.m < fieldDeg n := by rw [← S.hmn]; exact Nat.mod_lt _ hm
  have hz := S.hz ⟨_, hu⟩ ⟨_, hh⟩
  simp only [Nat.div_add_mod'] at hz
  have hx : 0 ≤ (add (var (pg + 1 + q)) (sumF D.s fun i =>
      mul (cst (D.bn ((q : ℕ) / D.m) ((q : ℕ) % D.m) i)) (var (D.pdR o (D.L + 1) + i)))).eval G := by
    simp only [WExp.eval, sumF_eval]
    have h1 : 0 ≤ G (pg + 1 + q) := by rw [hz]; positivity
    have h2 : 0 ≤ ∑ i ∈ Finset.range D.s,
        D.bn ((q : ℕ) / D.m) ((q : ℕ) % D.m) i * G (D.pdR o (D.L + 1) + i) :=
      Finset.sum_nonneg fun i hi => by
        have hd : 0 ≤ G (D.pdR o (D.L + 1) + i) := by
          rw [S.pd_val (D.L + 1) le_rfl i (Finset.mem_range.1 hi)]; positivity
        rcases S.lok.bn01 ((q : ℕ) / D.m) ((q : ℕ) % D.m) i with h | h <;> rw [h] <;> linarith
    linarith
  have he : (2 : ℤ) ^ D.eu ((q : ℕ) / D.m) * 2 ^ D.eu ((q : ℕ) / D.m) < 2 ^ (D.W - 1) := by
    have h1 : 2 ^ D.eu ((q : ℕ) / D.m) ≤ 2 ^ D.es := Nat.pow_le_pow_right (by norm_num) (S.hEu _ hu)
    have := S.sq_le (X := 2 ^ D.eu ((q : ℕ) / D.m)) (h1.trans (XL_es (D := D)))
    push_cast at this
    exact this
  rw [bc1_addsL_norL_eval, dvE_val D hx he]
  simp only [WExp.eval, sumF_eval]
  rw [sum_filter_eq_mul _ _ (S.lok.bn01 _ _)]

/-- The size `∑ d_i` and its bound `2^{bS}`. -/
theorem sum_pd_eq : ∑ i ∈ Finset.range D.s, G (D.pdR o (D.L + 1) + i) = ∑ i : Fin D.s, ((D.dF n z).get i : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => G (D.pdR o (D.L + 1) + i))]
  exact Finset.sum_congr rfl fun i _ => S.pd_val (D.L + 1) le_rfl i i.2

omit S in
theorem sum_d_lt : ∑ i : Fin D.s, ((D.dF n z).get i : ℤ) < 2 ^ D.bS := by
  have h1 := sd_le (D := D) (n := n) (z := z)
  have h2 : D.s * 2 ^ (D.L + 1) + D.L < 2 ^ D.bS := Nat.lt_size_self _
  have h2' : ((D.s * 2 ^ (D.L + 1) + D.L : ℕ) : ℤ) < ((2 ^ D.bS : ℕ) : ℤ) := by exact_mod_cast h2
  push_cast at h2'
  have h3 : (0 : ℤ) ≤ D.L := by positivity
  linarith

/-- **The final block.** -/
theorem finBD_eq : EqEvD G (D.finBD pg o) (D.finB pg o) := by
  unfold finBD finB
  have hpd : ∀ i < D.s, G (D.pdR o (D.L + 1) + i) % 2 ^ (D.L + 1) = G (D.pdR o (D.L + 1) + i) :=
    fun i hi => by
      rw [S.pd_val (D.L + 1) le_rfl i hi]
      exact Int.emod_eq_of_lt (by positivity) (d_lt (D := D) (n := n) (z := z) ⟨i, hi⟩)
  have hsd : G (D.pSd o) = ∑ i : Fin D.s, ((D.dF n z).get i : ℤ) := S.sd_val
  have hsd0 : 0 ≤ G (D.pSd o) := by rw [hsd]; exact sd_nonneg (D := D) (n := n) (z := z)
  have hsdlt : G (D.pSd o) < 2 ^ D.bS := by rw [hsd]; exact sum_d_lt (D := D) (n := n) (z := z)
  refine EqEvD.append (EqEvD.append (EqEvD.append ?_ S.cuBD_eq) ?_) ?_
  · refine EqEvD.cons ?_ (EqEvD.cons ?_ (EqEvD.cons ?_ (EqEvD.nil G)))
    · -- the size
      rw [bcE_sumExtL_eval' G (fun i => D.pdR o (D.L + 1) + i) (D.L + 1) D.bS D.s (fun i hi => ?_)]
      · simp only [WExp.eval, sumF_eval]
        rw [List.map_congr_left fun i hi => hpd i (List.mem_range.1 hi), list_sum_range, S.sum_pd_eq]
        exact Int.emod_eq_of_lt (sd_nonneg (D := D) (n := n) (z := z)) (sum_d_lt (D := D) (n := n) (z := z))
      · have h1 : D.L + 1 < D.bS := Nat.lt_size.2 (by
          have : 1 ≤ D.s := by omega
          have := Nat.mul_le_mul_right (2 ^ (D.L + 1)) this
          omega)
        omega
    · -- `[size ≤ L]`
      have hw2 := S.fF0 1 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw2
      have hL : D.L < 2 ^ D.bS := lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_size_self _)
      rw [bc1_leConstL_eval G (D.pSd o) D.bS D.L hL, ← hw2, show D.oFi o + 1 = D.pLe o from rfl,
        S.le_val, Int.emod_eq_of_lt hsd0 hsdlt, hsd]
      have e : (∑ i : Fin D.s, ((D.dF n z).get i : ℤ)) = ((∑ i : Fin D.s, (D.dF n z).get i : ℕ) : ℤ) := by
        push_cast; rfl
      rw [e]
      simp only [Nat.cast_le]
    · -- the degree register `[(z₀ + size) ≡ 0 (mod 2^{e_*})]`
      have hx : 0 ≤ (add (var pg) (var (D.pSd o))).eval G := by
        simp only [WExp.eval]; rw [S.hz0]; positivity
      have he : (2 : ℤ) ^ D.es * 2 ^ D.es < 2 ^ (D.W - 1) := by
        have := S.sq_le (X := 2 ^ D.es) (XL_es (D := D)); push_cast at this; exact this
      rw [bc1_addL_norL_eval, dvE_val D hx he]
      rfl
  · -- the acceptance
    refine EqEvD.cons ?_ (EqEvD.nil G)
    have hle01 : G (D.pLe o) = 0 ∨ G (D.pLe o) = 1 := by rw [S.le_val]; exact ite01 _
    have hc001 : G (D.pC0 o) = 0 ∨ G (D.pC0 o) = 1 := by rw [S.c0_val]; exact ite01 _
    have hcu : ∀ w < D.nW, G (D.oCu o + w) = 0 ∨ G (D.oCu o + w) = 1 := fun w hw => S.cu01 w hw
    have hn : ∀ w ∈ Finset.range D.nW, 0 ≤ 1 - G (D.oCu o + w) := fun w hw => by
      rcases hcu w (Finset.mem_range.1 hw) with h | h <;> rw [h] <;> norm_num
    have hn1 : ∀ w ∈ Finset.range D.nW, 1 - G (D.oCu o + w) ≤ 1 := fun w hw => by
      rcases hcu w (Finset.mem_range.1 hw) with h | h <;> rw [h] <;> norm_num
    have hle : 0 ≤ 1 - G (D.pLe o) ∧ 1 - G (D.pLe o) ≤ 1 := by rcases hle01 with h | h <;> rw [h] <;> norm_num
    have hc0 : 0 ≤ 1 - G (D.pC0 o) ∧ 1 - G (D.pC0 o) ≤ 1 := by rcases hc001 with h | h <;> rw [h] <;> norm_num
    have hsum0 : 0 ≤ ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) := Finset.sum_nonneg hn
    have hsum1 : ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) ≤ D.nW := by
      calc ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) ≤ ∑ _w ∈ Finset.range D.nW, (1 : ℤ) :=
            Finset.sum_le_sum hn1
        _ = D.nW := by simp
    have hX : (D.nW : ℤ) + 2 ≤ D.XL := by
      exact_mod_cast (show D.nW + 2 ≤ D.XL from XL_Lm (D := D))
    have hbad : (add (add (sub (cst 1) (var (D.pLe o))) (sub (cst 1) (var (D.pC0 o))))
        (sumF D.nW fun w => sub (cst 1) (var (D.oCu o + w)))).eval G =
        (1 - G (D.pLe o)) + (1 - G (D.pC0 o)) + ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) := by
      simp only [WExp.eval, sumF_eval]
    rw [eqE_val (X := (D.XL : ℤ)) (by rw [hbad]; linarith [hle.1, hc0.1])
      (by rw [hbad]; linarith [hle.2, hc0.2]) (by simp [WExp.eval])
      (by simp [WExp.eval]) S.hW, hbad]
    have hbel : Below ([(D.pLe o, 0), (D.pC0 o, 0)] ++ varsA D.nW (D.oCu o + ·)).length
        (List.range (D.nW + 2)) := by
      intro i hi
      rw [List.length_append, varsA_length]
      have := List.mem_range.1 hi
      simp only [List.length_cons, List.length_nil]
      omega
    rw [(comp1_andL (List.range (D.nW + 2))).bc1_eval hbel G, prod_map_eq_ite, val_ite01]
    have a0 : argW G ([(D.pLe o, 0), (D.pC0 o, 0)] ++ varsA D.nW (D.oCu o + ·)) 0 =
        ((G (D.pLe o) : ℤ) : ZMod 2) := by simp [argW, bitZ_zero_eq]
    have a1 : argW G ([(D.pLe o, 0), (D.pC0 o, 0)] ++ varsA D.nW (D.oCu o + ·)) 1 =
        ((G (D.pC0 o) : ℤ) : ZMod 2) := by simp [argW, bitZ_zero_eq]
    have a2 : ∀ w < D.nW, argW G ([(D.pLe o, 0), (D.pC0 o, 0)] ++ varsA D.nW (D.oCu o + ·)) (w + 2) =
        ((G (D.oCu o + w) : ℤ) : ZMod 2) := fun w hw => by
      have e : argW G ([(D.pLe o, 0), (D.pC0 o, 0)] ++ varsA D.nW (D.oCu o + ·)) (2 + w) =
          argW G (varsA D.nW (D.oCu o + ·)) w := argW_append_right G _ _ w
      rw [Nat.add_comm w 2, e, argW_varsA_eval G hw, bitZ_zero_eq]
    have hA : (∀ i ∈ List.range (D.nW + 2),
        argW G ([(D.pLe o, 0), (D.pC0 o, 0)] ++ varsA D.nW (D.oCu o + ·)) i = 1) ↔
        (G (D.pLe o) = 1 ∧ G (D.pC0 o) = 1 ∧ ∀ w < D.nW, G (D.oCu o + w) = 1) := by
      constructor
      · intro H
        refine ⟨?_, ?_, fun w hw => ?_⟩
        · have := H 0 (List.mem_range.2 (by omega))
          rwa [a0, cast_eq_one_iff_of01 hle01] at this
        · have := H 1 (List.mem_range.2 (by omega))
          rwa [a1, cast_eq_one_iff_of01 hc001] at this
        · have := H (w + 2) (List.mem_range.2 (by omega))
          rwa [a2 w hw, cast_eq_one_iff_of01 (hcu w hw)] at this
      · rintro ⟨h1, h2, h3⟩ i hi
        have hi' := List.mem_range.1 hi
        rcases i with _ | _ | w
        · rw [a0, h1]; simp
        · rw [a1, h2]; simp
        · rw [a2 w (by omega), h3 w (by omega)]; simp
    have hB : (1 - G (D.pLe o) + (1 - G (D.pC0 o)) + ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) = 0) ↔
        (G (D.pLe o) = 1 ∧ G (D.pC0 o) = 1 ∧ ∀ w < D.nW, G (D.oCu o + w) = 1) := by
      constructor
      · intro h
        have e3 : ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) = 0 := by linarith [hle.1, hc0.1]
        refine ⟨by linarith [hle.1, hc0.1], by linarith [hle.1, hc0.1], fun w hw => ?_⟩
        have := (Finset.sum_eq_zero_iff_of_nonneg hn).1 e3 w (Finset.mem_range.2 hw)
        linarith
      · rintro ⟨h1, h2, h3⟩
        rw [h1, h2, Finset.sum_eq_zero fun w hw => by rw [h3 w (Finset.mem_range.1 hw)]; ring]
        ring
    simp only [show (cst 0 : WExp).eval G = 0 from rfl, hA, hB]
  · -- the memberships `[d_i ≠ 0]`
    refine EqEvD.ofFn_fix S.fU fun i => ?_
    rw [S.u_val i.2, (comp1_orL' (List.range (D.L + 1))).bc1_eval
      (args := bitsA (D.pdR o (D.L + 1) + i) (D.L + 1))
      (by rw [bitsA_length]; exact fun x hx => List.mem_range.1 hx) G]
    have hiff : (∀ x ∈ List.range (D.L + 1), argW G (bitsA (D.pdR o (D.L + 1) + i) (D.L + 1)) x = 0) ↔
        (D.dF n z).get ⟨i, i.2⟩ = 0 := by
      refine (numW_eq_zero_iff _ _).symm.trans ?_
      have e := numW_argW_bitsA' G (D.pdR o (D.L + 1) + i) (D.L + 1)
      rw [hpd i i.2, S.pd_val (D.L + 1) le_rfl i i.2] at e
      constructor
      · intro h; rw [h] at e; exact_mod_cast e.symm
      · intro h; rw [h] at e; exact_mod_cast e
    by_cases h0 : (D.dF n z).get ⟨i, i.2⟩ = 0
    · rw [ite_eq_left (hiff.2 h0), ite_eq_left h0]; rfl
    · rw [ite_eq_right (mt hiff.1 h0), ite_eq_right h0]; rfl

/-- **`LevD` has, word by word, the values of `Lev`** at a fixed point of `Lev` with its inputs (stronger
than the target `LevD_fix`: every block has the value of the word of `Lev` at the same position). -/
theorem LevD_eq : EqEvD G (D.LevD pg o) (D.Lev pg o) := by
  unfold LevD Lev
  exact EqEvD.append (EqEvD.append (EqEvD.append S.wvBD_eq (d0BD_eq G)) (S.rdsBD_eq _ le_rfl))
    S.finBD_eq

end LIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
