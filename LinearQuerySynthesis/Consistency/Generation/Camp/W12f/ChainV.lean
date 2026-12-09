import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Tools

set_option autoImplicit false

/-!
# The steps of the chain, generically

* `chSteps_ok`: under the package's fit `LvT.ChFit C M Z i c`, every step has its environment bounded by `M`,
 its tables in their bounds, its shift below `2^Z` and its template's crude bound at most `(431, 3)`
 (`StepOK`);
* `chSteps_nat`: the natural numbers of every step at most `M` when those of every level are (`LvNat`);
* `chSteps_ob`: the operations of the steps sum to at most the package's `LvT.chOps C i`;
* `sum_stT_le`: the template terms of a list of `StepOK` steps at most `K (Σ ob + |l| (W + 1)) cB Z`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12f

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-- The natural numbers of an environment at most `M`. -/
def NatB (E : Env) (M : ℕ) : Prop := (∀ i, E.en i ≤ M) ∧ ∀ t i, E.tn t i ≤ M

/-- A step fit for the cost: environment within `M`, tables within bounds, shift below `2^Z`, crude bound at
most `(431, 3)`. -/
def StepOK (M Z : ℕ) (st : Step) : Prop :=
  EnvB st.2.1 M ∧ st.2.1.TabOK ∧ st.2.2 < 2 ^ Z ∧ (st.1.cdA []).1 ≤ 431 ∧ (st.1.cdA []).2 ≤ 3

theorem cdA_ok {q : RT.XP} {a b : ℕ} (h : q.cdA [] = (a, b)) (ha : a ≤ 431) (hb : b ≤ 3) :
    (q.cdA []).1 ≤ 431 ∧ (q.cdA []).2 ≤ 3 := by
  rw [h]; exact ⟨ha, hb⟩

theorem lvSteps_ok {V : LvT.LvEnvs} {c M Z : ℕ} (h : LvT.LvFit V c M Z) :
    ∀ st ∈ lvSteps V c, StepOK M Z st := by
  intro st hst
  simp only [lvSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
  have hf := h.st
  have a1 := h.hnZ
  have a2 := h.hoB
  have a3 := hf.hnW
  have a4 := hf.hoG
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨h.bsel, h.tsel, a1, cdA_ok SelT.selX_cdA (by norm_num) (by norm_num)⟩
  · exact ⟨h.bad, h.tad, show c < 2 ^ Z by omega, cdA_ok LvT.lvAdX_cdA (by norm_num) (by norm_num)⟩
  · exact ⟨hf.bph, hf.tph, a3, cdA_ok PhT.phX_cdA (by norm_num) (by norm_num)⟩
  · exact ⟨hf.bad, hf.tad, show c + V.oB < 2 ^ Z by omega, cdA_ok LvT.stAdX_cdA (by norm_num) (by norm_num)⟩
  · exact ⟨hf.bch, hf.tch, show c + V.oB + V.st.oA < 2 ^ Z by omega,
      cdA_ok ChT.childAX_cdA (by norm_num) (by norm_num)⟩
  · exact ⟨hf.bcl, hf.tcl, a4, cdA_ok CholT.cholX_cdA (by norm_num) (by norm_num)⟩
  · exact ⟨hf.bch, hf.tch, show c + V.oB + V.st.oA < 2 ^ Z by omega,
      cdA_ok ChT.childBX_cdA (by norm_num) (by norm_num)⟩

theorem chSteps_ok {C : LvT.ChEnvs} {M Z : ℕ} :
    ∀ i c, LvT.ChFit C M Z i c → ∀ st ∈ chSteps C i c, StepOK M Z st
  | 0, _, _ => by simp [chSteps]
  | i + 1, c, hf => by
    obtain ⟨hl, hb, ht, hsh, _, hrest⟩ := hf
    intro st hst
    rw [chSteps, List.mem_append, List.mem_cons] at hst
    rcases hst with h | rfl | h
    · exact lvSteps_ok hl st h
    · exact ⟨hb, ht, show c < 2 ^ Z by omega, cdA_ok LvT.chAdX_cdA (by norm_num) (by norm_num)⟩
    · exact chSteps_ok i _ hrest st h

/-- The natural numbers of the six environments of a level at most `M`. -/
def LvNat (V : LvT.LvEnvs) (M : ℕ) : Prop :=
  NatB V.Esel M ∧ NatB V.Elad M ∧ NatB V.st.Eph M ∧ NatB V.st.Ead M ∧ NatB V.st.Ech M ∧ NatB V.st.Ecl M

theorem lvSteps_nat {V : LvT.LvEnvs} {c M : ℕ} (h : LvNat V M) : ∀ st ∈ lvSteps V c, NatB st.2.1 M := by
  intro st hst
  simp only [lvSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h5

theorem chSteps_nat {C : LvT.ChEnvs} {M : ℕ} : ∀ i c, (∀ l < i, LvNat (C.lv l) M ∧ NatB (C.Ead l) M) →
    ∀ st ∈ chSteps C i c, NatB st.2.1 M
  | 0, _, _ => by simp [chSteps]
  | i + 1, c, h => by
    intro st hst
    rw [chSteps, List.mem_append, List.mem_cons] at hst
    rcases hst with h' | rfl | h'
    · exact lvSteps_nat (h i (by omega)).1 st h'
    · exact (h i (by omega)).2
    · exact chSteps_nat i _ (fun l hl => h l (by omega)) st h'

/-- The operations of a step. -/
def obS (st : Step) : ℕ := RT.XP.ob st.2.1 [] st.1

theorem lvSteps_ob (V : LvT.LvEnvs) (c : ℕ) : ((lvSteps V c).map obS).sum ≤ LvT.lvOps V := by
  have h1 := SelT.selX_ob_le V.Esel
  have h2 := LvT.lvAdX_ob V.Elad
  have h3 := PhT.phX_ob_le V.st.Eph
  have h4 := LvT.stAdX_ob_le V.st.Ead
  have h5 := ChT.childAX_ob_le V.st.Ech
  have h6 := CholT.cholX_ob_le V.st.Ecl
  have h7 := ChT.childBX_ob_le V.st.Ech
  simp only [lvSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, obS, LvT.lvOps, LvT.stOps]
  omega

theorem chSteps_ob (C : LvT.ChEnvs) : ∀ i c, ((chSteps C i c).map obS).sum ≤ LvT.chOps C i
  | 0, _ => by simp [chSteps, LvT.chOps]
  | i + 1, c => by
    have h1 := lvSteps_ob (C.lv i) (c + C.sh i)
    have h2 := LvT.chAdX_ob (C.Ead i)
    have h3 := chSteps_ob C i (c + C.inC (i + 1) + C.len i)
    rw [chSteps, List.map_append, List.sum_append, List.map_cons, List.sum_cons, LvT.chOps]
    simp only [obS] at h1 h3 ⊢
    omega

/-- **The template terms of a list of fit steps.** -/
theorem sum_stT_le {W Zs Zb Z₁ M K : ℕ} (hM : 1 ≤ M) (hZ : 1 ≤ Z₁) (hs : Zs ≤ Z₁) (hzb : Zb ≤ Z₁)
    (hb : bd M (431, 3) < 2 ^ Z₁) : ∀ l : List Step, (∀ st ∈ l, StepOK M Z₁ st ∧ (szXP st.1 + 1) ^ 2 ≤ K) →
    (l.map (stT W Zs Zb)).sum ≤ K * ((l.map obS).sum + l.length * (W + 1)) * cB Z₁
  | [], _ => by simp
  | st :: l, h => by
    obtain ⟨⟨hE, hT, hsh, hc1, hc2⟩, hK⟩ := h st (List.mem_cons_self ..)
    have ih := sum_stT_le (W := W) hM hZ hs hzb hb l (fun s hs' => h s (List.mem_cons_of_mem _ hs'))
    have hb' : bd M (st.1.cdA []) < 2 ^ Z₁ := lt_of_le_of_lt (bd_mono hM hc1 hc2) hb
    have h1 := stT_le (W := W) (Zs := Zs) (Zb := Zb) hM hE hT hZ hsh hb' hs hzb
    have h2 : (szXP st.1 + 1) ^ 2 * (RT.XP.ob st.2.1 [] st.1 + W + 1) * cB Z₁ ≤
        K * (RT.XP.ob st.2.1 [] st.1 + W + 1) * cB Z₁ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    simp only [List.map_cons, List.sum_cons, List.length_cons, obS] at ih ⊢
    have e : K * (RT.XP.ob st.2.1 [] st.1 + (l.map obS).sum + (l.length + 1) * (W + 1)) * cB Z₁ =
        K * (RT.XP.ob st.2.1 [] st.1 + W + 1) * cB Z₁ + K * ((l.map obS).sum + l.length * (W + 1)) * cB Z₁ := by
      ring
    omega

end W12f

end IBC

end LinearQuerySynthesis

