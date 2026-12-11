import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.MCount

/-! Supporting definitions and lemmas (`zW`, `envelope_lt_zW`, `fits_zW`, `zW_le`, `zW_mono`, `zW_polyN`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace G6

/-! ### The identifier width -/

/-- The identifier width in Appendix J.3 for a constant `M`. -/
def zW (M n p r : ℕ) : ℕ := M*(n+Nat.log2 (n+p+r+2)+1)

/-- **Every number below `16 (envelope + 8)` has a `zW` width**: with
`M = ⌈K⌉₊ + ⌈9/4+γ⌉₊ + c + 8`, `16 (envelope K c γ n p r + 8) < 2^(M (n + log₂(n+p+r+2) + 1))`. -/
theorem envelope_lt_zW (K : ℝ) (c : ℕ) (γ : ℝ) (n p r : ℕ) :
    16*(envelope K c γ n p r+8) < (2:ℝ)^(zW (⌈K⌉₊+⌈9/4+γ⌉₊+c+8) n p r) := by
  set L := Nat.log2 (n+p+r+2)
  set s := n+L+1
  have hs : 1 ≤ s := by omega
  have hK : K ≤ (2:ℝ)^⌈K⌉₊ :=
    (Nat.le_ceil K).trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈K⌉₊)).le)
  have hX : ((2:ℝ)^n)^(9/4+γ) ≤ (2:ℝ)^(n*⌈9/4+γ⌉₊) := by
    calc ((2:ℝ)^n)^(9/4+γ) ≤ ((2:ℝ)^n)^((⌈9/4+γ⌉₊ : ℕ):ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (Nat.le_ceil _)
      _ = (2:ℝ)^(n*⌈9/4+γ⌉₊) := by rw [Real.rpow_natCast, ← pow_mul]
  have hlt : 1+n+p+r < 2^(L+1) := by
    have h : n+p+r+2 < 2^(L+1) := Nat.lt_log2_self
    omega
  have hY : (((1+n+p+r : ℕ):ℝ))^c ≤ (2:ℝ)^((L+1)*c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlt.le) c
  have X0 : (0:ℝ) ≤ ((2:ℝ)^n)^(9/4+γ) := Real.rpow_nonneg (pow_nonneg (by norm_num) _) _
  have Y0 : (0:ℝ) ≤ (((1+n+p+r : ℕ):ℝ))^c := pow_nonneg (Nat.cast_nonneg _) _
  set T := (⌈K⌉₊+⌈9/4+γ⌉₊+c)*s
  have ex : ⌈K⌉₊+n*⌈9/4+γ⌉₊+(L+1)*c ≤ T := by
    have e1 : ⌈K⌉₊ ≤ ⌈K⌉₊*s := Nat.le_mul_of_pos_right _ hs
    have e2 : n*⌈9/4+γ⌉₊ ≤ ⌈9/4+γ⌉₊*s := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have e3 : (L+1)*c ≤ c*s := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    calc ⌈K⌉₊+n*⌈9/4+γ⌉₊+(L+1)*c ≤ ⌈K⌉₊*s+⌈9/4+γ⌉₊*s+c*s := Nat.add_le_add (Nat.add_le_add e1 e2) e3
      _ = T := by simp only [T]; ring
  have hE : envelope K c γ n p r ≤ (2:ℝ)^T := by
    unfold envelope
    calc K*((2:ℝ)^n)^(9/4+γ)*(((1+n+p+r : ℕ):ℝ))^c
          ≤ (2:ℝ)^⌈K⌉₊*((2:ℝ)^n)^(9/4+γ)*(((1+n+p+r : ℕ):ℝ))^c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK X0) Y0
      _ ≤ (2:ℝ)^⌈K⌉₊*(2:ℝ)^(n*⌈9/4+γ⌉₊)*(2:ℝ)^((L+1)*c) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) hY Y0 (by positivity)
      _ = (2:ℝ)^(⌈K⌉₊+n*⌈9/4+γ⌉₊+(L+1)*c) := by rw [pow_add, pow_add]
      _ ≤ (2:ℝ)^T := pow_le_pow_right₀ (by norm_num) ex
  have hT : (1:ℝ) ≤ (2:ℝ)^T := one_le_pow₀ (by norm_num)
  have h8 : (2:ℝ)^(T+8) ≤ (2:ℝ)^(zW (⌈K⌉₊+⌈9/4+γ⌉₊+c+8) n p r) := by
    apply pow_le_pow_right₀ (by norm_num)
    change T+8 ≤ (⌈K⌉₊+⌈9/4+γ⌉₊+c+8)*s
    have : 8 ≤ 8*s := Nat.le_mul_of_pos_right _ hs
    simp only [T]; nlinarith
  have h256 : (2:ℝ)^(T+8) = 256*(2:ℝ)^T := by rw [pow_add]; norm_num; ring
  linarith

/-- The natural-number form: a size `B` below the envelope fits the width `zW`. -/
theorem fits_zW {K : ℝ} {c : ℕ} {γ : ℝ} {n p r B : ℕ} (h : (B:ℝ) ≤ envelope K c γ n p r) :
    16*(B+8) < 2^(zW (⌈K⌉₊+⌈9/4+γ⌉₊+c+8) n p r) := by
  have := envelope_lt_zW K c γ n p r
  have h' : ((16*(B+8) : ℕ):ℝ) < ((2^(zW (⌈K⌉₊+⌈9/4+γ⌉₊+c+8) n p r) : ℕ):ℝ) := by
    push_cast; linarith
  exact_mod_cast h'

/-- `zW` is linear in `1+n+p+r`. -/
theorem zW_le (M n p r : ℕ) : zW M n p r ≤ M*(1+n+p+r+n+3) := by
  unfold zW
  have : Nat.log2 (n+p+r+2) ≤ n+p+r+2 := Nat.log2_le_self _
  exact Nat.mul_le_mul_left _ (by omega)

theorem zW_mono {M M' : ℕ} (h : M ≤ M') (n p r : ℕ) : zW M n p r ≤ zW M' n p r :=
  Nat.mul_le_mul_right _ h

theorem zW_polyN (M : ℕ) : PolyN (fun n p r => zW M n p r) :=
  PolyN.mono (fun n p r => zW_le M n p r)
    ((PolyN.const M).mul ((PolyN.size.add PolyN.var_n).add (PolyN.const 3)))

/-! ### Counts -/

theorem count_mono (n : ℕ → ℕ) (w : ℕ) (st : ℕ → Step) (t : Circuit) {i j : ℕ} (h : i ≤ j) :
    count n w st t i ≤ count n w st t j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j+1) with hi | hi
    · exact (ih (by omega)).trans (by simp only [count]; omega)
    · rw [Nat.le_antisymm h hi]

theorem count_congr (n : ℕ → ℕ) (w : ℕ) {st st' : ℕ → Step} (t : Circuit) (j : ℕ)
    (h : ∀ i<j, st i=st' i) : count n w st t j=count n w st' t j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [count, h j (by omega), ih (fun i hi => h i (by omega))]

/-! ### The majorant `lvl` -/

section
variable {x : ℝ} (f : Fixed x) (cf S C₀ n p : ℕ)
  (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix)

/-- Auxiliary specification `lvl`. -/
def lvl : ℕ :=
  (terminal (recipe f cf S C₀ n p X tape)).code.length+
  ∑ i ∈ Finset.range (final C₀ n p).J,
    ((frame f cf S C₀ n p X tape i).front.length+(payGates (frame f cf S C₀ n p X tape i)).length+
      width (final C₀ n p) (exponent C₀ n p) i+
      (30*AssembledBit.K (final C₀ n p)+4*AssembledBit.W (final C₀ n p)+12))+
  (width (final C₀ n p) (exponent C₀ n p) (final C₀ n p).J+
    (9+AssembledBit.W (final C₀ n p)+132*(AssembledBit.W (final C₀ n p))^2+2*AssembledBit.K (final C₀ n p)))

/-- **What `lvl` bounds** (certified levels): the gate count, the core length, every level body
and step, every state width, and the public word sizes. -/
theorem lvl_bounds (fits : StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get)
    (ct : ∀ i<(final C₀ n p).J, Certified (frame f cf S C₀ n p X tape i).F.K) :
    let C := final C₀ n p
    let es := exponent C₀ n p
    let R := recipe f cf S C₀ n p X tape
    let L := lvl f cf S C₀ n p X tape
    (gateList C es X (bodies R) (terminal R)).length ≤ L ∧
    count (width C es) (AssembledBit.K C) (stages C es (bodies R)) (terminal R) C.J ≤ L ∧
    (∀ i<C.J, (bodies R i).code.length ≤ L) ∧
    (∀ i<C.J, (stages C es (bodies R) i).code.length ≤
      (bodies R i).code.length+4*(AssembledBit.W C)+2+(9+6*(AssembledBit.K C))) ∧
    (∀ i≤C.J, width C es i ≤ L) ∧
    4+AssembledBit.W C+132*(AssembledBit.W C)^2+2*AssembledBit.K C ≤ L ∧
    12*C.J ≤ L := by
  intro C es R L
  have G := GateCount.gates_le f cf S C₀ n p X tape fits ct
  obtain ⟨-,-,st,-⟩ := GateCount.file f cf S C₀ n p X tape fits ct
  have bd := fun i hi => GateCount.body_le f cf S C₀ n p X tape i hi (ct i hi)
  -- the level terms
  set g : ℕ → ℕ := fun i => (frame f cf S C₀ n p X tape i).front.length+
    (payGates (frame f cf S C₀ n p X tape i)).length+width C es i+
    (30*AssembledBit.K C+4*AssembledBit.W C+12) with hg
  have hL : L = (terminal R).code.length+∑ i ∈ Finset.range C.J, g i+
      (width C es C.J+(9+AssembledBit.W C+132*(AssembledBit.W C)^2+2*AssembledBit.K C)) := rfl
  have single : ∀ i<C.J, g i ≤ ∑ j ∈ Finset.range C.J, g j := fun i hi =>
    Finset.single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  have cnt : count (width C es) (AssembledBit.K C) (stages C es (bodies R)) (terminal R) C.J ≤ L := by
    rw [RecordCostLedger.counts, hL]
    have s := GateCount.sum_le C.J (AssembledBit.K C) (AssembledBit.W C)
      (fun i => (stages C es (bodies R) i).code.length) (fun i => (bodies R i).code.length)
      (fun i => (frame f cf S C₀ n p X tape i).front.length)
      (fun i => (payGates (frame f cf S C₀ n p X tape i)).length) (fun i => width C es i) st bd
    simp only [hg]
    omega
  have sumJ : 12*C.J ≤ ∑ j ∈ Finset.range C.J, g j := by
    calc 12*C.J = ∑ _j ∈ Finset.range C.J, 12 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ j ∈ Finset.range C.J, g j := Finset.sum_le_sum fun j _ => by simp only [hg]; omega
  refine ⟨G, cnt, fun i hi => ?_, st, fun i hi => ?_, ?_, ?_⟩
  · have a : (bodies R i).code.length ≤ (frame f cf S C₀ n p X tape i).front.length+
        (payGates (frame f cf S C₀ n p X tape i)).length+21*AssembledBit.K C := bd i hi
    have b := single i hi
    have gi : g i = (frame f cf S C₀ n p X tape i).front.length+
        (payGates (frame f cf S C₀ n p X tape i)).length+width C es i+
        (30*AssembledBit.K C+4*AssembledBit.W C+12) := rfl
    rw [hL]; omega
  · rcases Nat.lt_or_ge i C.J with h | h
    · have b := single i h
      have gi : g i = (frame f cf S C₀ n p X tape i).front.length+
          (payGates (frame f cf S C₀ n p X tape i)).length+width C es i+
          (30*AssembledBit.K C+4*AssembledBit.W C+12) := rfl
      rw [hL]; omega
    · rw [Nat.le_antisymm hi h, hL]; omega
  · rw [hL]; omega
  · rw [hL]; omega

end

/-! ### The envelope bound of `lvl` -/

open GateCount in
/-- **`lvl` is enveloped** (no input format needed): C5's calculus on the same sum. -/
theorem lvl_env {γ : ℝ} (hγ : -1/4 ≤ γ) {x : ℝ} (f : Fixed x) (cf S : ℕ)
    (hF : FrontBound γ f cf S) : ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ), 0 ≤ K ∧
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      LegalTape C₀ n p r tape → ((lvl f cf S C₀ n p X tape : ℕ):ℝ) ≤ envelope K c γ n p r := by
  intro C₀
  have h94 : (0:ℝ) ≤ 9/4+γ := by linarith
  have h2 : (2:ℝ) ≤ 9/4+γ := by linarith
  obtain ⟨K1,c1,h1⟩ := hF C₀
  obtain ⟨K2,c2,hp⟩ := payload_count f cf S C₀
  obtain ⟨K3,c3,ht⟩ := terminal_count f cf S C₀
  obtain ⟨Kw,cw,hw⟩ := width_quad C₀
  have PK := (words_polyN C₀).1
  have PW := (words_polyN C₀).2.2.2.2.1
  have PJ := levels_polyN C₀
  have eT : Enveloped γ (fun n p r => K3*(((1+n+p+r : ℕ):ℝ))^c3) :=
    Poly.env h94 ⟨K3,c3,fun _ _ _ => le_rfl⟩
  have e1 : Enveloped γ (fun n p r => envelope K1 c1 γ n p r) := ⟨K1,c1,fun _ _ _ => le_rfl⟩
  have e2 : Enveloped γ (fun n p r => K2*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c2) :=
    Quad.env h2 ⟨K2,c2,fun _ _ _ => le_rfl⟩
  have e3 : Enveloped γ (fun n p r => Kw*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^cw) :=
    Quad.env h2 ⟨Kw,cw,fun _ _ _ => le_rfl⟩
  have e4 : Enveloped γ (fun n p _ =>
      ((30*AssembledBit.K (final C₀ n p)+4*AssembledBit.W (final C₀ n p)+12 : ℕ):ℝ)) :=
    Poly.env h94 ((((PolyN.const 30).mul PK).add ((PolyN.const 4).mul PW)).add (PolyN.const 12)).real
  have e5 : Enveloped γ (fun n p _ => ((9+AssembledBit.W (final C₀ n p)+132*(AssembledBit.W (final C₀ n p))^2+
      2*AssembledBit.K (final C₀ n p) : ℕ):ℝ)) :=
    Poly.env h94 ((((PolyN.const 9).add PW).add ((PolyN.const 132).mul (PW.pow 2))).add
      ((PolyN.const 2).mul PK)).real
  have eG := (eT.add (Enveloped.poly_mul PJ.real (fun _ _ _ => Nat.cast_nonneg _)
    (((e1.add e2).add e3).add e4))).add (e3.add e5)
  obtain ⟨KG,cG,-,KG0,-,hG⟩ := eG.raise 0 0
  refine ⟨KG,cG,KG0,fun n p r X tape legal => ?_⟩
  refine le_trans ?_ (hG n p r)
  exact sum_real _ _ _ _ _ _ _ _ _ _ _ _ _ le_rfl (ht n p r X tape)
    (fun i hi => (h1 n p r X tape legal i hi).2) (fun i hi => hp n p r X tape legal i hi)
    (fun i hi => hw n p r i hi) rfl

end G6
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

