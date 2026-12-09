/-
Fix (with `Consistency/RefTwice*.lean`): the hybrid argument of Appendix H.4, "Fourier phase from a reusable
register", for a whole elementary word circuit with the reference prepared once.

The manuscript (oracle_synthesis_10-12-26.tex:2604): replace the prepared reference by the ideal
one (cost `γ`), every later use returns the ideal reference exactly, undo the preparation (cost
`γ`): the preparation error is paid twice in the complete circuit.

* `prep_telescope_approx`: the hybrid step for matrices, with a middle part of error `ε₀` on the
  ideal reference: `‖P† C P J₀ - J₀ C'‖ ≤ ε₀ + 2γ`. `prep_telescope_exact` and
  `refConj_kick_impl'`: the existing one-gadget statements (`Gadget.prep_telescope`,
  `GridQ.refConj_kick_impl`) as corollaries.
* `VImpl S V E o c ε`: the elementary word circuit `o` implements the word circuit `c` within `ε`
  when the wires `S` hold the ideal reference `V` (a unitary on the wires `S`; the ideal state is
  `V · E.emb`): gate leaves carry their error on the ideal reference, lookups avoid `S`.
  `VImpl.ideal`, `VImpl.kick` (a circuit exact on the ideal reference: error `0`),
  `VImpl.of_wimpl` (a circuit off the wires `S` keeps its error), `VImpl.adj`, `VImpl.bound`.
* **`ecompile_impl_ref_twice`**: the compiled circuit of `P`, `o`, `P†` has error `ε₀ + 2γ`, for
  `γ` the preparation error of `P`, whatever the number of transforms, lookups and gates in `o`.
-/
import LinearQuerySynthesis.Refined.CmpW

/-! # Section H.4: the hybrid argument that pays the reference preparation twice -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Refined

namespace RefTwice

open Matrix SLC Elem

/-! ### The hybrid step for matrices -/

section Telescope

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

/-- **The preparation error is paid twice, around any middle part.** Let `P` prepare the
reference with clean-input error `γ` (`‖P J₀ - J_g‖ ≤ γ`) and let a contraction `C` act on the
ideal reference as `C'` within `ε₀` (`‖C J_g - J_g C'‖ ≤ ε₀`). Then preparing, running `C` and
unpreparing has clean-input error at most `ε₀ + 2γ`. -/
theorem prep_telescope_approx {P C : Matrix X X ℂ} (hP : P ∈ unitaryGroup X ℂ) (hC : ‖C‖ ≤ 1)
    {J₀ Jg : Matrix X A ℂ} {C' : Matrix A A ℂ} (hC' : ‖C'‖ ≤ 1) {ε₀ : ℝ}
    (hmid : ‖C * Jg - Jg * C'‖ ≤ ε₀) {γ : ℝ} (hprep : ‖P * J₀ - Jg‖ ≤ γ) :
    ‖Pᴴ * C * P * J₀ - J₀ * C'‖ ≤ ε₀ + 2 * γ := by
  have hPP : Pᴴ * P = 1 := by simpa [star_eq_conjTranspose] using hP.1
  have hPh : Pᴴ ∈ unitaryGroup X ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hP
  have e : Pᴴ * C * P * J₀ - J₀ * C' =
      Pᴴ * (C * (P * J₀ - Jg)) + (Pᴴ * (C * Jg - Jg * C') + Pᴴ * (Jg - P * J₀) * C') := by
    have h1 : Pᴴ * (P * J₀) = J₀ := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1]
    abel
  have hγ : ‖Jg - P * J₀‖ ≤ γ := by rw [← norm_neg, neg_sub]; exact hprep
  have h0 := norm_nonneg (P * J₀ - Jg)
  have t1 : ‖Pᴴ * (C * (P * J₀ - Jg))‖ ≤ γ := by
    rw [norm_unitary_mul hPh]
    calc ‖C * (P * J₀ - Jg)‖ ≤ ‖C‖ * ‖P * J₀ - Jg‖ := norm_mul_le' _ _
      _ ≤ 1 * γ := mul_le_mul hC hprep h0 zero_le_one
      _ = γ := one_mul _
  have t2 : ‖Pᴴ * (C * Jg - Jg * C')‖ ≤ ε₀ := by rw [norm_unitary_mul hPh]; exact hmid
  have t3 : ‖Pᴴ * (Jg - P * J₀) * C'‖ ≤ γ := by
    rw [Matrix.mul_assoc, norm_unitary_mul hPh]
    calc ‖(Jg - P * J₀) * C'‖ ≤ ‖Jg - P * J₀‖ * ‖C'‖ := norm_mul_le' _ _
      _ ≤ γ * 1 := mul_le_mul hγ hC' (norm_nonneg _) ((norm_nonneg _).trans hγ)
      _ = γ := mul_one _
  rw [e]
  calc _ ≤ ‖Pᴴ * (C * (P * J₀ - Jg))‖ +
        ‖Pᴴ * (C * Jg - Jg * C') + Pᴴ * (Jg - P * J₀) * C'‖ := norm_add_le _ _
    _ ≤ ‖Pᴴ * (C * (P * J₀ - Jg))‖ + (‖Pᴴ * (C * Jg - Jg * C')‖ +
        ‖Pᴴ * (Jg - P * J₀) * C'‖) := add_le_add le_rfl (norm_add_le _ _)
    _ ≤ γ + (ε₀ + γ) := add_le_add t1 (add_le_add t2 t3)
    _ = ε₀ + 2 * γ := by ring

/-- The existing statement `Gadget.prep_telescope` (a middle part exact on the ideal reference) is
the case `ε₀ = 0`. -/
theorem prep_telescope_exact {P C : Matrix X X ℂ} (hP : P ∈ unitaryGroup X ℂ) (hC : ‖C‖ ≤ 1)
    {J₀ Jg : Matrix X A ℂ} {C' : Matrix A A ℂ} (hC' : ‖C'‖ ≤ 1) (hkick : C * Jg = Jg * C')
    {γ : ℝ} (hprep : ‖P * J₀ - Jg‖ ≤ γ) :
    ‖Pᴴ * C * P * J₀ - J₀ * C'‖ ≤ 2 * γ := by
  have h := prep_telescope_approx hP hC hC' (ε₀ := 0)
    (by rw [hkick, sub_self, norm_zero]) hprep
  rwa [zero_add] at h

end Telescope

/-- The existing one-gadget statement `GridQ.refConj_kick_impl`, from `prep_telescope_approx`. -/
theorem refConj_kick_impl' {X : Type*} [Fintype X] [DecidableEq X] {E r : ℕ}
    {ab : Fin E → ℤ × ℤ} (hab : RefP.CoefOK r E ab) {c : ECirc (GradG.Xg X E)}
    {C' : Matrix (St X) (St X) ℂ} (h : GridQ.Kick E c C') (hC' : ‖C'‖ ≤ 1) :
    Impl (RefP.dE X E r) (RefP.refConj r ab c).eval C' (2 * (E * (8 * (1 / 2 ^ r)))) := by
  have hP := ECirc.eval_mem_unitaryGroup (RefP.prepW (X := X) r ab (List.finRange E))
  have hC : ‖(RefP.liftC (r := r) c).eval‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (ECirc.eval_mem_unitaryGroup _)
  have hk : (RefP.liftC (r := r) c).eval * RefP.refG X E r = RefP.refG X E r * C' := by
    unfold GridQ.Kick at h
    rw [RefP.refG, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, RefP.liftC_mul,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  have h' := prep_telescope_exact hP hC hC' hk (RefP.prep_err hab)
  unfold Impl
  rw [RefP.refConj, ECirc.eval_append, ECirc.eval_append, ECirc.eval_adj]
  simpa only [Matrix.mul_assoc] using h'

/-! ### Implementations on the ideal reference -/

section VImpl

variable {W : Type*} [DecidableEq W] [Fintype W] {Y : Type*} [Fintype Y] [DecidableEq Y]
  {T : Type*} {K : ℕ}

/-- An operation off the wires `S`: a gate on other wires, a lookup into other wires. -/
def OpOff (S : W → Prop) : EOp T K W → Prop
  | .g e => ∀ w, RefC.EG.wires e w → ¬ S w
  | .look _ tgt => ∀ k, ¬ S (tgt k)

/-- **The elementary word circuit `o` implements the word circuit `c` to error `ε` on the ideal
reference** `V · E.emb` (`V` the ideal preparation, on the wires `S`): every gate by an elementary
circuit, with its error on the ideal reference, every lookup by the lookup into the wires of its
lens, which are off `S`. -/
inductive VImpl (S : W → Prop) (V : Matrix (St W) (St W) ℂ) (E : Enc Y W) :
    List (EOp T K W) → WCirc T K Y → ℝ → Prop
  | gate {c : ECirc W} {G : Matrix Y Y ℂ} {ε : ℝ} (h : Impl E (Vᴴ * c.eval * V) G ε) :
      VImpl S V E (EOps.ofCirc c) (.gate G) ε
  | look {t : T} {L : BitLens Y K} {tgt : Fin K ↪ W} (h : LensEnc E L tgt)
      (hS : ∀ k, ¬ S (tgt k)) : VImpl S V E [.look t tgt] (.look t L) 0
  | seq {e₁ e₂ : List (EOp T K W)} {c₁ c₂ : WCirc T K Y} {ε₁ ε₂ : ℝ} :
      VImpl S V E e₁ c₁ ε₁ → VImpl S V E e₂ c₂ ε₂ → VImpl S V E (e₁ ++ e₂) (.seq c₁ c₂) (ε₁ + ε₂)

variable {S : W → Prop} {V : Matrix (St W) (St W) ℂ} {E : Enc Y W}

theorem conj_mul_self (hV : V ∈ unitaryGroup (St W) ℂ) : Vᴴ * V = 1 := by
  rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hV

theorem self_mul_conj (hV : V ∈ unitaryGroup (St W) ℂ) : V * Vᴴ = 1 := by
  rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 hV

theorem conj_mem (hV : V ∈ unitaryGroup (St W) ℂ) : Vᴴ ∈ unitaryGroup (St W) ℂ := by
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV

/-- The error on the ideal reference, in the two forms. -/
theorem norm_ideal_eq (hV : V ∈ unitaryGroup (St W) ℂ) (M : Matrix (St W) (St W) ℂ)
    (G : Matrix Y Y ℂ) :
    ‖M * (V * E.emb) - V * E.emb * G‖ = ‖Vᴴ * M * V * E.emb - E.emb * G‖ := by
  have e : M * (V * E.emb) - V * E.emb * G = V * (Vᴴ * M * V * E.emb - E.emb * G) := by
    rw [Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [self_mul_conj hV, Matrix.one_mul]
  rw [e, norm_unitary_mul hV]

/-- **A gate with its error on the ideal reference.** -/
theorem VImpl.ideal (hV : V ∈ unitaryGroup (St W) ℂ) {c : ECirc W} {G : Matrix Y Y ℂ} {ε : ℝ}
    (h : ‖c.eval * (V * E.emb) - V * E.emb * G‖ ≤ ε) :
    VImpl (T := T) (K := K) S V E (EOps.ofCirc c) (.gate G) ε := by
  refine VImpl.gate ?_
  unfold Impl
  rwa [← norm_ideal_eq hV]

/-- **A circuit that is exact on the ideal reference** (it returns the reference, as the cores of
the grid transforms do) has error `0`. -/
theorem VImpl.kick (hV : V ∈ unitaryGroup (St W) ℂ) {c : ECirc W} {G : Matrix Y Y ℂ}
    (h : c.eval * (V * E.emb) = V * E.emb * G) :
    VImpl (T := T) (K := K) S V E (EOps.ofCirc c) (.gate G) 0 :=
  VImpl.ideal hV (by rw [h, sub_self, norm_zero])

/-- **A circuit off the reference wires keeps its error**: an implementation on clean wires by
operations off the wires `S` is one on the ideal reference. -/
theorem VImpl.of_wimpl (hV : V ∈ unitaryGroup (St W) ℂ) (hVS : RefC.LocalOn S V)
    {e : List (EOp T K W)} {c : WCirc T K Y} {ε : ℝ} (h : WImpl E e c ε)
    (ha : ∀ o ∈ e, OpOff S o) : VImpl S V E e c ε := by
  induction h with
  | @gate c G ε h =>
    refine VImpl.gate ?_
    have hc : ∀ g ∈ c, ∀ w, RefC.EG.wires g w → ¬ S w := fun g hg =>
      ha (.g g) (List.mem_map.2 ⟨g, hg, rfl⟩)
    have hcomm : V * c.eval = c.eval * V :=
      RefC.localOn_circ (S := fun w => ¬ S w) (hVS.mono fun w hw => not_not_intro hw) c hc
    rwa [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, conj_mul_self hV, Matrix.one_mul]
  | look h => exact VImpl.look h (ha _ (List.mem_singleton.2 rfl))
  | seq h₁ h₂ ih₁ ih₂ =>
    exact VImpl.seq (ih₁ fun o ho => ha o (List.mem_append_left _ ho))
      (ih₂ fun o ho => ha o (List.mem_append_right _ ho))

/-- **The adjoint operations implement the adjoint circuit on the ideal reference**, with the same
error. -/
theorem VImpl.adj (hV : V ∈ unitaryGroup (St W) ℂ) {e : List (EOp T K W)} {c : WCirc T K Y}
    {ε : ℝ} (h : VImpl S V E e c ε) (hc : c.IsUnitary) : VImpl S V E (EOps.adj e) c.adj ε := by
  induction h with
  | @gate c G ε h =>
    rw [EOps.adj_ofCirc]
    refine VImpl.gate ?_
    have hU : Vᴴ * c.eval * V ∈ unitaryGroup (St W) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (conj_mem hV) (ECirc.eval_mem_unitaryGroup c)) hV
    have h' := Impl.adj h hU hc
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      ← ECirc.eval_adj] at h'
  | look h hS => exact VImpl.look h hS
  | @seq e₁ e₂ c₁ c₂ ε₁ ε₂ h₁ h₂ ih₁ ih₂ =>
    rw [EOps.adj_append, add_comm]
    exact VImpl.seq (ih₂ hc.2) (ih₁ hc.1)

/-- **The error on the ideal reference is at most the sum of the leaf errors**, for every word
assignment that agrees with `G` on the codes and ignores the wires `S`. -/
theorem VImpl.bound (hV : V ∈ unitaryGroup (St W) ℂ) (hVS : RefC.LocalOn S V)
    {e : List (EOp T K W)} {c : WCirc T K Y} {ε : ℝ} (h : VImpl S V E e c ε) (hc : c.IsUnitary)
    (G : T → Y → Fin K → ZMod 2) {G' : T → St W → Fin K → ZMod 2}
    (hG : ∀ t y, G' t (E.enc y) = G t y)
    (hG' : ∀ t (x x' : St W), (∀ w, ¬ S w → x w = x' w) → G' t x = G' t x') :
    Impl E (Vᴴ * EOps.eval G' e * V) (c.evalW G) ε := by
  induction h with
  | gate h => rw [EOps.eval_ofCirc]; exact h
  | @look t L tgt h hS =>
    simp only [EOps.eval, Matrix.one_mul, WCirc.evalW]
    have hcomm : permMat ((wireLens tgt).xorEquiv (G' t)) * V =
        V * permMat ((wireLens tgt).xorEquiv (G' t)) :=
      RefC.LocalOn.comm (RefC.localOn_look tgt hS (G' t) (hG' t)) hVS
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, conj_mul_self hV, Matrix.one_mul]
    exact Impl.of_perm fun y => h.xor_enc' (G t) (hG t) y
  | @seq e₁ e₂ c₁ c₂ ε₁ ε₂ h₁ h₂ ih₁ ih₂ =>
    have hsplit : Vᴴ * EOps.eval G' (e₁ ++ e₂) * V =
        (Vᴴ * EOps.eval G' e₂ * V) * (Vᴴ * EOps.eval G' e₁ * V) := by
      rw [EOps.eval_append]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, self_mul_conj hV, Matrix.one_mul]
    rw [hsplit]
    exact Impl.mul (ih₁ hc.1) (ih₂ hc.2)
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ (conj_mem hV)
        (EOps.eval_mem_unitaryGroup _ _)) hV)
      (WCirc.norm_evalW_le_one hc.1 G)

end VImpl

/-! ### The compiled circuit with the reference prepared once: the error is paid twice -/

section RefTwice

variable {Y W A T : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype A]
  [DecidableEq A] {K : ℕ}

/-- **The preparation error of the reference is paid twice in the complete circuit**
(Appendix H.4). Let `V` be the ideal preparation, a unitary on the wires `S`, and let the
elementary circuit `P` prepare the reference with clean-input error `γ`
(`‖P · emb - V · emb‖ ≤ γ`). If the elementary word circuit `o` (any number of transform cores,
lookups and other gates) implements the word circuit `c` within `ε₀` on the ideal reference
(`VImpl`), then the compiled circuit of `P`, `o`, `P†` implements `c` on clean wires within
`ε₀ + 2γ`, for an oracle whose words ignore the wires `S`. -/
theorem ecompile_impl_ref_twice {E : Enc Y W} {S : W → Prop} {V : Matrix (St W) (St W) ℂ}
    (hV : V ∈ unitaryGroup (St W) ℂ) (hVS : RefC.LocalOn S V) {o : List (EOp T K W)}
    {c : WCirc T K Y} {ε₀ : ℝ} (h : VImpl S V E o c ε₀) (hc : c.IsUnitary) {P : ECirc W} {γ : ℝ}
    (hprep : ‖P.eval * E.emb - V * E.emb‖ ≤ γ)
    {conv : T → RCirc (CW W K A)} {α : T → St W → St A}
    (hconv : ∀ t, ConvSpec (conv t) (α t)) (g : St A × St W → Fin K → ZMod 2)
    (G : T → Y → Fin K → ZMod 2) (hG : ∀ t y, g (α t (E.enc y), E.enc y) = G t y)
    (hP : ∀ t (x x' : St W), (∀ w, ¬ S w → x w = x' w) → g (α t x, x) = g (α t x', x')) :
    Impl (E.clean (K := K) (A := A))
      (EOps.eval (qWord (wordFn g))
        (ecompile conv (EOps.ofCirc P ++ (o ++ EOps.ofCirc (ECirc.adj P)))))
      (c.evalW G) (ε₀ + 2 * γ) := by
  have hb := h.bound hV hVS hc G (G' := fun t x => g (α t x, x)) hG hP
  unfold Impl at hb
  rw [← norm_ideal_eq hV] at hb
  have hM : ‖EOps.eval (fun t x => g (α t x, x)) o‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (EOps.eval_mem_unitaryGroup _ _)
  have ht := prep_telescope_approx (ECirc.eval_mem_unitaryGroup P) hM
    (WCirc.norm_evalW_le_one hc G) hb hprep
  unfold Impl
  rw [Enc.clean_emb, ← Matrix.mul_assoc, ecompile_correct hconv g, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_sub, ← cleanEnc_emb, norm_isometry_mul cleanEnc.emb_isometry,
    EOps.eval_append, EOps.eval_append, EOps.eval_ofCirc, EOps.eval_ofCirc, ECirc.eval_adj]
  simpa only [Matrix.mul_assoc] using ht

end RefTwice

end RefTwice

end Refined

end LinearQuerySynthesis
