import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.G6FrontA
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.G6Claim

/-! Supporting definitions and lemmas (`card_succ_ge`, `card_mono`, `card_le_twoD`, `numP`, `numArith`, `prime_le`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent ComplexStageSchedule
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace G6

/-! ### Register cardinalities -/

theorem card_succ_ge (C : Config) [NeZero C.Q] (i : ℕ) : card C i ≤ card C (i+1) := by
  have h : card C (i+1) = WiredPhaseAddressIndex.count C i*card C i := rfl
  have p := AssembledBit.card_pos C (i+1)
  rw [h] at p ⊢
  have c : 0 < WiredPhaseAddressIndex.count C i := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at p; omega
  exact Nat.le_mul_of_pos_left _ c

theorem card_mono (C : Config) [NeZero C.Q] {i j : ℕ} (h : i ≤ j) : card C i ≤ card C j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j+1) with hi | hi
    · exact (ih (by omega)).trans (card_succ_ge C j)
    · rw [Nat.le_antisymm h hi]

/-- Below the top level the cardinalities are at most `2^D` and the divisors at most `2^(D+1)`
(`WiredPhaseAddressIndex.size_caps`: the divisor has at most the bits of the next cardinality). -/
theorem card_le_twoD (C : Config) [NeZero C.Q] {i : ℕ} (hi : i<C.J) :
    card C i ≤ 2^(AssembledBit.D C) ∧ WiredPhaseAddressIndex.divisor C i ≤ 2*2^(AssembledBit.D C) := by
  obtain ⟨-,-,-,hrb,-⟩ := AssembledBit.caps C
  have r : card C C.J ≤ 2^(AssembledBit.D C) := hrb
  have c1 : card C (i+1) ≤ 2^(AssembledBit.D C) := (card_mono C hi).trans r
  have s1 : (card C (i+1)).size ≤ AssembledBit.D C+1 := size_le_of_le c1
  have sc := (WiredPhaseAddressIndex.size_caps C i).1
  have lt : WiredPhaseAddressIndex.divisor C i < 2^((WiredPhaseAddressIndex.divisor C i).size) := Nat.lt_size_self _
  have mono : 2^((WiredPhaseAddressIndex.divisor C i).size) ≤ 2^(AssembledBit.D C+1) :=
    Nat.pow_le_pow_right (by norm_num) (sc.trans s1)
  refine ⟨(card_mono C hi.le).trans r, ?_⟩
  rw [pow_succ] at mono
  omega

/-! ### The public numbers of a front -/

/-- Polynomial part of the bound of `frontNum`. -/
def numP (C₀ n p m co : ℕ) : ℕ :=
  let u := U n p
  let g := G C₀ n
  let v := RecordRoot.V n p
  (final C₀ n p).J+AssembledBit.W (final C₀ n p)+AssembledBit.D (final C₀ n p)+u+u+FrontCount.bQd C₀ n p+
    (2*v+3)+v+2*v+2*u+(u+g)+u+4*u+(u+2)+(3*u+3*g)+u+ScheduledAddress.wide C₀ n p+g+n+
    AssembledBit.K (final C₀ n p)+m+FrontCount.bKW C₀ n p co+64*u*(u+g)+3*u+u+((u+2)+(u+g)+2*g+4)+
    FrontCount.bTW n p

/-- The bound of `num_le` as pure arithmetic over variables (cheap for `omega`). -/
theorem numArith {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 J t P kc sc kt W D U V G bQd wide n K m bKW w64 bTW : ℕ}
    (h0 : x0 ≤ J) (h1 : x1 ≤ t) (h23 : x2+x3 ≤ t) (h4 : x4 = W) (h5 : x5 = D) (h6 : x6 ≤ U) (h7 : x7 ≤ U)
    (h8 : x8 ≤ sc) (h9 : x9 ≤ P) (h10 : x10 ≤ 2*P) (h11 : x11 ≤ bQd) (h12 : x12 ≤ 2*V+3) (h13 : x13 ≤ V)
    (h14 : x14 ≤ 2*t+2*V) (h15 : x15 ≤ 2*U) (h16 : x16 ≤ U+G) (h17 : x17 ≤ U) (h18 : x18+1 ≤ 4*U)
    (h19 : x19 = U+2) (h20 : x20 ≤ 3*U+3*G) (h21 : x21 ≤ U) (h22 : x22 = wide) (h23' : x23 ≤ G)
    (h24 : x24 ≤ n) (h25 : x25 = K) (h26 : x26 = m) (h27 : x27 ≤ 4*kt) (h28 : x28 ≤ bKW)
    (h2930 : x29+x30+1 = kc) (h31 : x31 ≤ w64) (h32 : x32+1 ≤ 3*U) (h33 : x33 ≤ U)
    (h34 : x34 ≤ (U+2)+(U+G)+2*G+4) (h35 : x35 ≤ bTW) :
    x0+(x1+(x2+(x3+(x4+(x5+(x6+(x7+(x8+(x9+(x10+(x11+(x12+(x13+(x14+(x15+(x16+(x17+(x18+(x19+(x20+(x21+(x22+(x23+(x24+(x25+(x26+(x27+(x28+(x29+(x30+(x31+(x32+(x33+(x34+(x35+0))))))))))))))))))))))))))))))))))) ≤
      3*P+kc+sc+(5*t+4*kt)+(J+W+D+U+U+bQd+(2*V+3)+V+2*V+2*U+(U+G)+U+4*U+(U+2)+(3*U+3*G)+U+wide+G+n+K+m+
        bKW+w64+3*U+U+((U+2)+(U+G)+2*G+4)+bTW) := by
  subst h4 h5 h19 h22 h25 h26 h2930
  linarith

section frame
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem prime_le : H.C.prime ≤ 2*2^n+2*RecordRoot.V n p := by
  have h := (Nat.find_spec (RecursiveSchedule.primeExists n (trunc n p))).2.1
  have l := (FrontCount.consts C₀ n p).2.1
  change RecursiveSchedule.prime n (trunc n p) ≤ _
  change (final C₀ n p).L ≤ _ at l
  change trunc n p ≤ _ at l
  unfold RecursiveSchedule.prime
  omega

theorem num_le (hi : i<(final C₀ n p).J) :
    FrontTwin.frontNum H ≤ 36*(3*2^(AssembledBit.D (final C₀ n p))+H.F.K.cost+stateCap C₀ n p+(5*2^n+4*(H.recipe.k*2^n))+numP C₀ n p H.ds.length (coeff H.recipe.formula H.recipe.coeff H.recipe.S)) := by
  obtain ⟨bd,nb,-,-⟩ := scheduled C₀ n p i hi
  obtain ⟨k,l,g1,g2⟩ := FrontCount.consts C₀ n p
  have hU : 1 ≤ U n p := by have := ComplexStageSchedule.cap n p; omega
  have cd := card_le_twoD (final C₀ n p) hi
  have c1 : card H.C i ≤ 2^(AssembledBit.D (final C₀ n p)) := cd.1
  have c2 : WiredPhaseAddressIndex.divisor H.C i ≤ 2*2^(AssembledBit.D (final C₀ n p)) := cd.2
  have dm := FrontCount.dims hi
  have d0 : dim H.C i+H.C.drop (i+1) ≤ 2^n := dm
  have d1 : H.d ≤ 2^n := dim_le (by omega : i+1 ≤ (final C₀ n p).J)
  have bs : H.base ≤ stateCap C₀ n p := width_le (by omega : i+1 ≤ (final C₀ n p).J)
  have e1 : H.e ≤ U n p := grid_le (by omega : i+1 ≤ (final C₀ n p).J)
  have e0 : exponent C₀ n p i ≤ U n p := grid_le (by omega : i ≤ (final C₀ n p).J)
  have qd := FrontCount.Qd_le H hi
  have qd' : H.Q.d ≤ FrontCount.bQd C₀ n p := by unfold SignedDivision.width at qd; omega
  have k' : H.C.K ≤ 2*RecordRoot.V n p+3 := k
  have l' : H.C.L ≤ RecordRoot.V n p := l
  have pr := prime_le H
  have tl := tol_le H hi
  have mx : H.C.mixBits i ≤ U n p+G C₀ n := bd.eMixed
  have tb : H.C.testBits i ≤ U n p := bd.eTest
  have pw : power H.C i+1 ≤ 4*U n p := bd.degreeScreen
  have lw : H.F.layout.w = U n p+2 := rfl
  have ow : H.F.layout.outW ≤ 3*U n p+3*G C₀ n := bd.vSlot
  have lc : H.F.layout.c ≤ U n p := bd.c
  have hv : H.V = ScheduledAddress.wide C₀ n p := rfl
  have st : ScheduledBank.steps (scheduled C₀ n p) C₀ i ≤ G C₀ n :=
    (ScheduledBank.stage_bounds (config n p) C₀ n i hi).2.1
  have wi : GateBank.wires H.C i ≤ n := FrontCount.log2_le (dim_le (by omega : i+1 ≤ (final C₀ n p).J))
  have kk : H.C.K₁+H.C.K₂ = AssembledBit.K (final C₀ n p) := rfl
  have kh : H.F.K.k^H.F.K.h ≤ 4*(H.recipe.k*2^n) := by
    have := kpow_le H hi
    have e : H.recipe.k*(4*2^n) = 4*(H.recipe.k*2^n) := by ring
    rw [e] at this; exact this
  have KW := FrontCount.KW_le H hi
  have kc : H.F.K.p+H.F.K.gs.length+1 = H.F.K.cost := by unfold Kernel.cost; rfl
  have Kw : H.F.K.w ≤ 64*U n p*(U n p+G C₀ n) := (bd.width hU).1
  have si : Exec.stepIters (H.C.tolerance i+1)+1 ≤ 3*U n p := bd.degreeFeedback
  have sb : Exec.stepBits (dim H.C i) (H.C.drop (i+1)) (H.C.tolerance i+1) ≤ U n p := nb
  have rw' : WiredRowsFinish.width H.F.layout.w (H.C.mixBits i) (ScheduledBank.steps (scheduled C₀ n p) C₀ i) ≤
      (U n p+2)+(U n p+G C₀ n)+2*G C₀ n+4 := by
    unfold WiredRowsFinish.width; rw [lw]; omega
  have tw : (WiredScreenNumber.Stage.template H.F.layout 0).W ≤ FrontCount.bTW n p := by
    let T := WiredScreenNumber.Stage.template H.F.layout 0
    have hk : T.K ≤ 2*RecordRoot.V n p+3 := k
    have hl : T.L ≤ RecordRoot.V n p := l
    have ph : T.e ≤ 4*U n p := bd.ePhase
    have sz : (T.L+2).size ≤ T.L+2 := Nat.size_le.mpr Nat.lt_two_pow_self
    change (T.L+2).size+2*T.K+3*T.e+10 ≤ _
    unfold FrontCount.bTW
    omega
  have hw : H.W = AssembledBit.W (final C₀ n p) := rfl
  have hD : AssembledBit.D H.C = AssembledBit.D (final C₀ n p) := rfl
  have hJ : i ≤ (final C₀ n p).J := hi.le
  have hmem : ∀ x ∈ FrontTwin.frontPub H, x ≤ 3*2^(AssembledBit.D (final C₀ n p))+H.F.K.cost+stateCap C₀ n p+(5*2^n+4*(H.recipe.k*2^n))+numP C₀ n p H.ds.length (coeff H.recipe.formula H.recipe.coeff H.recipe.S) := by
    unfold numP
    dsimp only
    intro x hx
    simp only [FrontTwin.frontPub, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals (rw [h]; omega)
  have hlen : (FrontTwin.frontPub H).length = 36 := by
    simp only [FrontTwin.frontPub, List.length_cons, List.length_nil]
  calc FrontTwin.frontNum H = (FrontTwin.frontPub H).sum := rfl
    _ ≤ (FrontTwin.frontPub H).length • (3*2^(AssembledBit.D (final C₀ n p))+H.F.K.cost+stateCap C₀ n p+(5*2^n+4*(H.recipe.k*2^n))+numP C₀ n p H.ds.length (coeff H.recipe.formula H.recipe.coeff H.recipe.S)) := List.sum_le_length_nsmul _ _ hmem
    _ = 36*(3*2^(AssembledBit.D (final C₀ n p))+H.F.K.cost+stateCap C₀ n p+(5*2^n+4*(H.recipe.k*2^n))+numP C₀ n p H.ds.length (coeff H.recipe.formula H.recipe.coeff H.recipe.S)) := by rw [hlen, smul_eq_mul]

end frame

/-! ### `FrontEnv` for the linked formula -/

/-- Auxiliary specification `frontEnv_of`. -/
theorem frontEnv_of {γ : ℝ} (hγ : 0<γ) (f : Fixed (9/4+γ)) (cf S : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hF : FrontBound γ f cf S)
    (kc : ∀ (C₀ n p : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix) (i : ℕ),
      i<(final C₀ n p).J → ((frame f cf S C₀ n p X tape i).F.K.cost : ℝ) ≤
        2*((f.k*ComplexStageExponent.xsize n : ℕ):ℝ)^2*
          ((coeff (Rational.clear f.formula) cf S*ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)+1+
        B*((ComplexStageExponent.xsize n : ℕ):ℝ)^(9/4+γ)*((ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)^3)
    (cb jb : ℕ) : FrontEnv γ f cf S cb jb := by
  intro C₀
  have h94 : (0:ℝ) ≤ 9/4+γ := by linarith
  have h2 : (2:ℝ) ≤ 9/4+γ := by linarith
  set co := coeff (Rational.clear f.formula) cf S with hco
  obtain ⟨KF0,cF0,hF0⟩ := hF C₀
  obtain ⟨KP,cP,hP⟩ := payload_count f cf S C₀
  obtain ⟨KS,cS,hS⟩ := BodyTwin.tailSmall_poly C₀
  -- the kernel cost
  have eK := linked_enveloped hγ C₀ f.k co B hB
  -- the counts and widths
  have Pc : PolyN (fun n p r => cB' C₀ n p (RecursiveTape.candidates C₀ n p r)) :=
    (((((((((candidates_polyN C₀).add ((PolyN.const 4).mul U_polyN)).add ((PolyN.const 3).mul U_polyN)).add
      (G_polyN C₀)).add PolyN.var_n).add (((PolyN.const 2).mul V_polyN).add (PolyN.const 3))).add V_polyN).add
      (((PolyN.const 2).mul V_polyN).add (PolyN.const 2))).add
      ((((PolyN.const 5).mul (((PolyN.const 4).mul V_polyN).add (PolyN.const 16))).add (PolyN.const 2)).add
        (Gbit_polyN C₀))).add (PolyN.const 4) |>.mono fun _ _ _ => le_of_eq rfl
  have PW := (words_polyN C₀).2.2.2.2.1
  have PD := (words_polyN C₀).2.2.2.1
  have PK := (words_polyN C₀).1
  have PJ := levels_polyN C₀
  have Pwide : PolyN (fun n p _ => ScheduledAddress.wide C₀ n p) :=
    (U_polyN.add (((PolyN.const 32).mul U_polyN).mul (U_polyN.add (G_polyN C₀)))).add (PolyN.const 4) |>.mono
      fun _ _ _ => le_of_eq rfl
  have Pw : PolyN (fun n p _ => wB C₀ n p co) := by
    have u := U_polyN
    have g := G_polyN C₀
    have rb : PolyN (fun n p _ => (U n p+2)+(U n p+G C₀ n)+2*G C₀ n+4) :=
      (((u.add (PolyN.const 2)).add (u.add g)).add ((PolyN.const 2).mul g)).add (PolyN.const 4)
    exact ((((((((((((((((((PW.add PD).add u).add u).add (FrontCount.PbQd C₀)).add
      ((PolyN.const 2).mul u)).add (u.add g)).add u).add (u.add (PolyN.const 2))).add
      (((PolyN.const 3).mul u).add ((PolyN.const 3).mul g))).add u).add Pwide).add (FrontCount.PbKW C₀ co)).add
      (((PolyN.const 64).mul u).mul (u.add g))).add u).add rb).add FrontCount.PbTW).add
      ((((((PolyN.const 6).mul ((PolyN.const 4).mul u)).add (((PolyN.const 4).mul u).mul (u.add u))).add
        ((((PolyN.const 4).mul u).mul (((rb.add rb).add u).add u)).add (((PolyN.const 4).mul u).mul (u.add u)))).add
        PolyN.var_n).add (PolyN.const 5))).add (PolyN.const 1)).mono fun _ _ _ => le_of_eq rfl
  have Pnum : PolyN (fun n p r => numP C₀ n p (RecursiveTape.candidates C₀ n p r) co) := by
    have u := U_polyN
    have g := G_polyN C₀
    have v := V_polyN
    exact (((((((((((((((((((((((((PJ.add PW).add PD).add u).add u).add (FrontCount.PbQd C₀)).add
      (((PolyN.const 2).mul v).add (PolyN.const 3))).add v).add ((PolyN.const 2).mul v)).add
      ((PolyN.const 2).mul u)).add (u.add g)).add u).add ((PolyN.const 4).mul u)).add (u.add (PolyN.const 2))).add
      (((PolyN.const 3).mul u).add ((PolyN.const 3).mul g))).add u).add Pwide).add g).add PolyN.var_n).add PK).add
      (candidates_polyN C₀)).add (FrontCount.PbKW C₀ co)).add (((PolyN.const 64).mul u).mul (u.add g))).add
      ((PolyN.const 3).mul u)).add u).add ((((u.add (PolyN.const 2)).add (u.add g)).add
        ((PolyN.const 2).mul g)).add (PolyN.const 4))).add FrontCount.PbTW |>.mono fun _ _ _ => le_of_eq rfl
  -- the work measure: `Wm`
  let Wm : ℕ → ℕ → ℕ → ℝ := fun n p r =>
    ((cB' C₀ n p (RecursiveTape.candidates C₀ n p r))^4 : ℕ)*
      (((4*f.k+1)^2*(FrontCount.bKW C₀ n p co+1) : ℕ)*((2:ℝ)^n)^2+
        (2*((f.k*ComplexStageExponent.xsize n : ℕ):ℝ)^2*((co*ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)+1+
          B*((ComplexStageExponent.xsize n : ℕ):ℝ)^(9/4+γ)*((ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)^3)+
        ((9*(wB C₀ n p co+1)^4 : ℕ):ℝ)*((2:ℝ)^n)^2)
  have eW : Enveloped γ Wm := by
    have q1 : Enveloped γ (fun n p r => (((4*f.k+1)^2*(FrontCount.bKW C₀ n p co+1) : ℕ):ℝ)*((2:ℝ)^n)^2) :=
      ((Quad.two_pow 0 ((((PolyN.const ((4*f.k+1)^2)).mul ((FrontCount.PbKW C₀ co).add (PolyN.const 1))).real))).env
        h2).mono fun n p r => le_of_eq (by rw [Nat.add_zero]; ring)
    have q3 : Enveloped γ (fun n p r => ((9*(wB C₀ n p co+1)^4 : ℕ):ℝ)*((2:ℝ)^n)^2) :=
      ((Quad.two_pow 0 (((PolyN.const 9).mul ((Pw.add (PolyN.const 1)).pow 4)).real)).env h2).mono
        fun n p r => le_of_eq (by rw [Nat.add_zero]; ring)
    exact Enveloped.poly_mul (Pc.pow 4).real (fun _ _ _ => Nat.cast_nonneg _) ((q1.add eK).add q3)
  -- the numbers of the body fit
  obtain ⟨KW0,cW0,-,KW00,-,hWm⟩ := eW.raise 0 0
  let Em : ℕ → ℕ → ℕ → ℝ := fun n p r =>
    36*(stateCap C₀ n p : ℝ)+36*(((5+4*f.k)*2^n : ℕ):ℝ)+
      36*(numP C₀ n p (RecursiveTape.candidates C₀ n p r) co : ℝ)+(stateCap C₀ n p : ℝ)+
      (envelope KF0 cF0 γ n p r+KP*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^cP+((21*AssembledBit.K (final C₀ n p) : ℕ):ℝ))+
      (cb:ℝ)*(envelope KW0 cW0 γ n p r+1)+
      (cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb+
      36*(2*((f.k*ComplexStageExponent.xsize n : ℕ):ℝ)^2*((co*ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)+1+
          B*((ComplexStageExponent.xsize n : ℕ):ℝ)^(9/4+γ)*((ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)^3)
  have eE : Enveloped γ Em := by
    have eW0 : Enveloped γ (fun n p r => envelope KW0 cW0 γ n p r) := ⟨KW0,cW0,fun _ _ _ => le_rfl⟩
    have sc : Enveloped γ (fun n p _ => (stateCap C₀ n p : ℝ)) := (stateCap_quad C₀).env h2
    have tn : Enveloped γ (fun n _ _ => (((5+4*f.k)*2^n : ℕ):ℝ)) := by
      refine ((Quad.two_pow 0 (Poly.const ((5+4*f.k : ℕ):ℝ))).env h2).mono fun n p r => ?_
      rw [Nat.add_zero]
      have a : (2:ℝ)^n ≤ ((2:ℝ)^n)^2 := by
        rw [sq]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      have b : (0:ℝ) ≤ ((5+4*f.k : ℕ):ℝ) := Nat.cast_nonneg _
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
      exact mul_le_mul_of_nonneg_right a b
    have np : Enveloped γ (fun n p r => (numP C₀ n p (RecursiveTape.candidates C₀ n p r) co : ℝ)) :=
      Poly.env h94 Pnum.real
    have bd : Enveloped γ (fun n p r => envelope KF0 cF0 γ n p r+KP*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^cP+
        ((21*AssembledBit.K (final C₀ n p) : ℕ):ℝ)) :=
      ((Enveloped.add (⟨KF0,cF0,fun _ _ _ => le_rfl⟩ : Enveloped γ (fun n p r => envelope KF0 cF0 γ n p r))
        (Quad.env h2 ⟨KP,cP,fun _ _ _ => le_rfl⟩)).add (Poly.env h94 ((PolyN.const 21).mul PK).real))
    have fw : Enveloped γ (fun n p r => (cb:ℝ)*(envelope KW0 cW0 γ n p r+1)) :=
      Enveloped.poly_mul (Poly.const (cb:ℝ)) (fun _ _ _ => Nat.cast_nonneg _) (eW0.add ((Poly.const 1).env h94))
    have tw : Enveloped γ (fun n p r => (cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb) := by
      have g : Poly (fun n p r => (cb:ℝ)*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb) :=
        (Poly.const (cb:ℝ)).mul ((((PolyN.const KS).mul (PolyN.size.pow cS)).add (PolyN.const 1)).real.pow
          (fun _ _ _ => Nat.cast_nonneg _) jb) (fun _ _ _ => Nat.cast_nonneg _)
      exact ((Quad.two_pow 1 g).env h2).mono fun n p r => le_of_eq (by ring)
    have c36 {g : ℕ → ℕ → ℕ → ℝ} (h : Enveloped γ g) : Enveloped γ (fun n p r => 36*g n p r) :=
      Enveloped.poly_mul (Poly.const 36) (fun _ _ _ => by norm_num) h
    exact ((((((c36 sc).add (c36 tn)).add (c36 np)).add sc).add bd).add fw).add tw |>.add (c36 eK)
  obtain ⟨KE,cE,-,KE0,-,hEm⟩ := eE.raise 0 0
  set ME := ⌈KE⌉₊+⌈9/4+γ⌉₊+cE+8 with hME
  -- the fit width is polynomial
  have Pfit : PolyN (fun n p r => AssembledBit.D (final C₀ n p)+zW ME n p r+7+
      (6*(4*U n p)+(4*U n p)*(U n p+U n p))+cb*(KS*(1+n+p+r)^cS+1)) :=
    ((((PD.add (zW_polyN ME)).add (PolyN.const 7)).add
      (((PolyN.const 6).mul ((PolyN.const 4).mul U_polyN)).add (((PolyN.const 4).mul U_polyN).mul
        (U_polyN.add U_polyN)))).add
      ((PolyN.const cb).mul (((PolyN.const KS).mul (PolyN.size.pow cS)).add (PolyN.const 1)))).mono
      fun _ _ _ => le_of_eq rfl
  obtain ⟨KB,cBb,hKB⟩ := Pfit
  refine ⟨KW0, max cW0 cBb, KB, fun n p r X tape legal i hi => ?_⟩
  let H := frame f cf S C₀ n p X tape i
  have ct : Certified H.F.K := (hF0 n p r X tape legal i hi).1
  have hm := FrontCount.ds_le f cf S C₀ n p r X tape legal i
  -- work
  have wn : FrontTwin.frontWork H ≤ cB' C₀ n p H.ds.length^4*
      ((H.recipe.k*(4*2^n)+1)^2*(FrontCount.bKW C₀ n p co+1)+H.F.K.cost+
        (2*2^n+1)^2*(wB C₀ n p co+1)^4) := work_le H hi
  have hm' : H.ds.length ≤ RecursiveTape.candidates C₀ n p r := hm
  have Wle : ((FrontTwin.frontWork H : ℕ):ℝ) ≤ Wm n p r := by
    have kcost := kc C₀ n p X tape i hi
    have c4 : cB' C₀ n p H.ds.length^4 ≤ cB' C₀ n p (RecursiveTape.candidates C₀ n p r)^4 :=
      Nat.pow_le_pow_left (by unfold cB'; omega) 4
    have q1 : (H.recipe.k*(4*2^n)+1)^2*(FrontCount.bKW C₀ n p co+1) ≤ (4*f.k+1)^2*(FrontCount.bKW C₀ n p co+1)*(2^n)^2 := by
      have hk : H.recipe.k = f.k := rfl
      rw [hk]
      have a : f.k*(4*2^n)+1 ≤ (4*f.k+1)*2^n := by
        have := Nat.one_le_two_pow (n:=n)
        have e : f.k*(4*2^n) = 4*f.k*2^n := by ring
        rw [e, Nat.add_mul, Nat.one_mul]; omega
      calc (f.k*(4*2^n)+1)^2*(FrontCount.bKW C₀ n p co+1) ≤ ((4*f.k+1)*2^n)^2*(FrontCount.bKW C₀ n p co+1) := by gcongr
        _ = _ := by ring
    have q3 : (2*2^n+1)^2*(wB C₀ n p co+1)^4 ≤ 9*(wB C₀ n p co+1)^4*(2^n)^2 := by
      have a : 2*2^n+1 ≤ 3*2^n := by have := Nat.one_le_two_pow (n:=n); omega
      calc (2*2^n+1)^2*(wB C₀ n p co+1)^4 ≤ (3*2^n)^2*(wB C₀ n p co+1)^4 := by gcongr
        _ = _ := by ring
    have wn' : FrontTwin.frontWork H ≤ cB' C₀ n p (RecursiveTape.candidates C₀ n p r)^4*
        ((4*f.k+1)^2*(FrontCount.bKW C₀ n p co+1)*(2^n)^2+H.F.K.cost+9*(wB C₀ n p co+1)^4*(2^n)^2) :=
      wn.trans (Nat.mul_le_mul c4 (by omega))
    have wr : ((FrontTwin.frontWork H : ℕ):ℝ) ≤ ((cB' C₀ n p (RecursiveTape.candidates C₀ n p r)^4 : ℕ):ℝ)*
        ((((4*f.k+1)^2*(FrontCount.bKW C₀ n p co+1) : ℕ):ℝ)*((2:ℝ)^n)^2+(H.F.K.cost : ℝ)+
          ((9*(wB C₀ n p co+1)^4 : ℕ):ℝ)*((2:ℝ)^n)^2) := by exact_mod_cast wn'
    refine wr.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact add_le_add (add_le_add le_rfl kcost) le_rfl
  refine ⟨(Wle.trans (hWm n p r)).trans (envelope_mono γ n p r KW00 le_rfl (le_max_left _ _)), ?_⟩
  -- the fit width
  have lit := lit_le H hi
  have ts : BodyTwin.tailSmall C₀ n p i ≤ KS*(1+n+p+r)^cS :=
    (hS n p i hi).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have nm := num_le H hi
  have nmc : numP C₀ n p H.ds.length (coeff H.recipe.formula H.recipe.coeff H.recipe.S) =
      numP C₀ n p H.ds.length co := rfl
  have nm' : numP C₀ n p H.ds.length co ≤ numP C₀ n p (RecursiveTape.candidates C₀ n p r) co := by
    unfold numP; dsimp only; omega
  have k6 : 5*2^n+4*(H.recipe.k*2^n) = (5+4*f.k)*2^n := by show 5*2^n+4*(f.k*2^n) = _; ring
  have wd : width (final C₀ n p) (exponent C₀ n p) (i+1) ≤ stateCap C₀ n p :=
    width_le (by omega : i+1 ≤ (final C₀ n p).J)
  have bl := GateCount.body_le f cf S C₀ n p X tape i hi ct
  have frb := (hF0 n p r X tape legal i hi).2
  have pyb := hP n p r X tape legal i hi
  have kcost := kc C₀ n p X tape i hi
  have tw : BodyTwin.tailWork C₀ n p i cb jb ≤ cb*(2^(n+1))^2*(KS*(1+n+p+r)^cS+1)^jb := by
    have d := dim_le (C₀:=C₀) (n:=n) (p:=p) (j:=i+1) (by omega)
    have e1 : dim (final C₀ n p) (i+1)+1 ≤ 2^(n+1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n:=n); omega
    unfold BodyTwin.tailWork
    gcongr
  have twr : ((BodyTwin.tailWork C₀ n p i cb jb : ℕ):ℝ) ≤
      (cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb := by exact_mod_cast tw
  have fwr := Wle.trans (hWm n p r)
  set E := 36*stateCap C₀ n p+36*((5+4*f.k)*2^n)+36*numP C₀ n p (RecursiveTape.candidates C₀ n p r) co+
    stateCap C₀ n p+(bodies (recipe f cf S C₀ n p X tape) i).code.length+cb*(FrontTwin.frontWork H+1)+
    BodyTwin.tailWork C₀ n p i cb jb+36*H.F.K.cost with hE
  have Er : (E:ℝ) ≤ Em n p r := by
    have blr : ((bodies (recipe f cf S C₀ n p X tape) i).code.length : ℝ) ≤
        envelope KF0 cF0 γ n p r+KP*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^cP+((21*AssembledBit.K (final C₀ n p) : ℕ):ℝ) := by
      have a : ((bodies (recipe f cf S C₀ n p X tape) i).code.length : ℝ) ≤
          ((frame f cf S C₀ n p X tape i).front.length : ℝ)+((payGates (frame f cf S C₀ n p X tape i)).length : ℝ)+
            ((21*AssembledBit.K (final C₀ n p) : ℕ):ℝ) := by exact_mod_cast bl
      linarith
    have cbr : ((cb*(FrontTwin.frontWork H+1) : ℕ):ℝ) ≤ (cb:ℝ)*(envelope KW0 cW0 γ n p r+1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    rw [hE]
    show _ ≤ 36*(stateCap C₀ n p : ℝ)+36*(((5+4*f.k)*2^n : ℕ):ℝ)+
      36*(numP C₀ n p (RecursiveTape.candidates C₀ n p r) co : ℝ)+(stateCap C₀ n p : ℝ)+
      (envelope KF0 cF0 γ n p r+KP*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^cP+((21*AssembledBit.K (final C₀ n p) : ℕ):ℝ))+
      (cb:ℝ)*(envelope KW0 cW0 γ n p r+1)+
      (cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb+
      36*(2*((f.k*ComplexStageExponent.xsize n : ℕ):ℝ)^2*((co*ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)+1+
          B*((ComplexStageExponent.xsize n : ℕ):ℝ)^(9/4+γ)*((ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)^3)
    push_cast at blr cbr twr kcost ⊢
    linarith
  have Efit : 16*(E+8) < 2^(zW ME n p r) := by rw [hME]; exact fits_zW (Er.trans (hEm n p r))
  have X1 : FrontTwin.frontNum H+width (final C₀ n p) (exponent C₀ n p) (i+1)+
      (bodies (recipe f cf S C₀ n p X tape) i).code.length+cb*(FrontTwin.frontWork H+1)+
      BodyTwin.tailWork C₀ n p i cb jb ≤ 108*2^(AssembledBit.D (final C₀ n p))+E := by
    omega
  have X2 : 108*2^(AssembledBit.D (final C₀ n p))+E < 2^(AssembledBit.D (final C₀ n p)+zW ME n p r+7) := by
    have a : 2^(AssembledBit.D (final C₀ n p)) ≤ 2^(AssembledBit.D (final C₀ n p)+zW ME n p r) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have b : 2^(zW ME n p r) ≤ 2^(AssembledBit.D (final C₀ n p)+zW ME n p r) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have c : 2^(AssembledBit.D (final C₀ n p)+zW ME n p r+7) = 128*2^(AssembledBit.D (final C₀ n p)+zW ME n p r) := by
      rw [pow_add]; ring
    omega
  have sz := Nat.size_le.mpr (lt_of_le_of_lt X1 X2)
  have fitB : BodyTwin.bodyFit (recipe f cf S C₀ n p X tape) i cb jb ≤
      AssembledBit.D (final C₀ n p)+zW ME n p r+7+(6*(4*U n p)+(4*U n p)*(U n p+U n p))+
        cb*(KS*(1+n+p+r)^cS+1) := by
    have tsm : cb*(BodyTwin.tailSmall C₀ n p i+1) ≤ cb*(KS*(1+n+p+r)^cS+1) := Nat.mul_le_mul_left _ (by omega)
    show (FrontTwin.frontNum H+width (final C₀ n p) (exponent C₀ n p) (i+1)+
        (bodies (recipe f cf S C₀ n p X tape) i).code.length+cb*(FrontTwin.frontWork H+1)+
        BodyTwin.tailWork C₀ n p i cb jb).size+FrontTwin.frontLit H+cb*(BodyTwin.tailSmall C₀ n p i+1) ≤ _
    omega
  exact fitB.trans ((hKB n p r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

end G6
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

