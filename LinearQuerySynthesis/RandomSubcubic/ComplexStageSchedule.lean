import LinearQuerySynthesis.RandomSubcubic.ComplexStageKernel
import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackNumerics
import LinearQuerySynthesis.RandomSubcubic.RecursiveGrid
import LinearQuerySynthesis.RandomSubcubic.WiredRowsFinish

/-! Explicit per-level signed widths on the public appendix schedule. These
hold for every tape, with the input magnitude reset to 2 by the guard at the
stage entrance. Failure confidence changes the slot count but not these widths.
The terminal-cutoff constant is independent of n,p. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexStageSchedule
open OracleRecords RecursiveSchedule ComplexFeedbackFull ComplexFeedback ComplexStageKernel Bilinear ComplexWireChain Exec

def U (n p : ℕ) := 655369*n+4*p+4*Nat.clog 2 (RecursiveAccuracy.lipBound
  (FixedTerminal.rounds PublicDepth.cutoff)+33)+108+4*n+128

noncomputable def G (C₀ n : ℕ) := ScheduledBank.maxSteps C₀ n
theorem G_eq (C₀ n : ℕ) : G C₀ n=C₀*(4^12*27)*(n+1)^15 := rfl

noncomputable def shape (C₀ n p i : ℕ) : Shape :=
  let D := final C₀ n p
  let s := D.drop (i+1)
  let t := D.tolerance i+1
  let T := G C₀ n
  ⟨dim D i,s,D.testBits i,D.mixBits i,phaseBits s D.K t,
   WiredRowsFinish.width (U n p+2) (D.mixBits i) T,1,power D i,stepIters t⟩

noncomputable def nextBits (C₀ n p i : ℕ) :=
  let D := final C₀ n p
  stepBits (dim D i) (D.drop (i+1)) (D.tolerance i+1)

theorem cap (n p : ℕ) : 128+n ≤ U n p := by unfold U;omega

structure Bounds (A : Shape) (u g : ℕ) : Prop where
  eTest : A.eTest≤u
  eMixed : A.eMixed≤u+g
  ePhase : A.ePhase≤4*u
  vSlot : A.vSlot≤3*u+3*g
  vPhase : A.vPhase≤1
  c : A.c≤u
  degreeScreen : A.u+1≤4*u
  degreeFeedback : A.m+1≤3*u

theorem scheduled (C₀ n p i : ℕ) (hi : i<PublicDepth.levels n) :
    let A := shape C₀ n p i
    Bounds A (U n p) (G C₀ n) ∧ nextBits C₀ n p i ≤ U n p ∧
    inputBits C₀ n p ≤ U n p ∧ A.sideCap ≤ 2^(n+2) := by
  let D := final C₀ n p
  let V := U n p
  let A := shape C₀ n p i
  let T := G C₀ n
  let d := dim D i
  let s := D.drop (i+1)
  let t := D.tolerance i+1
  have hi' : i ≤ (RecursiveSchedule.scheduled C₀ n p).J := hi.le
  have hw := RecursiveSchedule.inputBits_bound C₀ n p
  have hl := PublicDepth.linear n
  have hu := cap n p
  have h0 : n+(RecursiveSchedule.u n p+8+5*(RecursiveSchedule.scheduled C₀ n p).J)+4*n+128≤V := by
    change inputBits C₀ n p+4*n+128 ≤ U n p
    unfold U; omega
  have hp : t+4*n+120≤V := by
    change (RecursiveSchedule.u n p+8+5*i+1+1)+4*n+120 ≤ V;omega
  have hak : D.K ≤ RecursiveSchedule.u n p := by
    change 2*RecursiveSchedule.precision n p+3≤4*RecursiveSchedule.precision n p+16;omega
  have kg : D.K+n+16≤V := by omega
  have hd : d+s≤2^n := (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).1
  have hs : s≤2^n := by omega
  have hpos := Nat.two_pow_pos n
  have clS : Nat.clog 2 s≤n := Nat.clog_le_of_le_pow hs
  have clD : Nat.clog 2 (d+s)≤n := Nat.clog_le_of_le_pow hd
  have clMore : Nat.clog 2 (s+1)≤n+1 := Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
  have hsd : max 1 (side d s)≤2^(n+1) := by unfold side; rw [pow_succ];omega
  have cD : A.c≤n+1 := Nat.clog_le_of_le_pow hsd
  have hside : A.sideCap≤2^(n+2) := by
    change max 1 (side d s+side d s)≤2^(n+2);unfold side;rw [pow_add];norm_num;omega
  have ht : ScheduledBank.steps (RecursiveSchedule.scheduled C₀ n p) C₀ i ≤ T :=
    (ScheduledBank.stage_bounds (config n p) C₀ n i hi).2.1
  have hmix : A.eMixed≤V+T := by
    change (RecursiveSchedule.u n p+8+5*i+1+5)+n+ScheduledBank.steps _ C₀ i+7≤V+T
    omega
  have hph : A.ePhase≤4*V := by change t+2*D.K+11+Nat.clog 2 s≤4*V;omega
  have hvs : A.vSlot≤3*V+3*T := by change (V+2)+A.eMixed+2*T+4≤3*V+3*T; omega
  have huu : A.u+1≤4*V := by change 4*Nat.clog 2 (s+1)+1≤4*V;omega
  have hm : A.m+1≤3*V := by change 2*(t+4)+1≤3*V;omega
  have hc : A.c≤V := by omega
  refine ⟨⟨?_,hmix,hph,hvs,le_refl _,hc,huu,hm⟩,?_,?_,hside⟩
  · change n+10≤V;omega
  · change t+5+Nat.clog 2 (d+s)≤V;omega
  · change n+(RecursiveSchedule.u n p+8+5*(RecursiveSchedule.scheduled C₀ n p).J)≤V;omega

theorem rowWidth (C₀ n p i : ℕ) (hi : i<PublicDepth.levels n) (ls : ℕ → List (Code (final C₀ n p)))
    (π : (j : ℕ) → Equiv.Perm (Split (final C₀ n p) j)) (w : Code (final C₀ n p)) :
    let D := final C₀ n p
    let g := ScheduledBank.steps (RecursiveSchedule.scheduled C₀ n p) C₀
    let B := GateBank.bank D g ls π
    WiredRowsFinish.width (U n p+2) (D.mixBits i) (B.rows i w).length ≤ (shape C₀ n p i).vSlot := by
  let D := final C₀ n p
  let g := ScheduledBank.steps (RecursiveSchedule.scheduled C₀ n p) C₀
  have h := (GateFields.decode_length (GateBank.wires D i) (g i) w).trans
    (ScheduledBank.stage_bounds (config n p) C₀ n i hi).2.1
  change WiredRowsFinish.width _ _
    (((GateFields.decode (GateBank.wires D i) (g i) w).map _).length) ≤ WiredRowsFinish.width _ _ (G C₀ n)
  rw [List.length_map]
  unfold WiredRowsFinish.width G;omega

theorem Bounds.width {A : Shape} {u g : ℕ} (h : Bounds A u g) (_hu : 1≤u) :
    A.w ≤ 64*u*(u+g) ∧ mag A.v A.c A.m+2≤32*u*(u+g)+2 := by
  obtain ⟨a,b,c,d,e,f,p,q⟩ := h
  have e' : A.e≤4*(u+g) := by unfold Shape.e;omega
  have v' : A.v≤3*(u+g) := by unfold Shape.v;omega
  have x : (A.eTest+A.eTest)+((A.vSlot+A.vSlot+A.c)+A.c)≤10*(u+g) := by omega
  have y : (A.e+A.e)+((A.v+A.v+A.c)+A.c)≤16*(u+g) := by omega
  have z : (A.v+A.v+A.c)+A.c≤8*(u+g) := by omega
  constructor
  · unfold Shape.w ComplexFeedbackFull.guard
    apply max_le
    · exact (Nat.mul_le_mul p x).trans (by ring_nf;omega)
    · exact (Nat.mul_le_mul q y).trans (by ring_nf;omega)
  · unfold mag
    exact Nat.add_le_add_right ((Nat.mul_le_mul q z).trans (by ring_nf;omega)) 2

def coeff {k r : ℕ} (q : Scheme k r) (C S : ℕ) :=
  11*(6+6*S+BooleanLower.guard k r C+3*q.den+1)+1

theorem kernelWidth (C₀ n p i : ℕ) (hi : i<PublicDepth.levels n) {k r : ℕ} (q : Scheme k r)
    (hk : 1<k) (hr : 0<r) (C S : ℕ) :
    let A := shape C₀ n p i
    let K := A.kernel q hk hr C S
    K.W ≤ coeff q C S * (64*U n p*(U n p+G C₀ n)+n+3) := by
  let A := shape C₀ n p i
  obtain ⟨b,_,_,hh⟩ := scheduled C₀ n p i hi
  have hU : 1≤U n p := (by omega : 1≤128+n).trans (cap n p)
  have hw : A.w ≤ 64*U n p*(U n p+G C₀ n) := (b.width hU).1
  have hk2 : 2≤k := hk
  have ht : Nat.clog k A.sideCap ≤ n+2 :=
    Nat.clog_le_of_le_pow (hh.trans (Nat.pow_le_pow_left hk2 _))
  let K := A.kernel q hk hr C S
  have width_le : K.W ≤ coeff q C S*(A.w+Nat.clog k A.sideCap+1) := by
    dsimp [K,Shape.kernel,Kernel.W,ComplexWire.width,ExactProduct.divideBits,BooleanLower.bitWidth,SignedDivision.width,coeff]
    ring_nf
    omega
  exact width_le.trans (Nat.mul_le_mul_left _ (by omega))

end LinearQuerySynthesis.RandomSubcubic.ComplexStageSchedule
