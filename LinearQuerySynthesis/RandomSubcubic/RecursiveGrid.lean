import LinearQuerySynthesis.RandomSubcubic.RecursiveAccuracy
import LinearQuerySynthesis.RandomSubcubic.RecordPrecision
import LinearQuerySynthesis.RandomSubcubic.Strassen
import Mathlib.NumberTheory.Bertrand
/-! A single public schedule chosen from dimension, accuracy and the walk
constant. In particular no public grid, terminal budget, phase accuracy or
per-stage scalar hypotheses are supplied by the caller. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveSchedule
noncomputable section
open Matrix OracleRecords RecordHistory SampledCodeBank RecursiveCircuit RecordPrecision
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 220000
set_option maxRecDepth 12000

def trunc (n p : ℕ) := RecursiveAccuracy.depth (FixedTerminal.rounds PublicDepth.cutoff)
  (PublicDepth.levels n) p
def precision (n p : ℕ) := n+trunc n p

theorem primeExists (n L : ℕ) : ∃ q, (2^n+L<q ∧ q≤2*(2^n+L) ∧ q.Prime) := by
  obtain ⟨q,hq,hgt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2^n+L) (by positivity)
  exact ⟨q,hgt,hle,hq⟩

def prime (n L : ℕ) := Nat.find (primeExists n L)

/-- Phase and label widths depend only on the public sizes. Finding the prime
is an operation of the classical setup, never of the quantum circuit. -/
def template (n a L : ℕ) : Config :=
  {
    J := 0
    d₀ := 1
    positive := by decide
    drop := fun _ => 0
    L := L
    K := 2*a+3
    K₁ := 2*a+2
    K₂ := 5*bits a+2
    prime := prime n L
    Q := 1
    Bbits := 1
    prec := 1
    rowBits := 1
    zBits := 1
    mixBits := fun _ => 0
    testBits := fun _ => 0
    tolerance := fun _ => 0 }

def rawConfig (n a L : ℕ) := applyFields (template n a L) a
def config (n p : ℕ) := rawConfig n (precision n p) (trunc n p)

instance (n p : ℕ) : NeZero (config n p).Q := ⟨Nat.two_pow_pos _ |>.ne'⟩

def scheduled (C₀ n p : ℕ) := ScheduledBank.config (config n p) C₀ n
def u (n p : ℕ) := bits (precision n p)
def final (C₀ n p : ℕ) :=
  let D := scheduled C₀ n p
  PrecisionSchedule.configure D (u n p+8) n (ScheduledBank.steps D C₀)

theorem input_width (n p : ℕ) : trunc n p ≤ p+Nat.clog 2
    (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff)+33)+
      Nat.clog 2 (PublicDepth.levels n+1)+3 := by
  have H := RecursiveAccuracy.offset_bound (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n)
  unfold trunc RecursiveAccuracy.depth
  omega

private theorem qcheck (a : ℕ) : 8*(2^(2*a+2):ℝ)/(eps a/8)^2 ≤ 2^(2*bits a) := by
  unfold eps
  have h : 4*a+11≤2*bits a := by unfold bits; omega
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
  have hq : 8*(2^(2*a+2):ℝ)/((1/2:ℝ)^a/8)^2 = 2^(4*a+11) := by
    rw [one_div,inv_pow,pow_add,pow_add,Nat.mul_comm 2 a,pow_mul,Nat.mul_comm 4 a,pow_mul]
    field_simp
    ring
  exact hq.trans_le hp

private theorem recCap (a : ℕ) : (2^(2*bits a)+1)*(2^(2*bits a)+1)*2^(bits a)
    ≤ 2^(5*bits a+2) := by
  let b := bits a
  have hQ := Nat.two_pow_pos (2*b)
  have h : 2^(2*b)+1≤2^(2*b+1) := by rw [Nat.pow_succ]; omega
  calc
    _ ≤ (2^(2*b+1))*(2^(2*b+1))*2^b := Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
    _ = 2 ^ (5*bits a+2) := by rw [←pow_add,←pow_add]; congr 1; dsimp [b]; omega

private theorem gradeScalars (v L P d s : ℕ) (hv : 0<v) (hl : L+1≤v)
    (hp : P≤4*v) (hd : d+s≤v) :
    L*(P-1)<8*v*v ∧ 2*L<8*v*v ∧ 2*(L+1)*d≤4*v*v ∧ d+s+L≤4*v*v := by
  have hsq := Nat.le_mul_of_pos_right v hv
  have h₀ := Nat.mul_le_mul (by omega : L≤v) (by omega : P-1≤4*v)
  have hdv := Nat.mul_le_mul hl (show d≤v by omega)
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

private theorem labelBits {v d : ℕ} (hv : 0<v) (hd : d≤v) : 2*d≤4*v*v := by
  nlinarith [Nat.le_mul_of_pos_right v hv]

private theorem primeCases {N v p L d s : ℕ} (hN : N≤v) (hL : L+1≤v)
    (hp : N+L<p) (hP : p≤2*(N+L)) (hd : d+s≤N) :
    p≤4*v ∧ s<p ∧ L<p := by omega

theorem publicGrid (C : Config) (a n : ℕ) (val : Values C a) (hn : n≤a)
    (hL : C.L+1≤2^a) (hLp : 1≤C.L) (hK : C.K=2*a+3) (hK₁ : C.K₁=2*a+2)
    (hK₂ : 5*bits a+2≤C.K₂) (hcut : C.d₀≤PublicDepth.cutoff) (hd₀ : C.d₀≤2^n)
    (hd : ∀ i<C.J,dim C (i+1)≤2^n) (hP : 2^n+C.L<C.prime ∧
      C.prime≤2*(2^n+C.L) ∧ C.prime.Prime) :
    Public C PublicDepth.cutoff (eps a) (eps a) (eps a/8) := by
  let v := 2^a
  have hv : 0<v := Nat.two_pow_pos _
  have hN : 2^n≤v := Nat.pow_le_pow_right (by decide) hn
  have ep : 0<eps a := by unfold eps; positivity
  have cap : 2^C.K=8*v*v := by rw [hK,pow_add,two_mul,pow_add]; unfold v; ring
  have label : 2^C.K₁=4*v*v := by rw [hK₁,pow_add,two_mul,pow_add]; unfold v; ring
  have recordcap : (C.Q+1)*(C.Q+1)*2^C.Bbits≤2^C.K₂ := by
    rw [val.q,val.bbits]
    exact (recCap a).trans (Nat.pow_le_pow_right (by decide) hK₂)
  refine ⟨hcut,(labelBits hv (hd₀.trans hN)).trans_eq label.symm,recordcap,ep.le,ep.le,?_⟩
  intro i hi
  have HN : dim C i+C.drop (i+1) ≤ 2^n := hd i hi
  obtain ⟨psmall,ps,pl⟩ := primeCases hN hL hP.1 hP.2.1 HN
  obtain ⟨w₁,w₂,w₃,w₄⟩ := gradeScalars v C.L C.prime (dim C i) (C.drop (i+1))
    hv hL psmall (HN.trans hN)
  refine ⟨hP.2.2,ps,pl,lt_of_lt_of_eq w₁ cap.symm,hLp,lt_of_lt_of_eq w₂ cap.symm,
    ep,w₃.trans_eq label.symm,w₄.trans_eq label.symm,recordcap,div_pos ep (by norm_num),le_rfl,?_⟩
  rw [hK₁,val.q,Nat.cast_pow,Nat.cast_ofNat]
  exact qcheck a

theorem trunc_pos (n p : ℕ) : 1 ≤ trunc n p := by
  unfold trunc RecursiveAccuracy.depth
  omega

theorem bundle (base : Config) (C₀ n u a : ℕ) (hn : n≤a)
    (hu : bits a≤u) (v : Values base a) (hL : base.L+1≤2^a) :
    let D := ScheduledBank.config base C₀ n
    let C := PrecisionSchedule.configure D u n (ScheduledBank.steps D C₀)
    Public C PublicDepth.cutoff (eps a) (eps a) (eps a/8) →
      RecursiveConfidence.Parameters C (PrecisionSchedule.budget u) PublicDepth.cutoff
        (eps a) (eps a) (eps a/8) := by
  dsimp only
  intro H
  have nums := RecordPrecision.numerical base C₀ n u a hn hu v hL H.label H.record
  exact ⟨H,nums.1,nums.2⟩

/-- Supply the target unitary to the classical compiler at sufficient
dyadic precision. The extra n bits turn the entrywise error into an
operator-norm bound; a code record contains no exact input real numbers. -/
def inputBits (C₀ n p : ℕ) := n+(u n p+8+5*(scheduled C₀ n p).J)
/-- Uniform linear input mantissa bound. The additive quantity involves only
the single fixed terminal cutoff, not n, p or the target. -/
theorem inputBits_bound (C₀ n p : ℕ) : inputBits C₀ n p ≤
    655369*n+4*p+4*Nat.clog 2 (RecursiveAccuracy.lipBound
      (FixedTerminal.rounds PublicDepth.cutoff)+33)+108 := by
  have hj := PublicDepth.linear n
  change PublicDepth.levels n ≤ 131072*n at hj
  have hx : n≤2^n := Nat.lt_two_pow_self.le
  have hp := Nat.two_pow_pos n
  have hv : PublicDepth.levels n+1≤2^(n+18) := by
    rw [pow_add]; norm_num
    omega
  have hv' := Nat.clog_le_of_le_pow hv
  have ht := input_width n p
  change n + (4*(n+trunc n p)+16+8+5*PublicDepth.levels n) ≤ _
  omega

def roundArray {d : ℕ} (e : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : Exec.QArr d d :=
  Exec.QArr.ofMat (fun i j => (DyC.round (U i j) : DyC e).toQC)
theorem roundArray_error {d : ℕ} (e : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    ‖Exec.cm (roundArray e U).get-U‖ ≤ d*(1/2:ℝ)^e := by
  apply norm_le_card_mul_of_entry_le (by positivity)
  intro i j
  rw [Matrix.sub_apply,Exec.cm_apply]
  let f : Matrix (Fin d) (Fin d) Exec.QC := fun v w => (DyC.round (U v w) : DyC e).toQC
  change ‖Exec.QC.toC ((Exec.QArr.ofMat f).get i j)-U i j‖≤_
  rw [Exec.QArr.get_ofMat_apply f i j]
  exact DyC.norm_round_sub _
def rounded (C₀ n p : ℕ) (U : Mat (scheduled C₀ n p) (scheduled C₀ n p).J) :
    ArrayAt (scheduled C₀ n p) (scheduled C₀ n p).J :=
  roundArray (inputBits C₀ n p) U

theorem rounded_error (C₀ n p : ℕ) (U : Mat (scheduled C₀ n p) (scheduled C₀ n p).J) :
    ‖Exec.cm (rounded C₀ n p U).get-U‖ ≤ PrecisionSchedule.budget (u n p+8) (scheduled C₀ n p).J := by
  refine (roundArray_error (inputBits C₀ n p) U).trans ?_
  have hs : dim (scheduled C₀ n p) (scheduled C₀ n p).J = 2^n := ScheduledBank.top (config n p) C₀ n
  rw [hs]
  simp only [inputBits, PrecisionSchedule.budget, pow_add, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
  field_simp
  exact le_rfl

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveSchedule
