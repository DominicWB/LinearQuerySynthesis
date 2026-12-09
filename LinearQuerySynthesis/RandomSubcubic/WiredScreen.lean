import LinearQuerySynthesis.RandomSubcubic.StageWidths
import LinearQuerySynthesis.RandomSubcubic.PhysicalEmission

/-! A strict Gram trace screen as a genuine Boolean gate list. Its only inputs
are the signed two's-complement real diagonal words of the computed Gram
power, with a common dyadic denominator. The screen itself sums the words.
The sign of 8^(2u) sum - 3^(2u) 2^e is the answer, so equality is rejected.
The full expression tree (including partial sums) fits a public width. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreen
open SLC Exec
variable {s : ℕ}
open scoped Matrix Matrix.Norms.L2Operator

def left (u : ℕ) : ℕ := 8^(2*u)
def right (e u : ℕ) : ℕ := 3^(2*u)*2^e

def traceE : ℕ → WExp
  | 0 => .cst 0
  | s+1 => .add (traceE s) (.var s)

def testE (s e u : ℕ) : WExp :=
  .sub (.mul (.cst (left u)) (traceE s)) (.cst (right e u))

def width (s e u v : ℕ) := 6*u+e+v+s.log2+5

def cap (s e u v : ℕ) := left u*(s*2^v) + right e u

private theorem bound (s e u v : ℕ) :
    let W := width s e u v
    let lim := 2^(W-1)
    2^v < lim ∧ left u < lim ∧ s*2^v < lim ∧ cap s e u v < lim := by
  let a := 6*u+e+v+s.log2+1
  have eleft : left u = 2^(6*u) := by
    unfold left
    rw [show (8:ℕ)=2^3 by decide, ← pow_mul, show 3*(2*u)=6*u by ring]
  have sl : s ≤ 2^(s.log2+1) := Nat.lt_log2_self.le
  have tsum : s*2^v ≤ 2^(v+(s.log2+1)) := by
    rw [pow_add, Nat.mul_comm s]; exact Nat.mul_le_mul_left _ sl
  have prod : left u*(s*2^v) ≤ 2^a := by
    rw [eleft]
    calc
      _ ≤ 2^(6*u)*2^(v+(s.log2+1)) := Nat.mul_le_mul_left _ tsum
      _ = 2^(6*u+(v+(s.log2+1))) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
  have rhs : right e u ≤ 2^a := by
    unfold right
    calc
      _ ≤ (8:ℕ)^(2*u)*2^e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(6*u+e) := by change left u*2^e = _; rw [eleft,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
  have E : width s e u v - 1 = a+3 := by unfold width a; omega
  have bigger : (2:ℕ)^a+2^a < 2^(a+3) := by rw [pow_add 2 a 3]; have := Nat.two_pow_pos a; omega
  dsimp only
  rw [E]
  refine ⟨(Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega : v≤a)).trans_lt (by omega), ?_, ?_, ?_⟩
  · rw [eleft]
    exact (Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega : 6*u≤a)).trans_lt (by omega)
  · exact (tsum.trans (Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega : v+(s.log2+1)≤a))).trans_lt (by omega)
  · exact (Nat.add_le_add prod rhs).trans_lt bigger

private theorem trace_eval (s : ℕ) (x : ℕ → ℤ) :
    (traceE s).eval x = ∑ i : Fin s, x i := by
  induction s with
  | zero => simp [traceE,WExp.eval]
  | succ s ih => rw [Fin.sum_univ_castSucc]; exact congrArg (· + x s) ih

private theorem trace_vars (s t : ℕ) (h : s ≤ t) : (traceE s).VarsLt t := by
  induction s with
  | zero => trivial
  | succ s ih => exact ⟨ih (by omega),by change s < t; omega⟩

private theorem trace_size (s : ℕ) : (traceE s).size = s+1 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [traceE,WExp.size,ih]

private theorem trace_mag (s v : ℕ) : (traceE s).mag (fun _ => 2^v) = s*2^v := by
  induction s with
  | zero => simp [traceE,WExp.mag]
  | succ s ih => simp [traceE,WExp.mag,ih,Nat.add_mul]

private theorem trace_ok (s v W : ℕ) (hv : 2^v < 2^(W-1)) (ht : s*2^v < 2^(W-1)) :
    (traceE s).MagOK (fun _ => 2^v) W := by
  induction s with
  | zero => exact Nat.two_pow_pos _
  | succ s ih =>
    rw [Nat.add_mul,Nat.one_mul] at ht
    exact ⟨ih ((Nat.le_add_right _ _).trans_lt ht), hv, by change (traceE s).mag _ + 2^v < _; rwa [trace_mag]⟩

private theorem test_ok (s e u v : ℕ) :
    (testE s e u).MagOK (fun _ => 2^v) (width s e u v) := by
  obtain ⟨hv,hl,hs,hΔ⟩ := bound s e u v
  unfold cap at hΔ
  simp only [testE, WExp.MagOK,WExp.mag,Int.natAbs_natCast,trace_mag]
  exact ⟨⟨hl,trace_ok _ _ _ hv hs, by omega⟩,by omega,hΔ⟩

private theorem test_vars (s e u : ℕ) : (testE s e u).VarsLt s :=
  ⟨⟨trivial,trace_vars s s le_rfl⟩,trivial⟩

private theorem test_size (s e u : ℕ) : (testE s e u).size = s+5 := by
  simp only [testE,WExp.size,trace_size]; omega

def gates (s e u v : ℕ) : List Gt :=
  wcirc (width s e u v) s (letsProg s [testE s e u])

def output (s e u v : ℕ) : ℕ :=
  topW (wout (width s e u v) s (letsProg s [testE s e u]) (letsReg s [testE s e u] s))

theorem gate_count (s e u v : ℕ) :
    (gates s e u v).length ≤ 2+6*(width s e u v)^2*(s+5) := by
  simpa only [gates,letsSize,List.map_singleton,List.sum_singleton,test_size] using
    length_letsCirc_le (width s e u v) s [testE s e u]

private theorem sign_spec (s e u v : ℕ) (x : ℕ → ℤ) (hx : ∀ i<s, |x i| ≤ (2:ℕ)^v) :
    let W := width s e u v
    let g := gates s e u v
    WF (s*W) g ∧
      ((run (inBits W s x) (s*W) g) (output s e u v)).val =
        if (left u:ℤ)*(∑ i : Fin s, x i) < right e u then 1 else 0 := by
  let W := width s e u v
  let t := testE s e u
  have hW : 1 ≤ W := by unfold W width; omega
  have hOK : LetsOK [t] s := by
    apply BlkOK.letsOK
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    exact test_vars .. 
  have hin : ∀ i<s, InRange W (x i) := fun i hi => WExp.inRange_of_abs (hx i hi) (bound s e u v).1
  have ht := WExp.allIn_of_magOK hx (test_vars s e u) (test_ok s e u v)
  have hlets : LetsIn W [t] x s := ⟨ht,trivial⟩
  obtain ⟨hf,hs,_⟩ := letCirc_spec hW hOK x hin hlets
  have hword := hs s (by simp)
  have hval : letsEval [t] x s s = t.eval x := by simp [letsEval]
  rw [hval] at hword
  have hsign := (holds_top _ hword ht.2.2 hW).2
  refine ⟨hf,?_⟩
  simpa only [output,gates,t,testE,WExp.eval,trace_eval,sub_neg] using hsign

/-- Input `x i` is the numerator of real diagonal i of the *entire stored*
Gram power, not a supplied trace, reduced fraction, or success bit. All
width and arithmetic preconditions for the physical test are deduced. -/
theorem accepts (D : QArr s s) (u e v : ℕ) (x : ℕ → ℤ)
    (hdiag : ∀ i : Fin s, ((x i:ℤ):ℚ) = ((TraceQC.power (TraceQC.gram D) u).get i i).re * 2^e)
    (hx : ∀ i<s, |x i| ≤ (2:ℕ)^v) :
    let W := width s e u v
    let g := gates s e u v
    WF (s*W) g ∧ ((run (inBits W s x) (s*W) g) (output s e u v)).val =
      (TraceQC.accepts D u).toNat := by
  obtain ⟨hw,hv⟩ := sign_spec s e u v x hx
  refine ⟨hw,?_⟩
  have hsum : (((∑ i : Fin s, x i):ℤ):ℚ) = TraceQC.traceRat D u * 2^e := by
    rw [Int.cast_sum,TraceQC.traceRat,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => hdiag i)
  have realSum : (((∑ i : Fin s, x i):ℤ):ℝ) = (TraceQC.traceRat D u : ℝ) * 2^e := by exact_mod_cast hsum
  have iff' : (left u:ℤ)*(∑ i : Fin s, x i) < right e u ↔ TraceQC.accepts D u = true := by
    rw [TraceQC.accepts_iff, ← TraceQC.trace_sem,div_pow,lt_div_iff₀ (by positivity)]
    have toR : (left u:ℤ)*(∑ i : Fin s, x i) < right e u ↔
        (8:ℝ)^(2*u)*(((∑ i : Fin s, x i):ℤ):ℝ) < 3^(2*u)*2^e := by
      unfold left right; norm_cast
    rw [toR,realSum,← mul_assoc,mul_lt_mul_iff_left₀ (by positivity)]
    rw [mul_comm]
  by_cases hh : (left u:ℤ)*(∑ i : Fin s, x i) < right e u
  · simp only [hv,ite_eq_left hh,(iff'.mp hh),Bool.toNat_true]
  · have hf := Bool.eq_false_iff.mpr (fun ht => hh (iff'.mpr ht))
    simp only [hv,ite_eq_right hh,hf,Bool.toNat_false]


/-- The same comparison placed directly after earlier gates, using even
noncontiguous, repeated or aliased diagonal words. The compiler takes the
actual previous wire identifiers and adds no new input-copy bank. -/
def onWires (s e u v base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) :=
  SLC.comp (width s e u v) z₀ z₁ base pins s (letsProg s [testE s e u])

def flag (s e u v base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) :=
  topW ((onWires s e u v base z₀ z₁ pins).2 (letsReg s [testE s e u] s))

/-- The comparison may be wired *directly* to the sign-extended real
diagonal outputs of a sequence of Gram-power products, sharing the prior
constant-zero/one wires. Includes gate well-formedness, output-wire range,
size and Boolean semantics. No uncounted abstract sum or comparison. -/
theorem on_wires (s e u v base z₀ z₁ : ℕ) (pins : ℕ → List ℕ)
    (w : ℕ → ZMod 2) (x : ℕ → ℤ) (h₀ : z₀ < base) (h₁ : z₁ < base)
    (hz : w z₀ = 0) (ho : w z₁ = 1)
    (hx : ∀ i<s, |x i| ≤ (2:ℕ)^v)
    (hp : ∀ i<s, Holds w (pins i) (width s e u v) (x i) ∧ Below base (pins i)) :
    let g := (onWires s e u v base z₀ z₁ pins).1
    let bit := flag s e u v base z₀ z₁ pins
    WF base g ∧ bit < base+g.length ∧ g.length ≤ 6*(width s e u v)^2*(s+5) ∧
      ((run w base g) bit).val = if (left u:ℤ)*(∑ i : Fin s, x i) < right e u then 1 else 0 := by
  let W := width s e u v
  let t := testE s e u
  have hW : 1 ≤ W := by unfold W width; omega
  have hOK : LetsOK [t] s := by
    apply BlkOK.letsOK
    intro f hf; simp only [List.mem_singleton] at hf; subst f
    exact test_vars ..
  have hin : ∀ i<s, InRange W (x i) := fun i hi => WExp.inRange_of_abs (hx i hi) (bound s e u v).1
  have ha := WExp.allIn_of_magOK hx (test_vars s e u) (test_ok s e u v)
  have hlets : LetsIn W [t] x s := ⟨ha,trivial⟩
  have henv : WExp.EnvOK id s s x x := fun i hi => ⟨hi,rfl⟩
  obtain ⟨hprog,_,hval,hr⟩ := letsComp_spec [t] id s s x x hOK henv
  let p := letsProg s [t]
  have hrange : ∀ m<s+p.length, InRange W (wexec x s p m) := by
    intro m hm
    by_cases h : m < s
    · rw [wexec_lt _ _ _ h]; exact hin m h
    · exact hr W hlets m (by omega) hm
  have hid := hval s (by simp)
  obtain ⟨wf,vals,count⟩ := comp_spec hW p w base pins s x hprog h₀ h₁ hz ho hp hrange
  obtain ⟨H,below⟩ := vals _ hid.1
  have he : letsEval [t] x s s = t.eval x := by simp [letsEval]
  have Hval : wexec x s p ((letsComp [t] id s s).2 s) = t.eval x := hid.2.trans he
  rw [Hval] at H
  have hn := H.1
  have ne_ : (comp W z₀ z₁ base pins s p).2 ((letsComp [t] id s s).2 s) ≠ [] := by
    intro empty
    rw [empty,List.length_nil] at hn; omega
  have hbound := below _ (topW_mem ne_)
  have heqlen : p.length = s+5 := by
    rw [show p.length = letsSize [t] from length_letsComp ..]
    simp [letsSize, t, test_size]
  rw [heqlen] at count
  refine ⟨wf,hbound,count,?_⟩
  simpa only [flag,onWires,W,p,letsReg,t,testE,WExp.eval,trace_eval,sub_neg] using
    (holds_top _ H ha.2.2 hW).2

/-! The common-denominator input contract can also be derived for **all**
bounded dyadic candidate arrays (not just good ones). -/

private theorem power_get (D : QArr s s) (u : ℕ) : (TraceQC.power D u).get = D.get^u := by
  induction u with
  | zero => simp [TraceQC.power]
  | succ u ih => simp only [TraceQC.power,QArr.get_ofMat,ih,pow_succ]

def gramE (e u : ℕ) := u*(e+e)
def gramMag (v c u : ℕ) := u*((v+v+c)+c)
def numBits (e v c u : ℕ) := gramMag v c u + gramE e u

def diagonal (D : QArr s s) (u e : ℕ) (i : ℕ) : ℤ :=
  if h : i < s then DyadicM10b.word (gramE e u) ((TraceQC.power (TraceQC.gram D) u).get ⟨i,h⟩ ⟨i,h⟩).re
  else 0

theorem diagonal_spec (D : QArr s s) (u e v c : ℕ) (hd : StageWidths.Fits e v D.get)
    (hs : s ≤ 2^c) (i : Fin s) :
    ((diagonal D u e i:ℤ):ℚ) = ((TraceQC.power (TraceQC.gram D) u).get i i).re * 2^(gramE e u) ∧
    |diagonal D u e i| ≤ (2:ℕ)^(numBits e v c u) := by
  have hb := StageWidths.fits_pow (StageWidths.fits_gram hd hs) hs u i i
  rw [←power_get] at hb
  let a := (TraceQC.power (TraceQC.gram D) u).get i i
  have he : ((diagonal D u e i:ℤ):ℚ) = a.re * 2^(gramE e u) := by
    have h := StageWidths.round_on_grid hb.1.1
    change (⌊a.re * 2^(gramE e u)⌋:ℤ)/ (2:ℚ)^(gramE e u) = a.re at h
    simpa only [diagonal, dite_eq_left i.isLt, DyadicM10b.word] using
      (div_eq_iff (by positivity : (2:ℚ)^(gramE e u) ≠ 0)).mp h
  refine ⟨he,?_⟩
  have har : |(a.re:ℝ)| ≤ (2:ℝ)^(gramMag v c u) :=
    (Complex.abs_re_le_norm (QC.toC a)).trans hb.2
  have her : ((diagonal D u e i:ℤ):ℝ) = (a.re:ℝ)*2^(gramE e u) := by exact_mod_cast he
  have hmag : |((diagonal D u e i:ℤ):ℝ)| ≤ (2:ℝ)^(numBits e v c u) := by
    rw [her, abs_mul, abs_of_pos (by positivity : (0:ℝ)<2^(gramE e u)),numBits,pow_add]
    exact mul_le_mul_of_nonneg_right har (by positivity)
  exact_mod_cast hmag

private theorem flag_iff (D : QArr s s) (u e : ℕ) (x : ℕ → ℤ)
    (hdiag : ∀ i : Fin s, ((x i:ℤ):ℚ) = ((TraceQC.power (TraceQC.gram D) u).get i i).re * 2^e) :
    (left u:ℤ)*(∑ i : Fin s, x i) < right e u ↔ TraceQC.accepts D u = true := by
  have hsum : (((∑ i : Fin s, x i):ℤ):ℚ) = TraceQC.traceRat D u * 2^e := by
    rw [Int.cast_sum,TraceQC.traceRat,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => hdiag i)
  have hsum' : (((∑ i : Fin s, x i):ℤ):ℝ) = (TraceQC.traceRat D u : ℝ) * 2^e := by exact_mod_cast hsum
  rw [TraceQC.accepts_iff,←TraceQC.trace_sem,div_pow,lt_div_iff₀ (by positivity)]
  have toR : (left u:ℤ)*(∑ i : Fin s, x i) < right e u ↔
      (8:ℝ)^(2*u)*(((∑ i : Fin s, x i):ℤ):ℝ) < 3^(2*u)*2^e := by
    unfold left right; norm_cast
  rw [toR,hsum',←mul_assoc,mul_lt_mul_iff_left₀ (by positivity),mul_comm]

/-- Physical traced screen with numeric input extents eliminated. It
requires only a well-formed earlier producer of the specified `s` diagonal
words, not separate range or input accuracy promises. -/
theorem stage_flag (D : QArr s s) (u e v c base z₀ z₁ : ℕ) (pins : ℕ → List ℕ)
    (w : ℕ → ZMod 2) (h₀ : z₀ < base) (h₁ : z₁ < base)
    (hz : w z₀ = 0) (ho : w z₁ = 1)
    (hd : StageWidths.Fits e v D.get) (hs : s ≤ 2^c)
    (hp : ∀ i : Fin s,
      Holds w (pins i) (width s (gramE e u) u (numBits e v c u)) (diagonal D u e i) ∧ Below base (pins i)) :
    let e' := gramE e u
    let v' := numBits e v c u
    let g := (onWires s e' u v' base z₀ z₁ pins).1
    let bit := flag s e' u v' base z₀ z₁ pins
    WF base g ∧ bit < base+g.length ∧ g.length ≤ 6*(width s e' u v')^2*(s+5) ∧
      ((run w base g) bit).val = (TraceQC.accepts D u).toNat := by
  have hs₁ (i : Fin s) := diagonal_spec D u e v c hd hs i
  obtain ⟨a,b,c',out⟩ := on_wires s (gramE e u) u (numBits e v c u) base z₀ z₁ pins w
    (diagonal D u e) h₀ h₁ hz ho (fun i hi => (hs₁ ⟨i,hi⟩).2) (fun i hi => hp ⟨i,hi⟩)
  refine ⟨a,b,c',?_⟩
  rw [out]
  have h := flag_iff D u (gramE e u) (diagonal D u e) (fun i => (hs₁ i).1)
  cases hh : TraceQC.accepts D u <;> simp [hh] at h ⊢ <;> simp [*]

end LinearQuerySynthesis.RandomSubcubic.WiredScreen
