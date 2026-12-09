import LinearQuerySynthesis.RandomSubcubic.ProductSetup
import LinearQuerySynthesis.RandomSubcubic.StageWidths

/-! A Gaussian-dyadic rectangular product in one actual emitted integer
product circuit. Its signed block representation [[Re,-Im],[Im,Re]] is closed
under multiplication; the output negated copy is produced without a separate
subtraction circuit. The public side is padded to a radix power covering
twice the largest original side. No square-padding cost per output entry. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexWire
open Exec Matrix Bilinear BilinearEmit SLC BooleanLower DyadicM10b
open scoped Matrix
set_option maxHeartbeats 1500000

abbrev IMat (a b : ℕ) := Matrix (Fin a) (Fin b) ℤ

@[ext] structure Gaussian (a b : ℕ) where
  re : IMat a b
  im : IMat a b

def times {a b c : ℕ} (X : Gaussian a b) (Y : Gaussian b c) : Gaussian a c :=
  ⟨X.re * Y.re - X.im * Y.im, X.re * Y.im + X.im * Y.re⟩

def block {a b : ℕ} (X : Gaussian a b) : IMat (a+a) (b+b) :=
  (Matrix.fromBlocks X.re (-X.im) X.im X.re).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem block_mul {a b c : ℕ} (X : Gaussian a b) (Y : Gaussian b c) :
    block X * block Y = block (times X Y) := by
  unfold block
  rw [Matrix.submatrix_mul_equiv,Matrix.fromBlocks_multiply]
  unfold times
  simp only [Matrix.neg_mul, Matrix.mul_neg]
  congr 2 <;> abel

def padded {a b : ℕ} (A : IMat a b) (i j : ℕ) : ℤ :=
  if hi : i<a then if hj : j<b then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem radix_index (k h : ℕ) (u : Digits k h) : (radix k h u).val = idx k h u := by
  induction h with
  | zero => rfl
  | succ h ih =>
    obtain ⟨i,u⟩ := u
    change (radix k h u).val + k^h*i.val = i.val*k^h + idx k h u
    rw [ih]; ring

/-- Dense contiguous integer inputs of the exact product compiler. -/
def scalarInput {a b c k h : ℕ} (X : IMat a b) (Y : IMat b c) (u : ℕ) : ℤ :=
  let z := cells k h
  let m := k^h
  if u < z then padded X (u/m) (u%m) else padded Y ((u-z)/m) ((u-z)%m)

private theorem coord {k h : ℕ} (hk : 0<k) (a b : Digits k h) :
    xy k h a b / k^h = idx k h a ∧ xy k h a b % k^h = idx k h b := by
  have h1 := idx_lt k h b
  have hp := Nat.pow_pos hk (n:=h)
  unfold xy
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  exact ⟨rfl,rfl⟩

theorem scalar_left {a b c k h : ℕ} (hk : 0<k) (X : IMat a b) (Y : IMat b c)
    (u v : Digits k h) :
    scalarInput (k:=k) (h:=h) X Y (IndexCost.contiguous k h 0 u v) =
       padded X (radix k h u).val (radix k h v).val := by
  simp [IndexCost.contiguous,scalarInput,xy_lt,radix_index, (coord hk u v).1, (coord hk u v).2]

theorem scalar_right {a b c k h : ℕ} (hk : 0<k) (X : IMat a b) (Y : IMat b c)
    (u v : Digits k h) :
    scalarInput (k:=k) (h:=h) X Y (IndexCost.contiguous k h (cells k h) u v) =
       padded Y (radix k h u).val (radix k h v).val := by
  simp [IndexCost.contiguous, scalarInput, radix_index, (coord hk u v).1, (coord hk u v).2]

private theorem padded_mul {a b c k r : ℕ} (q : Scheme k r) (cert : TensorCertificate q)
    (h : ℕ) (ha : a ≤ k^h) (hb : b ≤ k^h) (hc : c ≤ k^h) (X : IMat a b) (Y : IMat b c)
    (i : Fin a) (j : Fin c) :
    mul k h (fun u v => padded X (radix k h u).val (radix k h v).val)
      (fun u v => padded Y (radix k h u).val (radix k h v).val)
      ((radix k h).symm (i.castLE ha)) ((radix k h).symm (j.castLE hc)) = (X*Y) i j := by
  have hp := rectProduct_eq q (base_of_certificate q cert) h ha hb hc X Y i j
  unfold rectProduct at hp
  dsimp only at hp
  rw [unscale_eq_mul q (base_of_certificate q cert)] at hp
  exact hp

def width {k r : ℕ} (q : Scheme k r) (C h w s : ℕ) :=
  SignedDivision.width (ExactProduct.divideBits q C w s h)

def output {k r : ℕ} (q : Scheme k r) (C h w s : ℕ) (i j : Fin (k^h)) : List ℕ :=
  let base := 2*cells k h
  let es := ExactProduct.program q h base w C s (IndexCost.contiguous k h 0) (IndexCost.contiguous k h (cells k h))
  wout (width q C h w s) base (letsProg base es)
    (letsReg base es (base+count k r h+xy k h ((radix k h).symm i) ((radix k h).symm j)))

def result {k r a b c : ℕ} (q : Scheme k r) (hk : 0<k) (hr : 0<r)
    (C h w s : ℕ) (A : IMat a b) (B : IMat b c) : ℕ → ZMod 2 :=
  let W := width q C h w s
  let base := 2*cells k h
  run (inBits W base (scalarInput (k:=k) (h:=h) A B)) (base*W)
    (ProductSetup.compiler q hk hr C h w s).val

/-- Rectangular signed integer product on actual compiler inputs and outputs. -/
theorem rectangular {a b c k r : ℕ} (q : Scheme k r) (cert : TensorCertificate q)
    (hk : 0<k) (hr : 0<r) (h C m w s : ℕ) (co : CoeffBound q C m)
    (hm : 1≤m) (ms : m≤2^s) (ha : a ≤ k^h) (hb : b ≤ k^h) (hc : c ≤ k^h)
    (X : IMat a b) (Y : IMat b c) (H : ∀ u<2*cells k h,(scalarInput (k:=k) (h:=h) X Y u).natAbs≤2^w)
    (i : Fin a) (j : Fin c) :
    Holds (result q hk hr C h w s X Y) (output q C h w s (i.castLE ha) (j.castLE hc))
      (width q C h w s) ((X*Y) i j) := by
  let L := cells k h
  have han : Smaller (IndexCost.contiguous k h 0) (2*L) := fun i j => by
    have hh := xy_lt k h i j; unfold IndexCost.contiguous; dsimp [L]; omega
  have hbn : Smaller (IndexCost.contiguous k h L) (2*L) := fun i j => by
    have hh := xy_lt k h i j; unfold IndexCost.contiguous; dsimp [L] at *; omega
  have hh := (ExactProduct.circuit q cert h (2*L) w C m s co hm ms _ _ han hbn _ H).2.2
    ((radix k h).symm (i.castLE ha)) ((radix k h).symm (j.castLE hc))
  change Holds _ _ _ (mul k h _ _ _ _) at hh
  simp only [L,scalar_left hk,scalar_right hk] at hh
  rw [padded_mul q cert h ha hb hc] at hh
  unfold result
  dsimp only
  rw [ProductSetup.compiler_value]
  exact hh

def bounded {a b : ℕ} (W : ℕ) (A : Gaussian a b) := ∀ i j,
  (A.re i j).natAbs ≤ 2^W ∧ (A.im i j).natAbs ≤ 2^W

private theorem block_bounded {a b w : ℕ} {A : Gaussian a b} (h : bounded w A) :
    ∀ i j, (block A i j).natAbs ≤ 2^w := by
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=a) (n:=a)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=b) (n:=b)).surjective j
  simp only [block,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  cases i <;> cases j <;> first | exact (h _ _).1 | exact (h _ _).2 | exact (Int.natAbs_neg _).le.trans (h _ _).2

private theorem padded_bounded {a b w : ℕ} {A : IMat a b} (H : ∀ i j, (A i j).natAbs ≤ 2^w)
    (i j : ℕ) : (padded A i j).natAbs ≤ 2^w := by
  unfold padded
  split
  · split
    · exact H _ _
    · simp
  · simp

/-- Every word of the resulting signed block product is held by the
same one real-product circuit; in particular its original real and
imaginary components can be consumed without a four-product adder. -/
theorem gaussian {a b c k r : ℕ} (q : Scheme k r) (cert : TensorCertificate q)
    (hk : 0<k) (hr : 0<r) (h C m w s : ℕ) (co : CoeffBound q C m)
    (hm : 1≤m) (ms : m≤2^s) (ha : a+a ≤ k^h) (hb : b+b ≤ k^h) (hc : c+c ≤ k^h)
    (X : Gaussian a b) (Y : Gaussian b c) (HX : bounded w X) (HY : bounded w Y)
    (i : Fin (a+a)) (j : Fin (c+c)) :
    Holds (result q hk hr C h w s (block X) (block Y))
      (output q C h w s (i.castLE ha) (j.castLE hc))
      (width q C h w s) (block (times X Y) i j) := by
  rw [← block_mul]
  apply rectangular q cert hk hr h C m w s co hm ms ha hb hc
  intro v _
  simp only [scalarInput]
  split
  · exact padded_bounded (block_bounded HX) _ _
  · exact padded_bounded (block_bounded HY) _ _


/-- The public denominator is 2^e; the integer matrices are the usual dyadic numerators. -/
def encode {a b} (e : ℕ) (A : Matrix (Fin a) (Fin b) QC) : Gaussian a b :=
  ⟨fun i j => word e (A i j).re, fun i j => word e (A i j).im⟩

def decode {a b} (e : ℕ) (X : Gaussian a b) : Matrix (Fin a) (Fin b) QC :=
  fun i j => ⟨(X.re i j : ℚ)/2^e,(X.im i j : ℚ)/2^e⟩

theorem decode_encode {a b e v : ℕ} {A : Matrix (Fin a) (Fin b) QC} (ha : StageWidths.Fits e v A) :
    decode e (encode e A) = A := StageWidths.fits_round ha

theorem encode_decode {a b} (e : ℕ) (X : Gaussian a b) :
    encode e (decode e X) = X := by
  obtain ⟨R,I⟩ := X
  ext i j <;> simp [encode,decode,word]

private def reH : QC →+ ℚ := ⟨⟨QC.re,rfl⟩,fun _ _ => rfl⟩
private def imH : QC →+ ℚ := ⟨⟨QC.im,rfl⟩,fun _ _ => rfl⟩

theorem decode_times {a b c : ℕ} (ea eb : ℕ) (A : Gaussian a b) (B : Gaussian b c) :
    decode (ea+eb) (times A B) = decode ea A * decode eb B := by
  funext i j
  apply QC.ext
  · change _ = reH (∑ l, (decode ea A i l)*(decode eb B l j))
    rw [map_sum]
    simp only [times, decode, Matrix.sub_apply, Matrix.mul_apply, Int.cast_sub, Int.cast_sum,
      Int.cast_mul, pow_add, ← Finset.sum_sub_distrib, Finset.sum_div, reH,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, QC.mul_re]
    apply Finset.sum_congr rfl
    intro l _
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  · change _ = imH (∑ l, (decode ea A i l)*(decode eb B l j))
    rw [map_sum]
    simp only [times, decode, Matrix.add_apply, Matrix.mul_apply, Int.cast_add, Int.cast_sum,
      Int.cast_mul, pow_add, ← Finset.sum_add_distrib, Finset.sum_div, imH,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, QC.mul_im]
    apply Finset.sum_congr rfl
    intro l _
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring

theorem encode_times {a b c ea eb va vb : ℕ} {A : Matrix (Fin a) (Fin b) QC}
    {B : Matrix (Fin b) (Fin c) QC} (ha : StageWidths.Fits ea va A) (hb : StageWidths.Fits eb vb B) :
    encode (ea+eb) (A*B) = times (encode ea A) (encode eb B) := by
  rw [← encode_decode (ea+eb) (times (encode ea A) (encode eb B)),decode_times,decode_encode ha, decode_encode hb]

private theorem word_abs {e v : ℕ} {x : ℚ} (hx : x.den ∣ 2^e) (h : |(x:ℝ)| ≤ 2^v) :
    (word e x).natAbs ≤ 2^(e+v) := by
  have hr := StageWidths.round_on_grid hx
  change (word e x : ℚ)/2^e = x at hr
  have eq := (div_eq_iff (by positivity : (2:ℚ)^e ≠ 0)).mp hr
  have eq' : ((word e x : ℤ):ℝ) = (x:ℝ)*2^e := by exact_mod_cast eq
  have hi : ((word e x).natAbs:ℝ) ≤ (2:ℝ)^(e+v) := by
    rw [Nat.cast_natAbs, Int.cast_abs,eq', abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^e), pow_add]
    calc
      _ ≤ (2:ℝ)^v*2^e := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := mul_comm _ _
  exact_mod_cast hi

theorem encode_bound {a b e v : ℕ} {A : Matrix (Fin a) (Fin b) QC} (ha : StageWidths.Fits e v A) :
    bounded (e+v) (encode e A) := by
  intro i j
  have hh := ha i j
  exact ⟨word_abs hh.1.1 ((Complex.abs_re_le_norm _).trans hh.2),word_abs hh.1.2 ((Complex.abs_im_le_norm _).trans hh.2)⟩

theorem bounded_mono {a b e w} {A : Gaussian a b} (h : bounded e A) (hw : e ≤ w) : bounded w A :=
  fun i j => ⟨(h i j).1.trans (Nat.pow_le_pow_right (by decide) hw),(h i j).2.trans (Nat.pow_le_pow_right (by decide) hw)⟩

/-- The public stage representation is closed: every signed output word holds exactly
the numerator required by the next stage, including the negative imaginary quadrant.
Both output signs, rectangular padding and all finite-word bounds are proved. -/
theorem dyadic {a b c k r ea eb va vb : ℕ} (q : Scheme k r) (cert : TensorCertificate q)
    (hk : 0<k) (hr : 0<r) (h C m s : ℕ) (co : CoeffBound q C m)
    (hm : 1≤m) (ms : m≤2^s) (ha : a+a ≤ k^h) (hb : b+b ≤ k^h) (hc : c+c ≤ k^h)
    (A : QArr a b) (B : QArr b c) (hA : StageWidths.Fits ea va A.get) (hB : StageWidths.Fits eb vb B.get)
    (i : Fin (a+a)) (j : Fin (c+c)) :
    let w := max (ea+va) (eb+vb)
    let X := block (encode ea A.get)
    let Y := block (encode eb B.get)
    Holds (result q hk hr C h w s X Y)
      (output q C h w s (i.castLE ha) (j.castLE hc))
      (width q C h w s) (block (encode (ea+eb) (A.get*B.get)) i j) := by
  dsimp only
  rw [encode_times hA hB]
  exact gaussian q cert hk hr h C m _ s co hm ms ha hb hc _ _
    (bounded_mono (encode_bound hA) (Nat.le_max_left _ _))
    (bounded_mono (encode_bound hB) (Nat.le_max_right _ _)) i j

end LinearQuerySynthesis.RandomSubcubic.ComplexWire
