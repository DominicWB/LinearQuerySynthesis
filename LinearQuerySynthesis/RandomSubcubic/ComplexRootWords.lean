import LinearQuerySynthesis.RandomSubcubic.RecursiveGrid
import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackNumerics

/-! The actual rounded target supplies the initial Cartesian wires. Each pin is
one of the two public constants chosen by a bit of the finite classical matrix
advice. No complex matrix or oracular state remains an uncharged runtime input. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexRootWords
open ComplexWireChain ComplexFeedbackInput ComplexFeedbackNumerics SLC Exec Matrix RecursiveSchedule
open scoped Matrix.Norms.L2Operator

def bitPin (W z o : ℕ) (v : ℤ) (j : ℕ) := if digit W v j=1 then o else z

def ports {d : ℕ} (W e z o : ℕ) (X : QArr d d) : ArrayPins d := fun i j k =>
  WiredScreen.wordPins W (bitPin W z o (DyadicM10b.word e (coordQ (X.get i j) k)))

theorem word {d e base z o : ℕ} (X : QArr d d) (x : WiredProduct.Mem)
    (f : StageWidths.Fits e 2 X.get) (hz : z<base) (ho : o<base) (zero : x z=0) (one : x o=1) :
    ArrayAtPins (e+4) base e 2 X (ports (e+4) e z o X) x := by
  refine ⟨by omega,f,?_⟩
  intro i j k
  let v := DyadicM10b.word e (coordQ (X.get i j) k)
  have bit (t : ℕ) : x (bitPin (e+4) z o v t)=digit (e+4) v t := by
    rcases BF.zmod2_cases (digit (e+4) v t) with h|h <;> simp [bitPin,h,zero,one]
  exact ⟨WiredScreen.holds_of_digits x _ _ v (fun t _ => bit t), WiredScreen.wordPins_below _
    (fun t _ => by unfold bitPin;split <;> assumption),signed f (by omega) i j k⟩

theorem roundFit {d : ℕ} (e : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) (unit : X∈unitaryGroup _ ℂ) :
    StageWidths.Fits e 2 (roundArray e X).get := by
  intro i j
  let y := (DyC.round (X i j):DyC e)
  have hnorm : ‖X i j‖≤1 := (norm_apply_le_norm _ i j).trans (norm_le_one_of_mem_unitaryGroup unit)
  have dist := DyC.norm_round_sub (E:=e) (X i j)
  have h1 : (1/2:ℝ)^e≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have triangle := norm_sub_norm_le y.toC (X i j)
  have val : (roundArray e X).get i j=y.toQC := QArr.get_ofMat_apply .. 
  rw [val]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [DyC.toQC,Nat.cast_pow,Nat.cast_ofNat] using den_intDiv_dvd y.re (2^e)
  · simpa only [DyC.toQC,Nat.cast_pow,Nat.cast_ofNat] using den_intDiv_dvd y.im (2^e)
  · change ‖y.toC‖≤(2:ℝ)^2
    change ‖y.toC-X i j‖≤_ at dist
    norm_num
    linarith

theorem scheduled {C₀ n p base z o : ℕ}
    (X : RecordHistory.Mat (RecursiveSchedule.scheduled C₀ n p) (RecursiveSchedule.scheduled C₀ n p).J)
    (unit : X∈unitaryGroup _ ℂ) (x : WiredProduct.Mem) (hz : z<base) (ho : o<base)
    (zero : x z=0) (one : x o=1) :
    let e := inputBits C₀ n p
    let Y := rounded C₀ n p X
    ArrayAtPins (e+4) base e 2 Y (ports (e+4) e z o Y) x :=
  word _ _ (roundFit _ X unit) hz ho zero one

end LinearQuerySynthesis.RandomSubcubic.ComplexRootWords
