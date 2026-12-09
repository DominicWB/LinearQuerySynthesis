import LinearQuerySynthesis.RandomSubcubic.ComplexGram

/-! The exact Horner feedback polynomial as one corner of a powered block
matrix. The zero columns prevent a second traversal through the output block.
The bottom identity keeps the additive column live. We materialise G·P once
so BZ and DZ are shared by every subsequent power. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexFeedback
open ComplexWire ComplexWireChain ComplexGram WiredProduct SLC Exec Matrix
open scoped Matrix
set_option maxHeartbeats 1500000

abbrev Rect (a b : ℕ) := Matrix (Fin a) (Fin b) QC
abbrev Idx (d s : ℕ) := (Fin d ⊕ Fin s) ⊕ Fin d
def side (d s : ℕ) := (d+s)+d
def coord (d s : ℕ) : Idx d s ≃ Fin (side d s) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
def flatten {d s : ℕ} (V : Matrix (Idx d s) (Idx d s) QC) : Rect (side d s) (side d s) :=
  V.submatrix (coord d s).symm (coord d s).symm

def UBlock {α β : Type} [DecidableEq β] (L : Matrix α α QC) (V : Matrix α β QC) :
    Matrix (α⊕β) (α⊕β) QC := Matrix.fromBlocks L V 0 1

def G {d s : ℕ} (A : Rect d d) (B : Rect d s) (C : Rect s d) (D : Rect s s) :
    Matrix (Idx d s) (Idx d s) QC :=
  UBlock (Matrix.fromBlocks 0 B 0 D) (Matrix.fromRows A C)

def P {d s : ℕ} (Z : Rect s s) : Matrix (Idx d s) (Idx d s) QC :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 Z) 0 0 1

theorem fused {d s : ℕ} (A : Rect d d) (B : Rect d s) (C : Rect s d) (D Z : Rect s s) :
    G A B C D * P Z = UBlock (Matrix.fromBlocks 0 (B*Z) 0 (D*Z)) (Matrix.fromRows A C) := by
  simp [UBlock,G,P,Matrix.fromBlocks_multiply]

def H {d s : ℕ} (C : Rect s d) (X : Rect s s) : ℕ → Rect s d
  | 0 => 0
  | n+1 => C + X*H C X n

theorem H_ref {d s : ℕ} (C : QArr s d) (X : QArr s s) (m : ℕ) :
    H C.get X.get m = (Feedback.horner FeedbackM10b.qExact C X m).1.get := by
  induction m with
  | zero => simp [H,Feedback.horner,FeedbackM10b.qExact]
  | succ m ih => simp [H,Feedback.horner,FeedbackM10b.qExact,Feedback.prod,ih]

def result {d s : ℕ} (A : Rect d d) (B : Rect d s) (C : Rect s d) (D Z : Rect s s) (m : ℕ) :=
  A+(B*Z)*(H C (D*Z) m)

theorem result_ref {d s : ℕ} (A : QArr d d) (B : QArr d s) (C : QArr s d) (D Z : QArr s s) (m : ℕ) :
    result A.get B.get C.get D.get Z.get m = (Feedback.run FeedbackM10b.qExact A B C D Z m).1.get := by
  unfold result
  rw [show H C.get (D.get*Z.get) m = (Feedback.horner FeedbackM10b.qExact C (QArr.ofMat (D.get*Z.get)) m).1.get by simpa using H_ref C (QArr.ofMat (D.get*Z.get)) m]
  simp [Feedback.run, Feedback.prod,FeedbackM10b.qExact]

def vec {α β : Type} [Fintype α] (M : Matrix α α QC) (V : Matrix α β QC) : ℕ → Matrix α β QC
  | 0 => 0
  | n+1 => V+M*(vec M V n)

private theorem blockpow {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α α QC) (V : Matrix α β QC) (n : ℕ) :
    (UBlock M V)^n = UBlock (M^n) (vec M V n) := by
  induction n with
  | zero => simp [vec,UBlock,Matrix.fromBlocks_one]
  | succ n ih =>
    rw [pow_succ',ih,pow_succ']
    simp [UBlock,Matrix.fromBlocks_multiply,vec,add_comm]

private theorem vec_as {d s : ℕ} (A : Rect d d) (B : Rect d s) (C : Rect s d) (X : Rect s s) (m : ℕ) :
    vec (Matrix.fromBlocks 0 B 0 X) (Matrix.fromRows A C) (m+1) =
      Matrix.fromRows (A+B*H C X m) (H C X (m+1)) := by
  induction m with
  | zero => simp [vec,H]
  | succ n ih =>
    rw [vec,ih]
    simp only [Matrix.fromBlocks_mul_fromRows,Matrix.zero_mul,zero_add]
    funext i j; cases i <;> rfl

private theorem flatten_pow {d s : ℕ} (V : Matrix (Idx d s) (Idx d s) QC) (u : ℕ) :
    (flatten V)^u= flatten (V^u) := by
  induction u with
  | zero => simp [flatten]
  | succ u ih => rw [pow_succ,ih,pow_succ]; exact Matrix.submatrix_mul_equiv ..

theorem corner {d s : ℕ} (A : Rect d d) (B : Rect d s) (C : Rect s d) (D Z : Rect s s)
    (m : ℕ) (i j : Fin d) :
    ((flatten (G A B C D) * flatten (P (d:=d) Z))^(m+1))
      (coord d s (.inl (.inl i))) (coord d s (.inr j)) = result A B C D Z m i j := by
  have tr := Matrix.submatrix_mul_equiv (G A B C D) (P (d:=d) Z)
    (coord d s).symm (coord d s).symm (coord d s).symm
  unfold flatten
  rw [tr]
  change ((flatten (_ *_))^_) _ _ = _
  rw [flatten_pow, fused, blockpow]
  simp only [flatten,Matrix.submatrix_apply,Equiv.symm_apply_apply,UBlock,Matrix.fromBlocks_apply₁₂,vec_as]
  rfl

end LinearQuerySynthesis.RandomSubcubic.ComplexFeedback
