import LinearQuerySynthesis.RandomSubcubic.RecordColumnGather
/-! From the selected array and the actual phase array to the column
amplitudes on ordinary addressable wires. Submatrix extraction is by
public references, even for a noncontiguous row permutation. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Arrays
open SLC SLC.WExp Exec FbC Matrix ComplexFeedbackInput
open Seed
variable (P : Shape)
structure Route (d : ℕ) where
  rr : Fin P.s → Fin d
  dr : Fin P.s → Fin d
  cr : Fin P.k → Fin d

namespace Route
variable {P} {d : ℕ} (R : Route P d)
def inputs (e : ℕ) (A : QArr d d) (Z : QArr P.s P.s) (i : Fin P.s) :=
  let w := fun (v : QC) (q : Fin 2) => DyadicM10b.word e (coordQ v q)
  gather P (i.val:ℤ) 0 (fun j => w (Z.get j j))
    (fun l c => w (A.get (R.rr l) (R.dr c))) (fun l c => w (A.get (R.rr l) (R.cr c)))
def pins (reg : List ℕ) (a : ArrayPins d) (z : ArrayPins P.s) :=
  gather P reg [] (fun j => z j j) (fun l c => a (R.rr l) (R.dr c)) (fun l c => a (R.rr l) (R.cr c))
def D (A : QArr d d) := A.get.submatrix R.rr R.dr
def C (A : QArr d d) := QArr.ofMat (A.get.submatrix R.rr R.cr)

private theorem num {e v d : ℕ} {A : QArr d d} (h : StageWidths.Fits e v A.get) (i j : Fin d) (q : Fin 2) :
    (DyadicM10b.word e (coordQ (A.get i j) q)).natAbs≤2^(e+v) ∧
    ((DyadicM10b.word e (coordQ (A.get i j) q):ℤ):ℚ)=part q.val (A.get i j)*2^e := by
  have b := ComplexWire.encode_bound h i j
  have hq : q=0 ↔ q.val=0 := Fin.ext_iff
  unfold coordQ part
  by_cases eq : q=0
  · rw [ite_eq_left eq,ite_eq_left (hq.mp eq)]
    exact ⟨b.1,Exec.numQ_eq (h i j).1.1⟩
  · rw [ite_eq_right eq,ite_eq_right (fun z => eq (hq.mpr z))]
    exact ⟨b.2,Exec.numQ_eq (h i j).1.2⟩

theorem values {e va vz : ℕ} {A : QArr d d} {Z : QArr P.s P.s} (i : Fin P.s)
    (diagZ : Z.get=Matrix.diagonal (fun l => Z.get l l))
    (ha : StageWidths.Fits e va A.get) (hz : StageWidths.Fits e vz Z.get) :
    Source P e (R.inputs e A Z i) Z (R.D A) (R.C A) i := by
  constructor
  · simp [inputs,Seed.gather]
  · exact diagZ
  · intro l q hq
    let u : Fin 2 := ⟨q,hq⟩
    unfold inputs
    rw [phase_at P (i.val:ℤ) 0 _ _ _ l u]
    exact (num hz l l u).2
  · intro l c q hq
    let u : Fin 2 := ⟨q,hq⟩
    unfold inputs
    rw [d_at P (i.val:ℤ) 0 _ _ _ l c u]
    exact (num ha (R.rr l) (R.dr c) u).2
  · intro l c q hq
    let u : Fin 2 := ⟨q,hq⟩
    unfold inputs
    rw [c_at P (i.val:ℤ) 0 _ _ _ l c u, C,QArr.get_ofMat]
    exact (num ha (R.rr l) (R.cr c) u).2

theorem wires {W base e va vz m : ℕ} {x : ℕ → ZMod 2} {A : QArr d d} {Z : QArr P.s P.s}
    {a : ArrayPins d} {z : ArrayPins P.s} {reg : List ℕ} {i : Fin P.s}
    (ha : ArrayAtPins W base e va A a x) (hz : ArrayAtPins W base e vz Z z x)
    (hr : Holds x reg W (i.val:ℤ)) (ir : Below base reg)
    (hi : i.val≤2^m) (ma : e+va≤m) (mz : e+vz≤m) :
    ∀ u<P.n+1, ((R.inputs e A Z i) u).natAbs≤2^m ∧
      Holds x ((R.pins reg a z) u) W ((R.inputs e A Z i) u) ∧ Below base ((R.pins reg a z) u) := by
  refine gather_property P (F:=fun u => ((R.inputs e A Z i) u).natAbs≤2^m ∧ Holds x ((R.pins reg a z) u) W ((R.inputs e A Z i) u) ∧ Below base ((R.pins reg a z) u)) ?_ ?_ ?_ ?_
  · simpa only [inputs,pins,Seed.gather,ite_true,Int.natAbs_natCast] using And.intro hi (And.intro hr ir)
  · intro l q
    simp only [inputs,pins,phase_at]
    exact ⟨(num hz.fits l l q).1.trans (Nat.pow_le_pow_right (by decide) mz), (hz.words l l q).1,(hz.words l l q).2.1⟩
  · intro l c q
    simp only [inputs,pins,d_at]
    exact ⟨(num ha.fits _ _ q).1.trans (Nat.pow_le_pow_right (by decide) ma), (ha.words _ _ q).1,(ha.words _ _ q).2.1⟩
  · intro l c q
    simp only [inputs,pins,c_at]
    exact ⟨(num ha.fits _ _ q).1.trans (Nat.pow_le_pow_right (by decide) ma), (ha.words _ _ q).1,(ha.words _ _ q).2.1⟩

end Route
end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Arrays
