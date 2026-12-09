import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackChild
import LinearQuerySynthesis.RandomSubcubic.WiredRowsGaussian

/-! Accept the ordinary signed real and imaginary words of the selected full
array and of the addressed phase. Each has its own dyadic grid and width.
Grid alignment is by aliases; only one negation per entry is paid, to make
the missing quadrant of the realification. Split blocks use public indices. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackInput
open ComplexWire ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackFull ComplexFeedbackChild WiredProduct SLC Exec Matrix OracleRecords

abbrev ArrayPins (d : ℕ) := Fin d → Fin d → Fin 2 → List ℕ

def coordQ (z : QC) (k : Fin 2) := if k=0 then z.re else z.im

structure ArrayAtPins {d : ℕ} (W base e v : ℕ) (X : QArr d d) (P : ArrayPins d) (x : Mem) : Prop where
  pos : 0<W
  fits : StageWidths.Fits e v X.get
  words : ∀ i j k,
    let y := DyadicM10b.word e (coordQ (X.get i j) k)
    Holds x (P i j k) W y ∧ Below base (P i j k) ∧ InRange W y

theorem ArrayAtPins.persist {d W base e v : ℕ} {X : QArr d d} {P : ArrayPins d} {x : Mem}
    (h : ArrayAtPins W base e v X P x) (gs : List Gt) :
    ArrayAtPins W (base+gs.length) e v X P (run x base gs) where
  pos := h.pos
  fits := h.fits
  words := by
    intro i j k
    obtain ⟨a,b,c⟩ := h.words i j k
    exact ⟨a.run b gs,b.mono (Nat.le_add_right ..),c⟩

def aligned {d : ℕ} (e f V z : ℕ) (P : ArrayPins d) : ArrayPins d :=
  fun i j k => WiredGridRound.output e f V z (P i j k)

theorem aligned_spec {d W base e v : ℕ} {X : QArr d d} {P : ArrayPins d} {x : Mem}
    (h : ArrayAtPins W base e v X P x) {f V z : ℕ} (hef : e≤f) (hv : f+v+2≤V)
    (hz : z<base) (v₀ : x z=0) :
    ArrayAtPins V base f v X (aligned e f V z P) x := by
  have hf := h.fits.weaken hef (le_refl _)
  refine ⟨by omega,hf,?_⟩
  intro i j k
  obtain ⟨w,b,hr⟩ := h.words i j k
  have hd : (coordQ (X.get i j) k).den ∣ 2^e := by
    unfold coordQ
    split <;> first | exact (h.fits i j).1.1 | exact (h.fits i j).1.2
  have g := WiredGridRound.output_spec (b:=f) x hd w h.pos hr b v₀ hz V
  have hm := encode_bound hf i j
  have hv' : (DyadicM10b.word f (coordQ (X.get i j) k)).natAbs ≤ 2^(f+v) := by
    unfold coordQ
    split <;> first | exact hm.1 | exact hm.2
  exact ⟨g.1,g.2,WExp.inRange_of_abs (by rw [Int.abs_eq_natAbs]; exact_mod_cast hv')
    (Nat.pow_lt_pow_right (by decide) (by omega))⟩

/-- Convert a Cartesian source directly to the four realified quadrants.
No stored table of minus-imaginary entries is assumed. -/
theorem realify {d W base e v : ℕ} {X : QArr d d} {P : ArrayPins d} {x : Mem}
    (h : ArrayAtPins W base e v X P x) (V z o : ℕ)
    (hz : z<base) (ho : o<base) (v0 : x z=0) (v1 : x o=1) :
    let gs := WiredRowsGaussian.gates d V base z o P
    let pi := WiredRowsGaussian.port d V base z o P
    WF base gs ∧ gs.length=d*d*(6*V) ∧ Bounded V (base+gs.length) pi ∧
      Reads V (run x base gs) pi (block (encode e X.get)) := by
  apply WiredRowsGaussian.to_block d W V base z o P x X e (fun i j k => DyadicM10b.word e (coordQ (X.get i j) k))
    h.pos hz ho v0 v1 _ h.words
  intro i j
  have u := StageWidths.round_on_grid (h.fits i j).1.1
  have w := StageWidths.round_on_grid (h.fits i j).1.2
  exact QC.ext u.symm w.symm

/-- Extract an arbitrary signed submatrix by public row/column coordinates. -/
def gather {d a b : ℕ} (P : Port (d+d) (d+d)) (rr : Fin a → Fin d) (cc : Fin b → Fin d) :
    Port (a+a) (b+b) := fun i j => P (part (flag i) (rr (ix i))) (part (flag j) (cc (ix j)))

theorem gather_spec {d a b W base e v : ℕ} (X : QArr d d) {x : Mem} {P : Port (d+d) (d+d)}
    (F : StageWidths.Fits e v X.get) (B : Bounded W base P) (V : Reads W x P (block (encode e X.get)))
    (rr : Fin a → Fin d) (cc : Fin b → Fin d) :
    StageWidths.Fits e v (X.get.submatrix rr cc) ∧ Bounded W base (gather P rr cc) ∧
    Reads W x (gather P rr cc) (block (encode e (X.get.submatrix rr cc))) := by
  refine ⟨fun i j => F _ _, fun i j => B _ _,?_⟩
  intro i j t ht
  obtain ⟨r,i,rfl⟩ := split_index i
  obtain ⟨c,j,rfl⟩ := split_index j
  simp only [gather,(of_part r i).1,(of_part r i).2,(of_part c j).1,(of_part c j).2]
  simpa only [block_part, Matrix.submatrix_apply] using V (part r (rr i)) (part c (cc j)) t ht

end LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackInput
