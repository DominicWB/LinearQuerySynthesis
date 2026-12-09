import LinearQuerySynthesis.RandomSubcubic.ComplexWireChain
import LinearQuerySynthesis.RandomSubcubic.WiredScreen
import LinearQuerySynthesis.RandomSubcubic.WiredScreenResize

/-! Read the real diagonal of a realified Gaussian integer matrix directly
from a previous gate module's digit port. Both the diagonal and the signed
width adaptation consist only of public aliases of existing wires. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreen
open SLC Exec ComplexWireChain
open scoped Matrix Matrix.Norms.L2Operator


private theorem bits_map (w : ℕ → ZMod 2) (f : ℕ → ℕ) (ls : List ℕ) :
    numW w (ls.map f) = numW (w∘f) ls := by
  induction ls with
  | nil => rfl
  | cons i ls ih => simp [numW,ih]

def wordPins (W : ℕ) (f : ℕ → ℕ) := (List.range' 0 W).map f

theorem holds_of_digits (w : ℕ → ZMod 2) (W : ℕ) (f : ℕ → ℕ) (x : ℤ)
    (h : ∀ t<W, w (f t) = digit W x t) : Holds w (wordPins W f) W x := by
  refine ⟨by simp [wordPins],?_⟩
  rw [wordPins,bits_map,numW_bits _ _ (x % 2^W).toNat W]
  · push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),Int.emod_emod_of_dvd _ (dvd_refl _)]
  · intro t ht
    simp [Function.comp_apply,h t ht,digit,ZMod.val_natCast]

theorem wordPins_below (f : ℕ → ℕ) {W base : ℕ} (h : ∀ t<W, f t<base) :
    Below base (wordPins W f) := by
  intro k hk
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
  apply h
  simpa using (List.mem_range'_1.mp ht).2

/-- Take the top-left (real) diagonal, leaving the imaginary and negative
copies of the realification untouched. No Boolean gates are used. -/
def diagPins {s : ℕ} (P : Port (s+s) (s+s)) (W V : ℕ) (i : ℕ) : List ℕ :=
  if h : i<s then
    let j := finSumFinEquiv (Sum.inl (⟨i,h⟩ : Fin s) : Fin s ⊕ Fin s)
    resize (wordPins W (P j j)) V
  else List.replicate V 0

theorem diagPins_length {s : ℕ} (P : Port (s+s) (s+s)) (W V i : ℕ) :
    (diagPins P W V i).length = V := by unfold diagPins; split <;> simp [resize_length]

private theorem power_eq {s : ℕ} (A : QArr s s) (u : ℕ) : (TraceQC.power A u).get=A.get^u := by
  induction u with
  | zero => simp [TraceQC.power]
  | succ u ih => simp [TraceQC.power,ih,pow_succ]

theorem diagPins_ready {s W base e v c u : ℕ} (D : QArr s s) (P : Port (s+s) (s+s))
    (w : ℕ → ZMod 2) (hD : StageWidths.Fits e v D.get) (hs : s≤2^c)
    (hW : numBits e v c u+2 ≤ W) (bounded : Bounded W base P)
    (reads : Reads W w P (ComplexWire.block (ComplexWire.encode (gramE e u) ((TraceQC.gram D).get^u))))
    (i : Fin s) :
    let V := width s (gramE e u) u (numBits e v c u)
    Holds w (diagPins P W V i) V (diagonal D u e i) ∧ Below base (diagPins P W V i) := by
  let j := finSumFinEquiv (.inl i : Fin s ⊕ Fin s)
  let A := ComplexWire.block (ComplexWire.encode (gramE e u) ((TraceQC.gram D).get^u))
  have hval : A j j = diagonal D u e i := by
    simp [A,j,ComplexWire.block,ComplexWire.encode,diagonal,i.isLt,power_eq]; rfl
  have H := holds_of_digits w W (P j j) (A j j) (reads j j)
  rw [hval] at H
  have hmag := (diagonal_spec D u e v c hD hs i).2
  have hr : InRange W (diagonal D u e i) := WExp.inRange_of_abs hmag
    (Nat.pow_lt_pow_right (by decide) (by omega))
  simpa only [diagPins,dite_eq_left i.isLt] using
    resize_port _ ⟨H,wordPins_below _ (bounded j j)⟩ (by omega) hr (width s (gramE e u) u (numBits e v c u))

theorem matrix_flag {s W : ℕ} (D : QArr s s) (u e v c base z₀ z₁ : ℕ)
    (P : Port (s+s) (s+s)) (w : ℕ → ZMod 2)
    (h₀ : z₀ < base) (h₁ : z₁ < base) (hz : w z₀ = 0) (ho : w z₁ = 1)
    (hd : StageWidths.Fits e v D.get) (hs : s≤2^c) (hW : numBits e v c u+2 ≤ W)
    (bounded : Bounded W base P)
    (reads : Reads W w P (ComplexWire.block (ComplexWire.encode (gramE e u) ((TraceQC.gram D).get^u)))) :
    let e' := gramE e u
    let v' := numBits e v c u
    let pins := diagPins P W (width s e' u v')
    let g := (onWires s e' u v' base z₀ z₁ pins).1
    let bit := flag s e' u v' base z₀ z₁ pins
    WF base g ∧ bit < base+g.length ∧ g.length ≤ 6*(width s e' u v')^2*(s+5) ∧
      ((run w base g) bit).val = (TraceQC.accepts D u).toNat :=
  stage_flag D u e v c base z₀ z₁ _ w h₀ h₁ hz ho hd hs (diagPins_ready D P w hd hs hW bounded reads)

end LinearQuerySynthesis.RandomSubcubic.WiredScreen
