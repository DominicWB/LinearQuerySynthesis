import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackRoute
import LinearQuerySynthesis.RandomSubcubic.WiredGridRound
import LinearQuerySynthesis.RandomSubcubic.WiredScreenMatrix

/-! A single primitive gate list computing the once-rounded feedback from
two fixed public representations of a selected matrix and its phase. Neither
the two initial products nor the intermediate Horner matrices are supplied.
The only numerical inputs are five blocks on earlier wires. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackFull
open ComplexWire ComplexWireChain ComplexFeedback ComplexFeedbackRoute WiredProduct SLC Exec Matrix
open scoped Matrix
set_option maxHeartbeats 1500000

/-- All public radix bounds use a side at most four times the parent side,
before rounding up once to a power of the fixed rank-formula radix. -/
theorem side_budget (d s : ℕ) : side d s + side d s ≤ 4*(d+s) := by unfold side; omega

def E (e m : ℕ) := (m+1)*(e+e)
def mag (v c m : ℕ) := (m+1)*((v+v+c)+c)
def guard (e v c m : ℕ) := (m+1)*((e+e)+((v+v+c)+c))

def aux {d s : ℕ} (V : Data d s) (m : ℕ) :=
  (flatten (G V.A V.B V.C V.D) * flatten (P (d:=d) V.Z))^(m+1)

def plan {d s : ℕ} (K : Kernel) (base z o e m : ℕ) (R : Ports d s)
    (H : side d s+side d s ≤ K.k^K.h) : ComplexGram.Plan (side d s) :=
  let A := route R K.W e z o gSite
  let B := route R K.W e z o pSite
  let g := gate K base z A B
  let tail := ComplexGram.powers K (base+g.length) z o H (portOf K base H H) (m+1)
  ⟨g++tail.gs,tail.out⟩

/-- The entire exact pre-rounding power with all intermediate wire identifiers
attached, with a single worst-case guard valid on losing tapes too. -/
theorem exact_plan {d s base z o e v c : ℕ} (K : Kernel) (ct : Certified K) (m : ℕ)
    (R : Ports d s) (V : Data d s) (x : Mem) (H : side d s+side d s ≤ K.k^K.h)
    (hd : side d s ≤ 2^c) (hw : guard e v c m ≤ K.w)
    (src : SourceOK K.W base e v x V R) (hz : z<base) (ho : o<base) (v0 : x z=0) (v1 : x o=1) :
    let p := plan K base z o e m R H
    WF base p.gs ∧ p.gs.length=(m+2)*K.cost ∧ Bounded K.W (base+p.gs.length) p.out ∧
    StageWidths.Fits (E e m) (mag v c m) (aux V m) ∧
    Reads K.W (run x base p.gs) p.out (block (encode (E e m) (aux V m))) := by
  obtain ⟨gFit,gTop,gReads⟩ := route_spec src hz ho v0 v1 gSite _ (g_val V)
  obtain ⟨pFit,pTop,pReads⟩ := route_spec src hz ho v0 v1 pSite _ (p_val V)
  let Rg := route R K.W e z o gSite
  let Rp := route R K.W e z o pSite
  let g := gate K base z Rg Rp
  let top := base+g.length
  let Y := flatten (G V.A V.B V.C V.D) * flatten (P (d:=d) V.Z)
  have hsize : (e+e)+((v+v+c)+c) ≤ K.w := (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)).trans hw
  have prod := mul_step K ct hz v0 Rg Rp H H H gFit pFit (by omega) (by omega) gTop pTop gReads pReads
  have wf := gate_wf K ct base z Rg Rp hz gTop pTop
  have len : g.length=K.cost := gate_length ..
  have fY : StageWidths.Fits (e+e) (v+v+c) Y := StageWidths.fits_mul gFit pFit hd
  have tp : Bounded K.W top (portOf K base H H) := by
    dsimp only [top]; rw [len]; exact out_bound K base H H
  let tail := ComplexGram.powers K top z o H (portOf K base H H) (m+1)
  obtain ⟨wf',len',bt',read'⟩ := ComplexGram.power_spec K ct H _ (run x base g)
    (hz.trans_le (Nat.le_add_right ..)) (ho.trans_le (Nat.le_add_right ..))
    ((run_lt _ _ _ hz).trans v0) ((run_lt _ _ _ ho).trans v1) tp prod hd fY (m+1) hw (by omega)
  change WF base (g++tail.gs) ∧ (g++tail.gs).length = _ ∧ Bounded K.W (base+(g++tail.gs).length) tail.out ∧ _ ∧ _
  refine ⟨WF_append wf wf',?_,?_,StageWidths.fits_pow fY hd (m+1),?_⟩
  · rw [List.length_append,len,show tail.gs.length=(m+1)*K.cost from len',Nat.succ_mul (m+1),Nat.add_comm]
  · rw [List.length_append,←Nat.add_assoc]; exact bt'
  · change Reads K.W (run x base (g++tail.gs)) _ _
    rw [run_append]; exact read'

def sideVal (imag : Bool) (x : QC) : ℚ := if imag then x.im else x.re

def outWord {d s : ℕ} (K : Kernel) (base z o e m grid target : ℕ) (R : Ports d s)
    (H : side d s+side d s ≤ K.k^K.h) (imag : Bool) (i j : Fin d) : List ℕ :=
  let p := plan K base z o e m R H
  let ws := WiredScreen.wordPins K.W (p.out (part imag (coord d s (.inl (.inl i))))
    (part false (coord d s (.inr j))))
  WiredGridRound.output (E e m) grid target z ws

def reference {d s : ℕ} (V : Data d s) (m : ℕ) :=
  (Feedback.run FeedbackM10b.qExact (QArr.ofMat V.A) (QArr.ofMat V.B) (QArr.ofMat V.C)
    (QArr.ofMat V.D) (QArr.ofMat V.Z) m).1.get

/-- Both ordinary components after exactly one output-grid floor. Even when
the output grid is finer than the intermediate dyadic grid, the conversion
is an alias (zero padding, or sign-preserving high-bit extraction). Do not
round the pre-existing negative-imaginary quadrant separately. -/
theorem rounded {d s base z o e v c : ℕ} (K : Kernel) (ct : Certified K) (m grid target : ℕ)
    (R : Ports d s) (V : Data d s) (x : Mem) (H : side d s+side d s ≤ K.k^K.h)
    (hd : side d s ≤ 2^c) (hw : guard e v c m ≤ K.w)
    (src : SourceOK K.W base e v x V R) (hz : z<base) (ho : o<base) (v0 : x z=0) (v1 : x o=1) :
    let p := plan K base z o e m R H
    WF base p.gs ∧ p.gs.length=(m+2)*K.cost ∧ ∀ b i j,
      let wires := outWord K base z o e m grid target R H b i j
      Holds (run x base p.gs) wires target (DyadicM10b.word grid (sideVal b (reference V m i j))) ∧
      Below (base+p.gs.length) wires := by
  let p := plan K base z o e m R H
  obtain ⟨wf,len,bd,fit,reads⟩ := exact_plan K ct m R V x H hd hw src hz ho v0 v1
  refine ⟨wf,len,?_⟩
  intro b i j
  let row := coord d s (.inl (.inl i))
  let col := coord d s (.inr j)
  let V0 := aux V m row col
  have ref : V0 = reference V m i j := by
    rw [show reference V m = result V.A V.B V.C V.D V.Z m from (by
      simpa only [QArr.get_ofMat,reference] using
        (result_ref (QArr.ofMat V.A) (QArr.ofMat V.B) (QArr.ofMat V.C)
          (QArr.ofMat V.D) (QArr.ofMat V.Z) m).symm)]
    exact corner V.A V.B V.C V.D V.Z m i j
  have comp : block (encode (E e m) (aux V m)) (part b row) (part false col) =
      DyadicM10b.word (E e m) (sideVal b V0) := by
    rw [block_part]
    cases b <;> rfl
  let fn := p.out (part b row) (part false col)
  let w := run x base p.gs
  have word := WiredScreen.holds_of_digits w K.W fn _ (reads (part b row) (part false col))
  rw [comp] at word
  have bound := WiredScreen.wordPins_below fn (bd (part b row) (part false col))
  have den : (sideVal b V0).den ∣ 2^(E e m) := by
    cases b
    · exact (fit row col).1.1
    · exact (fit row col).1.2
  have hmag := encode_bound fit row col
  have hlim : E e m + mag v c m ≤ K.w := by
    simpa only [E,mag,guard,Nat.mul_add] using hw
  have hlen : E e m + mag v c m + 2 ≤ K.W := by
    unfold Kernel.W ComplexWire.width SignedDivision.width ExactProduct.divideBits BooleanLower.bitWidth
    omega
  have hl : (DyadicM10b.word (E e m) (sideVal b V0)).natAbs ≤ 2^(E e m+mag v c m) := by
    cases b
    · exact hmag.1
    · exact hmag.2
  have hr : InRange K.W (DyadicM10b.word (E e m) (sideVal b V0)) := by
    apply WExp.inRange_of_abs (m:=2^(E e m+mag v c m))
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hl
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
  have fin := WiredGridRound.output_spec (b:=grid) w den word K.pos hr bound
    ((run_lt x base p.gs hz).trans v0) (hz.trans_le (Nat.le_add_right ..)) target
  rw [ref] at fin
  exact fin

end LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackFull
