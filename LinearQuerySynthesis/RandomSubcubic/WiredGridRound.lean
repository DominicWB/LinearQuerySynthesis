import LinearQuerySynthesis.RandomSubcubic.WiredScreenResize
import LinearQuerySynthesis.RandomSubcubic.StageWidths

/-! Grid reset of any exact dyadic real component, by aliases only. The coarse
case of the previous word is arithmetic right shift (floor, including on
negative numbers); going to a finer grid prepends references to a shared zero.
Return a new list of wire identifiers, never re-round a negated copy in place. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredGridRound
open SLC Exec

def rawWord (E b z : ℕ) (ws : List ℕ) :=
  if b ≤ E then sarW ws (E-b) else List.replicate (b-E) z ++ ws

def rawWidth (W E b : ℕ) := W+(b-E)

def numerator (E b : ℕ) (v : ℤ) := if b≤E then v/2^(E-b) else v*2^(b-E)

theorem grid_value (E b : ℕ) (v : ℤ) :
    DyadicM10b.word b ((v:ℚ)/2^E) = numerator E b v := by
  unfold numerator DyadicM10b.word
  by_cases h : b≤E
  · rw [ite_eq_left h]
    have eq : ((v:ℚ)/2^E)*2^b = (v:ℚ)/((2^(E-b):ℕ):ℚ) := by
      conv_lhs => rw [show E=E-b+b by omega, pow_add]
      push_cast; field_simp
    rw [eq, Rat.floor_intCast_div_natCast]
    push_cast
    rfl
  · rw [ite_eq_right h]
    have eq : ((v:ℚ)/2^E)*2^b = ((v*2^(b-E):ℤ):ℚ) := by
      conv_lhs => rw [show b=E+(b-E) by omega,pow_add]
      push_cast; field_simp
    rw [eq,Int.floor_intCast]

theorem value_of_exact {E b : ℕ} {x : ℚ} (hd : x.den ∣ 2^E) :
    DyadicM10b.word b x = numerator E b (DyadicM10b.word E x) := by
  have he := StageWidths.round_on_grid hd
  change ((DyadicM10b.word E x : ℤ):ℚ)/2^E=x at he
  simpa only [he] using grid_value E b (DyadicM10b.word E x)

private theorem leftWord {W : ℕ} {ws : List ℕ} (w : ℕ → ZMod 2) {v : ℤ} (H : Holds w ws W v)
    (hW : 0<W) (hr : InRange W v) {z : ℕ} (hz : w z=0) (k : ℕ) :
    Holds w (List.replicate k z ++ ws) (W+k) (v*2^k) := by
  have hl : (List.replicate k z ++ ws).length=W+k := by simp [H.1,Nat.add_comm]
  refine ⟨hl,?_⟩
  have ⟨ht,_⟩ := holds_top _ H hr hW
  have hrep := numW_replicate w z k
  simp only [hz,ZMod.val_zero,Nat.add_zero,Nat.zero_mul] at hrep
  have hp : (numW w (List.replicate k z++ws):ℤ) = v*2^k+2^(W+k)*(w (topW ws)).val := by
    rw [numW_append,hrep,Nat.zero_add,List.length_replicate]
    push_cast
    rw [ht,pow_add]; ring
  have hlt := numW_lt w (List.replicate k z++ws)
  rw [hl] at hlt
  calc
    _ = (numW w (List.replicate k z++ws):ℤ)%2^(W+k) :=
      (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)).symm
    _ = (v*2^k+2^(W+k)*(w (topW ws)).val)%2^(W+k) := by rw [hp]
    _ = _ := Int.add_mul_emod_self_left _ _ _

theorem raw_spec {W E b base : ℕ} {ws : List ℕ} (w : ℕ → ZMod 2) {v : ℤ} (H : Holds w ws W v)
    (hW : 0<W) (hr : InRange W v) (below : Below base ws) {z : ℕ} (hz : w z=0) (bz : z<base) :
    Holds w (rawWord E b z ws) (rawWidth W E b) (numerator E b v) ∧
      Below base (rawWord E b z ws) ∧ InRange (rawWidth W E b) (numerator E b v) := by
  by_cases h : b≤E
  · simp only [rawWord,rawWidth,numerator,ite_eq_left h,Nat.sub_eq_zero_of_le h,Nat.add_zero]
    have hne : ws≠[] := by intro e; have := H.1; simp [e] at this; omega
    refine ⟨sarW_spec _ H hr hW _,sarW_below hne below _,?_⟩
    have hl : 0 < (2:ℤ)^(E-b) := by positivity
    constructor
    · apply (Int.le_ediv_iff_mul_le hl).2
      have step : (2:ℤ)^(W-1) ≤ (2:ℤ)^(W-1)*2^(E-b) :=
        le_mul_of_one_le_right (by positivity) (by omega)
      calc
        -((2:ℤ)^(W-1))*2^(E-b) = -((2:ℤ)^(W-1)*2^(E-b)) := by ring
        _ ≤ -2^(W-1) := neg_le_neg step
        _ ≤ v := hr.1
    · exact (Int.ediv_lt_iff_lt_mul hl).mpr (hr.2.trans_le
        (le_mul_of_one_le_right (by positivity) (by omega)))
  · simp only [rawWord,numerator,ite_eq_right h]
    refine ⟨leftWord w H hW hr hz _,?_,?_⟩
    · intro j hj
      rcases List.mem_append.mp hj with hl|hr'
      · exact (List.mem_replicate.mp hl).2 ▸ bz
      · exact below _ hr'
    · have eq : rawWidth W E b -1=(W-1)+(b-E) := by unfold rawWidth; omega
      unfold InRange at *
      rw [eq,pow_add]
      constructor
      · simpa only [neg_mul] using mul_le_mul_of_nonneg_right hr.1 (by positivity : (0:ℤ)≤2^(b-E))
      · exact mul_lt_mul_of_pos_right hr.2 (by positivity)

def output (E b V z : ℕ) (ws : List ℕ) := WiredScreen.resize (rawWord E b z ws) V

theorem output_spec {W E b base : ℕ} {ws : List ℕ} (w : ℕ → ZMod 2) {x : ℚ} (hg : x.den ∣ 2^E)
    (H : Holds w ws W (DyadicM10b.word E x)) (hW : 0<W) (hr : InRange W (DyadicM10b.word E x))
    (below : Below base ws) {z : ℕ} (hz : w z=0) (bz : z<base) (V : ℕ) :
    Holds w (output E b V z ws) V (DyadicM10b.word b x) ∧ Below base (output E b V z ws) := by
  obtain ⟨H',hb,hr'⟩ := raw_spec (b:=b) w H hW hr below hz bz
  rw [value_of_exact hg]
  exact WiredScreen.resize_port w ⟨H',hb⟩ (by unfold rawWidth; omega) hr' V

end LinearQuerySynthesis.RandomSubcubic.WiredGridRound
