import LinearQuerySynthesis.SLWord

/-! Resize signed words when chaining Boolean modules with different public
working precisions. This changes **only references**, not the gate list.
Shrinking preserves the represented integer modulo the new width; a receiving
signed arithmetic module separately requires the integer in its own range. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreen
open SLC

def resize (pins : List ℕ) (V : ℕ) : List ℕ :=
  if V ≤ pins.length then pins.take V else pins ++ List.replicate (V-pins.length) (topW pins)

theorem resize_length (pins : List ℕ) (V : ℕ) : (resize pins V).length = V := by
  by_cases h : V ≤ pins.length
  · simp [resize,h]
  · simp [resize,h]; omega

theorem resize_below {base : ℕ} {pins : List ℕ} (h : Below base pins) (hne : pins ≠ [])
    (V : ℕ) : Below base (resize pins V) := by
  intro i hi
  unfold resize at hi
  split at hi
  · exact h _ (List.mem_of_mem_take hi)
  · rcases List.mem_append.mp hi with h₁ | h₁
    · exact h _ h₁
    · have eq := (List.mem_replicate.mp h₁).2
      subst i
      exact h _ (topW_mem hne)

theorem resize_holds (w : ℕ → ZMod 2) {pins : List ℕ} {W : ℕ} {x : ℤ}
    (h : Holds w pins W x) (hW : 1 ≤ W) (hx : InRange W x) (V : ℕ) :
    Holds w (resize pins V) V x := by
  refine ⟨resize_length ..,?_⟩
  by_cases hle : V ≤ W
  · rw [resize,ite_eq_left (h.1 ▸ hle),numW_take,Int.natCast_mod,h.2]
    push_cast
    exact Int.emod_emod_of_dvd x (pow_dvd_pow 2 hle)
  · let c := V-W
    obtain ⟨he,_⟩ := holds_top _ h hx hW
    let b := (w (topW pins)).val
    have hrep : (numW w (List.replicate c (topW pins)) : ℤ) + b = (b:ℤ)*2^c := by
      exact_mod_cast numW_replicate w (topW pins) c
    have ev : V=W+c := by dsimp [c]; omega
    have hval : (numW w (resize pins V):ℤ) = x+2^V*b := by
      rw [resize,ite_eq_right (by rw [h.1]; exact hle : ¬V≤pins.length),numW_append,h.1]
      change ((numW w pins + 2^W * numW w (List.replicate c (topW pins)) : ℕ):ℤ) = _
      push_cast
      rw [he,ev,pow_add]; dsimp only [b] at *
      linear_combination (2:ℤ)^W * hrep
    have hlt := numW_lt w (resize pins V)
    rw [resize_length] at hlt
    calc
      (numW w (resize pins V):ℤ) = (numW w (resize pins V):ℤ) % 2^V :=
        (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)).symm
      _ = (x+2^V*b) % 2^V := by rw [hval]
      _ = x % 2^V := Int.add_mul_emod_self_left _ _ _

theorem resize_port (w : ℕ → ZMod 2) {base W : ℕ} {pins : List ℕ} {x : ℤ}
    (h : Holds w pins W x ∧ Below base pins) (hW : 1 ≤ W) (hx : InRange W x) (V : ℕ) :
    Holds w (resize pins V) V x ∧ Below base (resize pins V) := by
  refine ⟨resize_holds _ h.1 hW hx _,resize_below h.2 ?_ _⟩
  intro h0
  have hh := h.1.1
  rw [h0,List.length_nil] at hh; omega

end LinearQuerySynthesis.RandomSubcubic.WiredScreen
