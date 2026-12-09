import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackInput
import LinearQuerySynthesis.RandomSubcubic.WiredRowsCandidate

/-! **Every memory holds some array on any well-shaped pins.**

`exists_arrayAt`: if every pin list of `P : ArrayPins d` has `W ≥ 1` wires below `base`, then for
every memory `x` and every exponent `e` there is an array `A` with `ArrayAtPins W base e W A P x`:
read each word in two's complement (`sgnW`) and divide by `2^e`. Used to run the length part of
the column block on a state whose chosen-array pins carry no certified array. -/
namespace LinearQuerySynthesis.RandomSubcubic.ArrayDecode
open SLC Exec ComplexFeedbackInput

/-- Two's-complement reading of a `W`-bit unsigned value. -/
def sgnW (W v : ℕ) : ℤ := if v<2^(W-1) then (v:ℤ) else (v:ℤ)-2^W

theorem sgnW_spec {W v : ℕ} (hW : 1≤W) (hv : v<2^W) :
    InRange W (sgnW W v) ∧ (v:ℤ)=sgnW W v%2^W := by
  have e2 : (2:ℤ)^W=2*2^(W-1) := by
    rw [← pow_succ']; congr 1; omega
  have hv' : (v:ℤ)<2^W := by exact_mod_cast hv
  have p0 : (0:ℤ)<2^(W-1) := by positivity
  unfold sgnW InRange
  split_ifs with h
  · have h' : (v:ℤ)<2^(W-1) := by exact_mod_cast h
    refine ⟨⟨by omega,h'⟩,(Int.emod_eq_of_lt (by omega) hv').symm⟩
  · have h' : ¬(v:ℤ)<2^(W-1) := by exact_mod_cast h
    refine ⟨⟨by omega,by omega⟩,?_⟩
    have e : (v:ℤ)-2^W=v+(-1)*2^W := by ring
    rw [e,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) hv']

theorem word_div (e : ℕ) (z : ℤ) : DyadicM10b.word e ((z:ℚ)/2^e)=z := by
  unfold DyadicM10b.word
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Int.floor_intCast z

/-- **Decoding.** Well-shaped pins carry some array in every memory. -/
theorem exists_arrayAt {d W base : ℕ} (e : ℕ) (hW : 1≤W) (P : ArrayPins d) (x : ℕ → ZMod 2)
    (hP : ∀ i j k, (P i j k).length=W ∧ Below base (P i j k)) :
    ∃ A : QArr d d, ArrayAtPins W base e W A P x := by
  let z : Fin d → Fin d → Fin 2 → ℤ := fun i j k => sgnW W (numW x (P i j k))
  have hv (i j k) : numW x (P i j k)<2^W := by
    have := numW_lt x (P i j k); rwa [(hP i j k).1] at this
  have hz (i j k) := sgnW_spec hW (hv i j k)
  let M : Matrix (Fin d) (Fin d) QC := fun i j => ⟨(z i j 0:ℚ)/2^e,(z i j 1:ℚ)/2^e⟩
  let A : QArr d d := QArr.ofMat M
  have hq : ∀ i j, A.get i j=⟨(z i j 0:ℚ)/2^e,(z i j 1:ℚ)/2^e⟩ := fun i j =>
    congrFun (congrFun (QArr.get_ofMat M) i) j
  refine ⟨A,⟨by omega,WiredRowsCandidate.grid_fits A z hW hq (fun i j a => (hz i j a).1),?_⟩⟩
  intro i j k
  have wk : DyadicM10b.word e (coordQ (A.get i j) k)=z i j k := by
    rw [hq]
    fin_cases k
    · exact word_div e _
    · exact word_div e _
  simp only [wk]
  exact ⟨⟨(hP i j k).1,(hz i j k).2⟩,(hP i j k).2,(hz i j k).1⟩

end LinearQuerySynthesis.RandomSubcubic.ArrayDecode
