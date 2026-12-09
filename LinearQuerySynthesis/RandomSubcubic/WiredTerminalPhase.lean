import LinearQuerySynthesis.FbCirc.AngleCirc
import LinearQuerySynthesis.RandomSubcubic.WiredTerminal

/-! Primitive terminal phase module, with no matrix-norm or nonzero promise.
The inputs are just two signed dyadic numerators of the selected entry. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredTerminalPhase
open SLC Exec
set_option maxHeartbeats 1000000

def width (M p b : ℕ) := 2*M+(p+3)*(b+1)+10
def regs (M p b : ℕ) := AngC.Ang (width M p b) p b 0 1 2
def code (M p b : ℕ) := wcirc (width M p b) 2 (letsProg 2 (regs M p b))
def out (M p b : ℕ) := wout (width M p b) 2 (letsProg 2 (regs M p b))
  (letsReg 2 (regs M p b) (2+7+3*AngC.nS b))

theorem count (M p b : ℕ) : (code M p b).length≤
    2+6*(width M p b)^2*(AngC.nA b*(3*b+20)) := by
  apply (length_letsCirc_le ..).trans
  apply Nat.add_le_add_left; apply Nat.mul_le_mul_left
  have fit : ∀ a ∈ (regs M p b).map WExp.size,a≤3*b+20 := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact AngC.size_angE ..
  simpa only [letsSize,List.length_map,regs,AngC.Ang_length,smul_eq_mul] using
    (List.sum_le_length_nsmul ((regs M p b).map WExp.size) (3*b+20) fit)

theorem circuit (M E p b : ℕ) (v : ℕ → ℤ) (hp : 7≤p) (hb : 1≤b)
    (hx : ∀ i<2,(v i).natAbs≤2^M) :
    let z : QC := ⟨(v 0:ℚ)/2^E,(v 1:ℚ)/2^E⟩
    let W := width M p b
    WF (2*W) (code M p b) ∧ (code M p b).length≤2+6*W^2*(AngC.nA b*(3*b+20)) ∧
      Holds (run (inBits W 2 v) (2*W) (code M p b)) (out M p b) W (angleIdx p b z : ℤ) := by
  let W := width M p b
  let es := regs M p b
  let z : QC := ⟨(v 0:ℚ)/2^E,(v 1:ℚ)/2^E⟩
  let G := letsEval es v 2
  have ix (j : ℕ) (hj : j<2) : G j=v j := letsEval_lt _ _ _ hj
  have ok : LetsOK es 2 := AngC.Ang_ok W p b (by decide) (by decide)
  have H : AngC.AIn W p b 0 1 2 G z E M := by
    refine ⟨isFix_letsEval ok v,?_,?_,?_,?_,hp,hb,?_⟩
    · rw [ix 0 (by decide)];simp [z]
    · rw [ix 1 (by decide)];simp [z]
    · rw [ix 0 (by decide)];exact hx _ (by decide)
    · rw [ix 1 (by decide)];exact hx _ (by decide)
    · dsimp [W,width];omega
  have hh : 2*M+(p+3)*(b+1)+8<W-1 := by dsimp [W,width];omega
  have safe := LetsIn_of_fix W es v 2 ok (fun j hj => H.allIn W p b hh es[j] (List.getElem_mem hj))
  have limit : 2^M<2^(W-1) := by
    apply Nat.pow_lt_pow_right (by decide);dsimp [W,width];omega
  have rin (i : ℕ) (hi : i<2) : InRange W (v i) := by
    apply WExp.inRange_of_abs (m:=2^M) _ limit
    rw [Int.abs_eq_natAbs];exact_mod_cast hx i hi
  obtain ⟨wf,values,_⟩ := letCirc_spec (by dsimp [W,width];omega : 1≤W) ok v rin safe
  have len : es.length=AngC.nA b := AngC.Ang_length ..
  have hv := values (2+7+3*AngC.nS b) (by rw [len];unfold AngC.nA;omega)
  rw [show letsEval es v 2 (2+7+3*AngC.nS b)=_ from H.idx] at hv
  exact ⟨wf,count ..,hv⟩

end LinearQuerySynthesis.RandomSubcubic.WiredTerminalPhase
