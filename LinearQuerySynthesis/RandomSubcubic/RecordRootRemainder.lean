import LinearQuerySynthesis.RandomSubcubic.RecordRootStage
/-! Public register reduction for a child call. The whole signed remainder
word is kept, even when the live tag needs fewer payload bits. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot
open SLC WiredProduct OracleRecords ComplexWireChain

def remBody (d m : ℕ) := AddressKernel.gates d m m 1
def remG (base d m : ℕ) (r : List ℕ) := link base r (remBody d m)
def remPins (base d m : ℕ) (r : List ℕ) :=
  (AddressKernel.output d m m 1 3).map (port base (r.length+(remBody d m).length))

theorem remainder {d m v base : ℕ} (x : Mem) (r : List ℕ) (hd : 0<d) (hm : 0<m)
    (hmv : m≤2^d) (hv : v≤2^d) (rr : Holds x r (SignedDivision.width d) (v:ℤ))
    (br : Below base r) :
    let W := SignedDivision.width d
    let G := remG base d m r
    let refs := remPins base d m r
    WF base G ∧ G.length≤W+3+132*W^2 ∧
      Holds (run x base G) refs W ((v%m:ℕ):ℤ) ∧ Below (base+G.length) refs := by
  let W := SignedDivision.width d
  obtain ⟨wf,sz,_,hh,_⟩ := AddressKernel.spec hd hm hm (by decide : 0<1) hmv hmv (Nat.two_pow_pos _) hv
  have eq : input x r = inBits W 1 (fun _ => (v:ℤ)) := by
    funext j
    by_cases hj : j<W
    · have h : j<r.length := rr.1.symm ▸ hj
      rw [input,dite_eq_left h,List.getD_eq_getElem r 0 h |>.symm]
      simp only [inBits,Nat.one_mul,ite_eq_left hj,Nat.mod_eq_of_lt hj]
      exact word_digit rr j hj
    · have neg : ¬j<r.length := rr.1.symm ▸ hj
      simp only [input,dite_eq_right neg,inBits,Nat.one_mul,ite_eq_right hj]
  have hh' : Holds (run (input x r) r.length (remBody d m)) (AddressKernel.output d m m 1 3) W ((v%m:ℕ):ℤ) := by
    rw [eq,rr.1];exact hh
  have hWF : WF r.length (remBody d m) := rr.1.symm ▸ wf
  have h := WiredPhaseGrid.linked_word x r _ _ br hWF hh'
  refine ⟨link_wf _ _ _ br hWF,?_,h⟩
  rw [remG,WiredProduct.length,rr.1]
  change (remBody d m).length≤_ at sz
  omega

end LinearQuerySynthesis.RandomSubcubic.RecordRoot
