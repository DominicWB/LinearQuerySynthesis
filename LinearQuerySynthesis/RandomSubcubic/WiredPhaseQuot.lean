import LinearQuerySynthesis.RandomSubcubic.WiredPhasePins
import LinearQuerySynthesis.RandomSubcubic.SignedDivision

/-! Counted public division of an arbitrary existing nonnegative integer
word and extraction of its low B bits. Both input and output widths may
differ from the working width; no table over phase points is used. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredPhaseQuot
open SLC WiredProduct ComplexWireChain WiredPhaseGrid SignedDivision
set_option maxHeartbeats 650000

def prim (d m : ℕ) := wcirc (width d) 1 (letsProg 1 [divExpr d m 0])
def out (d m : ℕ) := wout (width d) 1 (letsProg 1 [divExpr d m 0]) (letsReg 1 [divExpr d m 0] 1)
def pins (d : ℕ) (ws : List ℕ) := WiredScreen.resize ws (width d)
def gates (base d m : ℕ) (ws : List ℕ) := link base (pins d ws) (prim d m)
def refs (base d m B : ℕ) (ws : List ℕ) :=
  ((out d m).map (port base ((pins d ws).length+(prim d m).length))).take B

theorem spec {U base v d m B : ℕ} (mem : Mem) (ws : List ℕ) (hU : 0<U) (hv : v≤2^d)
    (hs : InRange U (v:ℤ)) (H : Holds mem ws U (v:ℤ)) (hb : Below base ws) (hd : 0<d)
    (hm : 0<m) (hmv : m≤2^d) (hB : B≤width d) :
    let gs := gates base d m ws
    let rs := refs base d m B ws
    WF base gs ∧ gs.length≤width d+(2+42*(width d)^2)+1 ∧
      Holds (run mem base gs) rs B (((v/m)%2^B:ℕ):ℤ) ∧ Below (base+gs.length) rs := by
  let W := width d
  obtain ⟨Ii,Bb⟩ := WiredScreen.resize_port mem ⟨H,hb⟩ hU hs W
  have plen : (pins d ws).length=W := Ii.1
  obtain ⟨wf,sz,hq⟩ := SignedDivision.circuit hd hm hmv (v:ℤ) (by simpa using hv)
  have wf' : WF (pins d ws).length (prim d m) := plen ▸ wf
  have xin : input mem (pins d ws)=inBits W 1 (fun _ => (v:ℤ)) := by
    funext j
    by_cases h : j<W
    · have pp : j<(pins d ws).length := plen ▸ h
      have val := word_digit Ii j h
      rw [input,dite_eq_left pp,inBits,ite_eq_left (by simpa using h)]
      rw [show (pins d ws)[j] = (WiredScreen.resize ws W).getD j 0 from (List.getD_eq_getElem _ _ pp).symm,
        val,Nat.mod_eq_of_lt h]
      rfl
    · simp [input,plen,h,inBits]
  have hloc : Holds (run (input mem (pins d ws)) (pins d ws).length (prim d m)) (out d m) W ((v/m:ℕ):ℤ) := by
    rw [xin,plen]
    exact hq
  obtain ⟨HQ,BQ⟩ := linked_word mem (pins d ws) (prim d m) (out d m) Bb wf' hloc
  have hlen := HQ.1
  refine ⟨link_wf _ _ _ Bb wf',?_,⟨?_,?_⟩,?_⟩
  · unfold gates;rw [WiredProduct.length,plen]
    exact Nat.add_le_add_right (Nat.add_le_add_left sz _) _
  · rw [refs,List.length_take,hlen,Nat.min_eq_left hB]
  · rw [refs,gates,numW_take,Int.natCast_mod,Int.natCast_pow,Int.cast_ofNat_Int,HQ.2,
      Int.emod_emod_of_dvd _ (pow_dvd_pow 2 hB)]
    push_cast
    exact (Int.emod_emod_of_dvd _ (dvd_refl _)).symm
  · exact fun _ h => BQ _ (List.mem_of_mem_take h)
end LinearQuerySynthesis.RandomSubcubic.WiredPhaseQuot
