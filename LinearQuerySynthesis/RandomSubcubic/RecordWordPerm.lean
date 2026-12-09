import LinearQuerySynthesis.RandomSubcubic.WiredPermutation
import LinearQuerySynthesis.RandomSubcubic.WiredPhaseQuot
import LinearQuerySynthesis.Exec.RowWordCount

/-! Full payload for the two front-permutation tags, including the second
all-zero word, instantiated at *live, noncontiguous* register wires. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordPerm
open SLC WiredProduct ComplexWireChain Exec FrontPermutation
set_option maxHeartbeats 1000000

theorem code_bits {w K n : ℕ} (x : Mem) {ps : List ℕ} (h : Holds x ps w (n:ℤ)) (hk : K≤w) :
    (ps.take K).map x=List.ofFn (natBits K n) := by
  have val : Holds x (ps.take K) K (n:ℤ) := by
    refine ⟨by rw [List.length_take,h.1,Nat.min_eq_left hk],?_⟩
    rw [numW_take,Int.natCast_mod,Int.natCast_pow,Int.cast_ofNat_Int,h.2,
      Int.emod_emod_of_dvd _ (pow_dvd_pow 2 hk)]
  apply List.ext_getElem
  · rw [List.length_map,val.1,List.length_ofFn]
  · intro i hi hj
    have hiK : i<K := by simpa using hj
    have e := word_digit val i hiK
    rw [List.getD_eq_getElem _ _ (val.1.symm ▸ hiK)] at e
    rw [List.getElem_map,List.getElem_ofFn,e]
    apply (ZMod.val_injective _)
    rw [natBits_apply]
    simp only [digit,ZMod.val_natCast,Nat.mod_mod]
    have en : (n:ℤ) % 2^K = ((n%2^K:ℕ):ℤ) := by push_cast; rfl
    rw [en,Int.toNat_natCast]

def src (d : ℕ) (reg : List ℕ) := WiredScreen.resize reg (FrontPermutation.width d)
def codeG (base d k s : ℕ) (reg : List ℕ) := link base (src d reg) (FrontPermutation.gates d k s)
def loc (base d k s : ℕ) (reg : List ℕ) :=
  (FrontPermutation.word d k s).map (port base ((src d reg).length+(FrontPermutation.gates d k s).length))
def output (base d k s K₁ K₂ pin0 : ℕ) (reg : List ℕ) :=
  (loc base d k s reg).take K₁ ++ List.replicate K₂ pin0

theorem circuit {d k s base U v K₁ K₂ z : ℕ} (mem : Mem) (reg : List ℕ) (uPos : 0<U)
    (hi : InRange U (v:ℤ)) (held : Holds mem reg U (v:ℤ)) (hb : Below base reg)
    (hs : k+s≤2^d) (hv : v≤2^d) (hk : K₁≤FrontPermutation.width d)
    (hzero : z<base) (zero : mem z=0) :
    let G := codeG base d k s reg
    let rs := output base d k s K₁ K₂ z reg
    WF base G ∧ G.length≤FrontPermutation.width d+(2+144*(FrontPermutation.width d)^2)+1 ∧
      Below (base+G.length) rs ∧ rs.map (run mem base G) =
        List.ofFn (Fin.append (natBits K₁ (rot k s v)) (0 : Fin K₂ → ZMod 2)) := by
  let W := FrontPermutation.width d
  obtain ⟨H,B⟩ := WiredScreen.resize_port mem ⟨held,hb⟩ uPos hi W
  have plen : (src d reg).length=W := H.1
  obtain ⟨F,C,R⟩ := FrontPermutation.rotate hs hv
  have WF' : WF (src d reg).length (FrontPermutation.gates d k s) := plen ▸ F
  have init : input mem (src d reg)=inBits W 1 (fun _ => (v:ℤ)) := by
    funext j
    by_cases h : j<W
    · have p : j<(src d reg).length := plen ▸ h
      have val := word_digit H j h
      rw [input,dite_eq_left p,inBits,ite_eq_left (by simpa using h)]
      rw [show (src d reg)[j]=(WiredScreen.resize reg W).getD j 0 from (List.getD_eq_getElem _ _ p).symm,
        val,Nat.mod_eq_of_lt h]
      rfl
    · simp [input,plen,h,inBits]
  have localH : Holds (run (input mem (src d reg)) (src d reg).length (FrontPermutation.gates d k s))
      (FrontPermutation.word d k s) W (rot k s v:ℕ) := by rw [init,plen];exact R
  obtain ⟨res,below⟩ := WiredPhaseGrid.linked_word mem (src d reg) _ _ B WF' localH
  dsimp only
  refine ⟨link_wf _ _ _ B WF',?_,?_,?_⟩
  · unfold codeG; rw [WiredProduct.length,plen]
    exact Nat.add_le_add_right (Nat.add_le_add_left C _) _
  · intro j hj
    rcases List.mem_append.mp hj with l|r
    · exact below j (List.mem_of_mem_take l)
    · have eq := (List.mem_replicate.mp r).2
      omega
  · have hb' := code_bits (run mem base (codeG base d k s reg)) res hk
    rw [output,List.map_append,List.map_replicate,List.ofFn_fin_append]
    apply congrArg₂ List.append hb'
    rw [run_lt _ _ _ hzero,zero]; exact (List.ofFn_const _ _).symm

def k' (inv : Bool) (k s : ℕ) := if inv then s else k
def s' (inv : Bool) (k s : ℕ) := if inv then k else s

/-- Both direction tags write precisely the counted stage word, for every
encoder target x. They use the same layout for every numerical input. -/
theorem permWord {d k s L base U K₁ K₂ z : ℕ} (mem : Mem) (reg : List ℕ) (inv : Bool)
    (x : TgR L s (Fin k)) (hU : 0<U) (hi : InRange U (idx x:ℤ)) (held : Holds mem reg U (idx x:ℤ))
    (hb : Below base reg) (hs : k+s≤2^d) (hv : idx x≤2^d) (hk : K₁≤FrontPermutation.width d)
    (hzero : z<base) (zero : mem z=0) :
    let G := codeG base d (k' inv k s) (s' inv k s) reg
    let rs := output base d (k' inv k s) (s' inv k s) K₁ K₂ z reg
    WF base G ∧ G.length≤FrontPermutation.width d+(2+144*(FrontPermutation.width d)^2)+1 ∧
      Below (base+G.length) rs ∧ rs.map (run mem base G) =
        List.ofFn (permWordC K₁ K₂ (OracleRecords.frontPerm k s) inv x).val := by
  have bound : k' inv k s+s' inv k s≤2^d := by cases inv <;> simp [k',s',Nat.add_comm] at * <;> assumption
  obtain ⟨a,b,c,w⟩ := circuit mem reg hU hi held hb bound hv hk hzero zero (K₂:=K₂)
  refine ⟨a,b,c, w.trans ?_⟩
  unfold permWordC
  change List.ofFn (Fin.append (natBits K₁ _) _) = List.ofFn (Fin.append (codePerm (K₁:=K₁)
    (if inv then (FrontPermutation.perm k s L).symm x else FrontPermutation.perm k s L x)) _)
  rw [FrontPermutation.code]
  cases inv <;> rfl

end LinearQuerySynthesis.RandomSubcubic.RecordWordPerm
