import LinearQuerySynthesis.RandomSubcubic.ParityAnswer
import LinearQuerySynthesis.RandomSubcubic.ComplexWireChain

/-! An address-independent word circuit, installed on the actual tag and register
wires, gives a raw one-bit oracle circuit. Out-of-range tags require no payload
contract. The original parity mask is never included in the local contract. -/
namespace LinearQuerySynthesis.RandomSubcubic.RawOracleGate
open SLC OracleRecords RawFields
abbrev Mem := ℕ → ZMod 2

theorem below (K A d span R tags t : ℕ) :
    Below (K+A+(front K A d span R tags).length) (out K A d span R tags t) := by
  intro y hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  have h := WiredProduct.port_lt (K+A+1) (SignedDivision.width d+(AddressKernel.gates d span R tags).length) j
  simp only [front,List.length_cons,WiredProduct.length,pins,List.length_ofFn]
  omega

def mask (K : ℕ) (j : Fin K) := j.val

def layout {J K N R d : ℕ} (body : List Gt) (words : Fin K → ℕ) :=
  let A := addrW J N R
  let F := front K A d (N*R) R ((J+1)*8)
  let b := K+A+F.length
  let flag := (out K A d (N*R) R ((J+1)*8) 4).getD 0 0
  F ++ (body ++ ParityAnswer.finish (b+body.length) flag words (mask K))

theorem compile {J K N R d : ℕ} (hd : 0<d) (hA : addrW J N R ≤ d)
    (hN : 0<N) (hR : 0<R) (hspan : N*R≤2^d) (hr : R≤2^d) (ht : (J+1)*8≤2^d)
    (Wrd : Fin (J+1) × Fin 8 → ℕ → Fin K → ZMod 2)
    (body : List Gt) (words : Fin K → ℕ) :
    let A := addrW J N R
    let tags := (J+1)*8
    let W := SignedDivision.width d
    let F := front K A d (N*R) R tags
    let b := K+A+F.length
    let field := out K A d (N*R) R tags
    WF b body → (∀ j, words j<b+body.length) →
    (∀ (x : Mem) (q r : ℕ) (hq : q<tags), r<R →
      Holds x (field 1) W (q:ℤ) → Holds x (field 3) W (r:ℤ) →
      ∀ j, run x b body (words j) = Wrd (Enum.equiv.symm ⟨q,hq⟩) r j) →
    let G := layout (J:=J) (N:=N) (R:=R) (d:=d) body words
    WF (K+A) G ∧ G.length≤body.length+4+W+132*W^2+2*K+2 ∧
      ∀ a, run (memory a) (K+A) G (K+A+G.length-1) = oracleN J K N R Wrd a := by
  let A := addrW J N R
  let tags := (J+1)*8
  let W := SignedDivision.width d
  let F := front K A d (N*R) R tags
  let b := K+A+F.length
  let field := out K A d (N*R) R tags
  let flag := (field 4).getD 0 0
  let gs := ParityAnswer.finish (b+body.length) flag words (mask K)
  change WF b body → _ → _ → WF (K+A) (F++(body++gs)) ∧ _ ∧ _
  intro wf wp payload
  have hp : 0<W := by dsimp [W,SignedDivision.width]; omega
  have dec (a : Fin (K+A) → ZMod 2) := RawFields.decode hd hA (Nat.mul_pos hN hR) hR
    (by dsimp [tags]; omega : 0<tags) hspan hr ht a
  have zero := dec (fun _ => 0)
  have flen : (field 4).length=W := zero.2.2.2.2.1
  have fi : 0<(field 4).length := flen ▸ hp
  have hf : flag<b := by
    unfold flag
    rw [List.getD_eq_getElem _ _ fi]
    exact below _ _ _ _ _ _ 4 _ (List.getElem_mem fi)
  have hf' : flag<b+body.length := by omega
  have hm (j : Fin K) : mask K j < b+body.length := by dsimp [mask,b]; omega
  have finlen : gs.length=2*K+2 := ParityAnswer.count _ _ _ _
  refine ⟨WF_append zero.1 (WF_append wf (ParityAnswer.spec _ _ _ _ (fun _ => 0) hf' wp hm).1),?_,?_⟩
  · have hh : F.length≤4+W+132*W^2 := zero.2.1
    change (F++(body++gs)).length≤body.length+4+W+132*W^2+2*K+2
    simp only [List.length_append,finlen]
    omega
  · intro a
    let x := run (memory a) (K+A) F
    let y := run x b body
    have D := dec a
    have fval := ComplexWireChain.word_digit D.2.2.2.2 0 hp
    change x flag = _ at fval
    have ready : y flag = if value a / (N*R)<tags then 1 else 0 := by
      change run x b body flag=_
      rw [run_lt _ _ _ hf,fval]
      change ComplexWireChain.digit W (if value a/(N*R)<tags then 1 else 0) 0 = _
      split
      · unfold ComplexWireChain.digit
        rw [Int.emod_eq_of_lt (by decide : (0:ℤ)≤1) (one_lt_pow₀ (by norm_num : (1:ℤ)<2) (by omega : W≠0))]
        decide
      · simp [ComplexWireChain.digit]
    have keep (j : Fin K) : y (mask K j) = a (Fin.castAdd A j) := by
      change run (run (memory a) (K+A) F) b body j.val = _
      rw [run_lt _ _ _ (by dsimp [b]; omega),run_lt _ _ _ (by omega)]
      change (if hj : j.val<K+A then a ⟨j.val,hj⟩ else 0) = _
      rw [dite_eq_left (show j.val<K+A by omega)]
      rfl
    have pp (h : value a/(N*R)<tags) (j : Fin K) := payload x _ _ h (Nat.mod_lt _ hR) D.2.2.1 D.2.2.2.1 j
    have ans := ParityAnswer.raw Wrd a (b+body.length) flag words (mask K) y hf' wp hm ready keep pp
    change run (memory a) (K+A) (F++(body++gs)) (K+A+(F++(body++gs)).length-1)=_
    rw [run_append,run_append]
    change run y (b+body.length) gs _ = _
    convert ans using 2
    simp only [List.length_append,finlen,b]
    omega

end LinearQuerySynthesis.RandomSubcubic.RawOracleGate
