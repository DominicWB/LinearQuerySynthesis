import LinearQuerySynthesis.RandomSubcubic.RootPins

/-! Root closure, conditional solely on local stage and leaf circuits and a
public description of the root input port. Uses the identical binary function
as the query theorem on every address, with a single list fixed by the tape. -/
namespace LinearQuerySynthesis.RandomSubcubic.AssembledBit
open SLC OracleRecords WiredChain WiredProduct
variable {C : Config} [NeZero C.Q]

theorem card_pos (C : Config) [NeZero C.Q] (j : ℕ) : 0<card C j := by
  have pos {α : Type} [Enum α] (x : α) : 0<Enum.card α := (Nat.zero_le _).trans_lt (Enum.equiv x).2
  have hQ := NeZero.pos C.Q
  induction j with
  | zero =>
    exact pos (α:=TReg C.d₀ C.L C.K₁ C.K₂ C.Q)
      (Sum.inl ⟨0,C.positive⟩, (((⟨0,C.positive⟩,false),false), ((0,(0,0)),⟨0,hQ⟩)))
  | succ i ih =>
    have hd := dimR_pos C.drop C.positive i
    exact Nat.mul_pos (pos (α:=EncReg (2^C.K) C.L (C.drop (i+1))
      (Fin (dim C i)) (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q))
      (Sum.inl (Sum.inl ⟨0,hd⟩), (((0,(0,⟨0,hd⟩)),(false,((0,(0,0)),⟨0,hQ⟩))),
        (((0,(0,0)),⟨0,hQ⟩),false)))) ih

def Jt (C : Config) := 2*C.J+1
def N (C : Config) := dim C C.J
def R (C : Config) := card C C.J
def A (C : Config) := addrW (Jt C) (N C) (R C)
def K (C : Config) := C.K₁+C.K₂
def D (C : Config) := A C+1
def W (C : Config) := SignedDivision.width (D C)
def front (C : Config) := RawFields.front (K C) (A C) (D C) (N C*R C) (R C) ((Jt C+1)*8)
def field (C : Config) := RawFields.out (K C) (A C) (D C) (N C*R C) (R C) ((Jt C+1)*8)
def origin (C : Config) := K C+A C+(front C).length

theorem caps (C : Config) [NeZero C.Q] :
    0<N C ∧ 0<R C ∧ N C*R C≤2^(D C) ∧ R C≤2^(D C) ∧ (Jt C+1)*8≤2^(D C) := by
  have hn : 0<N C := dimR_pos C.drop C.positive C.J
  have hr : 0<R C := card_pos C C.J
  have ht : 0<(Jt C+1)*8 := by omega
  have hspan := Nat.mul_pos hn hr
  have hd : (((Jt C+1)*8+1)*(N C*R C)) ≤ 2^(D C) :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (show A C≤D C by unfold D; omega))
  have h₁ := Nat.le_mul_of_pos_left (N C*R C) (by omega : 0<(Jt C+1)*8+1)
  have h₂ := Nat.le_mul_of_pos_right ((Jt C+1)*8+1) hspan
  exact ⟨hn,hr,h₁.trans hd,(Nat.le_mul_of_pos_left (R C) hn).trans (h₁.trans hd),by omega⟩

def pins (C : Config) (ps : List (RootPins.Pin (W C))) :=
  ps.map (RootPins.pin (origin C) (field C 1) (field C 3))
def stage (C : Config) (ps : List (RootPins.Pin (W C))) (core : Circuit) :=
  RootPins.headG ++ link (origin C+2) (pins C ps) core.code
def emit (C : Config) (ps : List (RootPins.Pin (W C))) (core : Circuit) :=
  let outs := fun j : Fin (K C) => port (origin C+2) (ps.length+core.code.length) (core.out.getD j 0)
  RawOracleGate.layout (J:=Jt C) (N:=N C) (R:=R C) (d:=D C) (stage C ps core) outs

/-- Raw address and parity-mask linkage depends only on the verified word circuit. -/
theorem raw_of_word (b : Bank C) {k rank : ℕ} (sch : Bilinear.Scheme k rank) (hk : 1<k)
    (X : ArrayAt C C.J) (n : ℕ → ℕ) (st : ℕ → Step) (t : Circuit)
    (enc : ∀ i, WiredChainOracle.State C i → Mem) (adm : ∀ i, WiredChainOracle.State C i → Prop)
    (ps : List (RootPins.Pin (W C))) (len : ps.length=n C.J)
    (checked : CircuitOK (n C.J) (K C) (build n st t C.J) ∧
      (build n st t C.J).code.length=count n (K C) st t C.J ∧
      ∀ x, adm C.J x → evaluate (n C.J) (build n st t C.J) (enc C.J x) =
        List.ofFn (readWord b (engine b (ExactQArr.fastKernel sch hk)) C.J x.1 x.2.1 x.2.2)) :
    (∀ q (hq : q<(Jt C+1)*8) r, r<R C →
      let x : WiredChainOracle.State C C.J := (X,Enum.equiv.symm ⟨q,hq⟩,r)
      adm C.J x ∧ RootPins.code ps q r = enc C.J x) →
    let gs := emit C ps (build n st t C.J)
    WF (K C+A C) gs ∧ gs.length≤count n (K C) st t C.J + ps.length + 7 + W C +
      132*(W C)^2+2*K C+2 ∧
      ∀ a, run (RawFields.memory a) (K C+A C) gs (K C+A C+gs.length-1)=fastBit sch hk b X a := by
  let E := engine b (ExactQArr.fastKernel sch hk)
  intro root
  let core := build n st t C.J
  obtain ⟨cw,cl,cv⟩ := checked
  let ps' := pins C ps
  let b₀ := origin C
  let outs := fun j : Fin (K C) => port (b₀+2) (ps.length+core.code.length) (core.out.getD j 0)
  obtain ⟨hN,hR,hs,hr,hTags⟩ := caps C
  have dec := RawFields.decode (by unfold D; omega : 0<D C) (show A C≤D C by unfold D; omega)
    (Nat.mul_pos hN hR) hR (by omega : 0<(Jt C+1)*8) hs hr hTags (fun _ : Fin (K C+A C) => (0:ZMod 2))
  have f1 : (field C 1).length=W C := dec.2.2.1.1
  have f3 : (field C 3).length=W C := dec.2.2.2.1.1
  have b1 : Below b₀ (field C 1) := RawOracleGate.below _ _ _ _ _ _ _
  have b3 : Below b₀ (field C 3) := RawOracleGate.below _ _ _ _ _ _ _
  have bl : Below (b₀+2) ps' := RootPins.pins b1 b3 f1 f3 ps
  have pl : ps'.length=ps.length := List.length_map _
  have pn := pl.trans len
  have hw : WF ps'.length core.code := pn.symm ▸ cw.wf
  have wf : WF b₀ (stage C ps core) :=
    WF_append (RootPins.headWf _) (link_wf _ _ _ bl hw)
  have sz : (stage C ps core).length=ps.length+core.code.length+3 := by
    simp only [stage,RootPins.headG,List.length_append,List.length_cons,List.length_nil,WiredProduct.length,pins,List.length_map]
    omega
  have outLive (j : Fin (K C)) : outs j<b₀+(stage C ps core).length := by
    rw [sz]
    exact (port_lt _ _ _).trans_le (by omega)
  have word (x : Mem) (q r : ℕ) (hq : q<(Jt C+1)*8) (hr' : r<R C)
      (ht' : Holds x (field C 1) (W C) (q:ℤ)) (hr'' : Holds x (field C 3) (W C) (r:ℤ)) (j : Fin (K C)) :
      run x b₀ (stage C ps core) (outs j) = readWord b E C.J X (Enum.equiv.symm ⟨q,hq⟩) r j := by
    let u : WiredChainOracle.State C C.J := (X,Enum.equiv.symm ⟨q,hq⟩,r)
    obtain ⟨ha,he⟩ := root q hq r hr'
    have eq := cv u ha
    have oj : j.val<core.out.length := by rw [show core.out.length=K C from cw.width]; exact j.isLt
    have bit := congrArg (fun v : List (ZMod 2) => v[j.val]?) eq
    change (List.map (run (enc C.J u) (n C.J) core.code) core.out)[j.val]? = _ at bit
    have hj : j.val<C.K₁+C.K₂ := j.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem oj,Option.map_some,List.getElem?_ofFn,
      dite_eq_left hj,Option.some.injEq] at bit
    have feed := RootPins.input_code b1 b3 ps x q r ht' hr''
    change input (run x b₀ RootPins.headG) ps' = _ at feed
    change run x b₀ (RootPins.headG++link (b₀+2) ps' core.code) (port (b₀+2) (ps.length+core.code.length) _) = _
    rw [run_append,←pl,show RootPins.headG.length=2 by rfl,link_spec _ _ _ _ bl hw,feed,he,pn]
    rw [List.getD_eq_getElem _ _ oj]
    exact bit
  have S := RawOracleGate.compile (by unfold D; omega : 0<D C) (show A C≤D C by unfold D; omega)
    hN hR hs hr hTags (readWord b E C.J X) (stage C ps core) outs wf outLive word
  refine ⟨S.1,?_,S.2.2⟩
  have h := S.2.1
  change (emit C ps core).length≤(stage C ps core).length+4+W C+132*(W C)^2+2*K C+2 at h
  change core.code.length=count n (K C) st t C.J at cl
  rw [sz,cl] at h
  change (emit C ps core).length≤_
  omega


theorem raw (b : Bank C) {k rank : ℕ} (sch : Bilinear.Scheme k rank) (hk : 1<k)
    (X : ArrayAt C C.J) (n : ℕ → ℕ) (st : ℕ → Step) (t : Circuit)
    (enc : ∀ i, WiredChainOracle.State C i → Mem) (adm : ∀ i, WiredChainOracle.State C i → Prop)
    (ps : List (RootPins.Pin (W C))) (len : ps.length=n C.J)
    (ht : CircuitOK (n 0) (K C) t) (steps : ∀ i<C.J, StepOK (n (i+1)) (n i) (K C) (st i)) :
    let E := engine b (ExactQArr.fastKernel sch hk)
    (∀ x, adm 0 x → evaluate (n 0) t (enc 0 x)=List.ofFn (WiredChainOracle.leaf b E x)) →
    (∀ i<C.J, WiredChainOracle.Local b E i n (st i) enc adm) →
    (∀ q (hq : q<(Jt C+1)*8) r, r<R C →
      let x : WiredChainOracle.State C C.J := (X,Enum.equiv.symm ⟨q,hq⟩,r)
      adm C.J x ∧ RootPins.code ps q r = enc C.J x) →
    let gs := emit C ps (build n st t C.J)
    WF (K C+A C) gs ∧ gs.length≤count n (K C) st t C.J + ps.length + 7 + W C +
      132*(W C)^2+2*K C+2 ∧
      ∀ a, run (RawFields.memory a) (K C+A C) gs (K C+A C+gs.length-1)=fastBit sch hk b X a := by
  dsimp only
  intro leaf localStep root
  apply raw_of_word b sch hk X n st t enc adm ps len _ root
  exact WiredChainOracle.finite b _ n st t enc adm ht steps leaf localStep

end LinearQuerySynthesis.RandomSubcubic.AssembledBit
