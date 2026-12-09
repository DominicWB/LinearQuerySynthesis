import LinearQuerySynthesis.RandomSubcubic.WiredChain
import LinearQuerySynthesis.RandomSubcubic.WiredProductCost
import LinearQuerySynthesis.RandomSubcubic.WiredChoiceEmit

/-! Counted emission for the one-child chain. Relocating a child is charged
again at each ancestor; the gate count remains additive. The inputs are
counted local gate and pin generators, not precomputed answers. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredChainEmit
open SLC Exec Gen WiredProduct WiredChain
set_option maxHeartbeats 1000000

def prependC : List Gt → List Gt → Cnt (List Gt)
  | [], tail => pure tail
  | g::gs, tail => do
    let t ← prependC gs tail
    (⟨g::t,1⟩ : Cnt _)

theorem prepend_spec (a b : List Gt) :
    (prependC a b).val = a++b ∧ (prependC a b).cost=a.length := by
  induction a with
  | nil => simp [prependC]
  | cons g gs ih => simp [prependC,ih.1,ih.2]

def nodeC (n : ℕ) (s : Step) (c : Circuit) : Cnt Circuit := do
  let g ← lenC s.code
  let b ← addN n g
  let m ← lenC s.child
  let u ← lenC c.code
  let span ← addN m u
  let h ← addN span 1
  let k ← addN b h
  let ps ← portsC b span c.out
  let mx ← WiredChoiceEmit.mux s.flag k s.answer ps
  let body ← linkC b s.child c.code mx.gs
  let gs ← prependC s.code body
  pure ⟨gs,mx.out⟩

def overhead (Z g m u w : ℕ) : ℕ :=
  (g+m+u+4)*cB Z + w*(2*cB Z+1) + w*(3*cB Z) + u*(2*cB Z+1) + 2*m + g

theorem nodeC_spec {Z n m w : ℕ} {s : Step} {c : Circuit} (hs : StepOK n m w s)
    (hc : CircuitOK m w c) (hz : 3<2^Z) (fit : n+(node n s c).code.length<2^Z) :
    (nodeC n s c).val=node n s c ∧
    (nodeC n s c).cost≤overhead Z s.code.length m c.code.length w := by
  rw [(node_layout hs hc).2] at fit
  let b := n+s.code.length
  let d := s.child.length+c.code.length
  let k := b+(d+1)
  let ys := c.out.map (port b d)
  have hb : b<2^Z := by dsimp [b]; omega
  have hd : d<2^Z := by dsimp [d]; rw [hs.next]; omega
  have hk : k+3*s.answer.length≤2^Z := by dsimp [k,b,d]; rw [hs.next,hs.width]; omega
  have hy : s.answer.length=ys.length := by simp [ys,hs.width,hc.width]
  let mx := WiredChoiceEmit.mux s.flag k s.answer ys
  have M := WiredChoiceEmit.mux_val s.flag k s.answer ys hy
  have mc := WiredChoiceEmit.mux_cost hz s.flag k s.answer ys hy hk
  have W : WF s.child.length c.code := hs.next.symm ▸ hc.wf
  obtain ⟨V,C⟩ := linkC_spec hb s.child c.code mx.val.gs W hd.le
  have pc := portsC_cost hb hd c.out (hc.live.mono (by simpa only [d,hs.next] using hd.le))
  have h₁ := lenC_cost_le (by omega : s.code.length<2^Z)
  have h₂ := lenC_cost_le (by rw [hs.next]; omega : s.child.length<2^Z)
  have h₃ := lenC_cost_le (by omega : c.code.length<2^Z)
  have a₁ := cN_le_cB (by omega : n<2^Z) (by omega : s.code.length<2^Z)
  have a₂ := cN_le_cB (by rw [hs.next]; omega : s.child.length<2^Z) (by omega : c.code.length<2^Z)
  have a₃ := cN_le_cB hd (by omega : 1<2^Z)
  have a₄ := cN_le_cB hb (by dsimp [d]; rw [hs.next]; omega : d+1<2^Z)
  have kEq : b+(link b s.child c.code).length=k := by simp only [WiredProduct.length,k,d]
  constructor
  · simp only [nodeC,val_bind,lenC_val,addN_val,portsC_val,val_pure]
    change (⟨(prependC s.code (linkC b s.child c.code mx.val.gs).val).val,mx.val.out⟩ : Circuit)=_
    rw [(prepend_spec ..).1,V]
    change (_ : Circuit) = ⟨s.code++(link b s.child c.code++muxW (b+(link b s.child c.code).length) s.flag s.answer ys),muxOut (b+(link b s.child c.code).length) s.answer ys⟩
    rw [kEq]
    change mx.val = _ at M
    rw [M]
  · simp only [nodeC,cost_bind,lenC_val,addN_val,addN_cost,portsC_val,cost_pure,Nat.add_zero]
    change _+(cN n s.code.length+(_+(_+(cN s.child.length c.code.length+(cN d 1+(cN b (d+1)+((portsC b d c.out).cost+(mx.cost+((linkC b s.child c.code mx.val.gs).cost + (prependC s.code _).cost))))))))) ≤ _
    rw [(prepend_spec ..).2]
    change mx.cost≤_ at mc
    rw [hs.width] at mc
    rw [hc.width] at pc
    rw [hs.next] at C h₂
    simp only [overhead,Nat.add_mul]
    omega

/-- Local generators are invoked exactly once per public stage, never once
per possible history. Linking below a parent does traverse the child list. -/
def compile (n : ℕ → ℕ) (gen : ℕ → Cnt Step) (t : Cnt Circuit) : ℕ → Cnt Circuit
  | 0 => t
  | i+1 => do
    let s ← gen i
    let c ← compile n gen t i
    nodeC (n (i+1)) s c

def charge (Z w : ℕ) (n : ℕ → ℕ) (gen : ℕ → Cnt Step) (t : Cnt Circuit) : ℕ → ℕ
  | 0 => t.cost
  | i+1 => (gen i).cost + charge Z w n gen t i +
    overhead Z (gen i).val.code.length (n i) (count n w (fun j => (gen j).val) t.val i) w

theorem compile_spec {Z w J : ℕ} (n : ℕ → ℕ) (gen : ℕ → Cnt Step) (t : Cnt Circuit)
    (hz : 3<2^Z) (ht : CircuitOK (n 0) w t.val)
    (hs : ∀ i<J, StepOK (n (i+1)) (n i) w (gen i).val)
    (fit : ∀ i≤J, n i+count n w (fun j => (gen j).val) t.val i<2^Z) :
    (compile n gen t J).val=build n (fun j => (gen j).val) t.val J ∧
    CircuitOK (n J) w (compile n gen t J).val ∧
    (compile n gen t J).val.code.length=count n w (fun j => (gen j).val) t.val J ∧
    (compile n gen t J).cost≤charge Z w n gen t J := by
  induction J with
  | zero => exact ⟨rfl,ht,rfl,le_rfl⟩
  | succ i ih =>
    obtain ⟨hv,hw,hl,hc⟩ := ih (fun i' hi' => hs i' (by omega)) (fun i' hi' => fit i' (by omega))
    have S := hs i (by omega)
    obtain ⟨nw,nl⟩ := node_layout S hw
    have nlen : (node (n (i+1)) (gen i).val (compile n gen t i).val).code.length =
        count n w (fun j => (gen j).val) t.val (i+1) := by rw [nl,hl]; rfl
    obtain ⟨nv,nc⟩ := nodeC_spec S hw hz (by rw [nlen]; exact fit (i+1) le_rfl)
    simp only [compile,val_bind,cost_bind,nv]
    refine ⟨?_,nw,nlen,?_⟩
    · rw [hv]; rfl
    · rw [hl] at nc
      simp only [charge]; omega

def write (Z : ℕ) (n : ℕ → ℕ) (gen : ℕ → Cnt Step) (t : Cnt Circuit) (J : ℕ) : Cnt (List Bool) := do
  let c ← compile n gen t J
  ProductSerial.emit Z c.code

/-- A fixed-width bitstring with decodable operands for the same circuit as
`WiredChainOracle.finite`; only the public local generators are parameters. -/
theorem serialises {Z w J : ℕ} (n : ℕ → ℕ) (gen : ℕ → Cnt Step) (t : Cnt Circuit)
    (hz : 3<2^Z) (ht : CircuitOK (n 0) w t.val)
    (hs : ∀ i<J, StepOK (n (i+1)) (n i) w (gen i).val)
    (fit : ∀ i≤J, n i+count n w (fun j => (gen j).val) t.val i<2^Z) :
    let G := count n w (fun j => (gen j).val) t.val J
    let F := write Z n gen t J
    ProductSerial.parse Z G F.val=((build n (fun j => (gen j).val) t.val J).code,[]) ∧
    F.val.length=G*(3+2*Z) ∧ F.cost≤charge Z w n gen t J+G*ProductSerial.gateCharge Z := by
  dsimp only
  obtain ⟨hv,hw,hl,hc⟩ := compile_spec n gen t hz ht hs fit
  let c := (compile n gen t J).val
  have top : n J+c.code.length<2^Z := by rw [show c.code.length=_ from hl]; exact fit J le_rfl
  have good (g : Gt) (hg : g∈c.code) : g.Reads (2^Z) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hg
    have wh := hw.wf i hi
    change c.code[i].Reads (n J+i) at wh
    generalize eq : c.code[i] = a at *
    cases a <;> simp only [Gt.Reads] at * <;> omega
  obtain ⟨p,l,cost⟩ := ProductSerial.serialises Z c.code (by omega) good
  change c.code.length=_ at hl
  rw [hl] at p l cost
  simp only [write,val_bind,cost_bind]
  refine ⟨p.trans ?_,l,Nat.add_le_add hc cost⟩
  change c=_ at hv
  rw [hv]

end LinearQuerySynthesis.RandomSubcubic.WiredChainEmit
