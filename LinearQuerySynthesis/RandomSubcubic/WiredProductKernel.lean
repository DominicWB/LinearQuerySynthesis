import LinearQuerySynthesis.RandomSubcubic.WiredProductCost

/-! The actual signed fast matrix multiplication, as a Boolean subcircuit
of a larger register with arbitrary incoming wire locations and contents.
Public bilinear coefficients, input pin addresses and exponents are parameters;
the module itself is constructed, including denominator removal. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredProduct
open SLC Exec Gen Bilinear BilinearEmit BooleanLower ExactProduct IndexCost

variable {k r : ℕ}

abbrev localWidth (q : Scheme k r) (h C w s : ℕ) := SignedDivision.width (divideBits q C w s h)
abbrev regs (k h : ℕ) := 2*cells k h

def localOutputs (q : Scheme k r) (h C w s : ℕ) (i j : Digits k h) : List ℕ :=
  let n := regs k h
  let es := program q h n w C s (contiguous k h 0) (contiguous k h (cells k h))
  wout (localWidth q h C w s) n (letsProg n es) (letsReg n es (n+count k r h+xy k h i j))

/-- The composable gate-list constructor. The suffix is already constructed;
no parent circuit prefix is scanned when a new call is appended there. -/
def kernel (q : Scheme k r) (hk : 0<k) (hr : 0<r) (h C w s b : ℕ)
    (pins : List ℕ) (tail : List Gt := []) : Cnt (List Gt) := do
  let g ← ProductSetup.compiler q hk hr C h w s
  linkC b pins g tail

private theorem raw (q : Scheme k r) (cert : TensorCertificate q)
    (hk : 0<k) (hr : 0<r) (h C m w s : ℕ) (hc : CoeffBound q C m) (hm : 1≤m)
    (hs : m≤2^s) (v : ℕ → ℤ) (hv : ∀ j<regs k h,(v j).natAbs≤2^w) :
    let g := (ProductSetup.compiler q hk hr C h w s).val
    let W := localWidth q h C w s
    let n := regs k h
    WF (n*W) g ∧ ∀ i j, Holds (run (inBits W n v) (n*W) g) (localOutputs q h C w s i j) W
       (mul k h (fun a z => v (contiguous k h 0 a z)) (fun a z => v (contiguous k h (cells k h) a z)) i j) := by
  let L := cells k h
  have ha : Smaller (contiguous k h 0) (2*L) := fun i j => by
    have hh := xy_lt k h i j; unfold contiguous; dsimp [L]; omega
  have hb : Smaller (contiguous k h L) (2*L) := fun i j => by
    have hh := xy_lt k h i j; unfold contiguous; dsimp [L] at *; omega
  have ht := ExactProduct.circuit q cert h (2*L) w C m s hc hm hs _ _ ha hb v hv
  dsimp only
  rw [ProductSetup.compiler_value]
  exact ⟨ht.1,ht.2.2⟩

/-- A single list whose gates may follow an arbitrary computation.
The address equation is needed only on *its inputs*. Nothing is assumed about
later wires, and the returned addresses are proved live for the next call. -/
theorem kernel_spec (q : Scheme k r) (cert : TensorCertificate q)
    (hk : 0<k) (hr : 0<r) (h C m w s b : ℕ) (hc : CoeffBound q C m) (hm : 1≤m)
    (hs : m≤2^s) (v : ℕ → ℤ) (hv : ∀ j<regs k h,(v j).natAbs≤2^w)
    (mem : Mem) (pins : List ℕ) (hp : Below b pins)
    (len : pins.length=regs k h*localWidth q h C w s)
    (read : ∀ j (hj : j<pins.length),mem pins[j]=inBits (localWidth q h C w s) (regs k h) v j) :
    let W := localWidth q h C w s
    let g := (ProductSetup.compiler q hk hr C h w s).val
    let emitted := (kernel q hk hr h C w s b pins).val
    WF b emitted ∧ emitted.length=pins.length+g.length+1 ∧
      ∀ i j, let outputs := (localOutputs q h C w s i j).map (port b (pins.length+g.length))
             Below (b+emitted.length) outputs ∧ Holds (run mem b emitted) outputs W
              (mul k h (fun a z => v (contiguous k h 0 a z))
                (fun a z => v (contiguous k h (cells k h) a z)) i j) := by
  let W := localWidth q h C w s
  let n := regs k h
  let g := (ProductSetup.compiler q hk hr C h w s).val
  obtain ⟨wf,val⟩ := raw q cert hk hr h C m w s hc hm hs v hv
  have wf' : WF pins.length g := len ▸ wf
  have same : input mem pins = inBits W n v := by
    funext j
    by_cases hj : j<pins.length
    · simpa only [input,dite_eq_left hj] using read j hj
    · simp [input,hj,inBits,show ¬j < n*W by rwa [←len]]
  let Z := (b+pins.length+g.length).size
  have hZ : b+pins.length+g.length < 2^Z := Nat.lt_size_self _
  have hb : b<2^Z := by omega
  have hM : pins.length+g.length≤2^Z := by omega
  have emitted : (kernel q hk hr h C w s b pins).val = link b pins g := by
    exact (linkC_spec hb pins g [] wf' hM).1.trans (List.append_nil _)
  dsimp only
  rw [emitted]
  refine ⟨link_wf b pins g hp wf',length ..,?_⟩
  intro i j
  constructor
  · intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    rw [length]
    have := port_lt b (pins.length+g.length) x
    omega
  · obtain ⟨h₁,h₂⟩ := val i j
    refine ⟨by simpa using h₁,?_⟩
    rw [port_word b pins g mem hp wf',same,len]
    exact h₂

/-- Identifier computation in addition to kernel construction, with a bound
that does not multiply the product size by the number of pins. The caller
pays separately for *producing* its list of earlier pin addresses. -/
theorem kernel_cost (q : Scheme k r) (cert : TensorCertificate q)
    (hk : 0<k) (hr : 0<r) (h C m w s b Z : ℕ)
    (hc : CoeffBound q C m) (hm : 1≤m) (hs : m≤2^s)
    (pins : List ℕ) (len : pins.length=regs k h*localWidth q h C w s)
    (tail : List Gt) (hb : b<2^Z) :
    let P := ProductSetup.compiler q hk hr C h w s
    pins.length+P.val.length≤2^Z →
      (kernel q hk hr h C w s b pins tail).cost ≤
        P.cost + (P.val.length*(2*cB Z+1)+2*pins.length) := by
  intro P fit
  obtain ⟨wf,_⟩ := raw q cert hk hr h C m w s hc hm hs (fun _ => 0) (by simp)
  have wf' : WF pins.length P.val := len ▸ wf
  exact Nat.add_le_add_left (linkC_spec hb pins _ tail wf' fit).2 P.cost

end LinearQuerySynthesis.RandomSubcubic.WiredProduct
