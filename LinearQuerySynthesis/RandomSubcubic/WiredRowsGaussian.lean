import LinearQuerySynthesis.RandomSubcubic.WiredRowsPort
import LinearQuerySynthesis.RandomSubcubic.ComplexWireChain
import LinearQuerySynthesis.RandomSubcubic.WiredScreenResize

/-! Materialise the missing negative imaginary block of the Gaussian
realification. There is z₁ ripple subtraction from z₀ per entry,
not z₁ per output of a matrix product. The other three blocks alias
already available ports. The same port can be transposed for the Gram step. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredRowsGaussian
open SLC Exec ComplexWire ComplexWireChain WiredProduct
set_option maxHeartbeats 1200000

def negs (W base z₀ z₁ : ℕ) (inputs : ℕ → List ℕ) : ℕ → List Gt
  | 0 => []
  | j+1 => negs W base z₀ z₁ inputs j ++
    subG (base+j*(6*W)) (List.replicate W z₀) (inputs j) z₁

def negOut (W base z₀ z₁ : ℕ) (inputs : ℕ → List ℕ) (j : ℕ) :=
  subOut (base+j*(6*W)) (List.replicate W z₀) (inputs j) z₁

theorem neg_length (W base z₀ z₁ : ℕ) (inputs : ℕ → List ℕ) (n : ℕ)
    (h : ∀ j<n,(inputs j).length=W) :
    (negs W base z₀ z₁ inputs n).length=n*(6*W) := by
  induction n with
  | zero => simp [negs]
  | succ n ih =>
    have hlast := h n (by omega)
    rw [negs,List.length_append,ih (fun i hi => h i (by omega)),subG_length _ _ _ _ (by simp [hlast]),hlast]
    ring

theorem neg_spec (W base z₀ z₁ : ℕ) (inputs : ℕ → List ℕ) (n : ℕ)
    (mem : Mem) (z : ℕ → ℤ) (h₀ : z₀<base) (h₁ : z₁<base) (hz : mem z₀=0) (ho : mem z₁=1)
    (hs : ∀ j<n, Holds mem (inputs j) W (z j) ∧ Below base (inputs j)) :
    let gs := negs W base z₀ z₁ inputs n
    WF base gs ∧ ∀ j<n, Holds (SLC.run mem base gs) (negOut W base z₀ z₁ inputs j) W (-(z j)) ∧
      Below (base+gs.length) (negOut W base z₀ z₁ inputs j) := by
  induction n with
  | zero => exact ⟨by intro j hj; simp [negs] at hj,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    let gs := negs W base z₀ z₁ inputs n
    let slot := base+n*(6*W)
    let step := subG slot (List.replicate W z₀) (inputs n) z₁
    let mem' := SLC.run mem base gs
    have hout := hs n (by omega)
    have hsg : gs.length=n*(6*W) := neg_length _ _ _ _ _ _ (fun j hj => (hs j (by omega)).1.1)
    have hsize : base+gs.length=slot := by simp [slot,hsg]
    have hpre : ∀ j<n, Holds mem (inputs j) W (z j) ∧ Below base (inputs j) :=
      fun j hj => hs j (by omega)
    obtain ⟨hwf,old⟩ := ih hpre
    have hb0 : Below slot (List.replicate W z₀) := fun a ha => by
      rw [(List.mem_replicate.mp ha).2]; dsimp [slot];omega
    have h1slot : z₁<slot := by dsimp [slot];omega
    have hb : Below slot (inputs n) := hout.2.mono (by dsimp [slot];omega)
    have h1v : mem' z₁=1 := (run_lt _ _ _ h₁).trans ho
    have h0v : mem' z₀=0 := (run_lt _ _ _ h₀).trans hz
    have hzero : Holds mem' (List.replicate W z₀) W 0 := by
      refine ⟨List.length_replicate,?_⟩
      have hh := numW_replicate mem' z₀ W
      simp [h0v] at hh
      simp [hh]
    have hneg := subG_mod mem' hzero (hout.1.run hout.2 gs) hb0 hb h1slot h1v
    have hbound := subOut_below (k:=slot) (z1:=z₁)
      (as:=List.replicate W z₀) (bs:=inputs n) (by simp [hout.1.1])
    have eh : SLC.run mem base (gs++step) = SLC.run mem' slot step := by rw [run_append,hsize]
    have htotal : base+(gs++step).length = slot+step.length := by rw [List.length_append,←Nat.add_assoc,hsize]
    change WF base (gs++step) ∧ _
    refine ⟨WF_append hwf (hsize ▸ subG_WF hb0 hb h1slot),?_⟩
    intro j hj
    by_cases h : j=n
    · subst j; change Holds (SLC.run mem base (gs++step)) _ W _ ∧ Below (base+(gs++step).length) _
      rw [eh,htotal]; exact ⟨by simpa only [zero_sub,step,slot,negOut] using hneg,hbound⟩
    · obtain ⟨holds,below⟩ := old j (by omega)
      change Holds (SLC.run mem base (gs++step)) _ W _ ∧ Below (base+(gs++step).length) _
      rw [run_append]
      exact ⟨holds.run below step,below.mono (by change base+gs.length ≤ base+(gs++step).length; rw [List.length_append];omega)⟩

variable {s : ℕ}

def imag (s V : ℕ) (ptr : Fin s → Fin s → Fin 2 → List ℕ) (j : ℕ) :=
  if h : j<s*s then
    let p := finProdFinEquiv.symm (⟨j,h⟩ : Fin (s*s))
    WiredScreen.resize (ptr p.1 p.2 1) V
  else []

def gates (s V base z₀ z₁ : ℕ) (ptr : Fin s → Fin s → Fin 2 → List ℕ) :=
  negs V base z₀ z₁ (imag s V ptr) (s*s)

def asWord (s V base z₀ z₁ : ℕ) (ptr : Fin s → Fin s → Fin 2 → List ℕ)
    (i j : Fin (s+s)) : List ℕ :=
  match finSumFinEquiv.symm i,finSumFinEquiv.symm j with
  | Sum.inl x, Sum.inl y | Sum.inr x, Sum.inr y => WiredScreen.resize (ptr x y 0) V
  | Sum.inr x, Sum.inl y => WiredScreen.resize (ptr x y 1) V
  | Sum.inl x, Sum.inr y => negOut V base z₀ z₁ (imag s V ptr) (finProdFinEquiv (x,y))

def port (s V base z₀ z₁ : ℕ) (ptr : Fin s → Fin s → Fin 2 → List ℕ) :
    Port (s+s) (s+s) := fun i j t => (asWord s V base z₀ z₁ ptr i j).getD t 0

theorem to_block (s W V base z₀ z₁ : ℕ) (ptr : Fin s → Fin s → Fin 2 → List ℕ)
    (mem : Mem) (D : QArr s s) (e : ℕ) (z : Fin s → Fin s → Fin 2 → ℤ)
    (hW : 1≤W) (h₀ : z₀<base) (h₁ : z₁<base) (hz : mem z₀=0) (ho : mem z₁=1)
    (hq : ∀ i j, D.get i j = ⟨(z i j 0:ℚ)/2^e,(z i j 1:ℚ)/2^e⟩)
    (hp : ∀ i j a, Holds mem (ptr i j a) W (z i j a) ∧ Below base (ptr i j a) ∧ InRange W (z i j a)) :
    let gs := gates s V base z₀ z₁ ptr
    let P := port s V base z₀ z₁ ptr
    WF base gs ∧ gs.length=s*s*(6*V) ∧ Bounded V (base+gs.length) P ∧
      Reads V (SLC.run mem base gs) P (ComplexWire.block (encode e D.get)) := by
  let gs := gates s V base z₀ z₁ ptr
  let vals := fun (j : ℕ) => if h : j<s*s then
    let a := finProdFinEquiv.symm (⟨j,h⟩ : Fin (s*s))
    z a.1 a.2 1 else 0
  have orig (i j a) := WiredScreen.resize_port mem ⟨(hp i j a).1,(hp i j a).2.1⟩ hW (hp i j a).2.2 V
  have init (j : ℕ) (hj : j<s*s) : Holds mem (imag s V ptr j) V (vals j) ∧ Below base (imag s V ptr j) := by
    simpa only [imag,vals,dite_eq_left hj] using orig _ _ (1:Fin 2)
  obtain ⟨wf,hold⟩ := neg_spec V base z₀ z₁ _ _ mem vals h₀ h₁ hz ho init
  have hlen : gs.length=s*s*(6*V) := neg_length _ _ _ _ _ _ (fun j hj => (init j hj).1.1)
  let G : Gaussian s s := ⟨fun i j => z i j 0, fun i j => z i j 1⟩
  have henc : encode e D.get = G := by
    rw [←encode_decode e G]
    congr 1
    exact funext fun i => funext fun j => hq i j
  have lane (i j : Fin (s+s)) :
      Holds (SLC.run mem base gs) (asWord s V base z₀ z₁ ptr i j) V (ComplexWire.block G i j) ∧
      Below (base+gs.length) (asWord s V base z₀ z₁ ptr i j) := by
    have plain (a b c) := And.intro ((orig a b c).1.run (orig a b c).2 gs)
      ((orig a b c).2.mono (by omega : base ≤ base+gs.length))
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa only [asWord,ComplexWire.block,Equiv.symm_apply_apply,Matrix.submatrix_apply,
          Matrix.fromBlocks,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,G] using plain i j (0:Fin 2)
      | inr j =>
        have hr := hold (finProdFinEquiv (i,j)).val (finProdFinEquiv (i,j)).isLt
        have q : ((-(G.im)) i j) = -z i j 1 := rfl
        simpa only [asWord,ComplexWire.block,Equiv.symm_apply_apply,Matrix.submatrix_apply,
          gs,gates,Matrix.fromBlocks,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Matrix.neg_apply,vals,dite_eq_left (finProdFinEquiv (i,j)).isLt,
          Fin.eta, q,G, (show ((-(fun i j => z i j 1 : Matrix (Fin s) (Fin s) ℤ)) i j) = -z i j 1 from rfl)] using hr
    | inr i =>
      cases j with
      | inl j => simpa only [asWord,ComplexWire.block,Equiv.symm_apply_apply,Matrix.submatrix_apply,
          Matrix.fromBlocks,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,G] using plain i j (1:Fin 2)
      | inr j => simpa only [asWord,ComplexWire.block,Equiv.symm_apply_apply,Matrix.submatrix_apply,
          Matrix.fromBlocks,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,G] using plain i j (0:Fin 2)
  refine ⟨wf,hlen,?_,?_⟩
  · intro i j t ht
    have h := lane i j
    apply h.2
    unfold port
    rw [List.getD_eq_getElem _ _ (by rw [h.1.1];exact ht)]
    exact List.getElem_mem ..
  · intro i j t ht
    rw [henc]
    exact word_digit (lane i j).1 t ht

end LinearQuerySynthesis.RandomSubcubic.WiredRowsGaussian
