import LinearQuerySynthesis.RandomSubcubic.RecordRoot
/-! Read a canonical state at opin level and reassemble a child from the
live output wires of another. Repeated or aliased source/constant pins
are allowed. A claim about arithmetic here is only a representation claim. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot
open SLC WiredProduct OracleRecords ComplexWireChain ComplexFeedbackInput

def num {d W e : ℕ} (s : Slot d W e) : ℕ := Enum.equiv s

def idx {d W e m : ℕ} (f : Fin m → Slot d W e) (n : ℕ) :=
  if h : n<m then num (f ⟨n,h⟩) else 0

def word {d W e m : ℕ} (f : Fin m → Slot d W e) := WiredScreen.wordPins m (idx f)

theorem word_read {d W e m : ℕ} (X : Exec.QArr d d) (q v : ℕ) (f : Fin m → Slot d W e)
    (a : ℤ) (h : ∀ t, cell X q v (f t)=digit m a t) :
    Holds (memory W e X q v) (word f) m a ∧ Below (cap d W e) (word f) := by
  refine ⟨WiredScreen.holds_of_digits _ _ _ _ ?_,WiredScreen.wordPins_below _ ?_⟩
  · intro t ht
    simp only [idx,dite_eq_left ht,num,location]
    exact h ⟨t,ht⟩
  · intro t ht
    simp only [idx,dite_eq_left ht]
    exact (Enum.equiv _).isLt

def matrix (d W e : ℕ) : ArrayPins d :=
  fun i j k => word (valSlot (W:=W) (e:=e) i j k)

theorem matrix_read {d W e : ℕ} (X : Exec.QArr d d) (q v : ℕ)
    (fit : StageWidths.Fits e 2 X.get) :
    ArrayAtPins (e+4) (cap d W e) e 2 X (matrix d W e) (memory W e X q v) := by
  refine ⟨by omega,fit,?_⟩
  intro i j k
  let a := DyadicM10b.word e (coordQ (X.get i j) k)
  have H := word_read X q v (valSlot (W:=W) (e:=e) i j k) a (fun _ => rfl)
  exact ⟨H.1,H.2,ComplexFeedbackNumerics.signed fit (by omega) i j k⟩

theorem fields {d W e : ℕ} (X : Exec.QArr d d) (q v : ℕ) :
    let x := memory W e X q v
    x (num (z d W e))=0 ∧ x (num (o d W e))=1 ∧
    (Holds x (word (@tag d W e)) W (q:ℤ) ∧ Below (cap d W e) (word (@tag d W e))) ∧
    (Holds x (word (@reg d W e)) W (v:ℤ) ∧ Below (cap d W e) (word (@reg d W e))) :=
  ⟨location X q v _,location X q v _,word_read X q v _ _ (fun _ => rfl),
    word_read X q v _ _ (fun _ => rfl)⟩

def plug {d W e : ℕ} (zpin opin : ℕ) (t r : List ℕ) (P : ArrayPins d) : Slot d W e → ℕ
  | .inl b => if b then opin else zpin
  | .inr (.inl j) => t.getD j 0
  | .inr (.inr (.inl j)) => r.getD j 0
  | .inr (.inr (.inr (i,j,k,l))) => (P i j k).getD l 0

private theorem liveDigit {base m : ℕ} {x : Mem} {v : ℤ} {ts : List ℕ} (h : Holds x ts m v)
    (bound : Below base ts) (j : Fin m) : ts.getD j 0<base := by
  have hj : j.val<ts.length := h.1.symm ▸ j.isLt
  rw [List.getD_eq_getElem _ _ hj]; exact bound _ (List.getElem_mem hj)

/-- Child layout can be fed by `WiredScreenStep.output` (or any layout
certified by `ArrayAtPins`); no materialisation of the numerical value or
table of child states is involved. -/
theorem replug {d W e : ℕ} (X : Exec.QArr d d) (q v : ℕ) (src : Mem) (base zpin opin : ℕ)
    (t r : List ℕ) (P : ArrayPins d) (hz : zpin<base) (ho : opin<base)
    (h₀ : src zpin=0) (h₁ : src opin=1) (ht : Holds src t W (q:ℤ))
    (hr : Holds src r W (v:ℤ)) (bt : Below base t) (br : Below base r)
    (a : ArrayAtPins (e+4) base e 2 X P src) :
    let ps := slots (plug (W:=W) (e:=e) zpin opin t r P)
    ps.length=cap d W e ∧ Below base ps ∧ input src ps=memory W e X q v := by
  let f := plug (W:=W) (e:=e) zpin opin t r P
  have each (s : Slot d W e) : f s<base ∧ src (f s)=cell X q v s := by
    rcases s with b|j|l|⟨i,j,k,l⟩
    · cases b
      · exact ⟨hz,h₀⟩
      · exact ⟨ho,h₁⟩
    · exact ⟨liveDigit ht bt j,word_digit ht _ j.isLt⟩
    · exact ⟨liveDigit hr br l,word_digit hr _ l.isLt⟩
    · obtain ⟨aa,bb,_⟩ := a.words i j k
      exact ⟨liveDigit aa bb l,word_digit aa _ l.isLt⟩
  change (slots f).length=_ ∧ Below _ (slots f) ∧ input _ (slots f)=_
  refine ⟨List.length_ofFn,?_,?_⟩
  · intro j hj
    obtain ⟨k,_,rfl⟩ := List.mem_ofFn.mp hj
    exact (each _).1
  · funext j
    by_cases hj : j<cap d W e
    · simp only [input,slots,List.length_ofFn,dite_eq_left hj,List.getElem_ofFn,memory]
      exact (each _).2
    · have no : ¬j<(slots f).length := by rwa [show (slots f).length=cap d W e from List.length_ofFn]
      simp only [input,memory,dite_eq_right hj,dite_eq_right no]

end LinearQuerySynthesis.RandomSubcubic.RecordRoot
