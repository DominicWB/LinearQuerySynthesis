import LinearQuerySynthesis.RandomSubcubic.IndexCost

/-! The bounded-step descriptor generator refers to exactly the wires and
coefficients of the list used by the product circuit.  The assertion is
about each requested operand, not just the destination of the line. -/
namespace LinearQuerySynthesis.RandomSubcubic.IndexCost
open Bilinear BilinearEmit Exec Gen

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

private theorem left_at (k : ℕ) (hk : 0 < k) (h origin pos : ℕ)
    (hp : pos < cells k h) (i j : Fin k) :
    leftVal origin k (k^h) (pos/k^h) (pos%k^h) i j =
      contiguous k (h+1) origin (i,(xyInv k hk h pos).1) (j,(xyInv k hk h pos).2) := by
  obtain ⟨hu,hv⟩ := coordinates k hk h pos hp
  change origin + ((i.val*k^h+pos/k^h)*(k*k^h)+(j.val*k^h+pos%k^h)) =
    origin + ((i.val*k^h+idx k h (xyInv k hk h pos).1)*k^(h+1)+
      (j.val*k^h+idx k h (xyInv k hk h pos).2))
  rw [hu,hv,pow_succ,Nat.mul_comm k (k^h)]

private theorem right_at (k r : ℕ) (hk : 0 < k) (h base pos : ℕ)
    (hp : pos < cells k (h+1)) (term : Fin r) :
    let s := k^h
    let f := k^(h+1)
    let l := stride k r h
    let uv := xyInv k hk (h+1) pos
    rightVal base l.forms l.childLen l.childOut term.val s
      ((pos/f)%s) ((pos%f)%s) =
      outWire k r h (childBase k r h base term.val) uv.1.2 uv.2.2 := by
  have hrow : pos/k^(h+1) < k^(h+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr hp
  have hcol := Nat.mod_lt pos (Nat.pow_pos hk (n := h+1))
  have ru := (inv_split k hk h _ hrow).2
  have cv := (inv_split k hk h _ hcol).2
  change rightVal base _ _ _ _ _ _ _ =
    outBase k r h (childBase k r h base term.val) +
      (idx k h (unidx k hk (h+1) (pos/k^(h+1))).2 * k^h +
       idx k h (unidx k hk (h+1) (pos%k^(h+1))).2)
  rw [ru,cv,outBase_shift k r h (childBase k r h base term.val)]
  rfl

/-- On every legal operand request the bit-cost instrumented routine returns
the coefficient and predecessor of the reference instruction selector. The
root operands can start at arbitrary contiguous positions. -/
theorem field_reads {k r : ℕ} (q : Scheme k r) (hk : 0 < k)
    (i j : Fin k) (t : Fin r) (second : Bool) (h : ℕ) (z : Loc)
    (hx : z.x < count k r h) :
    reads i j t second
      (field k i.val j.val t.val second (asCoefs q) (table k r h) z).out.val
      (select q hk h z.base (contiguous k h z.left) (contiguous k h z.right) z.x hx).line.op := by
  induction h generalizing z with
  | zero =>
    change (⟨0,if second then z.right else z.left,0⟩ : Field) =
      ⟨0,if second then z.right + 0 else z.left + 0,0⟩
    simp
  | succ h ih =>
    let l := stride k r h
    have hs : 0 < cells k h := Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos hk)
    have hpair : 0 < 2*cells k h := by omega
    rw [table,select]
    by_cases hp : z.x < 2*r*cells k h
    · rw [dite_eq_left hp, field_form _ _ _ _ _ _ _ _ _ hp]
      have ht : z.x/(2*cells k h) < r := (Nat.div_lt_iff_lt_mul hpair).mpr
        (by simpa only [Nat.mul_assoc,Nat.mul_comm r 2,Nat.mul_left_comm] using hp)
      have hrem := Nat.mod_lt z.x hpair
      by_cases hl : z.x%(2*cells k h) < cells k h
      · simp only [stride,hl,ite_true,selectForm,dite_eq_left,reads]
        refine ⟨True.intro, ?_⟩
        simp [asCoefs,ht,i.isLt,j.isLt,left_at k hk h z.left _ hl i j]
      · have hr : z.x%(2*cells k h)-cells k h < cells k h := by omega
        simp only [stride,hl,ite_false,selectForm,reads]
        refine ⟨rfl, ?_⟩
        simp [asCoefs,ht,i.isLt,j.isLt,left_at k hk h z.right _ hr i j]
    · rw [dite_eq_right hp]
      by_cases hm : z.x < 2*r*cells k h+r*count k r h
      · rw [dite_eq_left hm,field_child _ _ _ _ _ _ _ _ _ hp hm]
        let y := (z.x-2*r*cells k h)/count k r h
        have hL : (childLoc z l).left = leftBase k h z.base y := by
          dsimp [l,childLoc,stride,leftBase,y]; ac_rfl
        have hR : (childLoc z l).right = rightBase k h z.base y := by
          dsimp [l,childLoc,stride,rightBase,y]
          rw [Nat.add_mul,Nat.one_mul]; ac_rfl
        have hc := ih (childLoc z l) (Nat.mod_lt _ (count_pos k r h hk))
        have hA : contiguous k h (childLoc z l).left =
            (fun u v => leftBase k h z.base y + xy k h u v) := by rw [hL]; rfl
        have hB : contiguous k h (childLoc z l).right =
            (fun u v => rightBase k h z.base y + xy k h u v) := by rw [hR]; rfl
        change reads i j t second _ (select q hk h (childBase k r h z.base y)
          (fun u v => leftBase k h z.base y + xy k h u v)
          (fun u v => rightBase k h z.base y + xy k h u v) _ _).line.op
        rw [← hA, ← hB]
        exact hc
      · rw [dite_eq_right hm,field_out _ _ _ _ _ _ _ _ _ hp hm]
        let x := z.x - (2*r*cells k h+r*count k r h)
        have hx' : x < cells k (h+1) := by
          change z.x < 2*r*cells k h+r*count k r h+cells k (h+1) at hx
          dsimp [x]; omega
        have hrow : x/k^(h+1) < k^(h+1) :=
          (Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr hx'
        have hcol := Nat.mod_lt x (Nat.pow_pos hk (n := h+1))
        have hu := (inv_split k hk h _ hrow).1
        have hv := (inv_split k hk h _ hcol).1
        have hu' : (x/k^(h+1))/k^h < k := hu ▸
          (unidx k hk (h+1) (x/k^(h+1))).1.isLt
        have hv' : (x%k^(h+1))/k^h < k := hv ▸
          (unidx k hk (h+1) (x%k^(h+1))).1.isLt
        refine ⟨rfl, ?_⟩
        dsimp only [Fin.cast_refl, selectOut,outputLine]
        change (⟨2,_,(asCoefs q).out ((x/k^(h+1))/k^h) ((x%k^(h+1))/k^h) t.val⟩ : Field) =
          ⟨2,_,q.out (xyInv k hk (h+1) x).1.1 (xyInv k hk (h+1) x).2.1 t⟩
        congr 1
        · exact right_at k r hk h z.base x hx' t
        · simp only [asCoefs,hu',hv',t.isLt,dite_eq_left]
          congr 1 <;> apply Fin.ext
          · exact hu.symm
          · exact hv.symm

/-- Direct coverage of the numbered, topologically ordered instruction list,
without charging a scan of the list for a single field query. -/
theorem field_reads_generated {k r : ℕ} (q : Scheme k r) (hk : 0 < k)
    (i j : Fin k) (t : Fin r) (second : Bool) (h : ℕ) (z : Loc)
    (hx : z.x < count k r h) :
    reads i j t second
      (field k i.val j.val t.val second (asCoefs q) (table k r h) z).out.val
      ((generate q h z.base (contiguous k h z.left) (contiguous k h z.right))[z.x]'(by
        rw [generate_length]; exact hx)).op := by
  have hread := field_reads q hk i j t second h z hx
  rw [select_exact] at hread
  exact hread


/-- Reconstruct the actual opcode from its operand fields. The finite arities
do not depend on the matrix dimension. The tag comes from one default slot. -/
def recoverOp {k r : Nat} (i₀ : Fin k) (t₀ : Fin r)
    (get : Fin k → Fin k → Fin r → Bool → Field) : Op :=
  let d := get i₀ i₀ t₀ false
  if d.tag = 0 then .mul d.pred (get i₀ i₀ t₀ true).pred
  else if d.tag = 1 then .form k (fun i j => (get i j t₀ false).coeff)
    (fun i j => (get i j t₀ false).pred)
  else .dot r (fun t => (get i₀ i₀ t false).coeff) (fun t => (get i₀ i₀ t false).pred)

theorem recover_of_reads {k r : Nat} (i₀ : Fin k) (t₀ : Fin r)
    (get : Fin k → Fin k → Fin r → Bool → Field) (op : Op)
    (hg : ∀ i j t b, reads i j t b (get i j t b) op) :
    recoverOp i₀ t₀ get = op := by
  cases op with
  | mul a b =>
    have hl : get i₀ i₀ t₀ false = ⟨0,a,0⟩ := hg i₀ i₀ t₀ false
    have hr : get i₀ i₀ t₀ true = ⟨0,b,0⟩ := hg i₀ i₀ t₀ true
    simp [recoverOp,hl,hr]
  | form K w ids =>
    obtain ⟨ek,_⟩ := hg i₀ i₀ t₀ false
    subst K
    have h (i j : Fin k) : get i j t₀ false = ⟨1,ids i j,w i j⟩ := by
      obtain ⟨_,he⟩ := hg i j t₀ false
      exact he
    simp [recoverOp,h]
  | dot R w ids =>
    obtain ⟨er,_⟩ := hg i₀ i₀ t₀ false
    subst R
    have h (t : Fin r) : get i₀ i₀ t false = ⟨2,ids t,w t⟩ := by
      obtain ⟨_,he⟩ := hg i₀ i₀ t false
      exact he
    simp [recoverOp,h]

/-- Reading the finite set of requested fields really reconstructs the same
numbered instruction consumed by the physical product lowering. -/
theorem recover_generated {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r)
    (h : Nat) (z : Loc) (hx : z.x<count k r h) :
    recoverOp (⟨0,hk⟩ : Fin k) (⟨0,hr⟩ : Fin r)
      (fun i j t b => (field k i j t b (asCoefs q) (table k r h) z).out.val) =
      ((generate q h z.base (contiguous k h z.left) (contiguous k h z.right))[z.x]'(by
        rw [generate_length]; exact hx)).op := by
  apply recover_of_reads
  intro i j t b
  exact field_reads_generated q hk i j t b h z hx

end LinearQuerySynthesis.RandomSubcubic.IndexCost
