import LinearQuerySynthesis.Refined.ChainProg
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColWords

/-!
Kinds 4 and 5 of `LocalRecordWords.recWordC` are the column words of the conjugate transpose
`(permRowsQ π W)ᴴ` of the working matrix. Their internal-column records read the two lower blocks
of that adjoint, `(Vᴴ).toBlocks₂₂ = (V.toBlocks₂₂)ᴴ` and `(Vᴴ).toBlocks₂₁ = (V.toBlocks₁₂)ᴴ`.
-/
namespace LinearQuerySynthesis.RandomSubcubic.ColumnAdjoint
open SLC Exec FbC TermS WiredProduct WiredChain RecordColumn RecordColumn.Arrays RecordTerminalJobs
  ComplexFeedbackInput ColumnWords Matrix


/-! ### The conjugate transpose of a stored array -/

/-- The conjugate transpose of a stored square array. -/
def adjoint {d : ℕ} (A : QArr d d) : QArr d d := QArr.ofMat A.getᴴ

theorem adjoint_get {d : ℕ} (A : QArr d d) (i j : Fin d) : (adjoint A).get i j = star (A.get j i) := by
  rw [adjoint,QArr.get_ofMat,conjTranspose_apply]

/-- On the grid `2^e` the word of `-x` is minus the word of `x`. -/
theorem word_neg {e : ℕ} {x : ℚ} (h : x.den ∣ 2^e) :
    DyadicM10b.word e (-x) = -DyadicM10b.word e x := by
  obtain ⟨z,hz⟩ := h
  have den : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have xx : x * (x.den : ℚ) = x.num := (eq_div_iff den).mp (Rat.num_div_den x).symm
  have ee : (2:ℚ)^e = (x.den : ℚ)*z := by exact_mod_cast hz
  have hi : x*(2:ℚ)^e = ((x.num*(z:ℤ) : ℤ) : ℚ) := by
    rw [ee,←mul_assoc,xx]; push_cast; ring
  unfold DyadicM10b.word
  rw [neg_mul,hi,←Int.cast_neg,Int.floor_intCast,Int.floor_intCast]

theorem fits_adjoint {d e v : ℕ} {A : QArr d d} (h : StageWidths.Fits e v A.get) :
    StageWidths.Fits e v (adjoint A).get := by
  intro i j
  obtain ⟨⟨d1,d2⟩,nb⟩ := h j i
  rw [adjoint_get]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [QC.star_re]; exact d1
  · rw [QC.star_im,Rat.neg_den]; exact d2
  · rw [QC.toC_star,norm_star]; exact nb

/-- Signed words of width `W` fit width `W+1`, and so do their negatives. -/
theorem inRange_succ {W : ℕ} {y : ℤ} (hW : 1 ≤ W) (h : InRange W y) :
    InRange (W+1) y ∧ InRange (W+1) (-y) := by
  obtain ⟨c,rfl⟩ : ∃ c, W=c+1 := ⟨W-1,by omega⟩
  obtain ⟨lo,hi⟩ := h
  simp only [Nat.add_sub_cancel] at lo hi
  unfold InRange
  simp only [Nat.add_sub_cancel]
  have p : (0:ℤ) < 2^c := by positivity
  have e : (2:ℤ)^(c+1) = 2*2^c := by ring
  rw [e]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-! ### Jobs indexed by entries -/

theorem pos_of_lt_sq {m d : ℕ} (h : m<d*d) : 0<d  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.ChainC.pos_of_lt_sq, *]

/-- A value attached to job `m = r*d+c` (entry `(r, c)`), with a default beyond `d*d`. -/
def atJob {d : ℕ} {β : Sort*} (dflt : β) (f : Fin d → Fin d → β) (m : ℕ) : β :=
  if h : m<d*d then f ⟨m/d,Nat.div_lt_of_lt_mul h⟩ ⟨m%d,Nat.mod_lt _ (pos_of_lt_sq h)⟩ else dflt

theorem idx_lt {d : ℕ} (r c : Fin d) : r.val*d+c.val<d*d := by
  have := r.isLt; have := c.isLt
  calc r.val*d+c.val < r.val*d+d := by omega
    _ = (r.val+1)*d := by ring
    _ ≤ d*d := Nat.mul_le_mul_right _ (by omega)

theorem atJob_at {d : ℕ} {β : Sort*} (dflt : β) (f : Fin d → Fin d → β) (r c : Fin d) :
    atJob dflt f (r.val*d+c.val) = f r c := by
  have hd : 0<d := (Nat.zero_le _).trans_lt r.isLt
  have e1 : (r.val*d+c.val)/d = r.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt c.isLt,zero_add]
  have e2 : (r.val*d+c.val)%d = c.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt c.isLt]
  unfold atJob
  rw [dite_eq_left (idx_lt r c)]
  congr 1
  · exact Fin.ext e1
  · exact Fin.ext e2

theorem decode {d m : ℕ} (hm : m<d*d) : ∃ r c : Fin d, m=r.val*d+c.val :=
  ⟨⟨m/d,Nat.div_lt_of_lt_mul hm⟩,⟨m%d,Nat.mod_lt _ (pos_of_lt_sq hm)⟩,(Nat.div_add_mod' m d).symm⟩

theorem atJob_cases {d : ℕ} {β : Sort*} (dflt : β) (f : Fin d → Fin d → β) (P : β → Prop)
    (m : ℕ) (hm : m<d*d) (H : ∀ r c, P (f r c)) : P (atJob dflt f m) := by
  unfold atJob; rw [dite_eq_left hm]; exact H _ _

/-! ### The negation layer -/

section
variable {d : ℕ} (base W : ℕ) (a : ArrayPins d)

/-- Input of job `m = r*d+c`: the imaginary word of entry `(r, c)`, widened to `W+1`. -/
def jobIn (m : ℕ) : List ℕ := atJob [] (fun r c => WiredScreen.resize (a r c 1) (W+1)) m

/-- One negation per entry, at width `W+1`. -/
def negL : List Gt := (negOp (W+1)).jobs base (fun m _ => jobIn W a m) (d*d)

/-- Pins of the conjugate transpose: entry `(i, j)` is entry `(j, i)` of the source, real word
widened, imaginary word negated. -/
def adjPins : ArrayPins d := fun i j k =>
  if k=0 then WiredScreen.resize (a j i 0) (W+1)
  else (negOp (W+1)).out (base+(j.val*d+i.val)*(negOp (W+1)).size) 0

/-- Gate count of the layer. -/
def negCost (d W : ℕ) : ℕ := d*d*(negOp (W+1)).size
end

/-- **Conjugate transpose on live pins (P5, layer).** From live array pins of `A`, the layer
`negL` leaves live array pins of `adjoint A`, one bit wider. -/
theorem neg_layer {d W base e v : ℕ} {a : ArrayPins d} {A : QArr d d} {x : Mem}
    (hA : ArrayAtPins W base e v A a x) :
    WF base (negL base W a) ∧ (negL base W a).length=negCost d W ∧
      ArrayAtPins (W+1) (base+(negL base W a).length) e v (adjoint A) (adjPins base W a)
        (run x base (negL base W a)) := by
  have hW : 1≤W := hA.pos
  let val : ℕ → ℤ := atJob 0 (fun r c => DyadicM10b.word e (coordQ (A.get r c) 1))
  have rng (m : ℕ) : InRange (W+1) (val m) ∧ InRange (W+1) (-val m) := by
    by_cases hm : m<d*d
    · exact atJob_cases _ _ (fun y => InRange (W+1) y ∧ InRange (W+1) (-y)) m hm
        (fun r c => inRange_succ hW (hA.words r c 1).2.2)
    · have e0 : val m = 0 := by simp only [val,atJob,dite_eq_right hm]
      rw [e0,neg_zero]
      have z := inRange_succ hW (show InRange W 0 from
        ⟨by have : (0:ℤ)<2^(W-1) := by positivity
            omega,by positivity⟩)
      exact ⟨z.1,z.1⟩
  have nc (m : ℕ) := neg_circuit (W:=W+1) (by omega) (fun _ => val m) (rng m).1 (rng m).2
  have jv (r c : Fin d) : jobIn W a (r.val*d+c.val) = WiredScreen.resize (a r c 1) (W+1) :=
    atJob_at _ _ r c
  have vv (r c : Fin d) : val (r.val*d+c.val) = DyadicM10b.word e (coordQ (A.get r c) 1) :=
    atJob_at _ _ r c
  obtain ⟨nwf,nlen,nval⟩ := (negOp (W+1)).exec base (d*d) 1 x
    (fun m _ => jobIn W a m) (fun m _ => val m) (fun m _ => -val m) (by show 0<W+1; omega)
    (nc 0).1
    (fun m hm j _ => by
      obtain ⟨r,c,rfl⟩ := decode hm
      show Holds x (jobIn W a (r.val*d+c.val)) (W+1) (val (r.val*d+c.val)) ∧
        Below base (jobIn W a (r.val*d+c.val))
      rw [jv,vv]
      obtain ⟨h,b,g⟩ := hA.words r c 1
      exact WiredScreen.resize_port x ⟨h,b⟩ hW g (W+1))
    (fun m _ j _ => (nc m).2.2)
  refine ⟨nwf,nlen,⟨by omega,fits_adjoint hA.fits,?_⟩⟩
  intro i j k
  have hk : k=0 ∨ k=1 := by fin_cases k <;> simp
  rcases hk with rfl|rfl
  · have pv : DyadicM10b.word e (coordQ ((adjoint A).get i j) 0) =
        DyadicM10b.word e (coordQ (A.get j i) 0) := by
      rw [adjoint_get]; simp [coordQ]
    have pp : adjPins base W a i j 0 = WiredScreen.resize (a j i 0) (W+1) := by
      simp [adjPins]
    show Holds _ (adjPins base W a i j 0) (W+1) (DyadicM10b.word e (coordQ ((adjoint A).get i j) 0)) ∧
      Below _ (adjPins base W a i j 0) ∧ InRange (W+1) (DyadicM10b.word e (coordQ ((adjoint A).get i j) 0))
    rw [pv,pp]
    obtain ⟨h,b,g⟩ := hA.words j i 0
    obtain ⟨h',b'⟩ := WiredScreen.resize_port x ⟨h,b⟩ hW g (W+1)
    exact ⟨h'.run b' _,b'.mono (Nat.le_add_right ..),(inRange_succ hW g).1⟩
  · have pv : DyadicM10b.word e (coordQ ((adjoint A).get i j) 1) =
        -DyadicM10b.word e (coordQ (A.get j i) 1) := by
      rw [adjoint_get]
      simp only [coordQ,QC.star_im]
      simp only [show ¬((1:Fin 2)=0) by decide,ite_false]
      exact word_neg (hA.fits j i).1.2
    have pp : adjPins base W a i j 1 =
        (negOp (W+1)).out (base+(j.val*d+i.val)*(negOp (W+1)).size) 0 := by
      simp [adjPins]
    show Holds _ (adjPins base W a i j 1) (W+1) (DyadicM10b.word e (coordQ ((adjoint A).get i j) 1)) ∧
      Below _ (adjPins base W a i j 1) ∧ InRange (W+1) (DyadicM10b.word e (coordQ ((adjoint A).get i j) 1))
    rw [pv,pp]
    obtain ⟨h,b⟩ := nval (j.val*d+i.val) (idx_lt j i) 0 (by decide)
    rw [vv] at h
    refine ⟨h,b,?_⟩
    have g := (rng (j.val*d+i.val)).2
    rw [vv] at g
    exact g

/-! ### The adjoint record words -/

theorem adj_blocks₂₂ {P : Shape} {d : ℕ} (R : Route P d) (A : QArr d d)
    (V : Matrix (Fin P.k ⊕ Fin P.s) (Fin P.k ⊕ Fin P.s) QC)
    (hD : V.toBlocks₂₂=A.get.submatrix R.dr R.rr) : Vᴴ.toBlocks₂₂=R.D (adjoint A) := by
  refine Matrix.ext fun p q => ?_
  have h := congrFun (congrFun hD q) p
  simp only [Matrix.toBlocks₂₂,Matrix.of_apply,Matrix.submatrix_apply] at h
  simp only [Route.D,Matrix.toBlocks₂₂,Matrix.of_apply,Matrix.conjTranspose_apply,
    Matrix.submatrix_apply,adjoint_get,h]

theorem adj_blocks₂₁ {P : Shape} {d : ℕ} (R : Route P d) (A : QArr d d)
    (V : Matrix (Fin P.k ⊕ Fin P.s) (Fin P.k ⊕ Fin P.s) QC)
    (hC : V.toBlocks₁₂=A.get.submatrix R.cr R.rr) :
    Vᴴ.toBlocks₂₁=(adjoint A).get.submatrix R.rr R.cr := by
  refine Matrix.ext fun p q => ?_
  have h := congrFun (congrFun hC q) p
  simp only [Matrix.toBlocks₁₂,Matrix.of_apply,Matrix.submatrix_apply] at h
  simp only [Matrix.toBlocks₂₁,Matrix.of_apply,Matrix.conjTranspose_apply,
    Matrix.submatrix_apply,adjoint_get,h]

/-- Auxiliary specification `adjWords`. -/
theorem adjWords {P : Shape} {d : ℕ} [NeZero P.k] (G : Plan P d) {bz K Pr wr wa wz wT wN base₀ : ℕ}
    {a : ArrayPins d} (hbase : G.base=base₀+(negL base₀ wa a).length) (hpins : G.a=adjPins base₀ wa a)
    (hs : P.s≤2^G.n) {x : Mem} (zlt : G.zp<base₀) (olt : G.op<base₀)
    (z0 : x G.zp=0) (o1 : x G.op=1) {A : QArr d d} (zgrid : Grid (2^K) G.L)
    (hA : ArrayAtPins wa base₀ G.ea G.va A a x)
    (hZ : ArrayAtPins wz base₀ G.ez G.vz (phaseQ (s:=P.s) bz K Pr zgrid) G.z x)
    {i : Fin P.s} (hr : Holds x G.reg wr (i.val:ℤ)) (ir : Below base₀ G.reg)
    (hw : 1≤wr) (signed : InRange wr (i.val:ℤ))
    (hE : P.E=Route.E G.ea G.ez P.b+Route.E G.ea G.ez P.b) (hp : 7≤G.prec) (hb : 1≤G.bB)
    (V : Matrix (Fin P.k ⊕ Fin P.s) (Fin P.k ⊕ Fin P.s) QC)
    (hD : V.toBlocks₂₂=A.get.submatrix G.R.dr G.R.rr) (hC : V.toBlocks₁₂=A.get.submatrix G.R.cr G.R.rr)
    (t : Fin G.Q) (lw : Fin G.K₁ → ZMod 2)
    (Tv : Holds x G.T wT (t.val:ℤ)) (Tb : Below base₀ G.T) (sT : 1≤wT) (iT : InRange wT (t.val:ℤ))
    (Lv : Holds x G.lb wN (bitsNat lw:ℤ)) (Lb : Below base₀ G.lb) (sN : 1≤wN)
    (iN : InRange wN (bitsNat lw:ℤ)) :
    let recs := colRecsQ G.Q G.prec G.bB P.b bz K Pr Vᴴ (.inl (.inr i)) zgrid
    let code := negL base₀ wa a++G.code
    WF base₀ code ∧ code.length≤negCost d wa+G.size ∧
      Below (base₀+code.length) G.c₁.out ∧ Below (base₀+code.length) G.c₂.out ∧
      G.c₁.out.map (run x base₀ code) =
        List.ofFn (wordR₁ G.K₁ G.K₂ G.Q (2^G.bB) (codeCol (0:Fin P.k)) recs (lgC 0) t) ∧
      G.c₂.out.map (run x base₀ code) =
        List.ofFn (wordR₂ G.K₁ G.K₂ G.Q (2^G.bB) (decCol (0:Fin P.k)) recs lw) := by
  intro recs code
  obtain ⟨nwf,nlen,hA'⟩ := neg_layer hA
  have bl : base₀≤G.base := by rw [hbase]; exact Nat.le_add_right ..
  have mv {ws : List ℕ} {W : ℕ} {v : ℤ} (h : Holds x ws W v) (bd : Below base₀ ws) :
      Holds (run x base₀ (negL base₀ wa a)) ws W v := h.run bd _
  have hA'' : ArrayAtPins (wa+1) G.base G.ea G.va (adjoint A) G.a (run x base₀ (negL base₀ wa a)) := by
    rw [hbase,hpins]; exact hA'
  have hZ' : ArrayAtPins wz G.base G.ez G.vz (phaseQ (s:=P.s) bz K Pr zgrid) G.z
      (run x base₀ (negL base₀ wa a)) := by
    rw [hbase]; exact hZ.persist _
  obtain ⟨wf,len,b1,b2,e1,e2⟩ := ColumnWords.words G (wa:=wa+1) hs (zlt.trans_le bl) (olt.trans_le bl)
    ((run_lt _ _ _ zlt).trans z0) ((run_lt _ _ _ olt).trans o1) zgrid hA'' hZ' (mv hr ir) (ir.mono bl)
    hw signed hE hp hb Vᴴ (adj_blocks₂₂ G.R A V hD) (adj_blocks₂₁ G.R A V hC) t lw
    (mv Tv Tb) (Tb.mono bl) sT iT (mv Lv Lb) (Lb.mono bl) sN iN
  have top : base₀+code.length=G.base+G.code.length := by
    show base₀+(negL base₀ wa a++G.code).length=_
    rw [List.length_append,hbase,Nat.add_assoc]
  have run_eq : run x base₀ code=run (run x base₀ (negL base₀ wa a)) G.base G.code := by
    show run x base₀ (negL base₀ wa a++G.code)=_
    rw [run_append,hbase]
  refine ⟨WF_append nwf (by rw [←hbase]; exact wf),?_,by rw [top]; exact b1,by rw [top]; exact b2,
    by rw [run_eq]; exact e1,by rw [run_eq]; exact e2⟩
  show (negL base₀ wa a++G.code).length≤_
  rw [List.length_append,nlen]
  omega

end LinearQuerySynthesis.RandomSubcubic.ColumnAdjoint
