import LinearQuerySynthesis.RandomSubcubic.WiredScreenLevel
import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackInput

/-! The selected matrix port *with* a signed-range and dyadic certificate.
Starting with ordinary input matrix ports, this is exactly the data structure
used by the physical Horner/correction stage. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenCandidate
open SLC Exec OracleRecords WiredScreenBank ComplexWireChain WiredChoice ComplexFeedbackInput

private theorem hit {C : Config} {i : ℕ} (b : Bank C) (X : ArrayAt C (i+1)) (us : List (Code C))
    {u : Code C} {A : ArrayAt C (i+1)} (h : chooseList b i X us=some (u,A)) :
    u∈us ∧ A=mixed b i X u := by
  induction us with
  | nil => simp [chooseList] at h
  | cons x xs ih =>
    simp only [chooseList] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨.head _,rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

namespace Public
variable {C : Config} (S : Public C)

theorem winner_array (X : ArrayAt C (S.i+1)) (base inW mag : ℕ) (src : Mem)
    (R : Parts S.d) (sourceEq : S.source = WiredRowsInput.pins (S.w+2) S.z R)
    (ct : Certified S.K) (hz : S.z<base) (ho : S.o<base) (v0 : src S.z=0) (v1 : src S.o=1)
    (ht : S.e≤S.b) (hn : S.s≤2^S.c)
    (hw : ∀ u, (S.U+1)*((S.e+S.e)+((S.work u+S.work u+S.c)+S.c)) ≤ S.K.w)
    (hf : StageWidths.Fits S.E mag X.get) (numSize : S.E+mag≤S.w) (pos : 1 ≤ inW)
    (data : ∀ i j a, let n := WiredRowsInput.lane (ComplexWire.encode S.E X.get) i j a
      Holds src (R i j a) inW n ∧ Below base (R i j a) ∧ InRange inW n)
    (us : List (Code C)) (wide : ∀ u∈us, S.work u≤S.outW)
    (u : Code C) (A : ArrayAt C (S.i+1)) (found : chooseList S.bank S.i X us=some (u,A)) :
    let F := WiredScreenBank.choose S.make base (matrixWidth S.d S.outW) us
    ArrayAtPins S.outW (base+F.gs.length) S.b S.outW A (wordSlice (C.K₁+C.K₂) S.outW F.pins)
      (SLC.run src base F.gs) := by
  let F := WiredScreenBank.choose S.make base (matrixWidth S.d S.outW) us
  have H := S.from_complex_words X base inW mag src R sourceEq ct hz ho v0 v1 ht hn hw hf numSize pos data us
  have He : F.pins.map (SLC.run src base F.gs)=result S.b S.outW (some (u,A)) := found ▸ H.2.2.2.2
  have hp := winner_ports A u F.pins (SLC.run src base F.gs) H.2.1 He
  obtain ⟨hm,rfl⟩ := hit S.bank X us found
  let L := S.layout base u
  let vals := WiredRowsInput.source S.E X
  have magnitude := WiredRowsInput.bounds X hf numSize
  have initial := WiredRowsInput.initial X hf
  have orig := WiredRowsInput.pins_spec (W:=S.w+2) X src R pos v0 hz data
  rw [←sourceEq] at orig
  have pp t (h : t<WiredRows.cells S.d S.d) : Holds src (L.pins t) L.W (vals t) ∧ Below base (L.pins t) := by
    have hr : InRange (S.w+2) (vals t) := WExp.inRange_of_abs (magnitude t h) (Nat.pow_lt_pow_right (by decide) (by omega))
    exact WiredScreen.resize_port _ (orig t h) (by omega) hr L.W
  obtain ⟨_,_,_,_,_,grid,holds⟩ := L.front_spec X src vals hz ho v0 v1 ht magnitude initial pp
  have wsz : 1≤L.W := by change 1≤WiredRowsFinish.width _ _ _; unfold WiredRowsFinish.width;omega
  have grow : L.W≤S.outW := wide _ hm
  have plus : (2:ℤ)^(L.W-1) ≤ 2^(S.outW-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have rge (i j a) : InRange S.outW (L.zs vals i j a) := by
    have h := (holds i j a).2.2
    exact ⟨(neg_le_neg plus).trans h.1,h.2.trans_le plus⟩
  refine ⟨by omega,WiredRowsCandidate.grid_fits _ _ (by omega) grid rge,?_⟩
  intro i j a
  have eq : DyadicM10b.word S.b (coordQ ((mixed S.bank S.i X u).get i j) a) = L.zs vals i j a := by
    have hitWord : (mixed S.bank S.i X u).get i j = ⟨(L.zs vals i j 0:ℚ)/2^S.b,(L.zs vals i j 1:ℚ)/2^S.b⟩ := grid i j
    rw [hitWord]
    fin_cases a <;> simp [coordQ,DyadicM10b.word]
  have digits : WiredRowsInput.lane (ComplexWire.encode S.b (mixed S.bank S.i X u).get) i j a =
      DyadicM10b.word S.b (coordQ ((mixed S.bank S.i X u).get i j) a) := by
    fin_cases a <;> rfl
  exact ⟨digits ▸ (hp i j a).1,(hp i j a).2,eq ▸ rge i j a⟩

end Public
end LinearQuerySynthesis.RandomSubcubic.WiredScreenCandidate
