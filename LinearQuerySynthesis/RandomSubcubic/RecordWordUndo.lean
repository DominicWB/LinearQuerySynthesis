import LinearQuerySynthesis.RandomSubcubic.ScheduledAddress

/-! The reverse-word answer at the same physical stage as the addressed
feedback transition. It consists of existing pins and needs zero additional
Boolean gates. The child cap must NOT gate this answer: a selected word is
returned even when the speculative feedback child overflows. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordUndo
open SLC Exec OracleRecords WiredProduct ComplexWireChain WiredScreenCandidate WiredScreenNumber
set_option synthInstance.maxSize 8192
variable {C : Config}

def word {α : Type} (o : Option (Code C × α)) : Code C := (o.map Prod.fst).getD 0
def pins (S : Public C) (base : ℕ) (us : List (Code C)) :=
  ((S.mux base us).pins.drop 1).take (C.K₁+C.K₂)

theorem mux (S : Public C) (X : ArrayAt C (S.i+1)) (base : ℕ) (x : Mem)
    (us : List (Code C)) (I : S.Input X base x us) :
    let F := S.mux base us
    Below (base+F.gs.length) (pins S base us) ∧
      (pins S base us).map (run x base F.gs)=List.ofFn (word (chooseList S.bank S.i X us)) := by
  let F := S.mux base us
  have h := S.check_result X base x us I
  dsimp only
  constructor
  · intro j hj
    exact h.2.1 j (List.mem_of_mem_drop (List.mem_of_mem_take hj))
  · let w := run x base F.gs
    have eq := congrArg (fun l : List (ZMod 2) => (l.drop 1).take (C.K₁+C.K₂)) h.2.2.2.2
    change ((F.pins.drop 1).take _).map w=_
    rw [List.map_take,List.map_drop]
    refine eq.trans ?_
    cases hh : chooseList S.bank S.i X us with
    | none =>
      simp only [WiredChoice.result,WiredChoice.width,word,Option.map_none,Option.getD_none,List.drop_replicate,List.take_replicate]
      rw [Nat.min_eq_left (by omega)]
      exact (List.ofFn_const _ _).symm
    | some p =>
      obtain ⟨u,A⟩ := p
      simp [WiredChoice.result,word]

theorem append {base : ℕ} {ws : List ℕ} {x : Mem} {u : List (ZMod 2)}
    (hb : Below base ws) (hv : ws.map x=u) (gs : List Gt) :
    Below (base+gs.length) ws ∧ ws.map (run x base gs)=u :=
  ⟨hb.mono (Nat.le_add_right ..),(List.map_congr_left (fun j hj => run_lt _ _ _ (hb j hj))).trans hv⟩

/-- The same selected code pins on the *full* numbered-address circuit,
including its speculative Horner and reset suffix. No gate replication. -/
theorem addressed {S : Public C} (A : Stage S) (X : ArrayAt C (S.i+1))
    (base U : ℕ) (reg : List ℕ) (x : Mem) (us : List (Code C)) (I : S.Input X base x us) (V : ℕ) :
    let Q := AddressedStep.src S base U reg
    let base₁ := base+Q.qG.length
    let grid := Q.qr
    let base₂ := Stage.next S base₁ grid
    let G := Q.qG++WiredScreenStep.gates A base₁ grid us V
    Below (base+G.length) (pins S base₂ us) ∧ (pins S base₂ us).map (run x base G)=
      List.ofFn (word (chooseList S.bank S.i X us)) := by
  let Q := AddressedStep.src S base U reg
  let b₁ := base+Q.qG.length
  let P := Stage.phase S b₁ Q.qr
  let b₂ := b₁+P.gates.length
  let x₁ := run x base Q.qG
  let x₂ := run x₁ b₁ P.gates
  let F := S.mux b₂ us
  obtain ⟨bound,val⟩ := mux S X b₂ x₂ us (extend (extend I Q.qG) P.gates)
  let suffix := ((A.hor b₁ Q.qr).lay b₂ us).gates (A.hor b₁ Q.qr).padded ++
    WiredScreenStep.finish A b₁ Q.qr us V
  have out := append bound val suffix
  let G := Q.qG++WiredScreenStep.gates A b₁ Q.qr us V
  have eq : G=Q.qG++(P.gates++(F.gs++suffix)) := by
    simp only [G,WiredScreenStep.gates,Stage.gs,WiredScreenChild.Horner.circ,List.append_assoc]
    rfl
  have size : base+G.length=b₂+F.gs.length+suffix.length := by
    rw [eq]
    simp only [List.length_append,b₂,b₁,Nat.add_assoc]
  have eval : run x base G=run (run x₂ b₂ F.gs) (b₂+F.gs.length) suffix := by
    rw [eq]; simp only [run_append]; rfl
  change Below (base+G.length) (pins S b₂ us) ∧ (pins S b₂ us).map (run x base G)=_
  rw [size,eval]
  exact out

theorem undo [NeZero C.Q] (b : Bank C) (i : ℕ) (X : ArrayAt C (i+1)) (r : ℕ)
    (hf : fits X=true) :
    SinglePath.step b (reference b) i X (undoTag C (i+1)) r =
      .inl (word (chooseList b i X (b.codes i))) := by
  unfold SinglePath.step
  simp only [hf,ite_true,reference,choose]
  cases h : chooseList b i X (b.codes i) with
  | none => rfl
  | some y => obtain ⟨u,Y⟩ := y; simp [word]

end LinearQuerySynthesis.RandomSubcubic.RecordWordUndo
