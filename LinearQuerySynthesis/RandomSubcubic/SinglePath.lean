import LinearQuerySynthesis.RandomSubcubic.PhysicalBank

/-! First-order execution of an addressed oracle word. An active level
either returns an answer immediately or supplies exactly one child matrix
and the next register number. Neither case builds a table of children.
The counter counts visited levels, not bit operations. -/
namespace LinearQuerySynthesis.RandomSubcubic.SinglePath
open OracleRecords Exec
variable {C : Config} [NeZero C.Q]

abbrev Request (C : Config) (i : ℕ) := Code C ⊕ (ArrayAt C i × ℕ)

private theorem rec_inj (C : Config) (i : ℕ) : Function.Injective (recordTag C i) :=
  fun _ _ he => congrArg Prod.snd he

def step (b : Bank C) (E : Engine C) (i : ℕ) (X : ArrayAt C (i+1))
    (t : Tag C) (v : ℕ) : Request C i :=
  haveI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  if fits X then match E.select i X with
  | none => .inl 0
  | some (w,A) =>
    if t=undoTag C (i+1) then .inl w
    else if h : v / card C i < Enum.card (EncReg (2^C.K) C.L (C.drop (i+1)) (Fin (dim C i))
        (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)) then
      let y := Enum.equiv.symm ⟨v / card C i,h⟩
      if t=recordTag C (i+1) t.2 then
        let o := qOut C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime
          (pre (C:=C) (i:=i) A) (b.perm i)
        .inl (stageWordR (CW:=Unit) (Q:=C.Q) (2^C.Bbits) (recordTag C (i+1)) (0 : Fin (dim C i))
          o.colIn o.colOut (fun z => Exec.rowRecsQ (s:=C.drop (i+1)) C.prime C.Q z)
          o.perm (fun _ _ _ => 0) t (y,()))
      else .inr (E.next i A y.2.1.1.1,v % card C i)
    else .inl 0
  else .inl 0

theorem step_spec (b : Bank C) (E : Engine C) (i : ℕ) (X : ArrayAt C (i+1))
    (t : Tag C) (v : ℕ) :
    readWord b E (i+1) X t v =
      (step b E i X t v).elim id (fun z => readWord b E i z.1 t z.2) := by
  let _ : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  rw [readWord]
  unfold step
  by_cases hf : fits X=true
  · simp only [hf,ite_true]
    cases hs : E.select i X with
    | none => rfl
    | some pair =>
      obtain ⟨w,A⟩ := pair
      dsimp only
      by_cases hu : t=undoTag C (i+1)
      · simp [hu]
      · simp only [hu,ite_false]
        unfold stageWordN
        split <;> rename_i hrange
        · dsimp only
          by_cases htag : t=recordTag C (i+1) t.2
          · rw [ite_eq_left htag]
            have heq : ∃ k, t = recordTag C (i+1) k := ⟨t.2,htag⟩
            obtain ⟨k,rfl⟩ := heq
            fin_cases k <;> simp [stageWordR,recordTag]
          · rw [ite_eq_right htag]
            have hnr : t ∉ Set.range (recordTag C (i+1)) := by
              rintro ⟨k,he⟩
              subst t
              exact htag rfl
            rw [stageWordR_child (htg:=rec_inj C (i+1)) _ _ _ _ _ _ _ hnr]
            rfl
        · rfl
  · simp [hf]

def run (b : Bank C) (E : Engine C) :
    (i : ℕ) → ArrayAt C i → Tag C → ℕ → Code C × ℕ
  | 0,X,t,v => (readWord b E 0 X t v,1)
  | i+1,X,t,v =>
    match step b E i X t v with
    | .inl w => (w,1)
    | .inr (Y,r) =>
      let a := run b E i Y t r
      (a.1,a.2+1)

theorem run_spec (b : Bank C) (E : Engine C) (t : Tag C) :
    ∀ i (X : ArrayAt C i) v, (run b E i X t v).1 = readWord b E i X t v ∧
      1 ≤ (run b E i X t v).2 ∧ (run b E i X t v).2 ≤ i+1 := by
  intro i
  induction i with
  | zero => intro X v; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ i ih =>
    intro X v
    rw [step_spec b E i X t v]
    cases he : step b E i X t v with
    | inl w => simp [run,he]
    | inr y =>
      obtain ⟨Y,r⟩ := y
      obtain ⟨val,_,cost⟩ := ih Y r
      simp only [run,he,Sum.elim_inr, val, true_and]
      omega

/-- Every bit uses the one-path evaluator, also on illegal tags, failed
selections, invalid registers, or an initially out-of-range input. -/
def bit (b : Bank C) (E : Engine C) (X : ArrayAt C C.J) :=
  oracleN (2*C.J+1) (C.K₁+C.K₂) (dim C C.J) (card C C.J)
    (fun t v => (run b E C.J X t v).1)

theorem fast {k r : ℕ} (s : Bilinear.Scheme k r) (hs : Bilinear.BaseIdentity s)
    (hk : 1<k) (b : Bank C) (X : ArrayAt C C.J) :
    bit b (engine b (ExactQArr.fastKernel s hk)) X = OracleRecords.bit b X := by
  rw [← fastBit_eq s hs hk b X]
  unfold bit fastBit
  congr 1
  funext t v
  exact (run_spec b _ t _ X v).1

end LinearQuerySynthesis.RandomSubcubic.SinglePath
