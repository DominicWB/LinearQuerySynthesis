import LinearQuerySynthesis.Consistency.SubcubicAssemble
import LinearQuerySynthesis.RandomSubcubic.RecordRootFront
import LinearQuerySynthesis.RandomSubcubic.RecordRootReply

/-! # Theorem J.1: the concrete level body satisfies `Body.Layout` and `Body.Words` up to the payload words -/

/-!
 D5 standalone check. The concrete level body of the scheduled configuration
`final C₀ n p` on the canonical state pins: the package's guarded front
(`ChildFrame.front`), a payload block, and the eight-way read. `Body.Layout` and
`Body.Words` are proved for it given a `ChildFrame`, a certified kernel, the base identity of the formula, the bank rows, a well-formed payload with pin bounds and lengths, and the interface `PayloadWords`
(the eight record words on live pins). Active bit, winner word, child flag and
child pins are discharged here from `ChildFrame.parent`, `.circuit`, `.child_words`.
-/
namespace LinearQuerySynthesis.RandomSubcubic.RecordLevelBody
noncomputable section
open SLC Exec WiredProduct WiredChain OracleRecords ComplexWireChain ComplexFeedbackInput
open RecursiveSchedule RecordRoot RecordDispatchStage WiredPhaseAddressIndex
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
variable {C₀ n p i : ℕ}

local instance instQ (C₀ n p : ℕ) : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)

variable (H : ChildFrame C₀ n p i (final C₀ n p))

/-- The fast engine of the scheduled bank with the recipe's formula. -/
abbrev eng := engine H.F.bank (ExactQArr.fastKernel H.recipe.formula H.recipe.hk)

/-- The concrete level body for payload gates `pay` with output pins `pins`. -/
def levelBody (pay : List Gt) (pins : Fin 8 → List ℕ) : Body :=
  body H.C (exponent C₀ n p) i H.front pay H.active H.flag H.winner H.fullChild pins

/-- An admissible state exists at every level (zero array, register zero). -/
theorem demo : admissible H.C (exponent C₀ n p) (i+1)
    ((QArr.ofMat 0,recordTag H.C (i+1) 0,0) : WiredChainOracle.State H.C (i+1)) := by
  refine ⟨?_,AssembledBit.card_pos H.C (i+1)⟩
  rw [QArr.get_ofMat]
  exact fun _ _ => ⟨DenC.zero _,by simp [QC.toC_zero]⟩

theorem picked_eq (idn : Bilinear.BaseIdentity H.recipe.formula) (bankRows : H.ds=H.F.bank.codes i)
    (x : WiredChainOracle.State H.C (i+1)) :
    RecordDispatchLocal.picked (eng H) i x=
      if fits x.1 then chooseList H.F.bank i x.1 H.ds else none := by
  show RecordDispatchLocal.picked
    (engine H.F.bank (ExactQArr.fastKernel H.recipe.formula H.recipe.hk)) i x=_
  rw [ExactQArr.kernel_eq H.recipe.formula idn H.recipe.hk,engine_ref,bankRows]
  rfl

/--  **standalone check.** Layout and words of the concrete level body from the payload interface. -/
theorem level (hi : i<H.C.J) (ct : Certified H.F.K)
    (idn : Bilinear.BaseIdentity H.recipe.formula) (bankRows : H.ds=H.F.bank.codes i)
    (pay : List Gt) (pins : Fin 8 → List ℕ)
    (wp : WF (H.base+H.front.length) pay)
    (pb : ∀ j, Below (H.base+H.front.length+pay.length) (pins j))
    (pl : ∀ j, (pins j).length=AssembledBit.K H.C)
    (rec : PayloadWords H.F.bank (eng H) (exponent C₀ n p) i (H.front++pay) pins) :
    Body.Layout H.C (exponent C₀ n p) i (levelBody H pay pins) ∧
      Body.Words H.F.bank (eng H) (exponent C₀ n p) i (levelBody H pay pins) := by
  obtain ⟨wf,_,ha,_,_,wb,wv⟩ := H.parent hi ct _ (demo H)
  obtain ⟨_,_,fl,_,cl,cb,_,_⟩ := H.circuit hi ct _ (demo H)
  have ext : H.base+H.allG.length≤H.base+H.front.length := by
    change _≤H.base+(H.allG++_).length
    rw [List.length_append];omega
  have nw : H.winner.length=AssembledBit.K H.C := by
    have l := congrArg List.length wv
    rw [List.length_map,List.length_ofFn] at l
    exact l
  have keep (x : WiredChainOracle.State H.C (i+1)) (j : ℕ) (hj : j<H.base+H.allG.length) :
      run (state H.C (exponent C₀ n p) (i+1) x) H.base H.front j=
        run (state H.C (exponent C₀ n p) (i+1) x) H.base H.allG j := by
    change run _ _ (H.allG++_) j=_
    rw [run_append];exact run_lt _ _ _ hj
  refine ⟨layout (C:=H.C) (exponent C₀ n p) i H.front pay H.active H.flag H.winner H.fullChild pins
    wf wp ha (fl.trans_le ext) wb (cb.mono ext) nw cl pb pl,?_⟩
  refine words (C:=H.C) (exponent C₀ n p) i H.front pay H.active H.flag H.winner H.fullChild pins
    H.F.bank (eng H) wf wp ha (fl.trans_le ext) wb (cb.mono ext) pb pl ?_ ?_ ?_ rec
  · intro x hx
    rw [picked_eq H idn bankRows]
    exact (H.parent hi ct x hx).2.2.2.1
  · intro x hx w A pk
    have val := (H.parent hi ct x hx).2.2.2.2.2.2
    rw [picked_eq H idn bankRows] at pk
    have ch : chooseList H.F.bank i x.1 H.ds=some (w,A) := by
      split at pk
      · exact pk
      · cases pk
    rw [ch] at val
    exact val
  · intro x hx w A pk v h z y
    obtain ⟨c1,c2⟩ := H.child_words hi ct bankRows idn x hx w A pk
    have e1 : v H.flag=run (state H.C (exponent C₀ n p) (i+1) x) H.base H.allG H.flag := keep x _ fl
    refine ⟨by rw [e1];exact c1,fun fy => ⟨?_,(c2 fy).2⟩⟩
    refine Eq.trans ?_ (c2 fy).1
    funext j
    unfold input
    by_cases hj : j<H.fullChild.length
    · simp only [dite_eq_left hj];exact keep x _ (cb _ (List.getElem_mem ..))
    · simp only [dite_eq_right hj]

end
end LinearQuerySynthesis.RandomSubcubic.RecordLevelBody
