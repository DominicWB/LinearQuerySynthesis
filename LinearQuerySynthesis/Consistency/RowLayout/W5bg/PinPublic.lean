import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PinSelect
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag IBC.LP.W5bc IBC.LP.TN TwinRC SLC
open RowTwin RowTwin.RowNumbers OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin

attribute [-instance] Refined.instEnumPiFin
noncomputable section

def scheduledPin (TW TL : LProg) (left : Bool) : LProg :=
  (derP (letsP W5bc.L4 (tableProg ((prefixCtx TW (pinCode left TL)).call 13 118 args13)))).call 12 27 takeArgs

theorem pinEnvelope (C₀ n p i b g : ℕ) :
    let c := liftC g
    let w := tailWork C₀ n p i c 15
    let w' := tailWork C₀ n p i (c+2) 15
    let S := tailSmall C₀ n p i+1
    2+w≤w' ∧ 3≤(b+w).size+c*S ∧ (b+w).size+c*S≤(b+w').size+(c+2)*S := by
  intro c w w' S
  let X := (dim (final C₀ n p) (i+1)+1)^2*S^15
  have xp : 1≤X := Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have w0 : w=c*X := by unfold w tailWork X S;ring
  have w1 : w'=(c+2)*X := by unfold w' tailWork X S;ring
  have grow : 2+w≤w' := by rw [w0,w1,Nat.add_mul];omega
  have small : 3≤c := by unfold c liftC;omega
  have sc : c≤c*S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have sz := Nat.size_le_size (Nat.add_le_add_left (show w≤w' by omega) b)
  exact ⟨grow,by omega,Nat.add_le_add sz (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩

theorem prefixPins_components {TW TL : LProg} {CW CL : ℕ}
    (hTW : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TW 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CW * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CW))
    (hL : ∀ (Wd n : ℕ) (xs : List Refined.LX.LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
      IsTwin TL 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((TwinLX.encLEs xs).length : ℤ), (aO : ℤ),
          (o.length : ℤ)] ∧ HeapAt m a (TwinLX.encLEs xs) ∧ HeapAt m aO (encPr o) ∧
          Refined.LX.LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
        (fun _ _ => encL (o.map (TwinLX.lpo Wd n xs)))
        (fun _ => CL * (n + (TwinLX.encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CL))
    : RowTwin.prefixPins_twinJ_statement := by
  let g := cPin CW CL
  refine ⟨selectP (scheduledPin TW TL true) (scheduledPin TW TL false),liftC g+2,15,?_⟩
  intro C₀ n p i b k hi
  let S := rowLay C₀ n p i
  let w := tailWork C₀ n p i (liftC g) 15
  let B := (b+w).size+liftC g*(tailSmall C₀ n p i+1)
  have arm (left : Bool) : IsTwin (scheduledPin TW TL left) 27 (fun xs _=>xs=partArgs C₀ n p i b)
      (fun _ _=>pinsOut S left) (fun _=>w) (fun _=>B) := by
    exact scheduled13 (prefixCtx TW (pinCode left TL)) g (fun S=>pinsOut S left)
      (fun S aP aM _ _ hW h1 h2=>pinCore_pt hTW hL S aP aM left hW h1 h2) C₀ n p i b hi
  obtain ⟨wle,b3,bfit⟩ := pinEnvelope C₀ n p i b g
  have h := select_pt (partArgs C₀ n p i b) (pinsOut S true) (pinsOut S false) k w B rfl b3 (arm true) (arm false)
  have z := W5ag.of_pt_true h wle bfit
  have ld : (partArgs C₀ n p i b ++ [((k:ℕ):ℤ)]).length=28 := rfl
  rw [ld] at z
  by_cases hk : k=2
  · simpa [hk,pinsOut,S] using z
  · simpa [hk,pinsOut,S] using z

end
end LinearQuerySynthesis.RandomSubcubic.W5bgF
