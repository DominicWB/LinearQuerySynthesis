import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Bridge
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
open IBC IBC.LP IBC.LP.TC IBC.LP.W5bc OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin
attribute [-instance] Refined.instEnumPiFin
noncomputable section

abbrev mask := (List.range 47).map (fun x=>decide (x∈preIdx))


theorem zipFilter (l : List ℕ) (params : List ℕ) :
    (l.map fun x=>if x∈preIdx then params.getD x 0 else 0) =
    (l.map fun x=>decide (x∈preIdx)).zipWith (fun on x=>if on then params.getD x 0 else 0) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.zipWith_cons_cons, decide_eq_true_eq, ih]

set_option maxRecDepth 100000 in
theorem mask_eq : mask = [true,true,true,true,true,true,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true] := by decide

def asPar (I : Inp) : RwC.RPar :=
  ⟨I.W,I.k,I.s,I.L,I.qQ,2^I.Bb,I.K₁,I.K₂,0,1,I.cWB,I.cWc,I.cMA,I.tD⟩

def params (R : RwC.RPar) : List ℕ := Gen.RowT.prms R 0 1 2 (2+R.s) (3+R.s+(R.K₁+R.K₂+R.Kh+R.bF))

def masked (P : List ℕ) : List ℕ := (List.range 47).map (fun x=>if x∈preIdx then P.getD x 0 else 0)

theorem unpack (P : List ℕ) : masked P = mask.zipWith (fun on x=>if on then P.getD x 0 else 0) (List.range 47) :=
  zipFilter _ P

theorem generic (I : Inp) : I.preList = masked (params (asPar I)) := by
  rw [unpack,mask_eq]
  rfl

theorem asPar_eq (C : Config) (i q : ℕ) :
    asPar (ofC C i q) = RecordRowKinds.par C i q := by
  have cwb : (ofC C i q).cWB = Enum.card (Scr C.K₁ C.K₂ C.Q × Bool) := by
    simp only [Scr, Enum.card_prod,Enum.card_bool,Enum.card_fin]; rfl
  have cwc : (ofC C i q).cWc = Enum.card (WcT C.K₁ C.K₂ C.Q) := by
    simp only [WcT,Scr, Enum.card_prod,Enum.card_bool,Enum.card_fin]; rfl
  unfold asPar
  rw [width_eq,cwb,cwc,Inp.tD,aq_eq]
  rfl

theorem pre_eq (C₀ n p i : ℕ) :
    (ofC (final C₀ n p) i (SubcubicFile.rowQ n p)).preList = preList C₀ n p i := by
  rw [generic,asPar_eq]
  rfl

end
end LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
