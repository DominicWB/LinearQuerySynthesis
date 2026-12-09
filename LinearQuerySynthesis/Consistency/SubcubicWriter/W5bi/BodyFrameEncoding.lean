import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.BodyFrameProgram

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload FrontTwin


set_option maxRecDepth 8192
theorem bodyFrameEncoding (C₀ n p : ℕ) (R : Recipe (final C₀ n p))
  (i : ℕ) (hi : i < (final C₀ n p).J) 
  (fp : (SubcubicFile.bodies R i).payload = (readC R i).out) (H : ChildFrame C₀ n p i (final C₀ n p)) (hok : FrontOK H)
  (fc : (SubcubicFile.bodies R i).code = H.front ++ SubcubicFile.payGates H ++ (readC R i).code)
  (fa : (SubcubicFile.bodies R i).active = H.active) (ff : (SubcubicFile.bodies R i).childOK = H.flag)
  (fwn : (SubcubicFile.bodies R i).winner = H.winner) (fch : (SubcubicFile.bodies R i).child = H.fullChild)
  (hrows : H.ds = H.F.bank.codes i) (idn' : Bilinear.BaseIdentity H.recipe.formula)
  (hrc :
    readC R i =
      RecordDispatchKinds.mux (H.base + H.front.length + (SubcubicFile.payGates H).length)
        (tagPins (final C₀ n p) (exponent C₀ n p) (i + 1)) (SubcubicFile.payPins H)) :
    (let b := H.base + H.front.length + (SubcubicFile.payGates H).length
      let K := AssembledBit.K (final C₀ n p)
      let read := RecordDispatchKinds.mux b (tagPins (final C₀ n p) (exponent C₀ n p) (i+1)) (SubcubicFile.payPins H)
      encGtL H.front ++ (encGtL (SubcubicFile.payGates H) ++ (encGtL read.code ++
        ([(H.active : ℤ), (H.flag : ℤ), (K : ℤ)] ++ (encL H.winner ++ ([(K : ℤ)] ++
          (encL ((List.range K).map fun t => b + 18*K + 2 + 3*t) ++ ([(H.fullChild.length : ℤ)] ++ encL H.fullChild)))))))) = encBody (SubcubicFile.bodies R i) := by
  have hct : ComplexWireChain.Certified H.F.K := hok.cert
  have hwin : H.winner.length = AssembledBit.K (final C₀ n p) := winner_length H hi hct
  have hpinsL : ∀ j, (SubcubicFile.payPins H j).length = AssembledBit.K (final C₀ n p) :=
    payPins_length H hi hct idn' hrows hok.perm
  obtain ⟨htake, htagl⟩ := tag_take (dim (final C₀ n p) (i+1)) (AssembledBit.W (final C₀ n p))
    (exponent C₀ n p (i+1)) (W_ge _)
  -- the output is the encoded level body
  have hro := read_out (H.base + H.front.length + (SubcubicFile.payGates H).length)
    (AssembledBit.K (final C₀ n p)) (tagPins (final C₀ n p) (exponent C₀ n p) (i+1))
    (SubcubicFile.payPins H) htagl hpinsL
  exact encodedFromFields (SubcubicFile.bodies R i) H.front (SubcubicFile.payGates H) (RecordDispatchKinds.mux (H.base + H.front.length + (SubcubicFile.payGates H).length) (tagPins (final C₀ n p) (exponent C₀ n p) (i+1)) (SubcubicFile.payPins H)).code
    H.active H.flag (AssembledBit.K (final C₀ n p)) H.winner H.fullChild (fun t => (H.base + H.front.length + (SubcubicFile.payGates H).length) + 18 * AssembledBit.K (final C₀ n p) + 2 + 3 * t)
    (by rw [fc, hrc, List.append_assoc])
    fa ff fwn hwin ((fp.trans (congrArg (fun t => t.out) hrc)).trans hro) fch

end BodyTwin
end RandomSubcubic
end LinearQuerySynthesis
