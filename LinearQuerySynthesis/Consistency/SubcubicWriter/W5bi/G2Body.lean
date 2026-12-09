import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FrontChecked
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PhasePorts
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PChosen
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.BodyFrameEncoding

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload FrontTwin


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000 in
private theorem bodyForFrame (Tf : LProg) (Cf : ℕ)
  (hf :
    ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ),
      FrontOK H →
        IsTwin Tf 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm) (fun _ _ => encGtL H.front)
          (fun _ => Cf * frontWork H) fun _ => (frontNum H + Cf * frontWork H).size + frontLit H + Cf)
  (Tp : LProg) (Cp : ℕ)
  (hp :
    ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ),
      FrontOK H →
        IsTwin Tp 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm) (fun _ _ => encL (portList H))
          (fun _ => Cp * frontWork H) fun _ => (frontNum H + Cp * frontWork H).size + frontLit H + Cp)
  (Tc : LProg) (Cc : ℕ)
  (hc :
    ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ),
      FrontOK H →
        IsTwin Tc 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm) (fun _ _ => encAP H.chosen)
          (fun _ => Cc * frontWork H) fun _ => (frontNum H + Cc * frontWork H).size + frontLit H + Cc)
  (Taff : LProg) (Caff : ℕ)
  (haff :
    ∀ (a s m : ℕ),
      IsTwin Taff 3 (fun xs _ => xs = [↑a, ↑s, ↑m]) (fun _ _ => encL (List.map (fun i => a + s * i) (List.range m)))
        (fun _ => Caff * (m + 1)) fun _ => (a + s * m).size + Caff)
  (Tpay : LProg) (cpay jpay : ℕ)
  (hpay :
    ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ),
      i < (final C₀ n p).J →
        IsTwin Tpay 29
          (fun xs m => xs = payArgs H aC aπ ∧ HeapAt m aC (encAP H.chosen) ∧ HeapAt m aπ (encPerm (H.F.bank.perm i)))
          (fun _ _ => encGtL (SubcubicFile.payGates H) ++ encPay8 (SubcubicFile.payPins H))
          (fun _ => tailWork C₀ n p i cpay jpay) fun _ =>
          (H.base + H.front.length + tailWork C₀ n p i cpay jpay).size + cpay * (tailSmall C₀ n p i + 1))
  (Tread : LProg) (cread : ℕ)
  (hread :
    ∀ (b K : ℕ) (tag : List ℕ) (ps : Fin 8 → List ℕ) (aR aZ : ℕ),
      3 ≤ tag.length →
        (∀ (j : Fin 8), (ps j).length = K) →
          IsTwin Tread 5
            (fun xs m => xs = [↑b, ↑K, ↑aR, ↑aZ, 3] ∧ HeapAt m aR (encPay8 ps) ∧ HeapAt m aZ (encL (List.take 3 tag)))
            (fun _ _ => encGtL (RecordDispatchKinds.mux b tag ps).code) (fun _ => cread * (K + 1)) fun _ =>
            (b + 24 * K + 11).size + cread)
  (c : ℕ) (hc_def : c = 200 * (Cf + Cp + Cc + Caff + cpay + cread + 1)) (C₀ n p : ℕ) (R : Recipe (final C₀ n p))
  (i aK aU : ℕ) (hi : i < (final C₀ n p).J) 
  (fp : (SubcubicFile.bodies R i).payload = (readC R i).out) (H : ChildFrame C₀ n p i (final C₀ n p)) (hok : FrontOK H)
  (fc : (SubcubicFile.bodies R i).code = H.front ++ SubcubicFile.payGates H ++ (readC R i).code)
  (fa : (SubcubicFile.bodies R i).active = H.active) (ff : (SubcubicFile.bodies R i).childOK = H.flag)
  (fwn : (SubcubicFile.bodies R i).winner = H.winner) (fch : (SubcubicFile.bodies R i).child = H.fullChild)
  (hrows : H.ds = H.F.bank.codes i) (idn' : Bilinear.BaseIdentity H.recipe.formula)
  (hrc :
    readC R i =
      RecordDispatchKinds.mux (H.base + H.front.length + (SubcubicFile.payGates H).length)
        (tagPins (final C₀ n p) (exponent C₀ n p) (i + 1)) (SubcubicFile.payPins H)) :
  IsTwin (bodyP Tf Tp Tc Taff Tpay Tread) 64
    (fun xs m => xs = frontArgs H aK aU ++ pubArgs C₀ n p i ∧ FrontHeap H aK aU m)
    (fun _ _ => encBody (SubcubicFile.bodies R i)) (fun _ => c * (frontWork H + 1) + tailWork C₀ n p i c (jpay + 2))
    fun _ =>
    (frontNum H + width (final C₀ n p) (exponent C₀ n p) (i + 1) + (SubcubicFile.bodies R i).code.length +
              c * (frontWork H + 1) +
            tailWork C₀ n p i c (jpay + 2)).size +
        frontLit H +
      c * (tailSmall C₀ n p i + 1) := by
  have G := assembledForFrame Tf Cf hf Tp Cp hp Tc Cc hc Taff Caff haff Tpay cpay jpay hpay Tread cread hread c hc_def C₀ n p R i aK aU hi H hok fc hrows idn'
  have houtput := bodyFrameEncoding C₀ n p R i hi fp H hok fc fa ff fwn fch hrows idn' hrc
  exact stageOutput
    (P := fun xs m => xs = frontArgs H aK aU ++ pubArgs C₀ n p i ∧ FrontHeap H aK aU m)
    houtput G

/-- **G2, the level body as a twin** (the target `body_twin`). -/
theorem body_twin_of_parts (hFront : front_twin_stmt) (hPorts : ports_twin_stmt)
    (hChosen : chosen_twin_stmt) (hPayload : pay_twin_lt_proved_stmt) : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p : ℕ) (R : Recipe (final C₀ n p)) (i aK aU : ℕ),
    FrontOK (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) → i < (final C₀ n p).J →
    Bilinear.BaseIdentity R.formula →
    IsTwin T 64
      (fun xs m => xs = frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++
          pubArgs C₀ n p i ∧
        FrontHeap (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU m)
      (fun _ _ => encBody (SubcubicFile.bodies R i))
      (fun _ => c * (frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        tailWork C₀ n p i c j)
      (fun _ => bodyFit R i c j) := by
  obtain ⟨Tf, Cf, hf⟩ := hFront
  obtain ⟨Tp, Cp, hp⟩ := hPorts
  obtain ⟨Tc, Cc, hc⟩ := hChosen
  obtain ⟨Taff, Caff, haff⟩ := affine_twin
  obtain ⟨Tpay, cpay, jpay, hpay⟩ := hPayload
  obtain ⟨Tread, cread, hread⟩ := read_twin
  obtain ⟨c, hc_def⟩ : ∃ c, c = 200 * (Cf + Cp + Cc + Caff + cpay + cread + 1) := ⟨_, rfl⟩
  refine ⟨bodyP Tf Tp Tc Taff Tpay Tread, c, jpay + 2, fun C₀ n p R i aK aU hok hi idn => ?_⟩
  -- facts that need the frame `⟨R, R.lists i⟩` itself
  obtain ⟨fc, fa, ff, fwn, fp, fch⟩ := bodies_fields R i
  have hrows : (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).ds =
      (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).F.bank.codes i := rfl
  have idn' : Bilinear.BaseIdentity
      (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).recipe.formula := idn
  have hrc : readC R i = RecordDispatchKinds.mux
      ((⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).base +
        (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).front.length +
        (SubcubicFile.payGates (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p))).length)
      (tagPins (final C₀ n p) (exponent C₀ n p) (i+1))
      (SubcubicFile.payPins (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p))) := by
    simp only [readC, List.length_append]; rw [← Nat.add_assoc]; rfl
  exact bodyForFrame Tf Cf hf Tp Cp hp Tc Cc hc Taff Caff haff Tpay cpay jpay hpay Tread cread hread
    c hc_def C₀ n p R i aK aU hi fp ⟨R, R.lists i⟩ hok fc fa ff fwn fch hrows idn' hrc

abbrev body_twin_stmt : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p : ℕ) (R : Recipe (final C₀ n p)) (i aK aU : ℕ),
    FrontOK (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) → i < (final C₀ n p).J →
    Bilinear.BaseIdentity R.formula →
    IsTwin T 64
      (fun xs m => xs = frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++
          pubArgs C₀ n p i ∧
        FrontHeap (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU m)
      (fun _ _ => encBody (SubcubicFile.bodies R i))
      (fun _ => c * (frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        tailWork C₀ n p i c j)
      (fun _ => bodyFit R i c j)

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis

