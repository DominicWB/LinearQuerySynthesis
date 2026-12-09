import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Mid5
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib4
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Enc2
set_option autoImplicit false

/-! Supporting definitions and lemmas (`cG`, `cn`, `cLay`, `ctop`, `cI`, `cJ`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead

/-- The index block `Idx.G` of the connector. -/
def cG (d a Q base : ℕ) (Ts Ns : List ℕ) (F : ℕ → List ℕ) : List Gt :=
  Idx.G d a Q (base + RecordTerminalPayload.width a) (RecordTerminalPort.index d a Ts Ns F)

/-- The enable wire `n` of the writer. -/
def cn (d a Q base : ℕ) (Ts Ns : List ℕ) (F : ℕ → List ℕ) : ℕ :=
  base + RecordTerminalPayload.width a + (cG d a Q base Ts Ns F).length

/-- The payload jobs. -/
def cLay (d a Q B base z : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : List Gt :=
  RecordTerminalBatch.layer a Q B (cn d a Q base Ts Ns F + 1) (RecordTerminalPort.data d a z base F A) (d + 1)

def ctop (d a Q B base z : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : ℕ :=
  cn d a Q base Ts Ns F + 1 + (cLay d a Q B base z Ts Ns F A).length

def cI (d a Q base : ℕ) : List ℕ := Idx.idword d a Q (base + RecordTerminalPayload.width a) 0

def cJ (d a Q base : ℕ) : List ℕ := Idx.idword d a Q (base + RecordTerminalPayload.width a) 2

def cl (d a Q B K₁ K₂ base z o : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : WiredChain.Circuit :=
  RecordTerminalTable.emit (ctop d a Q B base z Ts Ns F A)
    (RecordTerminalWriter.row true a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o) (cI d a Q base)

def cn2 (d a Q B K₁ K₂ base z o : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : ℕ :=
  ctop d a Q B base z Ts Ns F A + (cl d a Q B K₁ K₂ base z o Ts Ns F A).code.length

def cr (d a Q B K₁ K₂ base z o : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : WiredChain.Circuit :=
  RecordTerminalTable.emit (cn2 d a Q B K₁ K₂ base z o Ts Ns F A)
    (RecordTerminalWriter.row false a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o) (cJ d a Q base)

def cm (d a Q B K₁ K₂ base z o : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : ℕ :=
  cn2 d a Q B K₁ K₂ base z o Ts Ns F A + (cr d a Q B K₁ K₂ base z o Ts Ns F A).code.length

def cp (d a Q B K₁ K₂ base z o q₂ : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : SelectArray.Plan :=
  SelectArray.select (cm d a Q B K₁ K₂ base z o Ts Ns F A) (List.replicate (K₁ + K₂) z)
    [⟨cn d a Q base Ts Ns F, (cl d a Q B K₁ K₂ base z o Ts Ns F A).out⟩,
      ⟨q₂, (cr d a Q B K₁ K₂ base z o Ts Ns F A).out⟩]

/-- **The connector, encoded, as eight pieces.** -/
theorem conn_enc (d a Q B K₁ K₂ base z o q₁ q₂ : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) :
    encCirc (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Ts Ns F A) =
      encGtL (natG (RecordTerminalPayload.width a) Q) ++ (encGtL (cG d a Q base Ts Ns F) ++
        (encGtL [Gt.and q₁ (Idx.enable d a Q (base + RecordTerminalPayload.width a))] ++
        (encGtL (cLay d a Q B base z Ts Ns F A) ++ (encGtL (cl d a Q B K₁ K₂ base z o Ts Ns F A).code ++
        (encGtL (cr d a Q B K₁ K₂ base z o Ts Ns F A).code ++
        (encGtL (SelectArray.gates (cp d a Q B K₁ K₂ base z o q₂ Ts Ns F A)) ++
          encL (cp d a Q B K₁ K₂ base z o q₂ Ts Ns F A).out)))))) := by
  simp only [encCirc, RecordTerminalPort.connector, published, RecordTerminalWriter.circuit,
    RecordTerminalMux.write, encGtL_append, List.append_assoc]
  rfl

/-! ## Quantities -/

theorem cG_eq (d a Q base : ℕ) (Ts Ns : List ℕ) (F : ℕ → List ℕ) :
    cG d a Q base Ts Ns F = WiredProduct.link (base + RecordTerminalPayload.width a)
      (Idx.P d a (RecordTerminalPort.index d a Ts Ns F)) (RecordTerminalIndex.gates d a Q) := rfl

theorem cG_length (d a Q base : ℕ) (Ts Ns : List ℕ) (F : ℕ → List ℕ) :
    (cG d a Q base Ts Ns F).length = (d + 3) * Idx.W d a + (RecordTerminalIndex.gates d a Q).length + 1 := by
  rw [cG_eq, WiredProduct.length, idxPins_len]

theorem cLay_length (d a Q B base z : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) :
    (cLay d a Q B base z Ts Ns F A).length = (d + 1) * RecordTerminalBatch.cost a Q B :=
  RecordTerminalBatch.size_layer _ _ _ _ _ _

theorem code_length (a Q B : ℕ) : (RecordTerminalPayload.code a Q B).length + 3 * RecordTerminalPayload.width a + 1 =
    RecordTerminalBatch.cost a Q B := by
  simp [RecordTerminalBatch.cost]; ring

/-- The register words of the index program. -/
theorem refs_eq (d a Q b j : ℕ) :
    Idx.refs d a Q b j = (wout (Idx.W d a) (d + 3) (letsProg (d + 3) (RecordTerminalIndex.es (Idx.W d a) d Q))
      (letsReg (d + 3) (RecordTerminalIndex.es (Idx.W d a) d Q) (d + 3 + j))).map
        (WiredProduct.port b ((d + 3) * Idx.W d a + (RecordTerminalIndex.gates d a Q).length)) := rfl

theorem enable_eq (d a Q b : ℕ) :
    [Idx.enable d a Q b] = (Idx.refs d a Q b 1).take 1 := by
  have hl : (Idx.refs d a Q b 1).length = Idx.W d a := by
    rw [refs_eq, List.length_map, wout_length]
  have hpos : 0 < (Idx.refs d a Q b 1).length := by rw [hl]; simp [Idx.W, RecordTerminalIndex.width]
  obtain ⟨x, l, hx⟩ := List.exists_cons_of_length_pos hpos
  simp [Idx.enable, hx]

theorem idword_eq (d a Q b j : ℕ) :
    Idx.idword d a Q b j = (Idx.refs d a Q b j).take (Nat.clog 2 (d + 1)) := rfl

theorem idword_length (d a Q b j : ℕ) :
    (Idx.idword d a Q b j).length = min (Nat.clog 2 (d + 1)) (Idx.W d a) := by
  rw [idword_eq, List.length_take, refs_eq, List.length_map, wout_length]

theorem out_length (a Q B : ℕ) : (RecordTerminalPayload.out a Q B).length = RecordTerminalPayload.width a :=
  wout_length _ _ _ _

theorem row_length (fst : Bool) (a d Q B K₁ K₂ base z o i : ℕ) :
    (RecordTerminalWriter.row fst a d Q B K₁ K₂ base z o i).length = K₁ + min K₂ (RecordTerminalPayload.width a) := by
  rw [row_eq, rowG_length, out_length]

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
