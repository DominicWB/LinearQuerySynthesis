import LinearQuerySynthesis.Consistency.RowLayout.W5af.RowTopEq
set_option autoImplicit false

/-!
# Facts about the joined row layout used by the glue

* `lay_wf`: the joined row layout `lay.gs` is well formed from `lay.F.base` at every level `i < J`
 of the scheduled configuration (the package's `RecordWordRowJoined.Layout.joined`, applied at the
 zero register and the zero inputs; `Widths` from `widths` and `pub_final`);
* `lay_reads`: hence every gate of `lay.gs` reads below `|inPins| + |lay.gs|` (`link_twin`
 hypothesis);
* `freqEnd_le`, `outN_le`: the two numbers of the layout's `output` map are at most
 `|inPins| + |lay.gs|` and `|lay.gs|` (fit width for `portMap_twin_W5ba`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin

attribute [-instance] Refined.instEnumPiFin

theorem gt_reads_mono {k k' : ℕ} {g : Gt} (h : g.Reads k) (hk : k ≤ k') : g.Reads k' := by
  cases g with
  | const _ => trivial
  | not i => exact lt_of_lt_of_le h hk
  | and i j => exact ⟨lt_of_lt_of_le h.1 hk, lt_of_lt_of_le h.2 hk⟩
  | xor i j => exact ⟨lt_of_lt_of_le h.1 hk, lt_of_lt_of_le h.2 hk⟩

theorem reads_of_wf : type_of% @_root_.LinearQuerySynthesis.Gen.reads_of_WF := @_root_.LinearQuerySynthesis.Gen.reads_of_WF

/-- **The joined row layout is well formed** at every level `i < J` of the scheduled configuration. -/
theorem lay_wf (C₀ n p i : ℕ) (hi : i < (final C₀ n p).J) :
    WF (rowLay C₀ n p i).F.base (rowLay C₀ n p i).gs := by
  have : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)
  have H := RecordRowKinds.pub_final C₀ n p i hi
  have Hw := RecordRowKinds.widths H
  have hk : NeZero (rowLay C₀ n p i).R.k :=
    ⟨Nat.ne_of_gt (dimR_pos (final C₀ n p).drop (final C₀ n p).positive i)⟩
  have hB : NeZero (rowLay C₀ n p i).R.B := instNeZeroTwoPow (final C₀ n p).Bbits
  have J := RecordWordRowJoined.Layout.joined (rowLay C₀ n p i)
    (Aq := RecordRowKinds.Aq (final C₀ n p) i (SubcubicFile.rowQ n p)) (q := 0) Hw (fun _ => 0)
    (0, (0, 0)) ⟨0, Nat.two_pow_pos _⟩ (natBits _ 0)
    (by simp [RwC.RPar.mN]) (by simp [RwC.RPar.aN]) (by simp [RwC.RPar.offN])
    (by rw [bitsNat_natBits (Nat.two_pow_pos _)]; simp [RwC.RPar.NN])
    (by simp) (Nat.two_pow_pos _) (by simp) (fun j hj => by simp)
    (fun j _ => ⟨by simp, by positivity⟩)
  exact J.1

/-- **Every gate of `lay.gs` reads below `|inPins| + |lay.gs|`.** -/
theorem lay_reads (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) :
    ∀ g ∈ (rowLay C₀ n p i).gs, g.Reads ((inPinsAt C₀ n p i b).length + (rowLay C₀ n p i).gs.length) := by
  have h := reads_of_wf (lay_wf C₀ n p i hi)
  have e : (inPinsAt C₀ n p i b).length = (rowLay C₀ n p i).F.base :=
    RecordRowKinds.inPins_length _ _ _ _
  rw [e]
  exact h

/-- The first number of the layout's `output` map. -/
theorem freqEnd_le (C₀ n p i b : ℕ) :
    (rowLay C₀ n p i).freqEnd ≤ (inPinsAt C₀ n p i b).length + (rowLay C₀ n p i).gs.length := by
  have e : (inPinsAt C₀ n p i b).length = (rowLay C₀ n p i).F.base :=
    RecordRowKinds.inPins_length _ _ _ _
  rw [e]
  show (rowLay C₀ n p i).F.base + (rowLay C₀ n p i).F.gateList.length ≤ _
  have : (rowLay C₀ n p i).gs.length = (rowLay C₀ n p i).F.gateList.length +
      ((rowLay C₀ n p i).pins.length + (rowLay C₀ n p i).D.gateList.length + 1) := by
    rw [RecordWordRowJoined.Layout.gs, List.length_append, WiredProduct.length]
  omega

/-- The second number of the layout's `output` map. -/
theorem outN_le (C₀ n p i : ℕ) :
    (rowLay C₀ n p i).pins.length + (rowLay C₀ n p i).D.gateList.length ≤ (rowLay C₀ n p i).gs.length := by
  have : (rowLay C₀ n p i).gs.length = (rowLay C₀ n p i).F.gateList.length +
      ((rowLay C₀ n p i).pins.length + (rowLay C₀ n p i).D.gateList.length + 1) := by
    rw [RecordWordRowJoined.Layout.gs, List.length_append, WiredProduct.length]
  omega

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis

