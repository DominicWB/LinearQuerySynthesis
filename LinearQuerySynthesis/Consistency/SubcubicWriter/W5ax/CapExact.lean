import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompFlag
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aLib
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapFlagT

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecordRoot ComplexFeedbackInput
theorem cap_twin_pf_concrete : ∃ (T : LProg) (C : ℕ), ∀ (base w e d v : ℕ) (P : ArrayPins d) (a : ℕ),
    (∀ x y k, (P x y k).length = v) →
    IsTwin T 6 (fun xs mm => xs = [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ∧
        HeapAt mm a (encAP P))
      (fun _ _ => encGtL (WiredArrayCap.gates base w e P))
      (fun _ => C * (d * d + 1) * (v + (w + e + 6) ^ 3))
      (fun _ => (base + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + C) := by
  obtain ⟨Tr, Cr, hr⟩ := RowsTwin.resizeTab_twin_concrete
  obtain ⟨To, Co, ho⟩ := ovfGates_twin_pf
  obtain ⟨Tl, Cl, hl⟩ := GateTwin.link_twin
  refine ⟨capP Tr To Tl, 2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50, fun base w e d v P a hP => ?_⟩
  have hf : ∀ q < d * (d * 2), (apWord P q).length = v := by
    intro q hq; have hq' : q < WiredArrayCap.N d := hq; unfold apWord; rw [dite_eq_left hq']; exact hP _ _ _
  have lg := twin_out_len (ho (w + e + 5) e (d * (d * 2))) (xs := [((w + e + 5 : ℕ) : ℤ), (e : ℤ),
    ((d * (d * 2) : ℕ) : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  rw [encGtL_len] at lg
  have hpow : ((2 : ℕ) ^ (e + 1)) = 2 ^ (e + 1) := rfl
  have key := cap_pt Tr To Tl Cr Co Cl base w e d v a (apWord P) (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (d * (d * 2)))
    (hr (d * (d * 2)) v (w + e + 5) (apWord P) a hf) (ho (w + e + 5) e (d * (d * 2)))
    (fun aP aG => hl base (d * (d * 2) * (w + e + 5) + (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (d * (d * 2))).length)
      _ _ aP aG (fun g hg => by
        have := ovf_reads (w + e + 5) (2 ^ (e + 1)) (d * (d * 2)) (by omega) g hg
        simpa [Nat.mul_comm] using this)) lg
  have e1 : WiredArrayCap.gates base w e P = WiredProduct.link base
      ((List.range (d * (d * 2))).flatMap fun q => WiredScreen.resize (apWord P q) (w + e + 5))
      (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (d * (d * 2))) := by
    unfold WiredArrayCap.gates; rw [ofFn_ref_eq]; rfl
  rw [e1]
  have ea : encAP P = RowsTwin.encWords (d * (d * 2)) (apWord P) := encAP_words P
  exact TW5.weaken key (fun xs mm _ hx => ⟨hx.1, ea ▸ hx.2⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

theorem capFlag_twin_pf_concrete : ∃ (T : LProg) (C : ℕ), ∀ (base d w e : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)])
      (fun _ _ => [(WiredArrayCap.flag base d w e : ℤ)])
      (fun _ => C * (d * d + 1) * (w + e + 6) ^ 3)
      (fun _ => (base + C * (d * d + 1) * (w + e + 6) ^ 3).size + C) := by
  obtain ⟨To, Co, ho⟩ := ovfGates_twin_pf
  obtain ⟨Tf, Cf, hf⟩ := ovfFlag_twin_pf
  refine ⟨capFlagP To Tf, 16 * Co + 2 * Cf + 60, fun base d w e => ?_⟩
  have lg := twin_out_len (ho (w + e + 5) e (d * (d * 2))) (xs := [((w + e + 5 : ℕ) : ℤ), (e : ℤ),
    ((d * (d * 2) : ℕ) : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  rw [encGtL_len] at lg
  have key := capFlag_pt To Tf Co Cf base d w e (WiredOverflow.flag (w + e + 5) (2 ^ (e + 1)) (d * (d * 2)))
    (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (d * (d * 2))) (ho _ _ _) (hf _ _ _) lg
  have e1 : WiredArrayCap.flag base d w e = base + min (WiredOverflow.flag (w + e + 5) (2 ^ (e + 1)) (d * (d * 2)))
      (d * (d * 2) * (w + e + 5) + (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (d * (d * 2))).length) := rfl
  rw [e1]
  exact TW5.weaken key (fun xs _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)


end LinearQuerySynthesis.RandomSubcubic.FrontTwin