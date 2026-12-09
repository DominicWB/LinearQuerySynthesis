import LinearQuerySynthesis.RandomSubcubic.FlattenRecord
import LinearQuerySynthesis.RandomSubcubic.CachedCoefficient

/-! The ordinary-column word writer has exactly the same two lookup semantics
as the terminal writer on a flattened degree/index register. No mass-sum
bound is needed. In particular this retains modular records and default labels
on tapes on which the mathematical encoder is not a state preparation. -/
namespace LinearQuerySynthesis.RandomSubcubic.FlattenColumnWords
open Exec TermS FlattenRecord
variable {L k Q B K₁ K₂ : ℕ} [NeZero k] [NeZero B]
abbrev A (L k : ℕ) := Fin (L+1) × Fin k
private theorem labelCode (x : Source (A L k)) :
    codeCol (K₁:=K₁) (0:Fin k) (lgC 0 x) = natBits K₁ (codeOf (E x)) := by
  rw [ColS.codeCol_lgC]
  cases x with
  | inl y =>
    rw [ColS.codeV,ColS.idx_inl,ite_eq_left (show (Enum.equiv y:ℕ)<(L+1)*k from (Enum.equiv y).isLt)]
    rfl
  | inr v =>
    rw [ColS.codeV,ColS.idx_inr,ColS.card_pair,ite_eq_right (Nat.lt_irrefl _)]
    rfl

private theorem decoded (w : Fin K₁→ZMod 2) :
    E (decCol (L:=L) (0:Fin k) w) = if h:bitsNat w<2*N (A L k) ∧ bitsNat w%2=0
      then Sum.inl ⟨bitsNat w/2,by change bitsNat w/2<N (A L k);omega⟩ else Sum.inr () := by
  apply Enum.equiv.injective
  apply Fin.ext
  rw [enumE,ColS.decCol_idx]
  unfold ColS.x2V
  change (if bitsNat w<2*N (A L k) ∧ bitsNat w%2=0 then _ else _) = _
  split_ifs <;> rfl

theorem both (m : A L k → ℚ) (hm : ∀ i,0≤m i) (p : A L k→ℕ) (t : Fin Q) (w : Fin K₁→ZMod 2) :
    let r := ampRecs Q (colLabels L k) m p
    wordR₁ K₁ K₂ Q B (codeCol (0:Fin k)) r (lgC 0) t =
        WiredTerminal.first K₁ K₂ Q B (flat m) (flat p) t ∧
      wordR₂ K₁ K₂ Q B (decCol (0:Fin k)) r w =
        WiredTerminal.second K₁ K₂ Q B (flat m) (flat p) (bitsNat w) := by
  dsimp only
  rw [colLabels_eq]
  let d := N (A L k)
  let ms := flat m
  let ph := flat p
  have pos (i) : 0≤ms i := hm _
  change wordR₁ _ _ _ _ _ (src Q m p) _ _ = _ ∧ wordR₂ _ _ _ _ _ (src Q m p) _ = _
  constructor
  · let y := WiredTerminal.label (d:=d) (WiredTerminal.pick d t (cumF Q ms))
    let x := (E (α:=A L k)).symm y
    have ex : E x = y := Equiv.apply_symm_apply _ _
    by_cases good : cumF Q ms d ≤ Q
    · have sumS : ∑ i, (src Q m p).len i=Q := (total Q m p).trans (ampRecs_sum Q pos ph good)
      have chosen := WiredTerminal.pick_interval ms pos t
      change leftOf Q ms y≤t ∧ (t:ℕ)<leftOf Q ms y+lenOf Q ms y at chosen
      have hx : ivLeft Enum.equiv (src Q m p).len (Enum.equiv x)=leftOf Q ms y := by
        rw [←left,ex];exact ampRecs_left Q pos ph y
      have lenX : (src Q m p).len x=lenOf Q ms y := by rw [←lengths,ex];exact ampRecs_len Q ms ph y
      have hit := ivLabel_eq Enum.equiv _ sumS t x (hx ▸ chosen.1) (by rw [hx,lenX];exact chosen.2)
      unfold wordR₁ WiredTerminal.first
      rw [dite_eq_left sumS,ite_eq_left good,hit,labelCode,←rec m p x,ex]
      exact congrArg (Fin.append _) (WiredTerminal.rec_mod ms pos ph y)
    · have no : (∑ i, (src Q m p).len i)≠Q := by
        rw [total];change (∑ i, (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph).len i)≠_
        rw [WiredTerminal.total_len ms pos ph]; change max (cumF Q ms d) Q≠Q;omega
      unfold wordR₁ WiredTerminal.first
      rw [dite_eq_right no,ite_eq_right good]
  · unfold wordR₂ WiredTerminal.second
    rw [←rec m p,decoded]
    exact congrArg (Fin.append 0) (WiredTerminal.rec_mod ms pos ph _)

end LinearQuerySynthesis.RandomSubcubic.FlattenColumnWords
