import LinearQuerySynthesis.RandomSubcubic.GateFactor
import LinearQuerySynthesis.RandomSubcubic.AddressKernel

/-! The physical bank uses a fixed cyclic exchange of the kept and dropped
rows. Both permutation tags can be computed directly from the numeric index;
they need neither a sampled table nor access to any QC matrix. -/
namespace LinearQuerySynthesis.RandomSubcubic.FrontPermutation
open OracleRecords SLC

def rot (k s x : ℕ) := if x<k then s+x else if x<k+s then x-k else x
def idx {k s L : ℕ} (x : TgR L s (Fin k)) := (Enum.equiv x).val
def perm (k s L : ℕ) := Equiv.sumCongr (frontPerm k s) (Equiv.refl (Fin L))

theorem forward {k s L : ℕ} (x : TgR L s (Fin k)) : idx (perm k s L x) = rot k s (idx x) := by
  have ee (y : Fin k ⊕ Fin s) : idx (Sum.inl y : TgR L s (Fin k))=(finSumFinEquiv y).val := by
    rcases y with a|b <;> rfl
  rcases x with (a|b)|c
  · change idx (Sum.inl (frontPerm k s (Sum.inl a)) : TgR L s (Fin k)) = rot k s a
    rw [ee,frontPerm_kept,rot,ite_eq_left a.isLt]
  · change idx (Sum.inl (frontPerm k s (Sum.inr b)) : TgR L s (Fin k)) = rot k s (k+b)
    rw [ee,frontPerm_internal,rot,ite_eq_right (by omega),ite_eq_left (by have := b.isLt; omega)]
    omega
  · change k+s+c=rot k s (k+s+c)
    simp only [rot,ite_eq_right (by omega : ¬k+s+c.val<k),ite_eq_right (by omega : ¬k+s+c.val<k+s)]

theorem inverse {k s L : ℕ} (x : TgR L s (Fin k)) : idx ((perm k s L).symm x) = rot s k (idx x) := by
  have h := forward ((perm k s L).symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  unfold rot
  split_ifs <;> omega

theorem code {k s L K : ℕ} (inv : Bool) (x : TgR L s (Fin k)) :
    codePerm (K₁:=K) (if inv then (perm k s L).symm x else perm k s L x) =
      natBits K (if inv then rot s k (idx x) else rot k s (idx x)) := by
  cases inv
  · exact congrArg (natBits K) (forward x)
  · exact congrArg (natBits K) (inverse x)

end LinearQuerySynthesis.RandomSubcubic.FrontPermutation
