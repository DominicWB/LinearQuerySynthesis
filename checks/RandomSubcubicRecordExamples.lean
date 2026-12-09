import LinearQuerySynthesis.RandomSubcubic.OracleRecords

/-! The first candidate is the identity and fails on the bottom-right
unit entry. The second candidate swaps the two rows, leaving a zero
internal block, and the same raw address must then return its code. -/
open LinearQuerySynthesis LinearQuerySynthesis.Exec
open LinearQuerySynthesis.RandomSubcubic
open OracleRecords

private def cfg : Config where
  J := 1
  d₀ := 1
  positive := by decide
  drop := fun _ => 1
  L := 1
  K := 1
  K₁ := 2
  K₂ := 1
  Q := 1
  Bbits := 1
  prime := 3
  prec := 8
  rowBits := 8
  zBits := 8
  mixBits := fun _ => 8
  testBits := fun _ => 8
  tolerance := fun _ => 8

private instance : NeZero cfg.Q := ⟨by decide⟩
private def tape : Bank cfg where
  codes := fun _ => [natBits 3 0, natBits 3 1]
  rows := fun _ w => if bitsNat w = 1 then [fun j => .copy j.rev] else []
  perm := fun _ => Equiv.refl _
private def x : ArrayAt cfg 1 := QArr.ofMat 1
private def badTape : Bank cfg := {tape with codes := fun _ => [natBits 3 0]}

#guard !passed tape 0 (mixed tape 0 x (natBits 3 0))
#guard passed tape 0 (mixed tape 0 x (natBits 3 1))
#guard bitsNat (word tape 1 x (undoTag cfg 1) 0) == 1
#guard bitsNat (word badTape 1 x (undoTag cfg 1) 0) == 0

private def raw (mask tag : ℕ) :=
  Fin.append (natBits 3 mask)
    (natBits (addrW 3 2 (card cfg 1)) ((card cfg 1)*2*tag))

#guard bit tape x (raw 1 24) == 1
#guard bit tape x (raw 0 24) == 0
#guard bit badTape x (raw 1 24) == 0
#guard bit tape x (raw 1 32) == 0
