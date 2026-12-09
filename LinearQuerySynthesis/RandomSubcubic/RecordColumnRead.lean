import LinearQuerySynthesis.RandomSubcubic.FlattenColumnWords
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalRead

/-! Reuse the physical two-lookup writer on the actual internal column,
without conditioning on validity or assuming any bound on the sum of masses.
The interface to the upstream arithmetic is a family of signed pins, not a
table of already computed output words. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumnRead
open Exec ColumnCache TermS FlattenRecord WiredTerminal SLC WiredChain WiredProduct
set_option maxHeartbeats 1000000
variable {s k K L : ℕ} [NeZero k]
abbrev MatrixQ (s k : ℕ) := Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC
abbrev dims (L k : ℕ) := (L+1)*k

omit [NeZero k] in
theorem positive (cache : List (QArr 1 k)) (i : Fin (L+1) × Fin k) :
    0 ≤ mass cache i := by
  unfold mass
  split_ifs
  · rfl
  · unfold QC.normSq
    exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem both (Q prec bB b bz P K₁ K₂ : ℕ) (V : MatrixQ s k)
    (z : Grid (2^K) L) (i : Fin s) (t : Fin Q) (w : Fin K₁→ZMod 2) :
    let cache := (data b bz P V z i).val.reverse
    let r := colRecsQ Q prec bB b bz K P V (.inl (.inr i)) z
    let m := flat (mass (L:=L) cache)
    let p := flat (phase (L:=L) prec bB cache)
    wordR₁ K₁ K₂ Q (2^bB) (codeCol (0:Fin k)) r (lgC 0) t = first K₁ K₂ Q (2^bB) m p t ∧
    wordR₂ K₁ K₂ Q (2^bB) (decCol (0:Fin k)) r w = second K₁ K₂ Q (2^bB) m p (bitsNat w) := by
  dsimp only
  rw [←ColumnCache.recs Q prec bB b bz P V z i]
  exact FlattenColumnWords.both _ (positive _) _ t w

theorem selected (Q prec bB b bz P K₁ K₂ tag : ℕ) (V : MatrixQ s k)
    (z : Grid (2^K) L) (i : Fin s) (t : Fin Q) (w : Fin K₁→ZMod 2) :
    let cache := (data b bz P V z i).val.reverse
    let r := colRecsQ Q prec bB b bz K P V (.inl (.inr i)) z
    let m := flat (mass (L:=L) cache)
    let p := flat (phase (L:=L) prec bB cache)
    (if tag=1 then first K₁ K₂ Q (2^bB) m p t
      else if tag=2 then second K₁ K₂ Q (2^bB) m p (bitsNat w) else 0) =
      (if tag=1 then wordR₁ K₁ K₂ Q (2^bB) (codeCol (0:Fin k)) r (lgC 0) t
       else if tag=2 then wordR₂ K₁ K₂ Q (2^bB) (decCol (0:Fin k)) r w else 0) := by
  obtain ⟨h,j⟩ := both Q prec bB b bz P K₁ K₂ V z i t w
  dsimp only at h j ⊢
  rw [h,j]
open RecordTerminalRead

noncomputable abbrev masses (b bz P : ℕ) (V : MatrixQ s k) (zgrid : Grid (2^K) L) (i : Fin s) :=
  flat (mass (L:=L) (data b bz P V zgrid i).val.reverse)
noncomputable abbrev phases (prec bB b bz P : ℕ) (V : MatrixQ s k) (zgrid : Grid (2^K) L) (i : Fin s) :=
  flat (phase (L:=L) prec bB (data b bz P V zgrid i).val.reverse)

/-- A single bounded-fan-in list, on signed prefix and phase pins, emits either ordinary
column record of the actual reference evaluator. The size guarantee is worst-case over tapes. -/
theorem physical {a Q prec bB b bz P K₁ K₂ base z o q₁ q₂ tag : ℕ}
    (V : MatrixQ s k) (zgrid : Grid (2^K) L) (i : Fin s) (t : Fin Q) (w : Fin K₁→ZMod 2)
    (x : Mem) (src : ℕ→List ℕ) (p : ℕ→ℕ→List ℕ)
    (ha:0<a) (hq:Q+1≤2^a) (hb:(2^bB)≤2^a) (hw:K₂≤RecordTerminalPayload.width a)
    (hW:0<Idx.W (dims L k) a) (hzW:Idx.h (dims L k)≤Idx.W (dims L k) a)
    (ht:(t:ℕ)≤2^a) (hN:bitsNat w≤2^a) (hd:2*(dims L k)≤2^a) (hF:∀ l≤(dims L k),cumF Q (masses b bz P V zgrid i) l≤2^a)
    (A:∀ j<RecordTerminalIndex.source (dims L k),Holds x (src j) (Idx.W (dims L k) a)
      (RecordTerminalIndex.numerals (cumF Q (masses b bz P V zgrid i)) t (bitsNat w) j) ∧ Below base (src j))
    (hv : ∀ l≤(dims L k),∀ j<3,RecordTerminalBatch.fields Q (masses b bz P V zgrid i) (phases prec bB b bz P V zgrid i) l j≤2^a)
    (H : ∀ l≤(dims L k),∀ j<3,Holds x (p l j) (RecordTerminalPayload.width a)
      (RecordTerminalBatch.fields Q (masses b bz P V zgrid i) (phases prec bB b bz P V zgrid i) l j:ℤ) ∧ Below base (p l j))
    (hz:z<base) (ho:o<base) (h0:x z=0) (h1:x o=1) (hf:q₁<base) (hg:q₂<base)
    (fok:x q₁=1 ↔ tag=1) (gok:x q₂=1 ↔ tag=2) :
    let records := colRecsQ Q prec bB b bz K P V (.inl (.inr i)) zgrid
    let c:=published (dims L k) a Q (2^bB) K₁ K₂ base z o q₁ q₂ src p
    CircuitOK base (K₁+K₂) c ∧ c.code.length≤
      (RecordTerminalIndex.source (dims L k)*Idx.W (dims L k) a+(2+6*(Idx.W (dims L k) a)^2*(7*(dims L k)+56))+1)+1+
      ((dims L k)+1)*(3*RecordTerminalPayload.width a+(2+6*(RecordTerminalPayload.width a)^2*120)+1)+
      12*(K₁+K₂)*((dims L k)+1) ∧
      evaluate base c x=List.ofFn
        (if tag=1 then wordR₁ K₁ K₂ Q (2^bB) (codeCol (0:Fin k)) records (lgC 0) t
        else if tag=2 then wordR₂ K₁ K₂ Q (2^bB) (decCol (0:Fin k)) records w else 0) := by
  let ms := masses b bz P V zgrid i
  let ph := phases prec bB b bz P V zgrid i
  have pos (j) : 0≤ms j := positive _ _
  obtain ⟨ok,cost,ev⟩ := RecordTerminalRead.complete x ms ph src p ha hq (Nat.two_pow_pos _) hb hw
    hW hzW pos ht hN hd hF A hv H hz ho h0 h1 hf hg fok gok
  refine ⟨ok,cost,ev.trans ?_⟩
  exact congrArg List.ofFn (selected Q prec bB b bz P K₁ K₂ tag V zgrid i t w)

end LinearQuerySynthesis.RandomSubcubic.RecordColumnRead
