import LinearQuerySynthesis.RandomSubcubic.WalkParams
import LinearQuerySynthesis.RandomSubcubic.GateBank
import LinearQuerySynthesis.RandomSubcubic.Depth

/-! A concrete reverse-indexed dimension schedule for the physical record
reader. Above the cutoff use s=floor(2^floor(log₂ d)/32768); below it use the
terminal circuit *immediately*. In particular no post-terminal stage needs a
positive drop or a local-design hypothesis. -/
namespace LinearQuerySynthesis.RandomSubcubic.PublicDepth
open OracleRecords

def divisor : ℕ := 32768
def cutoff : ℕ := 2^30
def next := Depth.next 1 divisor cutoff
def atDepth (n j : ℕ) := next^[j] (2^n)

theorem reaches (n : ℕ) : atDepth n (4*divisor*n) ≤ cutoff :=
  Depth.reaches (a:=1) (by decide) (by decide) (by decide) n le_rfl

private theorem exists_hit (n : ℕ) : ∃ j, atDepth n j ≤ cutoff := ⟨_,reaches n⟩

def levels (n : ℕ) : ℕ := Nat.find (exists_hit n)

theorem linear (n : ℕ) : levels n ≤ 4*divisor*n := Nat.find_min' _ (reaches n)
theorem terminal (n : ℕ) : atDepth n (levels n) ≤ cutoff := Nat.find_spec (exists_hit n)
theorem active {n j : ℕ} (h : j < levels n) : cutoff < atDepth n j :=
  by
  have hbad := Nat.find_min (exists_hit n) h
  exact Nat.lt_of_not_ge hbad

def d (n i : ℕ) := atDepth n (levels n - i)
def drop (n i : ℕ) := Depth.rows (d n i) / divisor

private theorem pos_next {v : ℕ} (hp : 0<v) : 0 < next v := by
  have h := (Depth.rows_window hp).1
  have hs : Depth.rows v / divisor < Depth.rows v :=
    Nat.div_lt_self (Nat.two_pow_pos _) (by decide)
  unfold next Depth.next Depth.removed
  split
  · simp only [one_mul]; omega
  · exact hp

theorem positive (n j : ℕ) : 0 < atDepth n j := by
  induction j with
  | zero => exact Nat.two_pow_pos _
  | succ j ih => simpa only [atDepth, Function.iterate_succ_apply'] using pos_next ih

theorem bounded (n j : ℕ) : atDepth n j ≤ 2^n := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => simpa only [atDepth, Function.iterate_succ_apply'] using (show next (atDepth n j) ≤ 2^n from (Depth.next_le 1 divisor cutoff _).trans ih)

theorem dim_eq (n i : ℕ) (hi : i ≤ levels n) : dimR (d n 0) (drop n) i = d n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hm := active (n:=n) (j:=levels n-(i+1)) (by omega)
    have hx := (Depth.rows_window (positive n (levels n-(i+1)))).1
    have hs := (Nat.div_le_self (Depth.rows (atDepth n (levels n-(i+1)))) divisor).trans hx
    have e : levels n-i = (levels n-(i+1))+1 := by omega
    rw [dimR, ih (by omega)]
    simp only [drop, d, e]
    rw [show atDepth n (levels n-(i+1)+1) = next (atDepth n (levels n-(i+1))) from Function.iterate_succ_apply' ..]
    simp only [next, Depth.next, hm, ite_true, Depth.removed, one_mul]
    omega

/-- Change only the public dimension fields of a record-reader configuration. -/
def configure (C : Config) (n : ℕ) : Config :=
  { C with J := levels n, d₀ := d n 0, positive := positive n _, drop := drop n }

theorem top (C : Config) (n : ℕ) : dim (configure C n) (configure C n).J = 2^n := by
  change dimR (d n 0) (drop n) (levels n) = _
  rw [dim_eq n _ le_rfl]
  simp [d, atDepth]

theorem terminal_range (C : Config) (n : ℕ) :
    0 < (configure C n).d₀ ∧ (configure C n).d₀ ≤ cutoff := by
  exact ⟨positive n _, by simpa [configure, d] using terminal n⟩

/-- The stage-size conditions for the actual physical comparator, Haar
tail and walk-size lemma follow from the same public schedule. -/
theorem stage (C : Config) (n i : ℕ) (hi : i < levels n) :
    let C' := configure C n
    let a := GateBank.wires C' i
    let s := C'.drop (i+1)
    dim C' (i+1) ≤ 2^n ∧ 30 ≤ a ∧ 2^20 ≤ 2^a ∧ 0 < s ∧
      divisor*s ≤ 2^a ∧ 3*Nat.clog 2 (4*HaarCutoff.order s) ≤ a := by
  dsimp only
  have he : dim (configure C n) (i+1) = d n (i+1) := dim_eq n _ hi
  have hact : cutoff < d n (i+1) := active (by omega : levels n-(i+1)<levels n)
  have hpos : 0 < d n (i+1) := positive n _
  have ha : 30 ≤ GateBank.wires (configure C n) i := by
    unfold GateBank.wires
    rw [he]
    exact (Nat.le_log2 hpos.ne').mpr hact.le
  have hq : 2^20 ≤ 2^(GateBank.wires (configure C n) i) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hdiv : divisor ≤ 2^(GateBank.wires (configure C n) i) := le_trans (by decide : divisor ≤ 2^20) hq
  have hs : (configure C n).drop (i+1) = 2^(GateBank.wires (configure C n) i) / divisor := by
    simp only [GateBank.wires, he]
    rfl
  refine ⟨he.le.trans (bounded n _), ha, hq, hs ▸ Nat.div_pos hdiv (by decide),
    ?_, WalkParams.design_size ha (hs ▸ Nat.div_le_self _ _)⟩
  rw [hs, Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

end LinearQuerySynthesis.RandomSubcubic.PublicDepth
