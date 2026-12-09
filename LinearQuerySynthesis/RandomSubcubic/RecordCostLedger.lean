import LinearQuerySynthesis.RandomSubcubic.RecordCostFile

/-! Amortised bound for the single-path compiler. Local programs are generated
once. Linking revisits the child gate stream at most once per depth, so it
does not multiply matrix dimensions or the matrix exponent. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostLedger
open SLC Exec Gen WiredChain WiredChainEmit OracleRecords AssembledBit PublishedBit

def sumCosts (gen : ℕ → Cnt Step) (t : Cnt Circuit) : ℕ → ℕ
 | 0 => t.cost
 | j+1 => (gen j).cost+sumCosts gen t j

theorem node {Z g m u w : ℕ} : overhead Z g m u w ≤
    (g+(m+u+1)+3*w+4)*(3*cB Z+3) := by
  unfold overhead
  nlinarith only [Nat.zero_le (cB Z),Nat.zero_le (g*cB Z),
    Nat.zero_le (m*cB Z),Nat.zero_le (w*cB Z),Nat.zero_le g,Nat.zero_le m,Nat.zero_le w,Nat.zero_le u]

/-- Do not charge a recursively repeated multiplication by the size of the
child circuit. The only repetition factor is the number of public levels. -/
theorem linking (Z w : ℕ) (n : ℕ → ℕ) (gen : ℕ → Cnt Step) (t : Cnt Circuit) (J : ℕ) :
    let g := count n w (fun j => (gen j).val) t.val J
    charge Z w n gen t J ≤ sumCosts gen t J + J*((g+4)*(3*cB Z+3)) := by
  dsimp only
  induction J with
  | zero => simp [charge,sumCosts]
  | succ j ih =>
    let g := count n w (fun j => (gen j).val) t.val j
    let bigger := (gen j).val.code.length+(n j+g+1)+3*w
    have le : g≤bigger := by dsimp [bigger];omega
    have mono := Nat.mul_le_mul_left j (Nat.mul_le_mul_right (3*cB Z+3) (Nat.add_le_add_right le 4))
    have h : overhead Z (gen j).val.code.length (n j) g w≤(bigger+4)*(3*cB Z+3) := node
    change charge Z w n gen t j ≤ sumCosts gen t j+j*((g+4)*(3*cB Z+3)) at ih
    change (gen j).cost + charge Z w n gen t j + overhead Z (gen j).val.code.length (n j) g w ≤
      (gen j).cost + sumCosts gen t j+(j+1)*((bigger+4)*(3*cB Z+3))
    rw [Nat.add_mul,Nat.one_mul]; omega

/-- The gate count itself is the direct sum of the local gate counts,
state wires copied into each child, and fixed per-level output overhead. -/
theorem counts (w : ℕ) (n : ℕ → ℕ) (st : ℕ → Step) (t : Circuit) (j : ℕ) :
    count n w st t j=t.code.length+∑ i∈Finset.range j, ((st i).code.length+n i+1+3*w) := by
  induction j with
  | zero => simp [count]
  | succ j ih => rw [Finset.sum_range_succ,count,ih];omega

end LinearQuerySynthesis.RandomSubcubic.RecordCostLedger
