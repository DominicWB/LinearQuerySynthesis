import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0TabNode
set_option autoImplicit false

/-!
`tabP`: the powers of two (`accR`), then one leaf `L < 2^K` at a time: its ones, trailing ones and the bit
reversals of `L` and `L - 1` (`accR` each), then the bits of its `tOB K L` nodes (`nodeB`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/-! ## The parameters of a leaf -/

/-- The known parameters of leaf `L` (index ↦ value). -/
def tev (b w aR aZ K aP L : ℕ) : ℕ → Option ℤ
  | 0 => some b | 1 => some w | 2 => some aR | 3 => some aZ | 4 => some K | 7 => some aP | 10 => some L
  | 15 => some (pcB K L) | 20 => some (tOB K L) | 25 => some (brB K L) | 26 => some ((L - 1 : ℕ) : ℤ)
  | 31 => some (brB K (L - 1)) | 32 => some ((tOB K L * w : ℕ) : ℤ) | _ => none

/-- The parameters of leaf `L` at level `n`, and the heap. -/
def LvQ (b w aR aZ K : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (n : ℕ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ (aP L : ℕ), ys.length = n ∧ L < 2 ^ K ∧
    (∀ i < n, ∀ v, tev b w aR aZ K aP L i = some v → ys.getD i 0 = v) ∧
    HeapAt m aR (encRows row K) ∧ HeapAt m aZ (encL as) ∧ HeapAt m aP (pows K)

section Lv

variable {b w aR aZ K : ℕ} {row : ℕ → List ℕ} {as : List ℕ}

theorem lvq_hmono (n : ℕ) : HMono (LvQ b w aR aZ K row as n) := by
  rintro xs m m' ht ⟨aP, L, h1, h2, h3, h4, h5, h6⟩
  exact ⟨aP, L, h1, h2, h3, heapAt_mono ht h4, heapAt_mono ht h5, heapAt_mono ht h6⟩

/-- One more value at level `n`. -/
theorem lvq_app {n : ℕ} {xs : List ℤ} {m : Mem} (h : LvQ b w aR aZ K row as n xs m) (l : List ℤ)
    (hnew : ∀ aP L, (∀ i < n, ∀ v, tev b w aR aZ K aP L i = some v → xs.getD i 0 = v) →
      ∀ i, n ≤ i → i < n + l.length → ∀ v, tev b w aR aZ K aP L i = some v → l.getD (i - n) 0 = v) :
    LvQ b w aR aZ K row as (n + l.length) (xs ++ l) m := by
  obtain ⟨aP, L, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨aP, L, by simp [h1], h2, fun i hi v hv => ?_, h4, h5, h6⟩
  by_cases hin : i < n
  · rw [getD_pre' _ _ (by omega)]; exact h3 i hin v hv
  · rw [List.getD_append_right _ _ _ _ (by omega), h1]
    exact hnew aP L h3 i (by omega) hi v hv

end Lv

/-! ## A leaf -/

/-- The leaf of a parameter list. -/
def Lof (ys : List ℤ) : ℕ := (ys.getD 10 0).toNat

theorem lof_app {xs : List ℤ} (l : List ℤ) (h : 11 ≤ xs.length) : Lof (xs ++ l) = Lof xs := by
  unfold Lof; rw [getD_pre' _ _ (by omega)]

/-- The bits of the nodes of leaf `L`. -/
def leafOut (b w : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (K L : ℕ) : List ℤ :=
  (List.range (tOB K L * w)).flatMap fun t => selNode b w row as K L (t / w) (t % w)

/-- Level `11` over `[b, w, aR, aZ, K, K + 1, aP + K + 1, aP, aP + K, 2^K, L]`. -/
def leafP : LProg :=
  accR 11 (.lit 0) (.var 4) (pcStep 11) <| accR 16 (.lit 0) (.var 4) (tOStep 16) <|
  accR 21 (.lit 0) (.var 4) (brStep 21 10) <| .bind .monus (.var 10) (.lit 1) <|
  accR 27 (.lit 0) (.var 4) (brStep 27 26) <| .bind .mul (.var 20) (.var 1) <| .loop (.var 32) nodeB

section Leaf

variable {b w aR aZ K : ℕ} {row : ℕ → List ℕ} {as : List ℕ}

theorem lvq_facts {n : ℕ} {xs : List ℤ} {m : Mem} (h : LvQ b w aR aZ K row as n xs m) (hn : 11 ≤ n) :
    ∃ (aP L : ℕ), xs.length = n ∧ L < 2 ^ K ∧ xs.getD 4 0 = K ∧ xs.getD 7 0 = aP ∧ xs.getD 10 0 = L ∧
      Lof xs = L ∧ HeapAt m aP (pows K) ∧
      (∀ i < n, ∀ v, tev b w aR aZ K aP L i = some v → xs.getD i 0 = v) := by
  obtain ⟨aP, L, h1, h2, h3, -, -, h6⟩ := h
  have h10 := h3 10 (by omega) L rfl
  exact ⟨aP, L, h1, h2, h3 4 (by omega) K rfl, h3 7 (by omega) aP rfl, h10, by rw [Lof, h10, Int.toNat_natCast], h6, h3⟩

theorem lvq_stepQ {n : ℕ} (hn : 11 ≤ n) : ∀ xs m, LvQ b w aR aZ K row as n xs m → StepQ K 10 xs m := by
  intro xs m h
  obtain ⟨aP, L, -, hL, h4, h7, h10, -, hP, -⟩ := lvq_facts h hn
  exact ⟨aP, L, h4, h7, h10, hL, hP⟩

theorem lvq_stepQ26 : ∀ xs m, LvQ b w aR aZ K row as 27 xs m → StepQ K 26 xs m := by
  intro xs m h
  obtain ⟨aP, L, -, hL, h4, h7, -, -, hP, h3⟩ := lvq_facts h (by norm_num)
  exact ⟨aP, L - 1, h4, h7, h3 26 (by norm_num) _ rfl, by omega, hP⟩

theorem lvq_nodeQ : ∀ xs m, LvQ b w aR aZ K row as 33 xs m → NodeQ b w aR aZ K row as xs m := by
  rintro xs m ⟨aP, L, -, hL, h3, hR, hZ, hP⟩
  exact ⟨aP, L, hL, h3 0 (by norm_num) _ rfl, h3 1 (by norm_num) _ rfl, h3 2 (by norm_num) _ rfl,
    h3 3 (by norm_num) _ rfl, h3 4 (by norm_num) _ rfl, h3 7 (by norm_num) _ rfl, h3 10 (by norm_num) _ rfl,
    h3 15 (by norm_num) _ rfl, h3 25 (by norm_num) _ rfl, h3 31 (by norm_num) _ rfl, h3 32 (by norm_num) _ rfl,
    hR, hZ, hP⟩

end Leaf

section LeafTwin

variable {b w aR aZ K : ℕ} {row : ℕ → List ℕ} {as : List ℕ}

/-- The new entries of an accumulation at level `k`: none at `k, …, k + 3`, the read value at `k + 4`. -/
theorem lvq_acc {k : ℕ} {xs : List ℤ} {m : Mem} (h : LvQ b w aR aZ K row as k xs m) (a1 a2 a3 a4 v : ℤ)
    (hnone : ∀ aP L i, k ≤ i → i < k + 4 → tev b w aR aZ K aP L i = none)
    (hnew : ∀ aP L, (∀ i < k, ∀ u, tev b w aR aZ K aP L i = some u → xs.getD i 0 = u) →
      ∀ u, tev b w aR aZ K aP L (k + 4) = some u → v = u) :
    LvQ b w aR aZ K row as (k + 5) (xs ++ [a1, a2, a3, a4, v]) m := by
  refine lvq_app h _ (fun aP L hold i hi1 hi2 u hu => ?_)
  simp only [List.length_cons, List.length_nil] at hi2
  by_cases h4 : i = k + 4
  · subst h4; rw [show k + 4 - k = 4 by omega]; exact hnew aP L hold u hu
  · rw [hnone aP L i hi1 (by omega)] at hu; cases hu

theorem leaf_twin (hK : as.length = K) (hrow : ∀ i < 2 ^ K, (row i).length = w) (B : ℕ)
    (hB16 : ∀ Z, B ≤ Z → (b + 3 * w * 2 ^ K + 2 ^ K + K + 1) * 16 ≤ 2 ^ Z) (hB3 : 3 ≤ B) :
    IsTwin leafP 11 (LvQ b w aR aZ K row as 11) (fun ys _ => leafOut b w row as K (Lof ys))
      (fun ys => 200 * (K + 1) + 61 * (tOB K (Lof ys) * w)) (fun _ => B) := by
  have hBK : ∀ Z, B ≤ Z → 2 * (2 ^ K + K) + 2 < 2 ^ Z := fun Z h => by have := hB16 Z h; omega
  have hB2 : 2 ≤ B := by omega
  have hN4 : ∀ (n : ℕ), 11 ≤ n → ∀ xs m, xs.length = n → LvQ b w aR aZ K row as n xs m →
      ((Atom.var 4).ev xs).toNat = K := fun n hn xs m _ h => by
    obtain ⟨-, -, -, -, h4, -⟩ := lvq_facts h hn
    show (xs.getD 4 0).toNat = K
    rw [h4, Int.toNat_natCast]
  -- the nodes
  have hN := nodeB_twin b w aR aZ K row as hK hrow B hB16 hB3 (Q := LvQ b w aR aZ K row as 33) lvq_nodeQ
  have hL33 : IsTwin (.loop (.var 32) nodeB) 33 (LvQ b w aR aZ K row as 33)
      (fun ys _ => leafOut b w row as K (Lof ys)) (fun ys => 2 + 61 * (tOB K (Lof ys) * w)) (fun _ => B) := by
    refine TW5.weaken (TW5.loopS (k := 33) (.var 32) (by simp [Atom.WS]) rfl (lvq_hmono 33).stable hN
      (fun xs m i hk h hi => ⟨xs, i, rfl, hk, hi, h⟩) (fun _ _ _ _ _ _ => le_rfl))
      (fun _ _ _ hp => hp) (fun xs m hk hp => ?_) (fun xs m hk hp => ?_) (fun _ _ _ _ => le_rfl)
    · obtain ⟨aP, L, -, hL, -, -, h10, hLof, -, h3⟩ := lvq_facts hp (by norm_num)
      have h32 := h3 32 (by norm_num) _ rfl
      simp only [Atom.ev, h32, Int.toNat_natCast, leafOut, hLof]
      refine List.flatMap_congr (fun i _ => ?_)
      have g10 : (xs ++ [(i : ℤ)]).getD 10 0 = L := by rw [getD_pre' _ _ (by omega), h10]
      have g33 : (xs ++ [(i : ℤ)]).getD 33 0 = i := by
        rw [show 33 = xs.length from hk.symm, getD_app0]; rfl
      rw [g10, g33, Int.toNat_natCast, Int.toNat_natCast]
    · obtain ⟨aP, L, -, hL, -, -, h10, hLof, -, h3⟩ := lvq_facts hp (by norm_num)
      have h32 := h3 32 (by norm_num) _ rfl
      simp only [Atom.ev, h32, Int.toNat_natCast, Finset.sum_const, Finset.card_range, smul_eq_mul, hLof]
      rw [Nat.mul_comm]
  have hF : ∀ (k : ℕ), 11 ≤ k → ∀ xs l, xs.length = k →
      leafOut b w row as K (Lof (xs ++ l)) = leafOut b w row as K (Lof xs) :=
    fun k hk xs l hl => by rw [lof_app l (by omega)]
  -- the product `tO w` (level 32)
  have hL32 : IsTwin (.bind .mul (.var 20) (.var 1) (.loop (.var 32) nodeB)) 32 (LvQ b w aR aZ K row as 32)
      (fun ys _ => leafOut b w row as K (Lof ys)) (fun ys => 1 + (2 + 61 * (tOB K (Lof ys) * w)))
      (fun _ => B) := by
    refine TW5.bind .mul (.var 20) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) hL33 ?_ ?_ ?_
      (fun _ _ _ _ => le_rfl) ?_
    · intro xs m hk hp
      refine lvq_app hp _ (fun aP L hold i hi1 hi2 u hu => ?_)
      simp only [List.length_cons, List.length_nil] at hi2
      obtain rfl : i = 32 := by omega
      simp only [tev, Option.some.injEq] at hu
      subst hu
      simp only [Nat.sub_self, List.getD_cons_zero, Atom.ev, Op.app, hold 20 (by norm_num) _ rfl,
        hold 1 (by norm_num) _ rfl]
      push_cast; ring
    · intro xs m hk hp; rw [hF 32 (by norm_num) xs _ hk]
    · intro xs m hk hp; rw [lof_app _ (by omega)]
    · rintro Z xs m hk hp hB - - - -
      obtain ⟨aP, L, -, hL, -, -, -, -, -, h3⟩ := lvq_facts hp (by norm_num)
      have h16 := hB16 Z hB
      have htK : tOB K L * w ≤ K * w := Nat.mul_le_mul_right _ (tO_le K L)
      have hKw : K * w ≤ 2 ^ K * w := Nat.mul_le_mul_right _ (le_of_lt Nat.lt_two_pow_self)
      have e3 : 3 * w * 2 ^ K = 3 * (2 ^ K * w) := by ring
      simp only [Atom.ev, Op.app, h3 20 (by norm_num) _ rfl, h3 1 (by norm_num) _ rfl]
      rw [← Nat.cast_mul, Int.natAbs_natCast]; omega
  -- the reversal of `L - 1` (level 27)
  have hR27 := accR_twin (k := 27) (lvq_hmono 27) (F := fun ys => leafOut b w row as K (Lof ys))
    (G := fun ys => 1 + (2 + 61 * (tOB K (Lof ys) * w))) (BB := B)
    (acc_twin (k := 27) (lvq_hmono 27).stable (.lit 0) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl K
      (fun xs i => ((brP K i (xs.getD 26 0).toNat : ℕ) : ℤ)) (hN4 27 (by norm_num))
      (fun _ _ _ _ => by simp [Atom.ev, brP]) 16 B
      (brStep_twin 27 26 K B (by norm_num) (by norm_num) hBK hB2 lvq_stepQ26) (by simp [Atom.lmax]))
    (TW5.weaken hL32 (pre' := fun ys m => ∃ (xs : List ℤ) (A : ℕ), ys = xs ++ [((K + 1 : ℕ) : ℤ),
        ((A + (K + 1) : ℕ) : ℤ), (A : ℤ), ((A + K : ℕ) : ℤ), ((brP K K (xs.getD 26 0).toNat : ℕ) : ℤ)] ∧
        xs.length = 27 ∧ LvQ b w aR aZ K row as 27 xs m ∧
        HeapAt m A ((List.range (K + 1)).map fun i => ((brP K i (xs.getD 26 0).toNat : ℕ) : ℤ)))
      (by
        rintro ys m - ⟨xs, A, rfl, hxl, hp, -⟩
        refine lvq_acc hp _ _ _ _ _ (fun aP L i h1 h2 => by interval_cases i <;> rfl) ?_
        intro aP L hold u hu
        simp only [tev, Option.some.injEq] at hu
        rw [← hu, hold 26 (by norm_num) _ rfl, Int.toNat_natCast]; rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (hF 27 (by norm_num)) (fun xs l hl => by rw [lof_app l (by omega)])
  -- `L - 1` (level 26)
  have hL26 := TW5.bind (k := 26) .monus (.var 10) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) hR27
    (pre := LvQ b w aR aZ K row as 26) (out := fun ys _ => leafOut b w row as K (Lof ys))
    (W := fun ys => 1 + (2 + (2 + K * (16 + 6)) + 7 * (K + 1) + (3 + (1 + (2 + 61 * (tOB K (Lof ys) * w)))) + 10))
    (B := fun _ => max B B)
    (by
      intro xs m hk hp
      refine lvq_app hp _ (fun aP L hold i hi1 hi2 u hu => ?_)
      simp only [List.length_cons, List.length_nil] at hi2
      obtain rfl : i = 26 := by omega
      simp only [tev, Option.some.injEq] at hu
      subst hu
      simp only [Nat.sub_self, List.getD_cons_zero, Atom.ev, Op.app, hold 10 (by norm_num) _ rfl]
      have := hold 10 (by norm_num) _ rfl
      omega)
    (fun xs m hk hp => by rw [hF 26 (by norm_num) xs _ hk])
    (fun xs m hk hp => by rw [lof_app _ (by omega)])
    (fun _ _ _ _ => le_rfl)
    (by
      rintro Z xs m hk hp hB - - - -
      obtain ⟨aP, L, -, hL, -, -, h10, -, -, -⟩ := lvq_facts hp (by norm_num)
      have h16 := hB16 Z (le_trans (le_max_left _ _) hB)
      simp only [Atom.ev, Op.app, h10]
      omega)
  -- the reversal of `L` (level 21)
  have hR21 := accR_twin (k := 21) (lvq_hmono 21) (F := fun ys => leafOut b w row as K (Lof ys))
    (G := fun ys => 1 + (2 + (2 + K * (16 + 6)) + 7 * (K + 1) + (3 + (1 + (2 + 61 * (tOB K (Lof ys) * w)))) + 10))
    (BB := max B B)
    (acc_twin (k := 21) (lvq_hmono 21).stable (.lit 0) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl K
      (fun xs i => ((brP K i (xs.getD 10 0).toNat : ℕ) : ℤ)) (hN4 21 (by norm_num))
      (fun _ _ _ _ => by simp [Atom.ev, brP]) 16 B
      (brStep_twin 21 10 K B (by norm_num) (by norm_num) hBK hB2 (lvq_stepQ (by norm_num))) (by simp [Atom.lmax]))
    (TW5.weaken hL26 (pre' := fun ys m => ∃ (xs : List ℤ) (A : ℕ), ys = xs ++ [((K + 1 : ℕ) : ℤ),
        ((A + (K + 1) : ℕ) : ℤ), (A : ℤ), ((A + K : ℕ) : ℤ), ((brP K K (xs.getD 10 0).toNat : ℕ) : ℤ)] ∧
        xs.length = 21 ∧ LvQ b w aR aZ K row as 21 xs m ∧
        HeapAt m A ((List.range (K + 1)).map fun i => ((brP K i (xs.getD 10 0).toNat : ℕ) : ℤ)))
      (by
        rintro ys m - ⟨xs, A, rfl, hxl, hp, -⟩
        refine lvq_acc hp _ _ _ _ _ (fun aP L i h1 h2 => by interval_cases i <;> rfl) ?_
        intro aP L hold u hu
        simp only [tev, Option.some.injEq] at hu
        rw [← hu, hold 10 (by norm_num) _ rfl, Int.toNat_natCast]; rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (hF 21 (by norm_num)) (fun xs l hl => by rw [lof_app l (by omega)])
  -- the trailing ones (level 16)
  have hR16 := accR_twin (k := 16) (lvq_hmono 16) (F := fun ys => leafOut b w row as K (Lof ys))
    (G := fun ys => 2 + (2 + K * (16 + 6)) + 7 * (K + 1) +
      (3 + (1 + (2 + (2 + K * (16 + 6)) + 7 * (K + 1) + (3 + (1 + (2 + 61 * (tOB K (Lof ys) * w)))) + 10))) + 10)
    (BB := max B (max B B))
    (acc_twin (k := 16) (lvq_hmono 16).stable (.lit 0) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl K
      (fun xs i => ((tOB i (xs.getD 10 0).toNat : ℕ) : ℤ)) (hN4 16 (by norm_num))
      (fun _ _ _ _ => by simp [Atom.ev, tOB]) 10 B
      (tOStep_twin 16 K B (by norm_num) hBK hB2 (lvq_stepQ (by norm_num))) (by simp [Atom.lmax]))
    (TW5.weaken hR21 (pre' := fun ys m => ∃ (xs : List ℤ) (A : ℕ), ys = xs ++ [((K + 1 : ℕ) : ℤ),
        ((A + (K + 1) : ℕ) : ℤ), (A : ℤ), ((A + K : ℕ) : ℤ), ((tOB K (xs.getD 10 0).toNat : ℕ) : ℤ)] ∧
        xs.length = 16 ∧ LvQ b w aR aZ K row as 16 xs m ∧
        HeapAt m A ((List.range (K + 1)).map fun i => ((tOB i (xs.getD 10 0).toNat : ℕ) : ℤ)))
      (by
        rintro ys m - ⟨xs, A, rfl, hxl, hp, -⟩
        refine lvq_acc hp _ _ _ _ _ (fun aP L i h1 h2 => by interval_cases i <;> rfl) ?_
        intro aP L hold u hu
        simp only [tev, Option.some.injEq] at hu
        rw [← hu, hold 10 (by norm_num) _ rfl, Int.toNat_natCast])
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (hF 16 (by norm_num)) (fun xs l hl => by rw [lof_app l (by omega)])
  -- the ones (level 11)
  have hR11 := accR_twin (k := 11) (lvq_hmono 11) (F := fun ys => leafOut b w row as K (Lof ys))
    (G := fun ys => 2 + (2 + K * (10 + 6)) + 7 * (K + 1) + (3 + (2 + (2 + K * (16 + 6)) + 7 * (K + 1) +
      (3 + (1 + (2 + (2 + K * (16 + 6)) + 7 * (K + 1) + (3 + (1 + (2 + 61 * (tOB K (Lof ys) * w)))) + 10))) +
        10)) + 10)
    (BB := max B (max B (max B B)))
    (acc_twin (k := 11) (lvq_hmono 11).stable (.lit 0) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl K
      (fun xs i => ((pcB i (xs.getD 10 0).toNat : ℕ) : ℤ)) (hN4 11 (by norm_num))
      (fun _ _ _ _ => by simp [Atom.ev, pcB]) 8 B
      (pcStep_twin 11 K B (by norm_num) hBK hB2 (lvq_stepQ (by norm_num))) (by simp [Atom.lmax]))
    (TW5.weaken hR16 (pre' := fun ys m => ∃ (xs : List ℤ) (A : ℕ), ys = xs ++ [((K + 1 : ℕ) : ℤ),
        ((A + (K + 1) : ℕ) : ℤ), (A : ℤ), ((A + K : ℕ) : ℤ), ((pcB K (xs.getD 10 0).toNat : ℕ) : ℤ)] ∧
        xs.length = 11 ∧ LvQ b w aR aZ K row as 11 xs m ∧
        HeapAt m A ((List.range (K + 1)).map fun i => ((pcB i (xs.getD 10 0).toNat : ℕ) : ℤ)))
      (by
        rintro ys m - ⟨xs, A, rfl, hxl, hp, -⟩
        refine lvq_acc hp _ _ _ _ _ (fun aP L i h1 h2 => by interval_cases i <;> rfl) ?_
        intro aP L hold u hu
        simp only [tev, Option.some.injEq] at hu
        rw [← hu, hold 10 (by norm_num) _ rfl, Int.toNat_natCast])
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (hF 11 (by norm_num)) (fun xs l hl => by rw [lof_app l (by omega)])
  exact TW5.weaken hR11 (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => by simp)

end LeafTwin

/-! ## The tree -/

/-- Level `5` over `[b, w, aR, aZ, K]`: the powers, then the leaves. -/
def tabP : LProg := accR 5 (.lit 1) (.var 4) powStep (.loop (.var 9) leafP)

theorem leafOut_eq (b w : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (hrow : ∀ i < 2 ^ as.length, (row i).length = w) :
    encGtL (RecordTerminalTable.emit b row as).code =
      (List.range (2 ^ as.length)).flatMap fun L => leafOut b w row as as.length L := by
  rw [emit_cf w as b row hrow, tabCF, encGtL_flatMap]
  refine List.flatMap_congr (fun L _ => ?_)
  rw [encGtL_flatMap, leafOut]
  rw [List.flatMap_congr (fun s _ => chunk_flat (b := b) (w := w) (K := as.length) (L := L) (s := s) as hrow)]
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  · rw [range_mul_flatMap w hw (selNode b w row as as.length L)]

theorem table_twin : ∃ (T : LProg) (C : ℕ), ∀ (b w : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (aR aZ : ℕ),
    (∀ i < 2 ^ as.length, (row i).length = w) →
    IsTwin T 5 (fun xs m => xs = [(b : ℤ), (w : ℤ), (aR : ℤ), (aZ : ℤ), (as.length : ℤ)] ∧
        HeapAt m aR (encRows row as.length) ∧ HeapAt m aZ (encL as))
      (fun _ _ => encGtL (RecordTerminalTable.emit b row as).code)
      (fun _ => C * 2 ^ as.length * (as.length + w + 1))
      (fun _ => (b + 3 * w * 2 ^ as.length + 2 ^ as.length + as.length).size + C) := by
  refine ⟨tabP, 250, fun b w row as aR aZ hrow => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, as.length = K := ⟨_, rfl⟩
  rw [hK] at hrow ⊢
  set B := (b + 3 * w * 2 ^ K + 2 ^ K + K).size + 250 with hBdef
  have hB16 : ∀ Z, B ≤ Z → (b + 3 * w * 2 ^ K + 2 ^ K + K + 1) * 16 ≤ 2 ^ Z := fun Z h => by
    have h1 := size_mul_le h
    have h2 : 16 ≤ 2 ^ 250 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ 250 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact le_trans (Nat.mul_le_mul_left _ h2) h1
  have hBK : ∀ Z, B ≤ Z → 2 * (2 ^ K + K) + 2 < 2 ^ Z := fun Z h => by have := hB16 Z h; omega
  have hB3 : 3 ≤ B := by omega
  set pre5 : List ℤ → Mem → Prop := fun xs m => xs = [(b : ℤ), (w : ℤ), (aR : ℤ), (aZ : ℤ), (K : ℤ)] ∧
    HeapAt m aR (encRows row K) ∧ HeapAt m aZ (encL as) with hpre5
  have hM5 : HMono pre5 := fun xs m m' ht h => ⟨h.1, heapAt_mono ht h.2.1, heapAt_mono ht h.2.2⟩
  -- the powers
  have hacc := acc_twin (k := 5) hM5.stable (.lit 1) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl K
    (fun _ i => ((2 ^ i : ℕ) : ℤ)) (fun xs m _ h => by rw [h.1]; rfl) (fun _ _ _ _ => by simp [Atom.ev]) 3 B
    (powStep_twin K B hBK (by omega) (Q := pre5)) (by simp [Atom.lmax]; omega)
  -- the leaves
  have hL := leaf_twin (b := b) (w := w) (aR := aR) (aZ := aZ) hK hrow B hB16 hB3
  set pre10 : List ℤ → Mem → Prop := fun ys m => ∃ (xs : List ℤ) (A : ℕ),
    ys = xs ++ [((K + 1 : ℕ) : ℤ), ((A + (K + 1) : ℕ) : ℤ), (A : ℤ), ((A + K : ℕ) : ℤ), ((2 ^ K : ℕ) : ℤ)] ∧
      xs.length = 5 ∧ pre5 xs m ∧ HeapAt m A ((List.range (K + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)) with hpre10
  have hS10 : TW5.Stable pre10 := by
    rintro ys m P env ⟨xs, A, h1, h2, h3, h4⟩
    have ht := run_hprefix P env m
    exact ⟨xs, A, h1, h2, hM5 xs m _ ht h3, heapAt_mono ht h4⟩
  have hLoop := TW5.loopS (k := 10) (.var 9) (by simp [Atom.WS]) rfl hS10 hL
    (by
      rintro ys m i - ⟨xs, A, rfl, -, ⟨rfl, hR, hZ⟩, hA⟩ hi
      have hi' : i < 2 ^ K := by
        simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
          Int.toNat_natCast] at hi
        exact hi
      refine ⟨A, i, by simp, hi', fun j hj v hv => ?_, hR, hZ, hA⟩
      interval_cases j <;> cases hv <;> rfl)
    (fun _ _ _ _ _ _ => le_rfl)
  have hLoop' : IsTwin (.loop (.var 9) leafP) 10 pre10
      (fun _ _ => (List.range (2 ^ K)).flatMap fun L => leafOut b w row as K L)
      (fun _ => 2 + ∑ L ∈ Finset.range (2 ^ K), (200 * (K + 1) + 61 * (tOB K L * w) + 2)) (fun _ => B) := by
    refine TW5.weaken hLoop (fun _ _ _ hp => hp) (fun xs m hk hp => ?_) (fun xs m hk hp => ?_)
      (fun _ _ _ _ => le_rfl)
    · obtain ⟨xs', A, rfl, hxl, -, -⟩ := hp
      have e9 : ((Atom.var 9).ev (xs' ++ [((K + 1 : ℕ) : ℤ), ((A + (K + 1) : ℕ) : ℤ), (A : ℤ), ((A + K : ℕ) : ℤ),
          ((2 ^ K : ℕ) : ℤ)])).toNat = 2 ^ K := by
        simp only [Atom.ev, List.getD_append_right, hxl, Nat.reduceSub, Nat.reduceLeDiff, List.getD_cons_succ,
          List.getD_cons_zero, Int.toNat_natCast]
      rw [e9]
      refine List.flatMap_congr (fun L _ => ?_)
      simp only [Lof, List.append_assoc, List.cons_append, List.nil_append, List.getD_append_right, hxl,
        Nat.reduceSub, Nat.reduceLeDiff, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    · obtain ⟨xs', A, rfl, hxl, -, -⟩ := hp
      have e9 : ((Atom.var 9).ev (xs' ++ [((K + 1 : ℕ) : ℤ), ((A + (K + 1) : ℕ) : ℤ), (A : ℤ), ((A + K : ℕ) : ℤ),
          ((2 ^ K : ℕ) : ℤ)])).toNat = 2 ^ K := by
        simp only [Atom.ev, List.getD_append_right, hxl, Nat.reduceSub, Nat.reduceLeDiff, List.getD_cons_succ,
          List.getD_cons_zero, Int.toNat_natCast]
      rw [e9]
      refine Nat.add_le_add_left (Finset.sum_le_sum (fun L _ => ?_)) 2
      simp only [Lof, List.append_assoc, List.cons_append, List.nil_append, List.getD_append_right, hxl,
        Nat.reduceSub, Nat.reduceLeDiff, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, le_refl]
  have hR := accR_twin (k := 5) hM5 hacc (F := fun _ => (List.range (2 ^ K)).flatMap fun L => leafOut b w row as K L)
    (G := fun _ => 2 + ∑ L ∈ Finset.range (2 ^ K), (200 * (K + 1) + 61 * (tOB K L * w) + 2)) (BB := B)
    (TW5.weaken hLoop' (fun ys m _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine TW5.weaken hR (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by simp)
  · rw [leafOut_eq b w row as (by rw [hK]; exact hrow), hK]
  · have hs := sum_tO K
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
      smul_eq_mul, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hs]
    have hK2 : K ≤ 2 ^ K * K := Nat.le_mul_of_pos_left _ h1
    have hw2 : (2 ^ K - 1) * w ≤ 2 ^ K * w := Nat.mul_le_mul_right _ (by omega)
    nlinarith

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
