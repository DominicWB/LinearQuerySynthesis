import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Refined.DecSize
set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

/-- The column block: `18 (t+1)² (m+1)³ + 36 (m+1)⁴`. -/
theorem polyB_col (t m : ℕ) :
    t * 8 + t * (t + 1) + t * (2 * m + 13) + (t + 1) * 3 + t * 1 + 2 + (t + 1) * m * (3 * t + 1) + (t + 1) * m * (3 * t + 1) + 2 * (m * m) * (18 * m ^ 2 + 6 * m + 7) + (t + 1) * m * (18 * m ^ 2 + 6 * m + 7) + t * ((t + 1) * m) * 7 + t * ((t + 1) * m) * (18 * m ^ 2 + 6 * m + 10) + t * ((t + 1) * m) * 14 + 1 ≤
      18 * ((t + 1) ^ 2 * (m + 1) ^ 3) + 36 * (m + 1) ^ 4 := by
  exact le_of_le_of_eq (Nat.le_add_right _ (48 * t ^ 2 * m ^ 2 + 132 * m ^ 3 + 96 * t * m ^ 2 + 17 * t ^ 2 * m + 250 * m ^ 2 + 60 * t * m + 17 * t ^ 2 + 189 * m + 10 * t + 48)) (by ring)

/-- A round (sizes), for `t ≤ s`. -/
theorem polyB_rd (t s m : ℕ) (h : t ≤ s) :
    2 * t * m * (6 * s + 18 * m ^ 2 + 6 * m + 9) + 1 + (t + 1) * (18 * ((t + 1) ^ 2 * (m + 1) ^ 3) + 36 * (m + 1) ^ 4) + (t + 2) * 1 + (t + 1) * 3 + s * ((t + 1) * m) * (12 * (t * m) + 6 * t + 13) + s * (t + 1) * (2 * m + 10) + s * (2 * t + 3) + s * 3 ≤
      (30 * ((s + 1) ^ 2 * (m + 1) ^ 3) + 36 * (m + 1) ^ 4) * (t + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_of_le_of_eq (Nat.le_add_right _ (30 * t * d ^ 2 * m ^ 3 + 60 * t ^ 2 * d * m ^ 3 + 12 * t ^ 3 * m ^ 3 + 30 * d ^ 2 * m ^ 3 + 120 * t * d * m ^ 3 + 90 * t * d ^ 2 * m ^ 2 + 36 * t ^ 2 * m ^ 3 + 168 * t ^ 2 * d * m ^ 2 + 24 * t ^ 3 * m ^ 2 + 60 * d * m ^ 3 + 90 * d ^ 2 * m ^ 2 + 348 * t * d * m ^ 2 + 90 * t * d ^ 2 * m + 96 * t ^ 2 * m ^ 2 + 174 * t ^ 2 * d * m + 30 * t ^ 3 * m + 12 * m ^ 3 + 180 * d * m ^ 2 + 90 * d ^ 2 * m + 96 * t * m ^ 2 + 327 * t * d * m + 30 * t * d ^ 2 + 75 * t ^ 2 * m + 60 * t ^ 2 * d + 12 * t ^ 3 + 36 * m ^ 2 + 165 * d * m + 30 * d ^ 2 + 75 * t * m + 108 * t * d + 24 * t ^ 2 + 36 * m + 44 * d + 16 * t + 6)) (by ring)

/-- A round (products), for `t ≤ s`. -/
theorem polyB_rdMul (t s m : ℕ) (h : t ≤ s) :
    2 * t * m * (2 * s + 1) + 0 + (t + 1) * (5 * t + 1) + (t + 2) * 1 + (t + 1) * 1 + s * ((t + 1) * m) * 0 + s * (t + 1) * 1 + s * (t + 1) + s * 1 ≤
      7 * ((s + 1) * (m + 1)) * (t + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_of_le_of_eq (Nat.le_add_right _ (3 * t * d * m + 3 * t ^ 2 * m + 7 * d * m + 12 * t * m + 5 * t * d + 7 * m + 4 * d + 3 * t + 3)) (by ring)

/-- The decoder (sizes). -/
theorem polyB_lev (L m s : ℕ) :
    L * m * 13 + s * 1 + (30 * ((s + 1) ^ 2 * (m + 1) ^ 3) + 36 * (m + 1) ^ 4) * (3 * L + 1) + ((s + 1) + ((L + 1) * 9 + 1) + 20 + L * m * (12 * s + 24) + (6 * (L * m) + 22) + s * 10) ≤
      105 * ((s + 1) ^ 2 * (L + 1) * (m + 1) ^ 3) + 108 * ((L + 1) * (m + 1) ^ 4) := by
  exact le_of_le_of_eq (Nat.le_add_right _ (15 * L * m ^ 3 * s ^ 2 + 75 * m ^ 3 * s ^ 2 + 45 * L * m ^ 2 * s ^ 2 + 30 * L * m ^ 3 * s + 225 * m ^ 2 * s ^ 2 + 150 * m ^ 3 * s + 72 * m ^ 4 + 45 * L * m * s ^ 2 + 90 * L * m ^ 2 * s + 15 * L * m ^ 3 + 225 * m * s ^ 2 + 450 * m ^ 2 * s + 363 * m ^ 3 + 15 * L * s ^ 2 + 78 * L * m * s + 45 * L * m ^ 2 + 75 * s ^ 2 + 450 * m * s + 657 * m ^ 2 + 30 * L * s + 2 * L * m + 138 * s + 513 * m + 6 * L + 94)) (by ring)

/-- The decoder (products). -/
theorem polyB_levMul (L m s : ℕ) :
    L * m * 2 + s * 0 + 7 * ((s + 1) * (m + 1)) * (3 * L + 1) + ((L + 1) + 3 + L * m * (4 * s + 3) + 1 + s * 1) ≤
      26 * ((s + 1) * (L + 1) * (m + 1)) := by
  exact le_of_le_of_eq (Nat.le_add_right _ (L * m * s + 19 * m * s + 5 * L * s + 18 * s + 19 * m + 4 * L + 14)) (by ring)

end DecC

end Refined

end LinearQuerySynthesis

namespace LinearQuerySynthesis
namespace Refined
namespace DecC
open SLC SLC.WExp XC
theorem mulCnt_sumF' : ∀ (k : ℕ) (f : ℕ → WExp),
    (sumF k f).mulCnt = ∑ i ∈ Finset.range k, (f i).mulCnt
  | 0, _ => by simp [sumF, WExp.mulCnt]
  | k + 1, f => by
    simp only [sumF, WExp.mulCnt]
    rw [mulCnt_sumF' k f, Finset.sum_range_succ]

namespace DPar

variable (D : DPar)

/-- **No product node** in the bit-level word. -/
theorem addMulEB_mulCnt (pa : ℕ) (pb pc : ℕ → ℕ) (h : ℕ) : (D.addMulEB pa pb pc h).mulCnt = 0 := by
  simp [addMulEB, parB, andB, WExp.mulCnt, mulCnt_sumF']

/-- **`18 m² + 6 m + 10` nodes** in the bit-level word (each a sum, a difference, a constant or a
shift: `≤ 6 W` gates). -/
theorem addMulEB_size (pa : ℕ) (pb pc : ℕ → ℕ) (h : ℕ) :
    (D.addMulEB pa pb pc h).size = 18 * D.m ^ 2 + 6 * D.m + 10 := by
  simp [addMulEB, parB, andB, WExp.size, sumF_size, Finset.sum_const, Finset.card_range]
  ring

/-- **No product node** in the bit-level product word. -/
theorem mulEB_mulCnt (pa pb : ℕ → ℕ) (h : ℕ) : (D.mulEB pa pb h).mulCnt = 0 := by
  simp [mulEB, parB, andB, WExp.mulCnt, mulCnt_sumF']

/-- **`18 m² + 6 m + 7` nodes** in the bit-level product word. -/
theorem mulEB_size (pa pb : ℕ → ℕ) (h : ℕ) : (D.mulEB pa pb h).size = 18 * D.m ^ 2 + 6 * D.m + 7 := by
  simp [mulEB, parB, andB, WExp.size, sumF_size, Finset.sum_const, Finset.card_range]
  ring

end DPar

end DecC


end Refined
end LinearQuerySynthesis

namespace LinearQuerySynthesis.Refined


namespace DecC

open SLC SLC.WExp XC

/-! ### Uniform bounds and the gadgets -/

/-- A measure summed over `List.ofFn f`, with a uniform bound per word. -/
theorem mapSum_ofFn_le (g : WExp → ℕ) {n c : ℕ} {f : Fin n → WExp} (h : ∀ u, g (f u) ≤ c) :
    ((List.ofFn f).map g).sum ≤ n * c := by
  rw [List.map_ofFn, List.sum_ofFn]
  calc ∑ i, (g ∘ f) i ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => h i
    _ = n * c := by simp

theorem size_parB (x : WExp) : (parB x).size = 3 * x.size + 4 := by
  simp only [parB, WExp.size]; ring

theorem mulCnt_eqE (W : ℕ) (x y : WExp) : (eqE W x y).mulCnt = 2 * (x.mulCnt + y.mulCnt) + 1 := by
  simp only [eqE, WExp.mulCnt]; ring

/-- `Σ_j ⌊L/2^j⌋ + 2 ⌊L/2^k⌋ ≤ 2L` over `j < k`. -/
theorem sum_div_pow_le (L : ℕ) : ∀ k, (∑ j ∈ Finset.range k, L / 2 ^ j) + 2 * (L / 2 ^ k) ≤ 2 * L
  | 0 => by simp
  | k + 1 => by
    have ih := sum_div_pow_le L k
    rw [Finset.sum_range_succ]
    have e : L / 2 ^ (k + 1) = L / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    omega

namespace DPar

variable (D : DPar)

theorem mulCnt_dvE (x : WExp) (e : ℕ) : (D.dvE x e).mulCnt = 4 * x.mulCnt + 3 := by
  simp only [dvE, eqE, WExp.mulCnt]; ring

/-- **The rounds' `t + 1` sum to at most `3L + 1`** (`t_j = min(s, ⌊L/2^j⌋)`). -/
theorem sum_tt_le : ∑ j ∈ Finset.range (D.L + 1), (D.tt j + 1) ≤ 3 * D.L + 1 := by
  have h1 : ∑ j ∈ Finset.range (D.L + 1), (D.tt j + 1) ≤
      ∑ j ∈ Finset.range (D.L + 1), (D.L / 2 ^ j + 1) :=
    Finset.sum_le_sum fun j _ => Nat.add_le_add_right (Nat.min_le_right _ _) 1
  have h2 := sum_div_pow_le D.L (D.L + 1)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    at h1 ⊢
  omega

/-! ### A column block -/

section Col

variable (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)

/-- The nodes of a column block, block by block. -/
theorem letsSize_colBB : letsSize (D.colBB t pM pr c o) ≤
    t * 8 + t * (t + 1) + t * (2 * D.m + 13) + (t + 1) * 3 + t * 1 + 2 +
      (t + 1) * D.m * (3 * t + 1) + (t + 1) * D.m * (3 * t + 1) +
      2 * (D.m * D.m) * (18 * D.m ^ 2 + 6 * D.m + 7) + (t + 1) * D.m * (18 * D.m ^ 2 + 6 * D.m + 7) +
      t * ((t + 1) * D.m) * 7 + t * ((t + 1) * D.m) * (18 * D.m ^ 2 + 6 * D.m + 10) +
      t * ((t + 1) * D.m) * 14 + 1 := by
  unfold colBB
  simp only [letsSize_append]
  have e1 : letsSize (D.isrB t pr) ≤ t * 8 :=
    FbC.letsSize_ofFn_le fun x => by simp [size_eqE, WExp.size]
  have e2 : letsSize (geB t o) ≤ t * (t + 1) := FbC.letsSize_ofFn_le fun x => by
    rw [size_sumF_const (c := 0) (fun _ => rfl)]; have := x.2; omega
  have e3 : letsSize (D.candB t pM c o) ≤ t * (2 * D.m + 13) := FbC.letsSize_ofFn_le fun x => by
    simp only [WExp.size, size_eqE]
    rw [size_sumF_const (c := 0) (fun _ => rfl)]; omega
  have e4 : letsSize (npB t o) ≤ (t + 1) * 3 := FbC.letsSize_ofFn_le fun x => by
    split_ifs <;> simp [WExp.size]
  have e5 : letsSize (fsB t o) ≤ t * 1 := FbC.letsSize_ofFn_le fun x => by simp [WExp.size]
  have e6 : letsSize [fdE t o] = 2 := rfl
  have e7 : letsSize (D.prBB t pM o) ≤ (t + 1) * D.m * (3 * t + 1) :=
    FbC.letsSize_ofFn_le fun w => by rw [size_sumF_const (c := 2) (fun _ => rfl)]; omega
  have e8 : letsSize (D.rrBB t pM o) ≤ (t + 1) * D.m * (3 * t + 1) :=
    FbC.letsSize_ofFn_le fun w => by rw [size_sumF_const (c := 2) (fun _ => rfl)]; omega
  have e9 : letsSize (D.ivBB t c o) ≤ 2 * (D.m * D.m) * (18 * D.m ^ 2 + 6 * D.m + 7) :=
    FbC.letsSize_ofFn_le fun w => by
      split_ifs
      all_goals first
        | (simp only [WExp.size]; omega)
        | (rw [mulEB_size])
  have e10 : letsSize (D.nrBB t o) ≤ (t + 1) * D.m * (18 * D.m ^ 2 + 6 * D.m + 7) :=
    FbC.letsSize_ofFn_le fun w => by rw [mulEB_size]
  have e11 : letsSize (D.srBB t pM o) ≤ t * ((t + 1) * D.m) * 7 :=
    FbC.letsSize_ofFn_le fun w => by simp [selB, andB, WExp.size]
  have e12 : letsSize (D.elBB t c o) ≤ t * ((t + 1) * D.m) * (18 * D.m ^ 2 + 6 * D.m + 10) :=
    FbC.letsSize_ofFn_le fun w => by rw [addMulEB_size]
  have e13 : letsSize (D.nwBB t pM o) ≤ t * ((t + 1) * D.m) * 14 :=
    FbC.letsSize_ofFn_le fun w => by simp [selB, andB, WExp.size]
  have e14 : letsSize [add (var pr) (var (oFd t o))] = 1 := rfl
  omega

/-- **A column block of `t` rows has at most `18 (t+1)²(m+1)³ + 36 (m+1)⁴` nodes** (the inverse chain:
`2m²` field products of `O(m²)` nodes each; the elimination: `t (t+1) m` words of `O(m²)` nodes). -/
theorem letsSize_colBB_le : letsSize (D.colBB t pM pr c o) ≤
    18 * ((t + 1) ^ 2 * (D.m + 1) ^ 3) + 36 * (D.m + 1) ^ 4 :=
  (D.letsSize_colBB t pM pr c o).trans (polyB_col t D.m)

/-- **A column block of `t` rows has at most `5t + 1` product nodes** (the tests `eqE` and the
selections of `candB`, `npB`, `fsB`; the bit-level blocks have none). -/
theorem mulCnt_colBB : ((D.colBB t pM pr c o).map WExp.mulCnt).sum ≤ 5 * t + 1 := by
  unfold colBB
  simp only [List.map_append, List.sum_append]
  have e1 : ((D.isrB t pr).map WExp.mulCnt).sum ≤ t * 1 :=
    mapSum_ofFn_le _ fun x => by simp [eqE, WExp.mulCnt]
  have e2 : ((geB t o).map WExp.mulCnt).sum ≤ t * 0 :=
    mapSum_ofFn_le _ fun x => by simp [mulCnt_sumF', WExp.mulCnt]
  have e3 : ((D.candB t pM c o).map WExp.mulCnt).sum ≤ t * 2 :=
    mapSum_ofFn_le _ fun x => by simp [eqE, WExp.mulCnt, mulCnt_sumF']
  have e4 : ((npB t o).map WExp.mulCnt).sum ≤ (t + 1) * 1 :=
    mapSum_ofFn_le _ fun x => by split_ifs <;> simp [WExp.mulCnt]
  have e5 : ((fsB t o).map WExp.mulCnt).sum ≤ t * 1 :=
    mapSum_ofFn_le _ fun x => by simp [WExp.mulCnt]
  have e6 : ([fdE t o].map WExp.mulCnt).sum = 0 := rfl
  have e7 : ((D.prBB t pM o).map WExp.mulCnt).sum ≤ (t + 1) * D.m * 0 :=
    mapSum_ofFn_le _ fun w => by simp [mulCnt_sumF', andB, WExp.mulCnt]
  have e8 : ((D.rrBB t pM o).map WExp.mulCnt).sum ≤ (t + 1) * D.m * 0 :=
    mapSum_ofFn_le _ fun w => by simp [mulCnt_sumF', andB, WExp.mulCnt]
  have e9 : ((D.ivBB t c o).map WExp.mulCnt).sum ≤ 2 * (D.m * D.m) * 0 :=
    mapSum_ofFn_le _ fun w => by split_ifs <;> simp [mulEB_mulCnt, WExp.mulCnt]
  have e10 : ((D.nrBB t o).map WExp.mulCnt).sum ≤ (t + 1) * D.m * 0 :=
    mapSum_ofFn_le _ fun w => by simp [mulEB_mulCnt]
  have e11 : ((D.srBB t pM o).map WExp.mulCnt).sum ≤ t * ((t + 1) * D.m) * 0 :=
    mapSum_ofFn_le _ fun w => by simp [selB, andB, WExp.mulCnt]
  have e12 : ((D.elBB t c o).map WExp.mulCnt).sum ≤ t * ((t + 1) * D.m) * 0 :=
    mapSum_ofFn_le _ fun w => by simp [addMulEB_mulCnt]
  have e13 : ((D.nwBB t pM o).map WExp.mulCnt).sum ≤ t * ((t + 1) * D.m) * 0 :=
    mapSum_ofFn_le _ fun w => by simp [selB, andB, WExp.mulCnt]
  have e14 : ([add (var pr) (var (oFd t o))].map WExp.mulCnt).sum = 0 := rfl
  omega

end Col

/-! ### A round -/

section Round

theorem letsSize_colsBB (j o : ℕ) : ∀ c, letsSize (D.colsBB j o c) ≤
    c * (18 * ((D.tt j + 1) ^ 2 * (D.m + 1) ^ 3) + 36 * (D.m + 1) ^ 4)
  | 0 => by simp [colsBB, letsSize]
  | c + 1 => by
    rw [colsBB, letsSize_append, Nat.succ_mul]
    have h1 := letsSize_colsBB j o c
    have h2 := D.letsSize_colBB_le (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c)
    omega

theorem mulCnt_colsBB (j o : ℕ) : ∀ c, ((D.colsBB j o c).map WExp.mulCnt).sum ≤
    c * (5 * D.tt j + 1)
  | 0 => by simp [colsBB]
  | c + 1 => by
    rw [colsBB, List.map_append, List.sum_append, Nat.succ_mul]
    have h1 := mulCnt_colsBB j o c
    have h2 := D.mulCnt_colBB (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c)
    omega

/-- The nodes of round `j`, block by block. -/
theorem letsSize_rdBB (j pw pd o : ℕ) : letsSize (D.rdBB j pw pd o) ≤
    2 * D.tt j * D.m * (6 * D.s + 18 * D.m ^ 2 + 6 * D.m + 9) + 1 +
      (D.tt j + 1) * (18 * ((D.tt j + 1) ^ 2 * (D.m + 1) ^ 3) + 36 * (D.m + 1) ^ 4) +
      (D.tt j + 2) * 1 + (D.tt j + 1) * 3 +
      D.s * ((D.tt j + 1) * D.m) * (12 * (D.tt j * D.m) + 6 * D.tt j + 13) +
      D.s * (D.tt j + 1) * (2 * D.m + 10) + D.s * (2 * D.tt j + 3) + D.s * 3 := by
  unfold rdBB
  simp only [letsSize_append]
  have e1 : letsSize (D.sBB j pw pd o) ≤ 2 * D.tt j * D.m * (6 * D.s + 18 * D.m ^ 2 + 6 * D.m + 9) :=
    FbC.letsSize_ofFn_le fun w => by
      split_ifs
      · rw [size_bitE]; simp only [WExp.size]
        rw [size_sumF_const (c := 2) (fun _ => by simp [WExp.size])]; omega
      · rw [mulEB_size]; omega
  have e2 : letsSize [cst 0] = 1 := rfl
  have e3 := D.letsSize_colsBB j o (D.tt j + 1)
  have e4 : letsSize (D.apB j o) ≤ (D.tt j + 2) * 1 :=
    FbC.letsSize_ofFn_le fun k => by split_ifs <;> simp [WExp.size]
  have e5 : letsSize (D.fnB j o) ≤ (D.tt j + 1) * 3 :=
    FbC.letsSize_ofFn_le fun k => by simp [WExp.size]
  have e6 : letsSize (D.e2BB j o) ≤
      D.s * ((D.tt j + 1) * D.m) * (12 * (D.tt j * D.m) + 6 * D.tt j + 13) :=
    FbC.letsSize_ofFn_le fun w => by
      rw [size_parB]; simp only [WExp.size]
      have hk : (w : ℕ) / D.m % (D.tt j + 1) ≤ D.tt j := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))
      have := size_sumF_le (n := (w : ℕ) / D.m % (D.tt j + 1)) (c := D.m * (3 + 1) + 1)
        (f := fun b => sumF D.m fun v => andB (cst (D.cm ((w : ℕ) / D.nM (D.tt j)) b v ((w : ℕ) % D.m)))
          (var (D.pMc j o (D.tt j + 1) b ((w : ℕ) / D.m % (D.tt j + 1)) v)))
        (fun b _ => by rw [size_sumF_const (c := 3) (fun _ => rfl)])
      have h2 : (w : ℕ) / D.m % (D.tt j + 1) * (D.m * (3 + 1) + 1 + 1) ≤ D.tt j * (4 * D.m + 2) :=
        Nat.mul_le_mul hk (by omega)
      have h3 : D.tt j * (4 * D.m + 2) = 4 * (D.tt j * D.m) + 2 * D.tt j := by ring
      omega
  have e7 : letsSize (D.zB j o) ≤ D.s * (D.tt j + 1) * (2 * D.m + 10) :=
    FbC.letsSize_ofFn_le fun w => by
      rw [size_eqE, size_sumF_const (c := 0) (fun _ => rfl)]; simp only [WExp.size]; omega
  have e8 : letsSize (D.hB j o) ≤ D.s * (2 * D.tt j + 3) :=
    FbC.letsSize_ofFn_le fun i => by rw [size_sumF_const (c := 1) (fun _ => rfl)]; omega
  have e9 : letsSize (D.dB j pd o) ≤ D.s * 3 := FbC.letsSize_ofFn_le fun i => by simp [WExp.size]
  omega

/-- **Round `j` has at most `(30 (s+1)²(m+1)³ + 36 (m+1)⁴)(t+1)` nodes**, `t = min(s, ⌊L/2^j⌋)`. -/
theorem letsSize_rdBB_le (j pw pd o : ℕ) : letsSize (D.rdBB j pw pd o) ≤
    (30 * ((D.s + 1) ^ 2 * (D.m + 1) ^ 3) + 36 * (D.m + 1) ^ 4) * (D.tt j + 1) :=
  (D.letsSize_rdBB j pw pd o).trans (polyB_rd (D.tt j) D.s D.m (Nat.min_le_left _ _))

/-- The products of round `j`, block by block. -/
theorem mulCnt_rdBB (j pw pd o : ℕ) : ((D.rdBB j pw pd o).map WExp.mulCnt).sum ≤
    2 * D.tt j * D.m * (2 * D.s + 1) + 0 + (D.tt j + 1) * (5 * D.tt j + 1) + (D.tt j + 2) * 1 +
      (D.tt j + 1) * 1 + D.s * ((D.tt j + 1) * D.m) * 0 + D.s * (D.tt j + 1) * 1 +
      D.s * (D.tt j + 1) + D.s * 1 := by
  unfold rdBB
  simp only [List.map_append, List.sum_append]
  have e1 : ((D.sBB j pw pd o).map WExp.mulCnt).sum ≤ 2 * D.tt j * D.m * (2 * D.s + 1) :=
    mapSum_ofFn_le _ fun w => by
      split_ifs
      · simp [bitE, WExp.mulCnt, mulCnt_sumF']; omega
      · simp [mulEB_mulCnt]
  have e2 : ([cst 0].map WExp.mulCnt).sum = 0 := rfl
  have e3 := D.mulCnt_colsBB j o (D.tt j + 1)
  have e4 : ((D.apB j o).map WExp.mulCnt).sum ≤ (D.tt j + 2) * 1 :=
    mapSum_ofFn_le _ fun k => by split_ifs <;> simp [WExp.mulCnt]
  have e5 : ((D.fnB j o).map WExp.mulCnt).sum ≤ (D.tt j + 1) * 1 :=
    mapSum_ofFn_le _ fun k => by simp [WExp.mulCnt]
  have e6 : ((D.e2BB j o).map WExp.mulCnt).sum ≤ D.s * ((D.tt j + 1) * D.m) * 0 :=
    mapSum_ofFn_le _ fun w => by simp [parB, andB, WExp.mulCnt, mulCnt_sumF']
  have e7 : ((D.zB j o).map WExp.mulCnt).sum ≤ D.s * (D.tt j + 1) * 1 :=
    mapSum_ofFn_le _ fun w => by simp [eqE, WExp.mulCnt, mulCnt_sumF']
  have e8 : ((D.hB j o).map WExp.mulCnt).sum ≤ D.s * (D.tt j + 1) :=
    mapSum_ofFn_le _ fun i => by simp [mulCnt_sumF', WExp.mulCnt]
  have e9 : ((D.dB j pd o).map WExp.mulCnt).sum ≤ D.s * 1 :=
    mapSum_ofFn_le _ fun i => by simp [WExp.mulCnt]
  omega

/-- **Round `j` has at most `7 (s+1)(m+1)(t+1)` product nodes** (`t ≤ s`; no product of two bits). -/
theorem mulCnt_rdBB_le (j pw pd o : ℕ) : ((D.rdBB j pw pd o).map WExp.mulCnt).sum ≤
    7 * ((D.s + 1) * (D.m + 1)) * (D.tt j + 1) :=
  (D.mulCnt_rdBB j pw pd o).trans (polyB_rdMul (D.tt j) D.s D.m (Nat.min_le_left _ _))

end Round

/-! ### The decoder -/

theorem letsSize_rdsBB (o : ℕ) : ∀ k, letsSize (D.rdsBB o k) ≤
    (30 * ((D.s + 1) ^ 2 * (D.m + 1) ^ 3) + 36 * (D.m + 1) ^ 4) * ∑ j ∈ Finset.range k, (D.tt j + 1)
  | 0 => by simp [rdsBB, letsSize]
  | k + 1 => by
    rw [rdsBB, letsSize_append, Finset.sum_range_succ, Nat.mul_add]
    have h1 := letsSize_rdsBB o k
    have h2 := D.letsSize_rdBB_le k o (D.pdR o k) (D.oR0 o + D.oRd k)
    omega

theorem mulCnt_rdsBB (o : ℕ) : ∀ k, ((D.rdsBB o k).map WExp.mulCnt).sum ≤
    7 * ((D.s + 1) * (D.m + 1)) * ∑ j ∈ Finset.range k, (D.tt j + 1)
  | 0 => by simp [rdsBB]
  | k + 1 => by
    rw [rdsBB, List.map_append, List.sum_append, Finset.sum_range_succ, Nat.mul_add]
    have h1 := mulCnt_rdsBB o k
    have h2 := D.mulCnt_rdBB_le k o (D.pdR o k) (D.oR0 o + D.oRd k)
    omega

/-- The nodes of the final block (the bound of `Refined/DecSize.lean`'s `letsSize_Lev`, step `e4`; `finB`
is unchanged in `LevB`). -/
theorem letsSize_finB (pg o : ℕ) : letsSize (D.finB pg o) ≤ (D.s + 1) + ((D.L + 1) * 9 + 1) + 20 +
    D.nW * (12 * D.s + 24) + (6 * D.nW + 22) + D.s * 10 := by
  unfold finB
  simp only [letsSize_append]
  have c1 : letsSize [sumF D.s fun i => var (D.pdR o (D.L + 1) + i),
      sumF (D.L + 1) fun v => eqE D.W (var (D.pSd o)) (cst (v : ℕ)),
      D.dvE (add (var pg) (var (D.pSd o))) D.es] = (D.s + 1) + ((D.L + 1) * 9 + 1) + 20 := by
    simp only [letsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [size_sumF_const (c := 0) (fun _ => rfl), size_sumF_const (c := 8) (fun _ => by
      simp [size_eqE, WExp.size]), size_dvE]
    simp [WExp.size]; ring
  have c2 : letsSize (D.cuB pg o) ≤ D.nW * (12 * D.s + 24) := FbC.letsSize_ofFn_le fun w => by
    rw [size_dvE]; simp only [WExp.size]
    rw [size_sumF_const (c := 2) (fun _ => by simp [WExp.size])]; omega
  have c3 : letsSize [eqE D.W (add (add (sub (cst 1) (var (D.pLe o))) (sub (cst 1) (var (D.pC0 o))))
      (sumF D.nW fun w => sub (cst 1) (var (D.oCu o + w)))) (cst 0)] = 6 * D.nW + 22 := by
    simp only [letsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [size_eqE]; simp only [WExp.size]
    rw [size_sumF_const (c := 2) (fun _ => by simp [WExp.size])]; ring
  have c4 : letsSize (List.ofFn fun i : Fin D.s =>
      sub (cst 1) (eqE D.W (var (D.pdR o (D.L + 1) + i)) (cst 0))) ≤ D.s * 10 :=
    FbC.letsSize_ofFn_le fun i => by simp [size_eqE, WExp.size]
  omega

/-- The products of the final block. -/
theorem mulCnt_finB (pg o : ℕ) : ((D.finB pg o).map WExp.mulCnt).sum ≤
    (D.L + 1) + 3 + D.L * D.m * (4 * D.s + 3) + 1 + D.s * 1 := by
  unfold finB
  simp only [List.map_append, List.sum_append]
  have c1 : ([sumF D.s fun i => var (D.pdR o (D.L + 1) + i),
      sumF (D.L + 1) fun v => eqE D.W (var (D.pSd o)) (cst (v : ℕ)),
      D.dvE (add (var pg) (var (D.pSd o))) D.es].map WExp.mulCnt).sum ≤ (D.L + 1) + 3 := by
    simp [mulCnt_sumF', eqE, mulCnt_dvE, WExp.mulCnt]
  have c2 : ((D.cuB pg o).map WExp.mulCnt).sum ≤ D.L * D.m * (4 * D.s + 3) :=
    mapSum_ofFn_le _ fun w => by simp [mulCnt_dvE, mulCnt_sumF', WExp.mulCnt]
  have c3 : ([eqE D.W (add (add (sub (cst 1) (var (D.pLe o))) (sub (cst 1) (var (D.pC0 o))))
      (sumF D.nW fun w => sub (cst 1) (var (D.oCu o + w)))) (cst 0)].map WExp.mulCnt).sum ≤ 1 := by
    simp [eqE, mulCnt_sumF', WExp.mulCnt]
  have c4 : ((List.ofFn fun i : Fin D.s =>
      sub (cst 1) (eqE D.W (var (D.pdR o (D.L + 1) + i)) (cst 0))).map WExp.mulCnt).sum ≤ D.s * 1 :=
    mapSum_ofFn_le _ fun i => by simp [eqE, WExp.mulCnt]
  omega

/-- **`LevB_mulCnt_le_sharp`: the bit-level decoder has at most `26 (s+1)(L+1)(m+1)` product nodes** -/
theorem LevB_mulCnt_le_sharp (pg o : ℕ) :
    ((D.LevB pg o).map WExp.mulCnt).sum ≤ 26 * ((D.s + 1) * (D.L + 1) * (D.m + 1)) := by
  unfold LevB
  simp only [List.map_append, List.sum_append]
  have e1 : ((D.wvB pg).map WExp.mulCnt).sum ≤ D.L * D.m * 2 :=
    mapSum_ofFn_le _ fun w => by simp [eqE, WExp.mulCnt]
  have e2 : (D.d0B.map WExp.mulCnt).sum ≤ D.s * 0 :=
    mapSum_ofFn_le _ fun _ => by simp [WExp.mulCnt]
  have e3 := D.mulCnt_rdsBB o (D.L + 1)
  have e3' := Nat.mul_le_mul_left (7 * ((D.s + 1) * (D.m + 1))) D.sum_tt_le
  have e4 := D.mulCnt_finB pg o
  have := polyB_levMul D.L D.m D.s
  omega

/-- **`LevB_size_le_sharp`: the bit-level decoder has at most
`105 (s+1)²(L+1)(m+1)³ + 108 (L+1)(m+1)⁴` nodes** -/
theorem LevB_size_le_sharp (pg o : ℕ) :
    letsSize (D.LevB pg o) ≤
      105 * ((D.s + 1) ^ 2 * (D.L + 1) * (D.m + 1) ^ 3) + 108 * ((D.L + 1) * (D.m + 1) ^ 4) := by
  unfold LevB
  simp only [letsSize_append]
  have e1 : letsSize (D.wvB pg) ≤ D.L * D.m * 13 := FbC.letsSize_ofFn_le fun w => by
    simp [size_eqE, WExp.size]
  have e2 : letsSize D.d0B ≤ D.s * 1 := FbC.letsSize_ofFn_le fun _ => by simp [WExp.size]
  have e3 := D.letsSize_rdsBB o (D.L + 1)
  have e3' := Nat.mul_le_mul_left (30 * ((D.s + 1) ^ 2 * (D.m + 1) ^ 3) + 36 * (D.m + 1) ^ 4)
    D.sum_tt_le
  have e4 : letsSize (D.finB pg o) ≤ (D.s + 1) + ((D.L + 1) * 9 + 1) + 20 +
      D.L * D.m * (12 * D.s + 24) + (6 * (D.L * D.m) + 22) + D.s * 10 := D.letsSize_finB pg o
  have := polyB_lev D.L D.m D.s
  omega


end DPar
end DecC
end LinearQuerySynthesis.Refined


