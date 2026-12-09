import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.LvData

set_option autoImplicit false

/-!
The program at base `0` (`LvQSpec`) is `PV; PT; cellsP g T`:

* **`ValsSpec`** (`PV`): from `i, n, p` in registers `0, 9, 10`, the atoms `aMr n p i` into registers `20, …, 30`
  and the values `Wv n p i k` (`k < 60`: the 58 numbers, `wR - 2^q`, `wI`) into registers `100 + k`;
* **`TabSpec A`** (`PT`): from the atoms and the numbers, the coefficient table `cfT n p i` into array `A`, which
  held zero or the table of level `i + 1`;
* **`cellsP g T`** (proved here): the numbers and integers of the seven environments into their arrays
  (`cpyM`), and the eight offsets into registers `1, …, 8` (`movL`).

**`lvQ_of`**: `ValsSpec → (∀ A, TabSpec A) → RootBd → LvQSpec g T` (`T ≥ 1`), where `RootBd` bounds the phase
root by `2 ^ Zae`. **`genLv_of_parts`**: the same three give `W1jB.GenLv` (`genLv_of_Q`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### The two computing parts and the root bound -/

/-- **The values of a level into registers.** -/
def ValsSpec : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ n p i : ℕ, i < Prm.J n →
    Triple (fun s => s.reg 0 = i ∧ s.reg 9 = n ∧ s.reg 10 = p) P
      (fun s s' => (∀ k < 11, s'.reg (20 + k) = (((PrmC.aMr n p i).getD k 0 : ℕ) : ℤ)) ∧
        (∀ k < 60, s'.reg (100 + k) = Wv n p i k) ∧ s'.arr = s.arr ∧ s'.out = s.out)
      (K * W1jB.BdG n p)

/-- **The coefficient table of a level into array `A`** (zero or level `i + 1` before). -/
def TabSpec (A : ℕ) : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ n p i : ℕ, i < Prm.J n →
    Triple (fun s => (∀ k < 11, s.reg (20 + k) = (((PrmC.aMr n p i).getD k 0 : ℕ) : ℤ)) ∧
        (∀ k < 58, s.reg (100 + k) = (((Vl n p i).getD k 0 : ℕ) : ℤ)) ∧
        ((∀ j, s.arr A j = 0) ∨ (i + 1 < Prm.J n ∧ ∀ j, s.arr A j = (((cfT n p (i + 1)).getD j 0 : ℕ) : ℤ)))) P
      (fun s s' => (∀ j, s'.arr A j = (((cfT n p i).getD j 0 : ℕ) : ℤ)) ∧
        (∀ r, 100 ≤ r → r < 160 → s'.reg r = s.reg r) ∧
        (∀ B, B ≠ A → s'.arr B = s.arr B) ∧ s'.out = s.out)
      (K * W1jB.BdG n p)

/-- **The phase root is at most `2 ^ Zae`.** -/
def RootBd : Prop :=
  ∀ n p i : ℕ, i < Prm.J n → (wR n p i).natAbs ≤ 2 ^ Zae n p ∧ (wI n p i).natAbs ≤ 2 ^ Zae n p

/-! ### The cell writer -/

/-- Array `m` of the cell writer: the numbers (`m` even) or integers (`m` odd) of environment `m / 2`. -/
def bA (g T m : ℕ) : ℕ := g + m / 2 * (2 + 2 * T) + m % 2

/-- Its registers. -/
def bR (m : ℕ) : List ℕ := (if m % 2 = 0 then enIx (m / 2) else ezIx (m / 2)).map (100 + ·)

def wsB (g T : ℕ) : List (ℕ × List ℕ) := (List.range 14).map fun m => (bA g T m, bR m)

def offL : List (ℕ × ℕ) := (List.range 8).map fun j => (1 + j, 100 + offIx j)

/-- **The cell writer.** -/
def cellsP (g T : ℕ) : Prog := .seq (cpyM 170 (wsB g T)) (movL offL)

theorem addr_inj {g T κ κ' u u' : ℕ} (hu : u < 2 + 2 * T) (hu' : u' < 2 + 2 * T)
    (h : g + κ * (2 + 2 * T) + u = g + κ' * (2 + 2 * T) + u') : κ = κ' ∧ u = u' := by
  have h1 : u + κ * (2 + 2 * T) = u' + κ' * (2 + 2 * T) := by omega
  have hp : 0 < 2 + 2 * T := by omega
  have e1 : (u + κ * (2 + 2 * T)) / (2 + 2 * T) = κ := by
    rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hu, Nat.zero_add]
  have e2 : (u' + κ' * (2 + 2 * T)) / (2 + 2 * T) = κ' := by
    rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hu', Nat.zero_add]
  have hk : κ = κ' := by rw [← e1, ← e2, h1]
  subst hk
  exact ⟨rfl, by omega⟩

theorem mem_wsB {g T : ℕ} {w : ℕ × List ℕ} (h : w ∈ wsB g T) : ∃ m < 14, w = (bA g T m, bR m) := by
  unfold wsB at h
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨m, List.mem_range.1 hm, rfl⟩

theorem wsB_pw (g T : ℕ) : (wsB g T).Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold wsB
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := 14))
  intro a b ha hb hab heq
  have ha' := List.mem_range.1 ha
  have hb' := List.mem_range.1 hb
  simp only [bA] at heq
  obtain ⟨h1, h2⟩ := addr_inj (κ := a / 2) (κ' := b / 2) (u := a % 2) (u' := b % 2) (by omega) (by omega) heq
  omega

theorem en_mem_wsB {g T κ : ℕ} (_hκ : κ < 7) :
    (g + κ * (2 + 2 * T), (enIx κ).map (100 + ·)) ∈ wsB g T := by
  unfold wsB; rw [List.mem_map]
  refine ⟨2 * κ, List.mem_range.2 (by omega), ?_⟩
  have h1 : 2 * κ / 2 = κ := by omega
  have h2 : 2 * κ % 2 = 0 := by omega
  simp only [bA, bR, h1, h2, ite_true, Nat.add_zero]

theorem ez_mem_wsB {g T κ : ℕ} (_hκ : κ < 7) :
    (g + κ * (2 + 2 * T) + 1, (ezIx κ).map (100 + ·)) ∈ wsB g T := by
  unfold wsB; rw [List.mem_map]
  refine ⟨2 * κ + 1, List.mem_range.2 (by omega), ?_⟩
  have h1 : (2 * κ + 1) / 2 = κ := by omega
  have h2 : (2 * κ + 1) % 2 = 1 := by omega
  simp only [bA, bR, h1, h2, Nat.one_ne_zero, ite_false]

/-- An array of a block other than its first two is written by no step of the cell writer. -/
theorem not_wsB {g T κ u : ℕ} (_hκ : κ < 7) (hu2 : 2 ≤ u) (hu : u < 2 + 2 * T) :
    ∀ w ∈ wsB g T, w.1 ≠ g + κ * (2 + 2 * T) + u := by
  intro w hw heq
  obtain ⟨m, hm, rfl⟩ := mem_wsB hw
  simp only [bA] at heq
  have := addr_inj (κ := m / 2) (u := m % 2) (by omega) hu heq
  omega

theorem bA_lt {g T m : ℕ} (hm : m < 14) : g ≤ bA g T m ∧ bA g T m < g + 7 * (2 + 2 * T) := by
  unfold bA
  have h1 : m / 2 * (2 + 2 * T) ≤ 6 * (2 + 2 * T) := Nat.mul_le_mul_right _ (by omega)
  have h2 : m % 2 < 2 := Nat.mod_lt _ (by omega)
  constructor <;> omega

theorem enIx_lt {κ k : ℕ} (h : k ∈ enIx κ) : k < 58 := by
  unfold enIx at h; split at h <;> simp at h <;> omega

theorem ezIx_lt {κ k : ℕ} (h : k ∈ ezIx κ) : k < 60 := by
  unfold ezIx at h; split at h <;> simp at h <;> omega

theorem enIx_len (κ : ℕ) : (enIx κ).length ≤ 12 := by unfold enIx; split <;> simp
theorem ezIx_len (κ : ℕ) : (ezIx κ).length ≤ 12 := by unfold ezIx; split <;> simp

theorem bR_mem {m r : ℕ} (h : r ∈ bR m) : ∃ k < 60, r = 100 + k := by
  unfold bR at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
  split_ifs at hk
  · exact ⟨k, by have := enIx_lt hk; omega, rfl⟩
  · exact ⟨k, ezIx_lt hk, rfl⟩

theorem bR_len (m : ℕ) : (bR m).length ≤ 12 := by
  unfold bR; split_ifs <;> simp [enIx_len, ezIx_len]

theorem wsB_len (g T : ℕ) : ((wsB g T).map fun w => w.2.length).sum = 59 := by
  unfold wsB; rw [List.map_map]; rfl

theorem offIx_lt {j : ℕ} (hj : j < 8) : offIx j < 58 := by
  interval_cases j <;> simp [offIx]

theorem offL_pw : offL.Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold offL
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := 8))
  intro a b _ _ hab heq; omega

theorem mem_offL {x : ℕ × ℕ} (h : x ∈ offL) : ∃ j < 8, x = (1 + j, 100 + offIx j) := by
  unfold offL at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  exact ⟨j, List.mem_range.1 hj, rfl⟩

theorem tzF_ne {κ t : ℕ} (hκ : κ < 7) (cf : List ℕ) (j : ℕ) (h : ¬(κ = 2 ∧ t = 0)) : tzF κ cf t j = 0 := by
  interval_cases κ
  · rfl
  · rfl
  · simp only [tzF]; rw [ite_eq_right (by omega)]
  · rfl
  · rfl
  · rfl
  · rfl

theorem Wv_lt {n p i k : ℕ} (hR : RootBd) (hi : i < Prm.J n) (_hk : k < 60) :
    (Wv n p i k).natAbs < 2 ^ (Zae n p + 1) := by
  have hp : 2 ^ (Zae n p + 1) = 2 * 2 ^ Zae n p := by rw [pow_succ]; ring
  have hpos := Nat.two_pow_pos (Zae n p)
  obtain ⟨r1, r2⟩ := hR n p i hi
  unfold Wv
  split_ifs with h1 h2
  · simp only [Int.natAbs_natCast]; have := Vl_lt (n := n) (p := p) hi.le k; omega
  · have := Vl_lt (n := n) (p := p) hi.le 52
    have := Int.natAbs_sub_le (wR n p i) (((Vl n p i).getD 52 0 : ℕ) : ℤ)
    simp only [Int.natAbs_natCast] at this
    omega
  · omega

/-- **The arrays of the environments of a template.** -/
theorem envAt_LZ {s : St} {g T : ℕ} {lp : List ℕ} {lz : List ℤ} {tz : ℕ → ℕ → ℤ}
    (h1 : ∀ j, s.arr g j = ((lp.getD j 0 : ℕ) : ℤ)) (h2 : ∀ j, s.arr (g + 1) j = lz.getD j 0)
    (h3 : ∀ t < T, ∀ j, s.arr (g + 2 + 2 * t) j = tz t j) (h4 : ∀ t < T, ∀ j, s.arr (g + 3 + 2 * t) j = 0)
    (h5 : ∀ t, T ≤ t → ∀ j, tz t j = 0) : EnvAt s g T (GenS.envLZ lp lz tz) :=
  ⟨h1, h2, fun t ht j => ⟨h3 t ht j, h4 t ht j⟩, fun t ht j => ⟨h5 t ht j, rfl⟩⟩

/-- The costs of the composition. -/
theorem cost_glue {cV cT c1 c2 KV KT B Am n p : ℕ} (hV : cV ≤ KV * B) (hT : cT ≤ KT * B)
    (h1 : c1 ≤ 59 * (Am.size + 9 * (400 * (2000 * (n + p + 1)) + 2 + 2) + 5))
    (h2 : c2 ≤ 8 * (4 * (400 * (2000 * (n + p + 1)) + 2 + 2) + 2)) (hB : n + p + 1 ≤ B) :
    cV + (cT + (c1 + c2)) ≤ (KV + KT + (59 * Am.size + 500000000)) * B := by
  have hB1 : 1 ≤ B := by omega
  have e : (KV + KT + (59 * Am.size + 500000000)) * B =
      KV * B + KT * B + 59 * (Am.size * B) + 500000000 * B := by ring
  have hA : Am.size ≤ Am.size * B := Nat.le_mul_of_pos_right _ hB1
  rw [e]
  omega

/-! ### The composition -/

/-- **The level loader at base `0` from its two computing parts.** -/
theorem lvQ_of (hV : ValsSpec) (hTab : ∀ A, TabSpec A) (hR : RootBd) (g T : ℕ) (hT1 : 1 ≤ T) :
    LvQSpec g T := by
  obtain ⟨PV, KV, hV⟩ := hV
  obtain ⟨PT, KT, hTb⟩ := hTab (g + 2 * (2 + 2 * T) + 2)
  refine ⟨.seq PV (.seq PT (cellsP g T)), KV + KT + (59 * (g + 7 * (2 + 2 * T)).size + 500000000), ?_⟩
  intro n p i hi s ⟨h0, h9, h10, hblk⟩
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := hV n p i hi s ⟨h0, h9, h10⟩
  set s1 := (PV.run s).val with hs1
  have hA2r : g ≤ g + 2 * (2 + 2 * T) + 2 ∧ g + 2 * (2 + 2 * T) + 2 < g + 7 * (2 + 2 * T) := by
    constructor <;> omega
  -- the table
  have hcase : (∀ j, s1.arr (g + 2 * (2 + 2 * T) + 2) j = 0) ∨ (i + 1 < Prm.J n ∧
      ∀ j, s1.arr (g + 2 * (2 + 2 * T) + 2) j = (((cfT n p (i + 1)).getD j 0 : ℕ) : ℤ)) := by
    rw [v3]
    rcases hblk with hz | ⟨hJ, hE⟩
    · exact Or.inl (hz _ hA2r.1 hA2r.2)
    · refine Or.inr ⟨hJ, fun j => ?_⟩
      have := ((hE 2 (by omega)).2.2.1 0 (by omega) j).1
      rw [lvEnv_eq hJ (by omega)] at this
      simpa [GenS.envLZ, tzF] using this
  obtain ⟨⟨t1, t2, t3, t4⟩, tc⟩ := hTb n p i hi s1
    ⟨v1, fun k hk => by rw [v2 k (by omega)]; simp [Wv, hk], hcase⟩
  set s2 := (PT.run s1).val with hs2
  have hs2r : ∀ k < 60, s2.reg (100 + k) = Wv n p i k := fun k hk => by rw [t2 _ (by omega) (by omega), v2 k hk]
  have hs2a : ∀ A, A ≠ g + 2 * (2 + 2 * T) + 2 → s2.arr A = s.arr A := fun A hA => by rw [t3 A hA, v3]
  -- the cells
  set W := Zae n p + 2 with hW
  have hW8 : 256 ≤ 2 ^ W := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by rw [hW]; unfold Zae Prm.Tb; omega)
  have hWZ : 2 ^ (Zae n p + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hws : ∀ w ∈ wsB g T, w.1 ≤ g + 7 * (2 + 2 * T) ∧ w.2.length ≤ 2 ^ W ∧
      ∀ r ∈ w.2, r ≠ 170 ∧ r < 2 ^ W ∧ (s2.reg r).natAbs < 2 ^ W := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := mem_wsB hw
    refine ⟨(bA_lt hm).2.le, by show (bR m).length ≤ 2 ^ W; have := bR_len m; omega, fun r hr => ?_⟩
    obtain ⟨k, hk, rfl⟩ := bR_mem hr
    refine ⟨by omega, by omega, ?_⟩
    rw [hs2r k hk]; exact (Wv_lt hR hi hk).trans_le hWZ
  obtain ⟨c1, c2, c3, c4, c5⟩ := cpyM_spec 170 W (g + 7 * (2 + 2 * T)) (by omega) (wsB g T) s2 (wsB_pw g T) hws
  set s3 := ((cpyM 170 (wsB g T)).run s2).val with hs3
  have hoff : ∀ x ∈ offL, x.1 < 2 ^ W ∧ x.2 < 2 ^ W ∧ (s3.reg x.2).natAbs < 2 ^ W := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_offL hx
    have := offIx_lt hj
    refine ⟨by simp only; omega, by simp only; omega, ?_⟩
    simp only
    rw [c3 _ (by omega), hs2r _ (by omega)]
    exact (Wv_lt hR hi (by omega)).trans_le hWZ
  obtain ⟨m1, m2, m3, m4, m5⟩ := movL_spec W offL s3 offL_pw (fun x hx y hy => by
    obtain ⟨j, hj, rfl⟩ := mem_offL hx
    obtain ⟨j', hj', rfl⟩ := mem_offL hy
    simp only; omega) hoff
  set s4 := ((movL offL).run s3).val with hs4
  have hrun : (Prog.seq PV (.seq PT (cellsP g T))).run s = ⟨s4, (PV.run s).cost + ((PT.run s1).cost +
      (((cpyM 170 (wsB g T)).run s2).cost + ((movL offL).run s3).cost))⟩ := rfl
  rw [hrun]
  -- the arrays of the blocks other than the first two of each
  have hrest : ∀ κ < 7, ∀ u, 2 ≤ u → u < 2 + 2 * T →
      s4.arr (g + κ * (2 + 2 * T) + u) = s2.arr (g + κ * (2 + 2 * T) + u) := by
    intro κ hκ u hu2 hu
    rw [m3, c2 _ (not_wsB hκ hu2 hu)]
  refine ⟨⟨fun κ hκ => ?_, fun j hj => ?_, fun A hA => ?_, ?_⟩, ?_⟩
  · -- the environments
    rw [lvEnv_eq hi hκ]
    have hblk' : (∀ j, (enIx κ).length ≤ j → s.arr (g + κ * (2 + 2 * T)) j = 0) ∧
        (∀ j, (ezIx κ).length ≤ j → s.arr (g + κ * (2 + 2 * T) + 1) j = 0) ∧
        (∀ t < T, ∀ j, ¬(κ = 2 ∧ t = 0) → s.arr (g + κ * (2 + 2 * T) + 2 + 2 * t) j = 0) ∧
        (∀ t < T, ∀ j, s.arr (g + κ * (2 + 2 * T) + 3 + 2 * t) j = 0) := by
      have hk1 : κ * (2 + 2 * T) ≤ 6 * (2 + 2 * T) := Nat.mul_le_mul_right _ (by omega)
      rcases hblk with hz | ⟨hJ, hE⟩
      · refine ⟨fun j _ => hz _ (by omega) (by omega) j, fun j _ => hz _ (by omega) (by omega) j,
          fun t ht j _ => hz _ (by omega) (by omega) j, fun t ht j => hz _ (by omega) (by omega) j⟩
      · have hE' := hE κ hκ
        rw [lvEnv_eq hJ hκ] at hE'
        obtain ⟨e1, e2, e3, -⟩ := hE'
        refine ⟨fun j hj => ?_, fun j hj => ?_, fun t ht j htz => ?_, fun t ht j => ?_⟩
        · rw [e1 j]; simp only [GenS.envLZ]
          rw [List.getD_eq_default _ _ (by simpa using hj)]; rfl
        · rw [e2 j]; simp only [GenS.envLZ]
          rw [List.getD_eq_default _ _ (by simpa using hj)]
        · rw [(e3 t ht j).1]; simp only [GenS.envLZ]; exact tzF_ne hκ _ _ htz
        · rw [(e3 t ht j).2]; rfl
    obtain ⟨b1, b2, b3, b4⟩ := hblk'
    have hne0 : g + κ * (2 + 2 * T) ≠ g + 2 * (2 + 2 * T) + 2 := fun h => by
      have h' : g + κ * (2 + 2 * T) + 0 = g + 2 * (2 + 2 * T) + 2 := by rw [Nat.add_zero]; exact h
      have := addr_inj (κ' := 2) (u := 0) (u' := 2) (by omega) (by omega) h'; omega
    have hne1 : g + κ * (2 + 2 * T) + 1 ≠ g + 2 * (2 + 2 * T) + 2 := fun h => by
      have := addr_inj (u := 1) (u' := 2) (by omega) (by omega) h; omega
    apply envAt_LZ
    · intro j
      rw [m3, c1 _ (en_mem_wsB hκ) j]
      simp only
      split_ifs with hj
      · rw [List.length_map] at hj
        rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hs2r _ (by
          have := enIx_lt (List.getElem_mem (l := enIx κ) (by simpa using hj)); omega)]
        rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
        have := enIx_lt (List.getElem_mem (l := enIx κ) (by simpa using hj))
        simp [Wv, this]
      · rw [List.length_map] at hj
        rw [hs2a _ hne0, b1 j (by omega), List.getD_eq_default _ _ (by simp; omega)]; rfl
    · intro j
      rw [m3, c1 _ (ez_mem_wsB hκ) j]
      simp only
      split_ifs with hj
      · rw [List.length_map] at hj
        rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hs2r _ (by
          exact ezIx_lt (List.getElem_mem (l := ezIx κ) (by simpa using hj)))]
        rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
      · rw [List.length_map] at hj
        rw [hs2a _ hne1, b2 j (by omega), List.getD_eq_default _ _ (by simp; omega)]
    · intro t ht j
      have e : g + κ * (2 + 2 * T) + 2 + 2 * t = g + κ * (2 + 2 * T) + (2 + 2 * t) := by omega
      rw [e, hrest κ hκ (2 + 2 * t) (by omega) (by omega)]
      by_cases h2 : κ = 2 ∧ t = 0
      · obtain ⟨rfl, rfl⟩ := h2
        rw [show g + 2 * (2 + 2 * T) + (2 + 2 * 0) = g + 2 * (2 + 2 * T) + 2 by omega, t1 j]
        simp [tzF]
      · have hne : g + κ * (2 + 2 * T) + (2 + 2 * t) ≠ g + 2 * (2 + 2 * T) + 2 := fun h => by
          have := addr_inj (u := 2 + 2 * t) (u' := 2) (by omega) (by omega) h; omega
        rw [hs2a _ hne, ← e, b3 t ht j h2, tzF_ne hκ _ _ h2]
    · intro t ht j
      have e : g + κ * (2 + 2 * T) + 3 + 2 * t = g + κ * (2 + 2 * T) + (3 + 2 * t) := by omega
      have hne : g + κ * (2 + 2 * T) + (3 + 2 * t) ≠ g + 2 * (2 + 2 * T) + 2 := fun h => by
        have := addr_inj (u := 3 + 2 * t) (u' := 2) (by omega) (by omega) h; omega
      rw [e, hrest κ hκ (3 + 2 * t) (by omega) (by omega), hs2a _ hne, ← e, b4 t ht j]
    · intro t ht j
      exact tzF_ne hκ _ _ (by omega)
  · -- the offsets
    have hx : (1 + j, 100 + offIx j) ∈ offL := by
      unfold offL; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
    have := offIx_lt hj
    rw [m1 _ hx]; simp only
    rw [c3 _ (by omega), hs2r _ (by omega), lvNum_eq hi hj]
    simp [Wv, this]
  · -- the arrays outside the blocks
    have hnw : ∀ w ∈ wsB g T, w.1 ≠ A := by
      intro w hw heq
      obtain ⟨m, hm, rfl⟩ := mem_wsB hw
      have := bA_lt (T := T) (g := g) hm
      simp only at heq; omega
    rw [m3, c2 A hnw, hs2a A (by omega)]
  · rw [m4, c4, t4, v4]
  · -- the time
    have h1 := c5
    rw [wsB_len] at h1
    have h2 := m5
    have hlen : offL.length = 8 := by simp [offL]
    rw [hlen] at h2
    simp only [hW, Zae, Prm.Tb] at h1 h2
    exact cost_glue vc tc h1 h2 (le_BdG n p)

/-- **The level loader from its two computing parts and the root bound.** -/
theorem genLv_of_parts (hV : ValsSpec) (hTab : ∀ A, TabSpec A) (hR : RootBd) : W1jB.GenLv :=
  genLv_of_Q fun T hT g _ => lvQ_of hV hTab hR g T hT

end W1z

end IBC

end LinearQuerySynthesis

