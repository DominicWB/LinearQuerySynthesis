import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.F1aK

set_option autoImplicit false

/-!
 `setup_holds: ∀ Bd T SS Ds Dc, Hyps Bd T SS Ds Dc → SetupStmt Bd T SS Ds`.

**The program** (fixed once `Bd T SS Ds Dc` are fixed):

1. `copyP`: `n`, `p` from registers `0`, `1` (`St.init (inU …)`) into `Lay.rn`, `Lay.rp`;
2. the 15 generators (`W1jB.EnvGenZAB`) of the blocks `κ < 15` (`envOf`: decoder, input, first-stage numbers,
 and per later stage its template, source and number environments), each at register base `80`, array
 bound `Lay.aL T` and index width `Lay.Zlay T` (`gens_triple`); all of them run before any table is written
 to array `0`;
3. the 17 numbers (`jR`, `jT`, `jK`: the five first-stage numbers, then `W`, `n_in`, `uo` of each later
 stage) by the template code with result register `jR i` in increasing order, so that each evaluation
 keeps the registers already written (`nums_triple`).

**Stronger form** (`setup_of`): `SetupStmt` from the generators, `EnvOKA` and number evaluations alone;
none of `F1aNETmpl`, `F1bStmtT'`, the level loader, `chFit`, the cost inputs, the stage templates' values,
sources, `XLetsOK`, `srcLt`, `uoLt`, the width bounds or `1 ≤ T` is used.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1u

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1k

/-! ### Layout facts -/

theorem gB_succ (T κ : ℕ) : Lay.gB T κ + 2 + 2 * T = Lay.gB T (κ + 1) := by
  unfold Lay.gB; ring

theorem gB_mono (T : ℕ) {κ κ' : ℕ} (h : κ ≤ κ') : Lay.gB T κ ≤ Lay.gB T κ' := by
  unfold Lay.gB; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem eight_le_gB (T κ : ℕ) : 8 ≤ Lay.gB T κ := by unfold Lay.gB; omega

theorem lt_two_pow_Zlay (T : ℕ) {b : ℕ} (hb : b ≤ 128) : b + Lay.aL T < 2 ^ Lay.Zlay T := by
  have := Nat.lt_size_self (128 + Lay.aL T)
  unfold Lay.Zlay; omega

/-- An environment in arrays `g …` stays when those arrays stay. -/
theorem envAt_congr {s s' : St} {g T : ℕ} {E : Env} (h : EnvAt s g T E)
    (hA : ∀ A, g ≤ A → A < g + 2 + 2 * T → s'.arr A = s.arr A) : EnvAt s' g T E := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, fun t ht i => ?_, h4⟩
  · rw [hA g le_rfl (by omega)]; exact h1 i
  · rw [hA (g + 1) (by omega) (by omega)]; exact h2 i
  · rw [hA (g + 2 + 2 * t) (by omega) (by omega), hA (g + 3 + 2 * t) (by omega) (by omega)]
    exact h3 t ht i

/-! ### The generators -/

/-- **The generators of the blocks `ks`** (increasing, each below `29`), one after the other, each at register
base `80`, array bound `Lay.aL T`, index width `Lay.Zlay T`: every block gets its environment, the registers
below `80`, the arrays below `Lay.aL T` outside the blocks and the tape stay. -/
theorem gens_triple (Bd : ℕ → ℕ → ℕ) (T : ℕ) (envOf : ℕ → (n p : ℕ) → UM n p → Env) :
    ∀ ks : List ℕ, (∀ κ ∈ ks, κ < 29 ∧ W1jB.EnvGenZAB Bd (envOf κ) (Lay.gB T κ) T) →
      ks.Pairwise (· < ·) →
    ∃ (P : Prog) (K : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ (∀ i, s.arr 0 i = (matCells Uin).getD i 0) ∧
          ∀ κ ∈ ks, ∀ A, Lay.gB T κ ≤ A → A < Lay.gB T (κ + 1) → ∀ i, s.arr A i = 0) P
        (fun s s' => (∀ κ ∈ ks, EnvAt s' (Lay.gB T κ) T (envOf κ n p Uin)) ∧
          (∀ j < 80, s'.reg j = s.reg j) ∧
          (∀ A < Lay.aL T, (∀ κ ∈ ks, A < Lay.gB T κ ∨ Lay.gB T (κ + 1) ≤ A) → s'.arr A = s.arr A) ∧
          s'.out = s.out)
        (K * Bd n p * cB (Lay.Zlay T))
  | [], _, _ => ⟨.skip, 0, fun _ _ _ _ _ _ =>
      ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩, by simp⟩⟩
  | κ :: ks, hk, hp => by
    obtain ⟨hlt, hp'⟩ := List.pairwise_cons.1 hp
    obtain ⟨P', K', h'⟩ := gens_triple Bd T envOf ks (fun x hx => hk x (List.mem_cons_of_mem _ hx)) hp'
    obtain ⟨hκ, P, K, h⟩ := hk κ (List.mem_cons.2 (Or.inl rfl))
    refine ⟨.seq (P 80 (Lay.aL T)) P', K + K', fun n p Uin hA s hs => ?_⟩
    obtain ⟨hs0, hs1, hsA, hsZ⟩ := hs
    have hblk : Lay.gB T κ + 2 + 2 * T ≤ Lay.aL T := by
      rw [gB_succ]; exact gB_mono T (by omega)
    have hg8 := eight_le_gB T κ
    have haL : 8 ≤ Lay.aL T := eight_le_gB T 29
    obtain ⟨hpost, c1⟩ := h 80 (Lay.aL T) (Lay.Zlay T) (by norm_num) hblk (by omega)
      (lt_two_pow_Zlay T (by norm_num)) n p Uin hA s
      ⟨hs0, hs1, hsA, fun A h1 h2 i =>
        hsZ κ (List.mem_cons.2 (Or.inl rfl)) A h1 (by rw [← gB_succ]; exact h2) i⟩
    have e1 := hpost.1
    have e2 := hpost.2.1
    have e3 := hpost.2.2.1
    have e4 := hpost.2.2.2
    have hpre : ((P 80 (Lay.aL T)).run s).val.reg 0 = n ∧ ((P 80 (Lay.aL T)).run s).val.reg 1 = p ∧
        (∀ i, ((P 80 (Lay.aL T)).run s).val.arr 0 i = (matCells Uin).getD i 0) ∧
        ∀ κ' ∈ ks, ∀ A, Lay.gB T κ' ≤ A → A < Lay.gB T (κ' + 1) → ∀ i,
          ((P 80 (Lay.aL T)).run s).val.arr A i = 0 := by
      refine ⟨by rw [e2 0 (by norm_num)]; exact hs0, by rw [e2 1 (by norm_num)]; exact hs1,
        fun i => by rw [e3 0 (by omega) (Or.inl (by omega))]; exact hsA i, fun κ' hκ' A h1 h2 i => ?_⟩
      have hk' := (hk κ' (List.mem_cons_of_mem _ hκ')).1
      have hA' : A < Lay.aL T := lt_of_lt_of_le h2 (gB_mono T (by omega))
      have hge : Lay.gB T κ + 2 + 2 * T ≤ A := by
        rw [gB_succ]; exact le_trans (gB_mono T (hlt κ' hκ')) h1
      rw [e3 A hA' (Or.inr hge)]
      exact hsZ κ' (List.mem_cons_of_mem _ hκ') A h1 h2 i
    obtain ⟨⟨f1, f2, f3, f4⟩, c2⟩ := h' n p Uin hA _ hpre
    rw [run_seq_val, run_seq_cost]
    refine ⟨⟨fun κ' hκ' => ?_, fun j hj => by rw [f2 j hj, e2 j hj], fun A hA' hout => ?_,
      by rw [f4, e4]⟩, ?_⟩
    · obtain rfl | hκ' := List.mem_cons.1 hκ'
      · refine envAt_congr e1 (fun A h1 h2 => f3 A (by omega) (fun κ'' h'' => Or.inl ?_))
        have := gB_mono T (show κ' + 1 ≤ κ'' from hlt κ'' h'')
        rw [← gB_succ] at this
        omega
      · exact f1 κ' hκ'
    · rw [f3 A hA' (fun κ' h => hout κ' (List.mem_cons_of_mem _ h))]
      apply e3 A hA'
      rcases hout κ (List.mem_cons.2 (Or.inl rfl)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [gB_succ]; exact h)
    · calc _ ≤ K * Bd n p * cB (Lay.Zlay T) + K' * Bd n p * cB (Lay.Zlay T) := Nat.add_le_add c1 c2
        _ = (K + K') * Bd n p * cB (Lay.Zlay T) := by ring

/-! ### The numbers -/

/--
 **The number programs of the jobs `is`**, in order: the code for the template `tt i` from the environment
at `gg i`, result in register `rg i`.
-/
def numsP (T : ℕ) (rg : ℕ → ℕ) (tt : ℕ → NE) (gg : ℕ → ℕ) : List ℕ → Prog
  | [] => .skip
  | i :: is => .seq (W1uF.TmplM.neP (gg i) T 0 0 (tt i) (rg i)) (numsP T rg tt gg is)

/--  The constant of one template: its operations and the traffic. -/
def numK (t : NE) : ℕ := t.ob + 12 * W1uF.neSz t * (1 + (W1uF.neSz t).size)

/-- The constant of a list of jobs. -/
def numsK (tt : ℕ → NE) : List ℕ → ℕ
  | [] => 0
  | i :: is => numK (tt i) + numsK tt is

theorem num_cost (t : NE) (Z c : ℕ) (hc : c ≤ t.ob * cB Z) :
    c + 12 * W1uF.neSz t * (cB Z + (W1uF.neSz t).size) ≤ numK t * cB Z := by
  have hB : 1 ≤ cB Z := le_trans (by omega) (_root_.LinearQuerySynthesis.IBC.F1aD.two_Z_le_cB Z)
  have h1 : 12 * W1uF.neSz t * (cB Z + (W1uF.neSz t).size) ≤
      12 * W1uF.neSz t * (1 + (W1uF.neSz t).size) * cB Z := by
    rw [mul_assoc (12 * W1uF.neSz t)]
    apply Nat.mul_le_mul_left
    nlinarith [Nat.mul_le_mul_left (W1uF.neSz t).size hB]
  unfold numK
  rw [add_mul]
  omega

/-- **The number jobs `is`** (result registers increasing): each register `rg i` gets the value of its
template, the registers below all of them, every array and the tape stay. -/
theorem nums_triple (T : ℕ) (rg : ℕ → ℕ) (tt : ℕ → NE) (gg : ℕ → ℕ) (EE : ℕ → Env) (Z : ℕ) :
    ∀ is : List ℕ, is.Pairwise (fun i j => rg i < rg j) →
    Triple (fun s => ∀ i ∈ is, EnvAt s (gg i) T (EE i) ∧ (tt i).Lt (EE i) [] Z ∧
        rg i + (gg i + 2 + 2 * T) < 2 ^ Z)
      (numsP T rg tt gg is)
      (fun s s' => (∀ i ∈ is, s'.reg (rg i) = ((tt i).eval (EE i) [] : ℤ)) ∧
        (∀ j, (∀ i ∈ is, j < rg i) → s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out)
      (numsK tt is * cB Z)
  | [], _ => fun _ _ =>
      ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, rfl, rfl⟩, by simp [numsP, numsK]⟩
  | i :: is, hp => by
    obtain ⟨hlt, hp'⟩ := List.pairwise_cons.1 hp
    intro s hs
    obtain ⟨hE, hLt, hZ⟩ := hs i (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := W1uF.F1a_NE_szK_at (gg i) T 0 (tt i) 0 (rg i) (gg i + 2 + 2 * T)
      (by omega) le_rfl Z (EE i) [] rfl hZ hLt s ⟨hE, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := nums_triple T rg tt gg EE Z is hp' _ (fun i' hi' => by
      obtain ⟨d1, d2, d3⟩ := hs i' (List.mem_cons_of_mem _ hi')
      exact ⟨envAt_congr d1 (fun A _ _ => by rw [a3]), d2, d3⟩)
    simp only [numsP, numsK]
    rw [run_seq_val, run_seq_cost]
    refine ⟨⟨fun i' hi' => ?_, fun j hj => ?_, by rw [b3, a3], by rw [b4, a4]⟩, ?_⟩
    · obtain rfl | hi' := List.mem_cons.1 hi'
      · rw [b2 (rg i') (fun i'' h => hlt i'' h), a1, NE.evalC_val]
      · exact b1 i' hi'
    · rw [b2 j (fun i' h => hj i' (List.mem_cons_of_mem _ h)), a2 j (hj i (List.mem_cons.2 (Or.inl rfl)))]
    · have hc := num_cost (tt i) Z _ (NE.cost_le (EE i) [] (tt i) hLt)
      calc _ ≤ ((tt i).evalC (EE i) []).cost + 12 * W1uF.neSz (tt i) * (cB Z + (W1uF.neSz (tt i)).size) +
            numsK tt is * cB Z := Nat.add_le_add a5 b5
        _ ≤ numK (tt i) * cB Z + numsK tt is * cB Z := by omega
        _ = (numK (tt i) + numsK tt is) * cB Z := by ring

/-- One constant for finitely many monotone conditions. -/
theorem uniform_c {Q : ℕ → ℕ → Prop} (hmono : ∀ i c c', c ≤ c' → Q i c → Q i c') :
    ∀ m : ℕ, (∀ i < m, ∃ c, Q i c) → ∃ c, ∀ i < m, Q i c
  | 0, _ => ⟨0, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | m + 1, h => by
    obtain ⟨c, hc⟩ := uniform_c hmono m (fun i hi => h i (by omega))
    obtain ⟨c', hc'⟩ := h m (by omega)
    refine ⟨c + c', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hmono i c _ (by omega) (hc i hi)
    · exact hmono _ c' _ (by omega) hc'

theorem bd_lt (c n p Z : ℕ) (x : ℕ × ℕ) (hZ : (x.1 + c * x.2) * Prm.Tb n p ≤ Z) :
    bd (2 ^ (c * (n + p + 1))) x < 2 ^ Z := by
  obtain ⟨C, D⟩ := x
  simp only at hZ
  unfold bd
  simp only
  rw [← pow_mul]
  have h1 : C < 2 ^ C := Nat.lt_two_pow_self
  have e1 : C ≤ C * (2000 * (n + p + 1)) := Nat.le_mul_of_pos_right _ (by omega)
  have e2 : c * (n + p + 1) * D ≤ c * D * (2000 * (n + p + 1)) := by
    calc c * (n + p + 1) * D = c * D * (n + p + 1) := by ring
      _ ≤ c * D * (2000 * (n + p + 1)) := Nat.mul_le_mul_left _ (by omega)
  have h2 : C + c * (n + p + 1) * D ≤ Z := by
    unfold Prm.Tb at hZ; rw [add_mul] at hZ; omega
  calc C * 2 ^ (c * (n + p + 1) * D) < 2 ^ C * 2 ^ (c * (n + p + 1) * D) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    _ = 2 ^ (C + c * (n + p + 1) * D) := by rw [pow_add]
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h2

/-- **The bound `Lt` of a fixed template** in an environment meeting `EnvOKA`, at every `Z ≥ c₀ Tb`. -/
theorem lt_of_okA {E : (n p : ℕ) → UM n p → Env} {T : ℕ} (h : W1jB.EnvOKA E T) (t : NE) :
    ∃ c₀ : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin → ∀ Z, c₀ * Prm.Tb n p ≤ Z →
      t.Lt (E n p Uin) [] Z := by
  obtain ⟨c, hc⟩ := h
  exact ⟨(t.cdA []).1 + c * (t.cdA []).2, fun n p Uin hA Z hZ =>
    NE.lt_of_cdA Nat.one_le_two_pow (hc n p Uin hA).1.1 (BndCD.nil _) t (bd_lt c n p Z _ hZ)⟩

/-! ### The data of the setup -/

/-- **The environment of block `κ < 15`**: decoder, input, first-stage numbers, then per later stage `j` its
template, source and number environments (`Lay.kT j`, `Lay.kS j`, `Lay.kN j`). -/
noncomputable def envOf (Ds : ℕ → SData) (Dc : CData) (κ : ℕ) : (n p : ℕ) → UM n p → Env :=
  if κ = 0 then decEnv else if κ = 1 then adEnv else if κ = 2 then Dc.EC else
    if (κ - 3) % 3 = 0 then (Ds ((κ - 3) / 3)).E else
      if (κ - 3) % 3 = 1 then (Ds ((κ - 3) / 3)).ES else (Ds ((κ - 3) / 3)).EN

section Data

variable (Ds : ℕ → SData) (Dc : CData)

theorem envOf_kDec : envOf Ds Dc Lay.kDec = decEnv := by simp [envOf, Lay.kDec]

theorem envOf_kAd : envOf Ds Dc Lay.kAd = adEnv := by simp [envOf, Lay.kAd]

theorem envOf_kC : envOf Ds Dc Lay.kC = Dc.EC := by simp [envOf, Lay.kC]

theorem envOf_kT (j : ℕ) : envOf Ds Dc (Lay.kT j) = (Ds j).E := by
  unfold envOf Lay.kT
  split_ifs <;> first | omega | rw [show (3 + 3 * j - 3) / 3 = j by omega]

theorem envOf_kS (j : ℕ) : envOf Ds Dc (Lay.kS j) = (Ds j).ES := by
  unfold envOf Lay.kS
  split_ifs <;> first | omega | rw [show (4 + 3 * j - 3) / 3 = j by omega]

theorem envOf_kN (j : ℕ) : envOf Ds Dc (Lay.kN j) = (Ds j).EN := by
  unfold envOf Lay.kN
  split_ifs <;> first | omega | rw [show (5 + 3 * j - 3) / 3 = j by omega]

theorem kappa_cases {κ : ℕ} (h : κ < 15) : κ = Lay.kDec ∨ κ = Lay.kAd ∨ κ = Lay.kC ∨
    ∃ j < 4, κ = Lay.kT j ∨ κ = Lay.kS j ∨ κ = Lay.kN j := by
  simp only [Lay.kDec, Lay.kAd, Lay.kC, Lay.kT, Lay.kS, Lay.kN]
  by_cases h3 : κ < 3
  · omega
  · exact Or.inr (Or.inr (Or.inr ⟨(κ - 3) / 3, by omega, by omega⟩))

theorem envOf_all (Q : ((n p : ℕ) → UM n p → Env) → Prop) (h0 : Q decEnv) (h1 : Q adEnv) (h2 : Q Dc.EC)
    (h3 : ∀ j < 4, Q (Ds j).E ∧ Q (Ds j).ES ∧ Q (Ds j).EN) : ∀ κ < 15, Q (envOf Ds Dc κ) := by
  intro κ hκ
  rcases kappa_cases hκ with rfl | rfl | rfl | ⟨j, hj, rfl | rfl | rfl⟩
  · rw [envOf_kDec]; exact h0
  · rw [envOf_kAd]; exact h1
  · rw [envOf_kC]; exact h2
  · rw [envOf_kT]; exact (h3 j hj).1
  · rw [envOf_kS]; exact (h3 j hj).2.1
  · rw [envOf_kN]; exact (h3 j hj).2.2

end Data

/-- The result register of number job `i < 17`: `Lay.rC i`, then `Lay.rW j`, `Lay.rN j`, `Lay.rU j`. -/
def jR (i : ℕ) : ℕ := if i < 5 then Lay.rC i else 24 + 4 * ((i - 5) / 3) + (i - 5) % 3

/-- The environment block of number job `i`. -/
def jK (i : ℕ) : ℕ := if i < 5 then Lay.kC else Lay.kN ((i - 5) / 3)

/-- The template of number job `i`. -/
def jT (Ds : ℕ → SData) (Dc : CData) (i : ℕ) : NE :=
  if i < 5 then Dc.tC i else (Ds ((i - 5) / 3)).tN ((i - 5) % 3)

theorem jR_lt {i i' : ℕ} (h : i < i') : jR i < jR i' := by
  unfold jR Lay.rC; split_ifs <;> omega

theorem jR_ge (i : ℕ) : 18 ≤ jR i := by unfold jR Lay.rC; split_ifs <;> omega

theorem jR_le {i : ℕ} (h : i < 17) : jR i ≤ 38 := by unfold jR Lay.rC; split_ifs <;> omega

theorem jK_lt {i : ℕ} (h : i < 17) : jK i < 15 := by unfold jK Lay.kC Lay.kN; split_ifs <;> omega

theorem job_core (Ds : ℕ → SData) (Dc : CData) {j : ℕ} (h : j < 5) :
    jR j = Lay.rC j ∧ jK j = Lay.kC ∧ jT Ds Dc j = Dc.tC j := by
  simp [jR, jK, jT, h]

theorem job_stage (Ds : ℕ → SData) (Dc : CData) (j r : ℕ) (hr : r < 3) :
    jR (5 + 3 * j + r) = 24 + 4 * j + r ∧ jK (5 + 3 * j + r) = Lay.kN j ∧
      jT Ds Dc (5 + 3 * j + r) = (Ds j).tN r := by
  have h1 : ¬ (5 + 3 * j + r < 5) := by omega
  have h2 : (5 + 3 * j + r - 5) / 3 = j := by omega
  have h3 : (5 + 3 * j + r - 5) % 3 = r := by omega
  refine ⟨?_, ?_, ?_⟩ <;> simp only [jR, jK, jT, h1, h2, h3, ↓reduceIte]

/-! ### The copies of `n` and `p` -/

/-- `n`, `p` from registers `0`, `1` into `Lay.rn`, `Lay.rp`. -/
def copyP : Prog := .seq (.ins (.mov (.reg Lay.rn) (.reg 0))) (.ins (.mov (.reg Lay.rp) (.reg 1)))

theorem copyP_spec (s : St) (Z : ℕ) (h0 : (s.reg 0).natAbs < 2 ^ Z) (h1 : (s.reg 1).natAbs < 2 ^ Z) :
    (copyP.run s).val.reg Lay.rn = s.reg 0 ∧ (copyP.run s).val.reg Lay.rp = s.reg 1 ∧
    (∀ j, j ≠ Lay.rn → j ≠ Lay.rp → (copyP.run s).val.reg j = s.reg j) ∧
    (copyP.run s).val.arr = s.arr ∧ (copyP.run s).val.out = s.out ∧ (copyP.run s).cost ≤ 24 * cB Z := by
  have e1 : (s.setReg Lay.rn (s.reg 0)).reg 1 = s.reg 1 := by simp [St.setReg, Lay.rn]
  have hv : (copyP.run s).val = (s.setReg Lay.rn (s.reg 0)).setReg Lay.rp (s.reg 1) := by
    show (s.setReg Lay.rn (s.reg 0)).setReg Lay.rp ((s.setReg Lay.rn (s.reg 0)).reg 1) = _
    rw [e1]
  have hc : (copyP.run s).cost =
      acc 0 (s.reg 0) + acc Lay.rn (s.reg 0) + (acc 1 (s.reg 1) + acc Lay.rp (s.reg 1)) := by
    show acc 0 (s.reg 0) + acc Lay.rn (s.reg 0) +
      (acc 1 ((s.setReg Lay.rn (s.reg 0)).reg 1) + acc Lay.rp ((s.setReg Lay.rn (s.reg 0)).reg 1)) = _
    rw [e1]
  rw [hv, hc]
  refine ⟨by simp [St.setReg, Lay.rn, Lay.rp], by simp [St.setReg],
    fun j hj1 hj2 => by simp [St.setReg, Function.update_of_ne hj1, Function.update_of_ne hj2], rfl, rfl, ?_⟩
  have a0 := acc_le (a := 0) (A := 5) (by norm_num) h0
  have a1 := acc_le (a := Lay.rn) (A := 5) (by norm_num [Lay.rn]) h0
  have a2 := acc_le (a := 1) (A := 5) (by norm_num) h1
  have a3 := acc_le (a := Lay.rp) (A := 5) (by norm_num [Lay.rp]) h1
  have := _root_.LinearQuerySynthesis.IBC.F1aD.two_Z_le_cB Z
  omega

theorem init_arr_pos (n p : ℕ) (Uin : UM n p) {A : ℕ} (hA : 1 ≤ A) (i : ℕ) :
    (St.init (inU n p Uin)).arr A i = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, A = k + 1 := ⟨A - 1, by omega⟩
  simp [St.init, inU, Input.ofLists]

/-!  ### Auxiliary definitions for `Setup` -/

/-- **B1 from its inputs alone** (stronger form of `setup_holds`): the generators and `EnvOKA` of the
decoder, input and first-stage number environments and of each later stage's template, source and number
environments, and the values of the 5 + 12 number templates. -/
theorem setup_of {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Dc : CData}
    (hdec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd decEnv g T) ∧ W1jB.EnvOKA decEnv T)
    (had : (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd adEnv g T) ∧ W1jB.EnvOKA adEnv T)
    (hCg : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd Dc.EC g T) (hCo : W1jB.EnvOKA Dc.EC T)
    (hCn : ∀ n p Uin, AddrP.Adm n p Uin → ∀ j < 5, (Dc.tC j).eval (Dc.EC n p Uin) [] = coreNum n p Uin j)
    (hS : ∀ j < 4, (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (Ds j).E g T) ∧ W1jB.EnvOKA (Ds j).E T ∧
      (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (Ds j).ES g T) ∧ W1jB.EnvOKA (Ds j).ES T ∧
      (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (Ds j).EN g T) ∧ W1jB.EnvOKA (Ds j).EN T ∧
      ∀ n p Uin, AddrP.Adm n p Uin → ∀ r < 3,
        ((Ds j).tN r).eval ((Ds j).EN n p Uin) [] =
          [(SS j).W n p Uin, (SS j).nIn n p Uin, (SS j).uo n p Uin].getD r 0) :
    SetupStmt Bd T SS Ds := by
  have hgen : ∀ κ < 15, ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (envOf Ds Dc κ) g T :=
    envOf_all Ds Dc (fun E => ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) hdec.1 had.1 hCg
      (fun j hj => ⟨(hS j hj).1, (hS j hj).2.2.1, (hS j hj).2.2.2.2.1⟩)
  have hok : ∀ κ < 15, W1jB.EnvOKA (envOf Ds Dc κ) T :=
    envOf_all Ds Dc (fun E => W1jB.EnvOKA E T) hdec.2 had.2 hCo
      (fun j hj => ⟨(hS j hj).2.1, (hS j hj).2.2.2.1, (hS j hj).2.2.2.2.2.1⟩)
  obtain ⟨Pg, Kg, hPg⟩ := gens_triple Bd T (envOf Ds Dc) (List.range 15)
    (fun κ hκ => ⟨by have := List.mem_range.1 hκ; omega,
      hgen κ (List.mem_range.1 hκ) _ (by have := eight_le_gB T κ; omega)⟩)
    List.pairwise_lt_range
  obtain ⟨cL, hcL⟩ := uniform_c
    (Q := fun i c => ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin → ∀ Z, c * Prm.Tb n p ≤ Z →
      (jT Ds Dc i).Lt (envOf Ds Dc (jK i) n p Uin) [] Z)
    (fun i c c' hc h n p Uin hA Z hZ => h n p Uin hA Z (le_trans (Nat.mul_le_mul_right _ hc) hZ))
    17 (fun i hi => lt_of_okA (hok (jK i) (jK_lt hi)) (jT Ds Dc i))
  refine ⟨.seq copyP (.seq Pg (numsP T jR (jT Ds Dc) (fun i => Lay.gB T (jK i)) (List.range 17))),
    Kg + 24 + numsK (jT Ds Dc) (List.range 17), cL + Lay.Zlay T + 1, ?_⟩
  intro n p Uin hA Z hZ s hs
  subst hs
  rw [run_seq_val, run_seq_val, run_seq_cost, run_seq_cost]
  have hTb := Prm.Tb_pos n p
  have hZ1 : cL * Prm.Tb n p ≤ Z := le_trans (Nat.mul_le_mul_right _ (by omega)) hZ
  have hZ2 : Lay.Zlay T ≤ Z := by
    have : (cL + Lay.Zlay T + 1) * 1 ≤ (cL + Lay.Zlay T + 1) * Prm.Tb n p := Nat.mul_le_mul_left _ hTb
    omega
  have hTZ : Prm.Tb n p ≤ Z := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hZ
  have hnZ : n < 2 ^ Z := by
    have h1 : n < Prm.Tb n p := by unfold Prm.Tb; omega
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 hTZ) (le_of_lt Nat.lt_two_pow_self)
  have hpZ : p < 2 ^ Z := by
    have h1 : p < Prm.Tb n p := by unfold Prm.Tb; omega
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 hTZ) (le_of_lt Nat.lt_two_pow_self)
  have hpow : 2 ^ Lay.Zlay T ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ2
  have i0 : (St.init (inU n p Uin)).reg 0 = n := rfl
  have i1 : (St.init (inU n p Uin)).reg 1 = p := rfl
  have haL : 8 ≤ Lay.aL T := eight_le_gB T 29
  -- the copies
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := copyP_spec (St.init (inU n p Uin)) Z
    (by rw [i0, Int.natAbs_natCast]; exact hnZ) (by rw [i1, Int.natAbs_natCast]; exact hpZ)
  set s1 := (copyP.run (St.init (inU n p Uin))).val with hs1
  -- the generators
  have hpre1 : s1.reg 0 = n ∧ s1.reg 1 = p ∧ (∀ i, s1.arr 0 i = (matCells Uin).getD i 0) ∧
      ∀ κ ∈ List.range 15, ∀ A, Lay.gB T κ ≤ A → A < Lay.gB T (κ + 1) → ∀ i, s1.arr A i = 0 :=
    ⟨by rw [c3 0 (by unfold Lay.rn; omega) (by unfold Lay.rp; omega)]; exact i0,
      by rw [c3 1 (by unfold Lay.rn; omega) (by unfold Lay.rp; omega)]; exact i1,
      fun i => by rw [c4]; rfl,
      fun κ _ A h1 _ i => by rw [c4]; exact init_arr_pos n p Uin (by have := eight_le_gB T κ; omega) i⟩
  obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := hPg n p Uin hA.admW s1 hpre1
  set s2 := (Pg.run s1).val with hs2
  -- the numbers
  have hpre2 : ∀ i ∈ List.range 17, EnvAt s2 ((fun i => Lay.gB T (jK i)) i) T
      ((fun i => envOf Ds Dc (jK i) n p Uin) i) ∧
      (jT Ds Dc i).Lt ((fun i => envOf Ds Dc (jK i) n p Uin) i) [] Z ∧
      jR i + ((fun i => Lay.gB T (jK i)) i + 2 + 2 * T) < 2 ^ Z := by
    intro i hi
    have hi' := List.mem_range.1 hi
    refine ⟨g1 (jK i) (List.mem_range.2 (jK_lt hi')), hcL i hi' n p Uin hA.admW Z hZ1, ?_⟩
    show jR i + (Lay.gB T (jK i) + 2 + 2 * T) < 2 ^ Z
    rw [gB_succ]
    have h1 := jR_le hi'
    have h2 : Lay.gB T (jK i + 1) ≤ Lay.aL T := gB_mono T (by have := jK_lt hi'; omega)
    have h3 := lt_two_pow_Zlay T (b := 38) (by norm_num)
    omega
  obtain ⟨⟨m1, m2, m3, m4⟩, m5⟩ := nums_triple T jR (jT Ds Dc) (fun i => Lay.gB T (jK i))
    (fun i => envOf Ds Dc (jK i) n p Uin) Z (List.range 17)
    (List.pairwise_lt_range.imp (fun h => jR_lt h)) s2 hpre2
  set s3 := ((numsP T jR (jT Ds Dc) (fun i => Lay.gB T (jK i)) (List.range 17)).run s2).val with hs3
  have hEnv : ∀ κ < 15, EnvAt s3 (Lay.gB T κ) T (envOf Ds Dc κ n p Uin) := fun κ hκ =>
    envAt_congr (g1 κ (List.mem_range.2 hκ)) (fun A _ _ => by rw [m3])
  have hst : ∀ j < 4, ∀ r < 3, s3.reg (24 + 4 * j + r) =
      (([(SS j).W n p Uin, (SS j).nIn n p Uin, (SS j).uo n p Uin].getD r 0 : ℕ) : ℤ) := by
    intro j hj r hr
    have h := m1 (5 + 3 * j + r) (List.mem_range.2 (by omega))
    obtain ⟨e1, e2, e3⟩ := job_stage Ds Dc j r hr
    rw [e1, e2, e3, envOf_kN, (hS j hj).2.2.2.2.2.2 n p Uin hA r hr] at h
    exact h
  refine ⟨⟨⟨?_, ?_, fun j hj => ?_, fun j hj => ⟨?_, ?_, ?_⟩, ?_, ?_, fun j hj => ⟨?_, ?_⟩⟩,
    fun i => ?_, fun A h1 h2 i => ?_, ?_⟩, ?_⟩
  · rw [m2 Lay.rn (fun i _ => lt_of_lt_of_le (by unfold Lay.rn; omega) (jR_ge i)),
      g2 Lay.rn (by unfold Lay.rn; omega), c1, i0]
  · rw [m2 Lay.rp (fun i _ => lt_of_lt_of_le (by unfold Lay.rp; omega) (jR_ge i)),
      g2 Lay.rp (by unfold Lay.rp; omega), c2, i1]
  · have h := m1 j (List.mem_range.2 (by omega))
    obtain ⟨e1, e2, e3⟩ := job_core Ds Dc hj
    rw [e1, e2, e3, envOf_kC, hCn n p Uin hA j hj] at h
    exact h
  · have e : Lay.rW j = 24 + 4 * j + 0 := by unfold Lay.rW; omega
    rw [e, hst j hj 0 (by norm_num)]; rfl
  · have e : Lay.rN j = 24 + 4 * j + 1 := by unfold Lay.rN; omega
    rw [e, hst j hj 1 (by norm_num)]; rfl
  · have e : Lay.rU j = 24 + 4 * j + 2 := by unfold Lay.rU; omega
    rw [e, hst j hj 2 (by norm_num)]; rfl
  · have h := hEnv Lay.kDec (by unfold Lay.kDec; omega)
    rw [envOf_kDec] at h
    exact h
  · have h := hEnv Lay.kAd (by unfold Lay.kAd; omega)
    rw [envOf_kAd] at h
    exact h
  · have h := hEnv (Lay.kT j) (by unfold Lay.kT; omega)
    rw [envOf_kT] at h
    exact h
  · have h := hEnv (Lay.kS j) (by unfold Lay.kS; omega)
    rw [envOf_kS] at h
    exact h
  · rw [m3, g3 2 (by omega) (fun κ _ => Or.inl (lt_of_lt_of_le (by norm_num) (eight_le_gB T κ))), c4]
    exact init_arr_pos n p Uin (by norm_num) i
  · have hA8 : 8 ≤ A := le_trans (eight_le_gB T _) h1
    rw [m3, g3 A h2 (fun κ hκ => Or.inr (le_trans
      (gB_mono T (by have := List.mem_range.1 hκ; unfold Lay.kL0; omega)) h1)), c4]
    exact init_arr_pos n p Uin (by omega) i
  · rw [m4, g4, c5]; rfl
  · have e1 : Kg * Bd n p * cB (Lay.Zlay T) ≤
        (Kg + 24 + numsK (jT Ds Dc) (List.range 17)) * Bd n p * cB (Lay.Zlay T) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have e2 : 24 * cB Z + numsK (jT Ds Dc) (List.range 17) * cB Z ≤
        (Kg + 24 + numsK (jT Ds Dc) (List.range 17)) * cB Z := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega

/--  **B1, the setup**. -/
theorem setup_holds : ∀ Bd T SS Ds Dc, Hyps Bd T SS Ds Dc → SetupStmt Bd T SS Ds := by
  intro Bd T SS Ds Dc h
  obtain ⟨hc, hs⟩ := h
  exact setup_of hc.dec hc.ad hc.genN hc.okN hc.numEval (fun j hj =>
    ⟨(hs j hj).gen, (hs j hj).okE, (hs j hj).genS, (hs j hj).okS, (hs j hj).genN, (hs j hj).okN,
      (hs j hj).numEval⟩)

end W1u

end IBC

end LinearQuerySynthesis

