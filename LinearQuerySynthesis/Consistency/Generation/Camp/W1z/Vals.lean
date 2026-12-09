import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Setup
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.LvQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz

set_option autoImplicit false

/-!
**`codeL_spec`**: the expression compiler (`AEMz.code`, ported in `AEMz.lean`) run over a list, the `k`-th value into register
`d + k`, keeping the registers below `d`, the arrays and the tape, within `(4 ops + |es|) opM Z`.

**`valsSpec_of`**: `AtomSpec → RootSpec → ValsSpec`, where

* **`AtomSpec`**: from `i, n, p` in registers `0, 9, 10`, the atoms `aMr n p i` into registers `20, …, 30` and
 the width `Zae n p` into register `31`;
* **`RootSpec`**: from the 58 numbers in registers `100, …, 157`, `wR - 2^q` and `wI` into registers `158, 159`,
 keeping the registers below `158`.

The 58 numbers are computed by `codeL` at width `Zae n p = 400 Tb + 2` (`lt_of_static`), time
`O((n + p + 1)^3)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- **A list of expressions into consecutive registers.** -/
def codeL (ra na zr : ℕ) : List AE → ℕ → Prog
  | [], _ => .skip
  | e :: es, d => .seq (AEMz.code ra na zr e d) (codeL ra na zr es (d + 1))

theorem opsL_cons (e : AE) (es : List AE) : AE.opsL (e :: es) = e.ops + AE.opsL es := by
  simp [AE.opsL]

theorem codeL_spec (as : List ℕ) (ra zr Z : ℕ) (hZ : 2 ≤ Z) : ∀ (es : List AE) (d : ℕ) (s : St),
    ra + as.length ≤ d → zr < d → d + es.length + 4 * AE.opsL es + 4 < 2 ^ Z →
    AEMz.Good as ra zr Z s → (∀ e ∈ es, e.Lt as Z) →
    (∀ k < es.length, ((codeL ra as.length zr es d).run s).val.reg (d + k) =
      (((es.map (AE.eval as)).getD k 0 : ℕ) : ℤ)) ∧
    (∀ r < d, ((codeL ra as.length zr es d).run s).val.reg r = s.reg r) ∧
    ((codeL ra as.length zr es d).run s).val.arr = s.arr ∧
    ((codeL ra as.length zr es d).run s).val.out = s.out ∧
    ((codeL ra as.length zr es d).run s).cost ≤ (4 * AE.opsL es + es.length) * AEMz.opM Z
  | [], d, s, _, _, _, _, _ => ⟨fun k hk => by simp at hk, fun _ _ => rfl, rfl, rfl, by simp [codeL]⟩
  | e :: es, d, s, hd, hz, hZd, hG, hL => by
    rw [opsL_cons] at hZd
    simp only [List.length_cons] at hZd
    obtain ⟨a1, a2, a3⟩ := AEMz.code_spec as ra zr Z hZ e d s hd hz (by omega) hG (hL e (by simp))
    set s1 := ((AEMz.code ra as.length zr e d).run s).val with hs1
    have hG1 : AEMz.Good as ra zr Z s1 := hG.of_agree hd hz a2
    obtain ⟨b1, b2, b3, b4, b5⟩ := codeL_spec as ra zr Z hZ es (d + 1) s1 (by omega) (by omega) (by omega) hG1
      (fun e' he' => hL e' (by simp [he']))
    have hrun : (codeL ra as.length zr (e :: es) d).run s = ⟨((codeL ra as.length zr es (d + 1)).run s1).val,
        ((AEMz.code ra as.length zr e d).run s).cost + ((codeL ra as.length zr es (d + 1)).run s1).cost⟩ := rfl
    rw [hrun]
    refine ⟨fun k hk => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
    · simp only
      rcases k with _ | k
      · rw [b2 _ (by omega), Nat.add_zero, a1]; simp
      · rw [show d + (k + 1) = d + 1 + k by omega, b1 k (by simpa using hk)]; simp
    · simp only; rw [b2 r (by omega), a2 r hr]
    · simp only; rw [b3, hs1, AEMz.arr_of_noWA _ (AEMz.code_noWA _ _ _ e d)]
    · simp only; rw [b4, hs1, AEMz.out_of_noEmit _ (AEMz.code_noEmit _ _ _ e d)]
    · simp only [List.length_cons]
      have e1 : (4 * (e.ops + AE.opsL es) + (es.length + 1)) * AEMz.opM Z =
          (4 * e.ops + 1) * AEMz.opM Z + (4 * AE.opsL es + es.length) * AEMz.opM Z := by ring
      rw [opsL_cons, e1]
      omega

/-! ### The two parts -/

/-- **The atoms of a level and the width.** -/
def AtomSpec : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ n p i : ℕ, i < Prm.J n →
    Triple (fun s => s.reg 0 = i ∧ s.reg 9 = n ∧ s.reg 10 = p) P
      (fun s s' => (∀ k < 11, s'.reg (20 + k) = (((PrmC.aMr n p i).getD k 0 : ℕ) : ℤ)) ∧
        s'.reg 31 = (Zae n p : ℤ) ∧ s'.arr = s.arr ∧ s'.out = s.out)
      (K * W1jB.BdG n p)

/-- **The phase root of a level.** -/
def RootSpec : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ n p i : ℕ, i < Prm.J n →
    Triple (fun s => ∀ k < 58, s.reg (100 + k) = (((Vl n p i).getD k 0 : ℕ) : ℤ)) P
      (fun s s' => s'.reg 158 = Wv n p i 58 ∧ s'.reg 159 = Wv n p i 59 ∧ (∀ r < 158, s'.reg r = s.reg r) ∧
        s'.arr = s.arr ∧ s'.out = s.out)
      (K * W1jB.BdG n p)

theorem term3_le (n p : ℕ) : (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 ≤ W1jB.BdG n p := by
  unfold W1jB.BdG; omega


theorem opM_Zae_le (n p : ℕ) : AEMz.opM (Zae n p) ≤ 64 * 800005 ^ 3 * W1jB.BdG n p := by
  have h1 : Zae n p + 3 ≤ 800005 * (n + p + 1) := by unfold Zae Prm.Tb; omega
  have h2 : (Zae n p + 3) ^ 3 ≤ (800005 * (n + p + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 := _root_.LinearQuerySynthesis.IBC.W1gd.Q3_le_BdG n p
  unfold AEMz.opM
  rw [mul_pow] at h2
  have h4 : 800005 ^ 3 * (n + p + 1) ^ 3 ≤ 800005 ^ 3 * W1jB.BdG n p := Nat.mul_le_mul_left _ h3
  calc 64 * (Zae n p + 3) ^ 3 ≤ 64 * (800005 ^ 3 * W1jB.BdG n p) := Nat.mul_le_mul_left _ (h2.trans h4)
    _ = 64 * 800005 ^ 3 * W1jB.BdG n p := by ring

theorem lvRE_len : PrmC.lvRE.length = 58 := by
  have h := congrArg List.length (PrmC.lvRE_val 0 0 0)
  rw [List.length_map] at h
  rw [h]; rfl

theorem lvRE_Lt {n p i : ℕ} (hi : i ≤ Prm.J n) : ∀ e ∈ PrmC.lvRE, e.Lt (PrmC.aMr n p i) (Zae n p) := by
  intro e hm
  have hwf : e.wf 1 PrmC.caM = true := List.all_eq_true.1 PrmC.lvRE_wf _ hm
  have hmx : e.mx PrmC.caM ≤ 400 := (le_foldr_max _ _ (List.mem_map_of_mem hm)).trans PrmC.lvRE_mx
  have hT : 1 ≤ Prm.Tb n p := by unfold Prm.Tb; omega
  have hL := AE.lt_of_static hT (PrmC.atomsMr n p hi) (by decide : (1 : ℕ) < AE.dInf) _ hwf hmx
  rw [pow_one] at hL
  exact hL

/-- **The values of a level from its atoms and its root.** -/
theorem valsSpec_of (hA : AtomSpec) (hR : RootSpec) : ValsSpec := by
  obtain ⟨PA, KA, hA⟩ := hA
  obtain ⟨PR, KR, hR⟩ := hR
  refine ⟨.seq PA (.seq (codeL 20 11 31 PrmC.lvRE 100) PR), KA + 4458 * (64 * 800005 ^ 3) + KR, ?_⟩
  intro n p i hi s hs
  obtain ⟨⟨a1, a2, a3, a4⟩, ac⟩ := hA n p i hi s hs
  set s1 := (PA.run s).val with hs1
  have hlen : (PrmC.aMr n p i).length = 11 := rfl
  have hG : AEMz.Good (PrmC.aMr n p i) 20 31 (Zae n p) s1 := ⟨fun k hk => a1 k (by omega), a2⟩
  have hZ2 : 2 ≤ Zae n p := by unfold Zae; omega
  have hZbig : 100 + 58 + 4 * AE.opsL PrmC.lvRE + 4 < 2 ^ Zae n p := by
    have h1 := PrmC.lvRE_ops
    have h2 : 5000 < 2 ^ 13 := by norm_num
    have h3 : 2 ^ 13 ≤ 2 ^ Zae n p := Nat.pow_le_pow_right (by norm_num) (by unfold Zae Prm.Tb; omega)
    omega
  have hc := codeL_spec (PrmC.aMr n p i) 20 31 (Zae n p) hZ2 PrmC.lvRE 100 s1 (by rw [hlen]; omega) (by omega)
    (by rw [lvRE_len]; exact hZbig) hG (lvRE_Lt hi.le)
  rw [hlen, lvRE_len] at hc
  have hVl : PrmC.lvRE.map (AE.eval (PrmC.aMr n p i)) = Vl n p i := (Vl.eq_1 n p i).symm
  rw [hVl] at hc
  have hops := PrmC.lvRE_ops
  generalize codeL 20 11 31 PrmC.lvRE 100 = C at hc ⊢
  generalize AE.opsL PrmC.lvRE = os at hc hops
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  set s2 := (C.run s1).val with hs2
  have hV : ∀ k < 58, s2.reg (100 + k) = (((Vl n p i).getD k 0 : ℕ) : ℤ) := fun k hk => c1 k hk
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, rc⟩ := hR n p i hi s2 hV
  rw [run_seq_cost, run_seq_cost, run_seq_val, run_seq_val, ← hs1, ← hs2]
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_⟩, ?_⟩
  · rw [r3 _ (by omega), c2 _ (by omega), a1 k hk]
  · rcases Nat.lt_or_ge k 58 with h | h
    · rw [r3 _ (by omega), hV k h]; simp [Wv, h]
    · rcases (by omega : k = 58 ∨ k = 59) with rfl | rfl
      · exact r1
      · exact r2
  · rw [r4, c3, a3]
  · rw [r5, c4, a4]
  · have h2 : (4 * os + 58) * AEMz.opM (Zae n p) ≤ 4458 * AEMz.opM (Zae n p) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 4458 * AEMz.opM (Zae n p) ≤ 4458 * (64 * 800005 ^ 3 * W1jB.BdG n p) :=
      Nat.mul_le_mul_left _ (opM_Zae_le n p)
    have e : (KA + 4458 * (64 * 800005 ^ 3) + KR) * W1jB.BdG n p =
        KA * W1jB.BdG n p + 4458 * (64 * 800005 ^ 3 * W1jB.BdG n p) + KR * W1jB.BdG n p := by ring
    rw [e]
    omega

/-- **The level loader from the atoms, the root, the table and the root bound.** -/
theorem genLv_of_parts2 (hA : AtomSpec) (hR : RootSpec) (hTab : ∀ A, TabSpec A) (hB : RootBd) :
    W1jB.GenLv :=
  genLv_of_parts (valsSpec_of hA hR) hTab hB

end W1z

end IBC

end LinearQuerySynthesis

