import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.B2VArmsH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.StmtH
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.SharpC

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Twin.pure_of`, `rowsW_of_rows`, `compile_cost_le`, `KB2V`, `b2VH_of`, `b2VH_exists_of_cstVH`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace B2V

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### Twins against the value -/

/-- **A twin of a counted computation is a twin of its value**, with the counted cost added to the traffic
(the traffic may use the precondition). -/
theorem Twin.pure_of {α : Type} {Z b a v : ℕ} {pre : St → Prop} {P : Prog} {c : Cnt α}
    {gs : α → List Gt} {o : ℕ} {ws : α → List ℕ} {X Y : ℕ} (h : Twin Z b a v pre P c gs o ws X)
    (hY : ∀ s, pre s → X + c.cost ≤ Y) : Twin Z b a v pre P (pure c.val) gs o ws Y := by
  intro e kr B tab s hs
  obtain ⟨h1, h2⟩ := h e kr B tab s hs
  refine ⟨h1, ?_⟩
  rw [cost_pure]
  have := hY s hs.2
  beta_reduce at h2 ⊢
  omega


/-- The rows an instruction reads have width `W` when the first `m` rows do. -/
theorem rowsW_of_rows {Z W m i j : ℕ} {R : ℕ → List ℕ} {s : St} (κ : XK) (hrd : D12.Reads Z κ i j m)
    (hRows : Rows s W m R) : D12.RowsW W R κ i j := by
  cases κ with
  | cst => trivial
  | add => exact ⟨(hRows i hrd.1).1, (hRows j hrd.2).1⟩
  | sub => exact ⟨(hRows i hrd.1).1, (hRows j hrd.2).1⟩
  | mul => exact ⟨(hRows i hrd.1).1, (hRows j hrd.2).1⟩
  | sar => exact (hRows i hrd.1).1
  | div => exact ⟨(hRows i hrd.1).1, (hRows j hrd.2).1⟩
  | sqrt => exact (hRows i hrd).1

/-! ### The counted compile of a non-constant instruction -/

/-- **The counted compile of a non-constant instruction costs at most `20 (gates + W + 1) cB (Z + 6)`** at
the index width: only the gate bound, `(m + 2)(W + 1) < 2^Z`, the shift bound of `sar` and the width of the
rows read are used (no `W + 2 ≤ Zc`, no width condition on unread rows). -/
theorem compile_cost_le {W z0 z1 k Z m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} (κ : XK) (hκ : κ ≠ .cst)
    (hrd : D12.Reads Z κ i j m) (hrw : D12.RowsW W R κ i j) (hmW : (m + 2) * (W + 1) < 2 ^ Z)
    (hg : k + (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length < 2 ^ Z) :
    (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).cost ≤
      20 * ((GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length + W + 1) * cB (Z + 6) := by
  have h6 := pow6 Z
  have hp1 : 1 ≤ 2 ^ Z := Nat.one_le_two_pow
  have e2 : (m + 2) * (W + 1) = m * W + m + 2 * W + 2 := by ring
  have hW1 : W + 1 < 2 ^ (Z + 6) := by omega
  have h16 : 16 < 2 ^ (Z + 6) := by omega
  have hg6 : k + (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length < 2 ^ (Z + 6) := by
    omega
  cases κ with
  | cst => exact absurd rfl hκ
  | add =>
    obtain ⟨hi, hj⟩ := hrw
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.add.ins i j c)).val.1.length = 5 * W := by
      show (addWC k (R i) (R j) z0).val.length = 5 * W
      rw [addWC_val, addW_length _ _ _ _ (by rw [hi, hj]), hi]
    have hc : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.add.ins i j c)).cost =
        (addWC k (R i) (R j) z0).cost + ((addSumC k (R i) (R j) z0).cost + 0) := rfl
    rw [hgl] at hg6 ⊢
    have h1 := addWC_cost_le (Z := Z + 6) k (R i) (R j) z0 (by rw [hi]; omega)
    have h2 := addSumC_cost_le (Z := Z + 6) k (R i) (R j) z0 (by rw [hi]; omega)
    rw [hi] at h1 h2
    rw [hc]
    have e : W * (4 * cB (Z + 6)) + W * (3 * cB (Z + 6)) = 7 * W * cB (Z + 6) := by ring
    have k7 : 7 * W * cB (Z + 6) ≤ 20 * (5 * W + W + 1) * cB (Z + 6) := Nat.mul_le_mul_right _ (by omega)
    omega
  | sub =>
    obtain ⟨hi, hj⟩ := hrw
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.sub.ins i j c)).val.1.length = 6 * W := by
      show (subGC k (R i) (R j) z1).val.length = 6 * W
      rw [subGC_val, subG_length _ _ _ _ (by rw [hi, hj]), hj]
    have hc : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.sub.ins i j c)).cost =
        (subGC k (R i) (R j) z1).cost + ((subOutC k (R i) (R j) z1).cost + 0) := rfl
    rw [hgl] at hg6 ⊢
    have h1 := subGC_cost_le (Z := Z + 6) (k := k) (as := R i) (bs := R j) (z1 := z1)
      (by rw [hi, hj]; omega)
    have h2 := subOutC_cost_le (Z := Z + 6) (k := k) (as := R i) (bs := R j) (z1 := z1)
      (by rw [hi, hj]; omega)
    rw [hi, hj] at h1 h2
    rw [hc]
    have e : (3 * W + 4 * W + 1) * cB (Z + 6) + (2 * W + 3 * W + 1) * cB (Z + 6) =
        (12 * W + 2) * cB (Z + 6) := by ring
    have k7 : (12 * W + 2) * cB (Z + 6) ≤ 20 * (6 * W + W + 1) * cB (Z + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  | mul =>
    obtain ⟨hi, hj⟩ := hrw
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.mul.ins i j c)).val.1.length =
        (mulG W z0 k (R i) (R j)).1.length := by
      show (mulGC W z0 k (R i) (R j)).val.1.length = _
      rw [mulGC_val]
    have hc : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.mul.ins i j c)).cost =
        (mulGC W z0 k (R i) (R j)).cost := rfl
    rw [hgl] at hg6 ⊢
    have h1 := mulGC_cost_le (Z := Z + 6) (z0 := z0) (k := k) hi hj (by omega) hg6
    have hL := GenX.W1kS.mulAux_length_ge W z0 (R i) hi k (List.replicate W z0) 0 (R j) (by simp)
      (by rw [hj]; omega)
    rw [hj] at hL
    have hL' : W * (5 * W) ≤ (mulG W z0 k (R i) (R j)).1.length := hL
    have key : (W + 1) * (15 * W + 5) ≤ 20 * ((mulG W z0 k (R i) (R j)).1.length + W + 1) := by
      nlinarith
    rw [hc]
    calc (mulGC W z0 k (R i) (R j)).cost ≤ (W + 1) * ((15 * W + 5) * cB (Z + 6)) := h1
      _ = (W + 1) * (15 * W + 5) * cB (Z + 6) := by ring
      _ ≤ 20 * ((mulG W z0 k (R i) (R j)).1.length + W + 1) * cB (Z + 6) := Nat.mul_le_mul_right _ key
  | sar =>
    obtain ⟨-, hj⟩ := hrd
    have hi : (R i).length = W := hrw
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.sar.ins i j c)).val.1.length = 0 := rfl
    have hc : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.sar.ins i j c)).cost =
        (sarWC (R i) j).cost + 0 := rfl
    rw [hgl]
    have h1 := sarWC_cost_le (Z := Z + 6) (as := R i) (c := j) (by rw [hi]; omega) (by omega)
    rw [hi] at h1
    rw [hc]
    have k7 : (5 * W + 2) * cB (Z + 6) ≤ 20 * (0 + W + 1) * cB (Z + 6) := Nat.mul_le_mul_right _ (by omega)
    omega
  | div =>
    obtain ⟨hi, hj⟩ := hrw
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.div.ins i j c)).val.1.length =
        W + 2 + W * (8 * W + 5) := by
      show (GenX.udivC k (R i) (R j)).val.1.length = _
      rw [GenX.udivC_val]
      dsimp only
      rw [GenX.udivG_length, hi, hj]
    have hgk : k + (udivG k (R i) (R j)).length < 2 ^ (Z + 6) := by
      rw [GenX.udivG_length, hi, hj]; rw [hgl] at hg6; exact hg6
    have hc : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.div.ins i j c)).cost =
        (GenX.udivC k (R i) (R j)).cost := rfl
    rw [hgl]
    have h1 := GenX.udivC_cost_le (Z := Z + 6) (k := k) (as := R i) (bs := R j) h16 hgk
    rw [hi, hj] at h1
    have key : 4 * W + 3 + W * (17 * W + 15) ≤ 20 * (W + 2 + W * (8 * W + 5) + W + 1) := by nlinarith
    rw [hc]
    exact h1.trans (Nat.mul_le_mul_right _ key)
  | sqrt =>
    have hi : (R i).length = W := hrw
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.sqrt.ins i j c)).val.1.length =
        2 + (W + 1) / 2 * (9 * ((W + 1) / 2 + 1) + 12) := by
      show (GenX.usqrtC k (R i)).val.1.length = _
      rw [GenX.usqrtC_val]
      dsimp only
      rw [GenX.usqrtG_length, hi]
    have hlen : k + (usqrtG k (R i)).length < 2 ^ (Z + 6) := by
      rw [GenX.usqrtG_length, hi]; rw [hgl] at hg6; exact hg6
    rw [hgl]
    have c1 := GenX.usqrtC_cost_le (Z := Z + 6) (k := k) (as := R i) h16 hlen (by rw [hi]; omega)
    rw [hi] at c1
    have c2 := lenC_cost_le (Z := Z + 6) (l := R i) (by rw [hi]; omega)
    rw [hi] at c2
    have c3 := cN_le_cB (a := W) (b := 1) (Z := Z + 6) (by omega) (by omega)
    have c4 := cN_le_cB (a := W + 1) (b := 2) (Z := Z + 6) (by omega) (by omega)
    have c5 := cN_le_cB (a := W) (b := (W + 1) / 2) (Z := Z + 6) (by omega)
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    have c6 := mul_cN_le (m := W - (W + 1) / 2) (Z := Z + 6) (by omega)
    simp only [XK.ins, GenX.xcompInsC, cost_bind, GenX.usqrtC_val, lenC_val, addN_cost, addN_val,
      divN_cost, divN_val, subN_cost, subN_val, repC_val, cost_pure, hi]
    simp only [repC]
    have e1 : (W - (W + 1) / 2) * cB (Z + 6) ≤ W * cB (Z + 6) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hmW : (W + 1) / 2 ≤ W := by omega
    have key : W + 2 * ((W + 1) / 2) + 6 + (W + 1) / 2 * (20 * ((W + 1) / 2) + 50) + W + 3 + W ≤
        20 * (2 + (W + 1) / 2 * (9 * ((W + 1) / 2 + 1) + 12) + W + 1) := by nlinarith
    have : (W + 2 * ((W + 1) / 2) + 6 + (W + 1) / 2 * (20 * ((W + 1) / 2) + 50) + W + 3 + W) * cB (Z + 6) ≤
        20 * (2 + (W + 1) / 2 * (9 * ((W + 1) / 2 + 1) + 12) + W + 1) * cB (Z + 6) :=
      Nat.mul_le_mul_right _ key
    nlinarith

/-! ### The instruction layer -/

/--
 **The constant of the instruction layer at the small width**: the constant over the nine
non-constant twins, `169 · 20` for the compile cost, and the constant twin's `Kc`.
-/
def KB2V (Kaw Kas Ksg Kso Krp Ksr Kml Kdv Ksq Kc : ℕ) : ℕ :=
  KB9 Kaw Kas Ksg Kso Krp Ksr Kml Kdv Ksq + 169 * 20 + Kc

/-- **`b2VH_of`: builds `B2VH` from the ten instruction twins** with width hints `Zl`, `Zh` in
registers `4`, `5` and constant arm `D12.CstVH`. -/
theorem b2VH_of {Paw Pas Psg Pso Prp Psr Pml Pdv Psq Pc : ℕ → ℕ → Prog}
    {Kaw Kas Ksg Kso Krp Ksr Kml Kdv Ksq Kc : ℕ}
    (haw : TwAddW Paw Kaw) (has : TwAddS Pas Kas) (hsg : TwSubG Psg Ksg) (hso : TwSubO Pso Kso)
    (hrp : TwRep Prp Krp) (hsr : TwSar Psr Ksr) (hml : TwMul Pml Kml) (hdv : TwDiv Pdv Kdv)
    (hsq : TwSqrt Psq Ksq) (hc : D12.CstVH Pc Kc) :
    D12.B2VH (progB2V Paw Pas Psg Pso Prp Psr Pml Pdv Psq Pc)
      (KB2V Kaw Kas Ksg Kso Krp Ksr Kml Kdv Ksq Kc) := by
  intro κ b a ha Zs v W z0 z1 k m i j Zl Zh c R hrd hba hmW hz0 hz1 hR hg hcZh
  refine ⟨len_R κ, ?_⟩
  by_cases hκ : κ = .cst
  · subst hκ
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.cst.ins i j c)).val.1.length = W := by
      rw [GenX.xcompInsC_val]
      simp only [XK.ins, xcompIns, compIns, natG_length]
    have T := hc b a ha Zs v W z0 z1 k m Zl Zh c R hba hmW (by omega) (hcZh rfl)
    refine Twin.mono (_root_.LinearQuerySynthesis.IBC.B1a.twin_pre_mono T fun s hs =>
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1⟩) ?_
    rw [hgl]
    simp only [D12.cstWH]
    unfold KB2V
    set A := v + cB Zs
    set S := (Zl + 1) ^ 2 + (if c.natAbs < 2 ^ Zl then 0 else (Zh + 1) ^ 2)
    set K := KB9 Kaw Kas Ksg Kso Krp Ksr Kml Kdv Ksq + 169 * 20 + Kc with hKd
    have hK : Kc ≤ K := by omega
    have h1 : Kc * ((W + 1) * A) ≤ K * ((W + W + 1) * A) :=
      Nat.mul_le_mul hK (Nat.mul_le_mul_right _ (by omega))
    have h2 : Kc * S ≤ K * S := Nat.mul_le_mul_right _ hK
    calc Kc * ((W + 1) * A + (Zl + 1) ^ 2 + (if c.natAbs < 2 ^ Zl then 0 else (Zh + 1) ^ 2))
        = Kc * ((W + 1) * A) + Kc * S := by ring
      _ ≤ K * ((W + W + 1) * A) + K * S := Nat.add_le_add h1 h2
      _ = K * (W + W + 1) * A + K * S := by ring
  · have T := arms_of (Pc := Pc) haw has hsg hso hrp hsr hml hdv hsq κ b a hκ ha Zs v W z0 z1 k m i j c R hrd
      hba hmW hz0 hz1 hR hg
    refine Twin.pure_of (_root_.LinearQuerySynthesis.IBC.B1a.twin_pre_mono T fun s hs => hs.2.2) fun s hs => ?_
    have hrw : D12.RowsW W R κ i j := rowsW_of_rows κ hrd hs.2.2.2.2.2.2.2.2.2.2
    have hcost := compile_cost_le (c := c) (z0 := z0) (z1 := z1) (k := k) κ hκ hrd hrw hmW hg
    have h0 : D12.cstWH κ c Zl Zh = 0 := by
      cases κ <;> first | exact absurd rfl hκ | rfl
    rw [h0, mul_zero, add_zero]
    unfold KB2V
    set L := (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length + W + 1
    set A := v + cB Zs with hAd
    set K9 := KB9 Kaw Kas Ksg Kso Krp Ksr Kml Kdv Ksq
    have h6 := cB6_le Zs
    have hA : cB (Zs + 6) ≤ 169 * A := by omega
    have h1 : 20 * L * cB (Zs + 6) ≤ 20 * L * (169 * A) := Nat.mul_le_mul_left _ hA
    have e1 : 20 * L * (169 * A) = 169 * 20 * L * A := by ring
    have e2 : (K9 + 169 * 20 + Kc) * L * A = K9 * L * A + 169 * 20 * L * A + Kc * L * A := by ring
    rw [e2]
    omega

/-- **`B2VH` from a supplied constant twin**: combines the supplied constant-instruction witness `hc`
with the nine non-constant instruction witnesses (`twAddW_ex` through `twSqrt_ex`) to establish `B2VH`. -/
theorem b2VH_exists_of_cstVH (hc : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), D12.CstVH P K) :
    ∃ (P : XK → ℕ → ℕ → Prog) (K : ℕ), D12.B2VH P K := by
  obtain ⟨Paw, Kaw, haw⟩ := twAddW_ex
  obtain ⟨Pas, Kas, has⟩ := twAddS_ex
  obtain ⟨Psg, Ksg, hsg⟩ := twSubG_ex
  obtain ⟨Pso, Kso, hso⟩ := twSubO_ex
  obtain ⟨Prp, Krp, hrp⟩ := twRep_ex
  obtain ⟨Psr, Ksr, hsr⟩ := twSar_ex
  obtain ⟨Pml, Kml, hml⟩ := twMul_ex
  obtain ⟨Pdv, Kdv, hdv⟩ := twDiv_ex
  obtain ⟨Psq, Ksq, hsq⟩ := twSqrt_ex
  obtain ⟨Pc, Kc, hcs⟩ := hc
  exact ⟨_, _, b2VH_of haw has hsg hso hrp hsr hml hdv hsq hcs⟩

end B2V

end IBC

end LinearQuerySynthesis

