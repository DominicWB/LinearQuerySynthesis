import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VTwins
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Refined.GenXCost

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Sim.of_pre`, `PreB2.row`, `cB6_le`, `tw_le`, `blk_le`, `add_le_mul`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace B2V

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### Small lemmas -/

theorem Sim.of_pre {α : Type} {pre : St → Prop} {P : Prog} {c : Cnt α} {post : α → St → St → Prop}
    {X : St → ℕ} (h : ∀ s, pre s → Sim pre P c post X) : Sim pre P c post X :=
  fun s hs => h s hs s hs

theorem PreB2.row {b k W z0 z1 m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s t : St}
    (hP : PreB2 b k W z0 z1 m i j c R s) (h : t.arr = s.arr) {l : ℕ} (hl : l < m) : Word t (l * W) (R l) :=
  Word.frame (hP.2.2.2.2.2.2.2.2 l hl).2 fun _ _ _ => by rw [h]

/-! ### The traffic -/

theorem cB6_le (Z : ℕ) : cB (Z + 6) ≤ 169 * cB Z := by
  unfold cB
  have h : 2 * (Z + 6) + 1 ≤ 13 * (2 * Z + 1) := by omega
  calc 4 * (2 * (Z + 6) + 1) ^ 2 ≤ 4 * (13 * (2 * Z + 1)) ^ 2 := by gcongr
    _ = 169 * (4 * (2 * Z + 1) ^ 2) := by ring

theorem tw_le {Kt n L v Z : ℕ} (h : n ≤ L) :
    Kt * n * (v + cB (Z + 6)) ≤ 169 * Kt * (L * (v + cB Z)) := by
  have h1 : v + cB (Z + 6) ≤ 169 * (v + cB Z) := by have := cB6_le Z; omega
  calc Kt * n * (v + cB (Z + 6)) ≤ Kt * L * (169 * (v + cB Z)) := by gcongr
    _ = 169 * Kt * (L * (v + cB Z)) := by ring

theorem blk_le {L : ℕ} (v Z c : ℕ) (hL : 1 ≤ L) : c * cB (Z + 6) ≤ 169 * c * (L * (v + cB Z)) := by
  have h1 := cB6_le Z
  have h2 : cB Z ≤ L * (v + cB Z) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hL)
  calc c * cB (Z + 6) ≤ c * (169 * (L * (v + cB Z))) := Nat.mul_le_mul_left _ (by omega)
    _ = 169 * c * (L * (v + cB Z)) := by ring

theorem add_le_mul {x y A B Q : ℕ} (hx : x ≤ A * Q) (hy : y ≤ B * Q) : x + y ≤ (A + B) * Q := by
  rw [add_mul]; exact Nat.add_le_add hx hy

theorem core_le {c0 K1 K2 n1 n2 L v Z KB : ℕ} (h1 : n1 ≤ L) (h2 : n2 ≤ L) (hL : 1 ≤ L)
    (hK : 169 * c0 + 169 * K1 + 169 * K2 ≤ KB) :
    c0 * cB (Z + 6) + K1 * n1 * (v + cB (Z + 6)) + K2 * n2 * (v + cB (Z + 6)) ≤ KB * L * (v + cB Z) := by
  rw [show KB * L * (v + cB Z) = KB * (L * (v + cB Z)) from Nat.mul_assoc _ _ _]
  exact (add_le_mul (add_le_mul (blk_le v Z c0 hL) (tw_le (Kt := K1) (v := v) (Z := Z) h1))
    (tw_le (Kt := K2) (v := v) (Z := Z) h2)).trans (Nat.mul_le_mul_right _ hK)

/-- The traffic of `call1`. -/
theorem traffic1 {cs K1 n1 L v Z KB : ℕ} (h1 : n1 ≤ L) (hL : 1 ≤ L) (hK : 169 * (cs + 4) + 169 * K1 ≤ KB) :
    cs * cB (Z + 6) + K1 * n1 * (v + cB (Z + 6)) + 4 * cB (Z + 6) ≤ KB * L * (v + cB Z) := by
  have := core_le (c0 := cs + 4) (K2 := 0) (n2 := 0) (v := v) (Z := Z) h1 (Nat.zero_le _) hL (by omega)
  rw [add_mul] at this
  omega

/-- The traffic of `callAS`. -/
theorem trafficAS {cs K1 K2 n1 n2 L v Z KB : ℕ} (h1 : n1 ≤ L) (h2 : n2 ≤ L) (hL : 1 ≤ L)
    (hK : 169 * (2 * cs + 8) + 169 * K1 + 169 * K2 ≤ KB) :
    2 * (cs * cB (Z + 6)) + K1 * n1 * (v + cB (Z + 6)) + K2 * n2 * (v + cB (Z + 6)) + 8 * cB (Z + 6) ≤
      KB * L * (v + cB Z) := by
  have := core_le (c0 := 2 * cs + 8) (v := v) (Z := Z) h1 h2 hL hK
  rw [add_mul, mul_assoc] at this
  omega

/-- The traffic of `callQ`. -/
theorem trafficQ {K1 K2 n1 n2 L v Z KB : ℕ} (h1 : n1 ≤ L) (h2 : n2 ≤ L) (hL : 1 ≤ L)
    (hK : 169 * 56 + 169 * K1 + 169 * K2 ≤ KB) :
    56 * cB (Z + 6) + K1 * n1 * (v + cB (Z + 6)) + K2 * n2 * (v + cB (Z + 6)) ≤ KB * L * (v + cB Z) :=
  core_le h1 h2 hL hK

/-- The traffic of `callS`. -/
theorem trafficS {cs K1 n1 L v Z KB : ℕ} (h1 : n1 ≤ L) (hL : 1 ≤ L) (hK : 169 * cs + 169 * K1 ≤ KB) :
    cs * cB (Z + 6) + K1 * n1 * (v + cB (Z + 6)) ≤ KB * L * (v + cB Z) := by
  have := core_le (c0 := cs) (K2 := 0) (n2 := 0) (v := v) (Z := Z) h1 (Nat.zero_le _) hL (by omega)
  omega

/-! ### The program and the constant -/

/-- Auxiliary specification `progB2V`. -/
def progB2V (Paw Pas Psg Pso Prp Psr Pml Pdv Psq Pc : ℕ → ℕ → Prog) : XK → ℕ → ℕ → Prog
  | .cst, b, a => Pc b a
  | .add, b, a => .seq (setAS b 2) (.seq (Paw (b + 16) a) (.seq (rblock [.mv (b + 9) (b + 16)])
      (.seq (setAS b 2) (.seq (Pas (b + 16) a) (rblock [.mv b (b + 9)])))))
  | .sub, b, a => .seq (setAS b 3) (.seq (Psg (b + 16) a) (.seq (rblock [.mv (b + 9) (b + 16)])
      (.seq (setAS b 3) (.seq (Pso (b + 16) a) (rblock [.mv b (b + 9)])))))
  | .mul, b, a => .seq (setM b) (.seq (Pml (b + 16) a) (rblock [.mv b (b + 16)]))
  | .sar, b, a => .seq (setS b) (Psr (b + 16) a)
  | .div, b, a => .seq (setD b) (.seq (Pdv (b + 16) a) (rblock [.mv b (b + 16)]))
  | .sqrt, b, a => .seq (setQ b) (.seq (Psq (b + 16) a) (.seq (midQ b) (.seq (Prp (b + 16) a)
      (rblock [.mv b (b + 9)]))))

/--  **The constant of the six non-constant kinds**: `169 (ΣK + 64)` over their nine twin constants (`KB2` without the constant kind's two twins). -/
def KB9 (Kaw Kas Ksg Kso Krp Ksr Kml Kdv Ksq : ℕ) : ℕ :=
  169 * (Kaw + Kas + Ksg + Kso + Krp + Ksr + Kml + Kdv + Ksq + 64)


/-! ### The result length -/

/-- **The result word has length `W`** when the rows read do. -/
theorem len_R {W z0 z1 k i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} (κ : XK) (h : D12.RowsW W R κ i j) :
    (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.2.length = W := by
  let R' : ℕ → List ℕ := fun l => if (R l).length = W then R l else List.replicate W 0
  have hR' : ∀ l, (R' l).length = W := fun l => by
    simp only [R']
    split_ifs with h
    · exact h
    · exact List.length_replicate
  have key : ∀ l, (R l).length = W → R' l = R l := fun l hl => by simp [R', hl]
  have e : xcompIns W z0 z1 k R (κ.ins i j c) = xcompIns W z0 z1 k R' (κ.ins i j c) := by
    cases κ with
    | cst => simp only [XK.ins, xcompIns, compIns]
    | add => simp only [XK.ins, xcompIns, compIns, key i h.1, key j h.2]
    | sub => simp only [XK.ins, xcompIns, compIns, key i h.1, key j h.2]
    | mul => simp only [XK.ins, xcompIns, compIns, key i h.1, key j h.2]
    | sar => simp only [XK.ins, xcompIns, compIns, key i h]
    | div => simp only [XK.ins, xcompIns, key i h.1, key j h.2]
    | sqrt => simp only [XK.ins, xcompIns, key i h]
  rw [GenX.xcompInsC_val, e, GenX.xcompIns_snd_length hR']

/-- **The six non-constant instruction kinds against the counted compile (`arms_of`)**: requires no
register `b + 4`, no `c.natAbs < 2^Z`, and no `W < Z`, establishing the two-width bound for `progB2V`
on every non-constant `XK` kind. -/
theorem arms_of {Paw Pas Psg Pso Prp Psr Pml Pdv Psq Pc : ℕ → ℕ → Prog}
    {Kaw Kas Ksg Kso Krp Ksr Kml Kdv Ksq : ℕ}
    (haw : TwAddW Paw Kaw) (has : TwAddS Pas Kas) (hsg : TwSubG Psg Ksg) (hso : TwSubO Pso Kso)
    (hrp : TwRep Prp Krp) (hsr : TwSar Psr Ksr)
    (hml : TwMul Pml Kml) (hdv : TwDiv Pdv Kdv) (hsq : TwSqrt Psq Ksq) :
    ∀ κ b a, κ ≠ .cst → 2 ≤ a →
    ∀ (Z v W z0 z1 k m i j : ℕ) (c : ℤ) (R : ℕ → List ℕ), D12.Reads Z κ i j m →
      b + a < 2 ^ Z → (m + 2) * (W + 1) < 2 ^ Z →
      z0 < 2 ^ Z → z1 < 2 ^ Z → (∀ l < m, ∀ x ∈ R l, x < 2 ^ Z) →
      k + (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length < 2 ^ Z →
      Twin Z b a v (PreB2 b k W z0 z1 m i j c R)
        (progB2V Paw Pas Psg Pso Prp Psr Pml Pdv Psq Pc κ b a)
        (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)) Prod.fst (m * W) Prod.snd
        (KB9 Kaw Kas Ksg Kso Krp Ksr Kml Kdv Ksq *
          ((GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length + W + 1) * (v + cB Z)) := by
  intro κ b a hκ ha Z v W z0 z1 k m i j c R hrd hba hmW hz0 hz1 hR hg
  refine fun e kr B tab => Sim.of_pre fun s0 hs0 => ?_
  have hRows : Rows s0 W m R := hs0.2.2.2.2.2.2.2.2.2
  have hk : k < 2 ^ Z := by omega
  have H : Hyp Z b W z0 z1 k m i j c := ⟨by omega, hmW, hz0, hz1, hk⟩
  obtain ⟨f6, -, fW, fm, fmW, f1⟩ := H.facts
  have hL : 1 ≤ (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length + W + 1 := by omega
  unfold KB9
  clear hs0
  cases κ with
  | cst => exact absurd rfl hκ
  | add =>
    obtain ⟨hi, hj⟩ := hrd
    have hRi : (R i).length = W := (hRows i hi).1
    have hRj : (R j).length = W := (hRows j hj).1
    have bi : ∀ x ∈ R i, x < 2 ^ (Z + 6) := fun x hx => by have := hR i hi x hx; omega
    have bj : ∀ x ∈ R j, x < 2 ^ (Z + 6) := fun x hx => by have := hR j hj x hx; omega
    have fi := row_le W hi
    have fj := row_le W hj
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.add.ins i j c)).val.1.length =
        (addWC k (R i) (R j) z0).val.length := rfl
    have T1 := haw (b + 16) a (by omega) ha (Z + 6) v k z0 (i * W) (j * W) (R i) (R j) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) bi bj e kr B tab
    have T2 := has (b + 16) a (by omega) ha (Z + 6) v k z0 (i * W) (j * W) (m * W) (R i) (R j) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) bi bj e kr B tab
    refine Sim.mono (callAS (S1 := setAS b 2) (S2 := setAS b 2) (gc := addWC k (R i) (R j) z0)
      (oc := addSumC k (R i) (R j) z0) (CS := 24 * cB (Z + 6)) H ha (by omega)
      (fun s hs => ?_) (fun s hs => ?_) T1 T2) (fun _ _ => ?_)
    · obtain ⟨hA, h0, h1, h2, h3, h4, -, hc6⟩ := setAS_spec H hi hj hs (by norm_num) hs.2.2.1 hz0
      exact ⟨hA, h0, ⟨h0, h1, by rw [h2, hRi], h3, h4, hs.row hA.1 hi, hs.row hA.1 hj⟩, hc6⟩
    · obtain ⟨hA, h0, h1, h2, h3, h4, h5, hc6⟩ := setAS_spec H hi hj hs (by norm_num) hs.2.2.1 hz0
      exact ⟨hA, ⟨h0, h1, by rw [h2, hRi], h3, h4, h5, hs.row hA.1 hi, hs.row hA.1 hj⟩, hc6⟩
    · exact trafficAS (by omega) (by omega) hL (by omega)
  | sub =>
    obtain ⟨hi, hj⟩ := hrd
    have hRi : (R i).length = W := (hRows i hi).1
    have hRj : (R j).length = W := (hRows j hj).1
    have bi : ∀ x ∈ R i, x < 2 ^ (Z + 6) := fun x hx => by have := hR i hi x hx; omega
    have bj : ∀ x ∈ R j, x < 2 ^ (Z + 6) := fun x hx => by have := hR j hj x hx; omega
    have fi := row_le W hi
    have fj := row_le W hj
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.sub.ins i j c)).val.1.length =
        (subGC k (R i) (R j) z1).val.length := rfl
    have T1 := hsg (b + 16) a (by omega) ha (Z + 6) v k z1 (i * W) (j * W) (R i) (R j) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) bi bj e kr B tab
    have T2 := hso (b + 16) a (by omega) ha (Z + 6) v k z1 (i * W) (j * W) (m * W) (R i) (R j) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) bi bj e kr B tab
    refine Sim.mono (callAS (S1 := setAS b 3) (S2 := setAS b 3) (gc := subGC k (R i) (R j) z1)
      (oc := subOutC k (R i) (R j) z1) (CS := 24 * cB (Z + 6)) H ha (by omega)
      (fun s hs => ?_) (fun s hs => ?_) T1 T2) (fun _ _ => ?_)
    · obtain ⟨hA, h0, h1, h2, h3, h4, -, hc6⟩ := setAS_spec H hi hj hs (by norm_num) hs.2.2.2.1 hz1
      exact ⟨hA, h0, ⟨h0, h1, by rw [h2, hRi], h3, h4, hs.row hA.1 hi, hs.row hA.1 hj⟩, hc6⟩
    · obtain ⟨hA, h0, h1, h2, h3, h4, h5, hc6⟩ := setAS_spec H hi hj hs (by norm_num) hs.2.2.2.1 hz1
      exact ⟨hA, ⟨h0, h1, by rw [h2, hRi], h3, h4, h5, hs.row hA.1 hi, hs.row hA.1 hj⟩, hc6⟩
    · exact trafficAS (by omega) (by omega) hL (by omega)
  | mul =>
    obtain ⟨hi, hj⟩ := hrd
    have hRi : (R i).length = W := (hRows i hi).1
    have hRj : (R j).length = W := (hRows j hj).1
    have bi : ∀ x ∈ R i, x < 2 ^ (Z + 6) := fun x hx => by have := hR i hi x hx; omega
    have bj : ∀ x ∈ R j, x < 2 ^ (Z + 6) := fun x hx => by have := hR j hj x hx; omega
    have fi := row_le W hi
    have fj := row_le W hj
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.mul.ins i j c)).val.1.length =
        (mulGC W z0 k (R i) (R j)).val.1.length := rfl
    have T := hml (b + 16) a (by omega) ha (Z + 6) v W z0 k (i * W) (j * W) (m * W) (R i) (R j) hRi hRj
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) bi bj e kr B tab
    refine Sim.mono (call1 (S := setM b) (cc := mulGC W z0 k (R i) (R j)) (CS := 24 * cB (Z + 6)) H
      (by omega) (fun s hs => ?_) T) (fun _ _ => ?_)
    · obtain ⟨hA, h0, h1, h2, h3, h4, h5, hc6⟩ := setM_spec H hi hj hs
      exact ⟨hA, h0, ⟨h0, h1, h2, h3, h4, h5, hs.row hA.1 hi, hs.row hA.1 hj⟩, hc6⟩
    · exact traffic1 (by omega) hL (by omega)
  | sar =>
    obtain ⟨hi, hj⟩ := hrd
    have hRi : (R i).length = W := (hRows i hi).1
    have bi : ∀ x ∈ R i, x < 2 ^ (Z + 6) := fun x hx => by have := hR i hi x hx; omega
    have fi := row_le W hi
    have T := hsr (b + 16) a (by omega) ha (Z + 6) v j (i * W) (m * W) (R i) (by omega) (by omega)
      (by omega) (by omega) bi e kr B tab
    refine Sim.mono (callS (S := setS b) (oc := sarWC (R i) j) (CS := 16 * cB (Z + 6)) H
      (fun s hs => ?_) T) (fun _ _ => ?_)
    · obtain ⟨hA, h1, h2, h3, h4, hc6⟩ := setS_spec H hi hj hs
      exact ⟨hA, ⟨h1, by rw [h2, hRi], h3, h4, hs.row hA.1 hi⟩, hc6⟩
    · exact trafficS (by omega) hL (by omega)
  | div =>
    obtain ⟨hi, hj⟩ := hrd
    have hRi : (R i).length = W := (hRows i hi).1
    have hRj : (R j).length = W := (hRows j hj).1
    have bi : ∀ x ∈ R i, x < 2 ^ (Z + 6) := fun x hx => by have := hR i hi x hx; omega
    have bj : ∀ x ∈ R j, x < 2 ^ (Z + 6) := fun x hx => by have := hR j hj x hx; omega
    have fi := row_le W hi
    have fj := row_le W hj
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.div.ins i j c)).val.1.length =
        (GenX.udivC k (R i) (R j)).val.1.length := rfl
    have T := hdv (b + 16) a (by omega) ha (Z + 6) v k (i * W) (j * W) (m * W) (R i) (R j) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) bi bj e kr B tab
    refine Sim.mono (call1 (S := setD b) (cc := GenX.udivC k (R i) (R j)) (CS := 20 * cB (Z + 6)) H
      (by omega) (fun s hs => ?_) T) (fun _ _ => ?_)
    · obtain ⟨hA, h0, h1, h2, h3, h4, hc6⟩ := setD_spec H hi hj hs
      exact ⟨hA, h0, ⟨h0, by rw [h1, hRi], h2, h3, h4, hs.row hA.1 hi, hs.row hA.1 hj⟩, hc6⟩
    · exact traffic1 (by omega) hL (by omega)
  | sqrt =>
    have hi : i < m := hrd
    have hRi : (R i).length = W := (hRows i hi).1
    have bi : ∀ x ∈ R i, x < 2 ^ (Z + 6) := fun x hx => by have := hR i hi x hx; omega
    have fi := row_le W hi
    have hgl : (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.sqrt.ins i j c)).val.1.length =
        (GenX.usqrtC k (R i)).val.1.length := rfl
    have hlen : (GenX.usqrtC k (R i)).val.2.length = (W + 1) / 2 := by
      rw [GenX.usqrtC_val, GenX.usqrtQ_length, hRi]
    have T1 := hsq (b + 16) a (by omega) ha (Z + 6) v k (i * W) (m * W) (R i) (by omega) (by omega)
      (by omega) (by omega) bi e kr B tab
    have T2 := hrp (b + 16) a (by omega) ha (Z + 6) v (W - (W + 1) / 2) z0 (m * W + (W + 1) / 2) (by omega)
      (by omega) (by omega) (by omega) e kr B tab
    refine Sim.mono (Sim.of_le ?_ ?_ (callQ (qc := GenX.usqrtC k (R i)) H ha hi (by omega) hlen
      (fun s hs => ?_) (fun t h1 h2 h3 => ⟨h1, h2, h3⟩) T1 T2)) (fun _ _ => ?_)
    · simp only [XK.ins, GenX.xcompInsC, val_bind, val_pure, lenC_val, addN_val, divN_val, subN_val,
        repC_val, hRi]
    · simp only [XK.ins, GenX.xcompInsC, cost_bind, cost_pure, lenC_val, addN_val, divN_val, subN_val, hRi]
      omega
    · obtain ⟨hA, h0, h1, h2, h3, -⟩ := setQ_spec H hi hs
      exact ⟨h0, by rw [h1, hRi], h2, h3, hs.row hA.1 hi⟩
    · exact trafficQ (by omega) (by omega) hL (by omega)

end B2V

end IBC

end LinearQuerySynthesis

