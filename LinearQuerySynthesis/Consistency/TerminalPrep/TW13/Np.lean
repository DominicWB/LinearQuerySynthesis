import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Perm
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Chains2
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Chains3
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Sel
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Each chain of `Perm`, `Chains2`, `Chains3`, with `NPTwin` inputs, is an `NPTwin` when the component twin's
size is polynomial in `n + p + 1`: `on_np`, `look_np`, `flip_np`, `adj_np`, `rnd_np`, `ben_np`,
`phs_np`, `perm_np`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW Refined.CoefG

theorem Poly.pow_poly {s : ℕ → ℕ → ℕ} (c i C j : ℕ) (hs : ∀ n p, s n p ≤ c * (n + p + 1) ^ i) :
    Poly fun n p => C * (s n p) ^ j := by
  refine ⟨C * c ^ j, i * j, fun n p => ?_⟩
  rw [Nat.mul_assoc, pow_mul, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (hs n p) j)

/-- The values of an `NPTwin` are at most its work long. -/
theorem np_len {v : ℕ → ℕ → List ℤ} (h : NPTwin v) :
    ∃ C j : ℕ, ∀ n p, (v n p).length ≤ C * (n + p + 1) ^ j := by
  obtain ⟨T, C, j, hT⟩ := h
  refine ⟨C, j, fun n p => ?_⟩
  have h1 := (hT n p).run [(n : ℤ), (p : ℤ)] ⟨[], []⟩ rfl rfl
  have h2 := (hT n p).work [(n : ℤ), (p : ℤ)] ⟨[], []⟩ rfl rfl
  have h3 := run_len_work T [(n : ℤ), (p : ℤ)] ⟨[], []⟩
  rw [h1] at h3
  simp only [List.nil_append, List.length_nil, zero_add] at h3
  omega

/-- A sum of three envelopes under one power. -/
theorem sum3_le {m : ℕ} (hm : 1 ≤ m) {a b c A B C i j k : ℕ} (ha : a ≤ A * m ^ i) (hb : b ≤ B * m ^ j)
    (hc : c ≤ C * m ^ k) : a + b + c + 1 ≤ (A + B + C + 1) * m ^ (i + j + k) := by
  have e1 := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hm (show i ≤ i + j + k by omega))
  have e2 := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hm (show j ≤ i + j + k by omega))
  have e3 := Nat.mul_le_mul_left C (Nat.pow_le_pow_right hm (show k ≤ i + j + k by omega))
  have e4 : 1 ≤ m ^ (i + j + k) := Nat.one_le_pow _ _ hm
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul]
  omega

/-! ### One-qubit words, lookups, the flip, adjoints, rounds -/

theorem on_np (kk : ℕ → ℕ → ℕ) (w : List OG) (ρ : ∀ n p, Fin (kk n p) → ℕ)
    (ht : NPTwin fun n p => encL (List.ofFn (ρ n p))) (hw : NPTwin fun _ _ => encOGL w)
    (c : ℕ) (hk : ∀ n p, kk n p ≤ c * (n + p + 1)) :
    NPTwin fun n p => encC (ECirc.map (ρ n p) (onWs fun _ : Fin (kk n p) => w)) := by
  obtain ⟨Tt, Ct, jt, hTt⟩ := ht
  obtain ⟨Tw, Cw, jw, hTw⟩ := hw
  obtain ⟨To, Co, hTo⟩ := onWs_twin
  have hP : Poly fun n p => 8 * (Ct * (n + p + 1) ^ jt) + 8 * (Cw * (n + p + 1) ^ jw) +
      Co * ((kk n p + 1) * (w.length + 1)) + 30 :=
    ((((Poly.np Ct jt).mul_const 8).add ((Poly.np Cw jw).mul_const 8)).add
      (Poly.mono (f := fun n p => Co * ((kk n p + 1) * (w.length + 1)))
        (Poly.np (Co * (w.length + 1) * (c + 1)) 1) (fun n p => by
          have h1 := hk n p
          have h2 : kk n p + 1 ≤ (c + 1) * (n + p + 1) := by nlinarith
          have h3 := Nat.mul_le_mul_left (Co * (w.length + 1)) h2
          simp only [pow_one]
          calc Co * ((kk n p + 1) * (w.length + 1)) = Co * (w.length + 1) * (kk n p + 1) := by ring
            _ ≤ Co * (w.length + 1) * ((c + 1) * (n + p + 1)) := h3
            _ = Co * (w.length + 1) * (c + 1) * (n + p + 1) := by ring))).add (Poly.const 30)
  refine np_of_chain (T := onP Tt Tw To) hP (Ct + Cw + Co + 5) fun n p => ?_
  have hm : 1 ≤ n + p + 1 := by omega
  exact on_chain (To := To) (Co := Co) (B := (Ct + Cw + Co + 5) * (n + p + 1)) n p (kk n p) w (ρ n p)
    (np_at hTt n p _ (Nat.mul_le_mul_right _ (by omega)))
    (np_at hTw n p _ (Nat.mul_le_mul_right _ (by omega))) hTo (by nlinarith) (by nlinarith)

theorem look_np (l : ℕ → ℕ → List ℕ) (tg : ℤ) (htg : tg.natAbs < 32)
    (ht : NPTwin fun n p => encL (l n p)) :
    NPTwin fun n p => [4, tg, ((l n p).length : ℤ)] ++ encL (l n p) := by
  obtain ⟨Cl, jl, hl⟩ := np_len ht
  obtain ⟨Tt, Ct, jt, hTt⟩ := ht
  have hP : Poly fun n p => 8 * (Ct * (n + p + 1) ^ jt) + 7 * (encL (l n p)).length + 30 :=
    (((Poly.np Ct jt).mul_const 8).add ((Poly.np Cl jl).mul_const 7 |>.mono fun n p => by
      exact Nat.mul_le_mul_left 7 (hl n p))).add (Poly.const 30)
  refine np_of_chain (T := lookP Tt tg) hP (Ct + 5) fun n p => ?_
  obtain ⟨W, hW, h⟩ := look_chain (B := (Ct + 5) * (n + p + 1)) n p (l n p) tg htg
    (np_at hTt n p _ (Nat.mul_le_mul_right _ (by omega))) (by nlinarith)
  exact ⟨W, hW.trans (by simp [encL]), h⟩

theorem flip_np (f : ℕ → ℕ → ℕ) (vS : ℕ → ℕ → List ℤ) (hS : ∀ n p, (vS n p).getD 2 0 = (f n p : ℤ))
    (hSl : ∀ n p, 2 < (vS n p).length) (hs : NPTwin vS) :
    NPTwin fun n p => encC [EG.H (f n p), EG.T (f n p), EG.T (f n p), EG.T (f n p), EG.T (f n p),
      EG.H (f n p)] := by
  obtain ⟨Ts, Cs, js, hTs⟩ := hs
  have hP : Poly fun n p => 8 * (Cs * (n + p + 1) ^ js) + 60 :=
    ((Poly.np Cs js).mul_const 8).add (Poly.const 60)
  refine np_of_chain (T := flipP Ts) hP (Cs + 5) fun n p => ?_
  exact flip_chain n p (f n p) (vS n p) (hS n p) (hSl n p)
    (np_at hTs n p _ (Nat.mul_le_mul_right _ (by omega))) (by nlinarith)

theorem adj_np (c : ℕ → ℕ → List (EG ℕ)) (hc : NPTwin fun n p => encC (c n p)) :
    NPTwin fun n p => encC (ECirc.adj (c n p)) := by
  obtain ⟨Cl, jl, hl⟩ := np_len hc
  obtain ⟨Tc, Cc, jc, hTc⟩ := hc
  have hP : Poly fun n p => 8 * (Cc * (n + p + 1) ^ jc) + 36 * (c n p).length + 20 :=
    (((Poly.np Cc jc).mul_const 8).add ((Poly.np Cl jl).mul_const 36 |>.mono fun n p => by
      have := hl n p
      rw [encC_len] at this
      exact Nat.mul_le_mul_left 36 (by omega))).add (Poly.const 20)
  refine np_of_chain (T := adjP Tc) hP (Cc + 5) fun n p => ?_
  exact adj_chain n p (c n p) (np_at hTc n p _ (Nat.mul_le_mul_right _ (by omega))) (by nlinarith)

theorem rnd_np (r : ℕ → ℕ → ℕ) (X : ℕ → ℕ → Type) [∀ n p, Fintype (X n p)] [∀ n p, DecidableEq (X n p)]
    (cw : ∀ n p, Fin (2 * r n p + 5) ↪ X n p) (k : PK) (ρ : ∀ n p, Wg (X n p) (r n p) → ℕ)
    (vP : ℕ → ℕ → List ℤ) (hvP : ∀ n p, (vP n p).getD 6 0 = (r n p : ℤ))
    (hvPl : ∀ n p, 6 < (vP n p).length) (hp : NPTwin vP)
    (hC : NPTwin fun n p => tblC (cw n p) (ρ n p)) (hG : NPTwin fun n p => tblG (ρ n p))
    (hinj : ∀ n p, Function.Injective (ρ n p)) (c : ℕ) (hr : ∀ n p, r n p ≤ c * (n + p + 1)) :
    NPTwin fun n p => encC (ECirc.map (ρ n p) (roundW (cw n p) k)) := by
  obtain ⟨Tp, Cp, jp, hTp⟩ := hp
  obtain ⟨TC, CC, jC, hTC⟩ := hC
  obtain ⟨TG, CG, jG, hTG⟩ := hG
  obtain ⟨Tr, Cr, hTr⟩ := roundW_twin
  have hP : Poly fun n p => 8 * (Cp * (n + p + 1) ^ jp) + 8 * (CC * (n + p + 1) ^ jC) +
      8 * (CG * (n + p + 1) ^ jG) + Cr * (r n p + 1) + 60 :=
    (((((Poly.np Cp jp).mul_const 8).add ((Poly.np CC jC).mul_const 8)).add
      ((Poly.np CG jG).mul_const 8)).add
      ((Poly.pow_lin (c + 1) Cr 1 (s := fun n p => r n p + 1) (fun n p => by
        have := hr n p; nlinarith)).mono (fun n p => by simp))).add (Poly.const 60)
  refine np_of_chain (T := rndP Tp TC TG Tr (pkN k)) hP (Cp + CC + CG + Cr + 5) fun n p => ?_
  exact rnd_chain (Tr := Tr) n p (r n p) (X n p) (cw n p) k (ρ n p) (vP n p) (hvP n p) (hvPl n p)
    (np_at hTp n p _ (Nat.mul_le_mul_right _ (by omega)))
    (np_at hTC n p _ (Nat.mul_le_mul_right _ (by omega)))
    (np_at hTG n p _ (Nat.mul_le_mul_right _ (by omega)))
    hTr (by nlinarith) (by nlinarith) (hinj n p)

/-- A sum of two envelopes and one, under one power. -/
theorem sum2_le {m : ℕ} (hm : 1 ≤ m) {a b A B i j : ℕ} (ha : a ≤ A * m ^ i) (hb : b ≤ B * m ^ j) :
    a + b + 1 ≤ (A + B + 1) * m ^ (i + j) := by
  have e1 := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hm (show i ≤ i + j by omega))
  have e2 := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hm (show j ≤ i + j by omega))
  have e4 : 1 ≤ m ^ (i + j) := Nat.one_le_pow _ _ hm
  rw [Nat.add_mul, Nat.add_mul, one_mul]
  omega

/-! ### Bennett circuits, phase oracles, canonical permutation circuits -/

theorem ben_np (Wd K nn m G : ℕ → ℕ → ℕ) (Wt : ℕ → ℕ → Type) [∀ n p, DecidableEq (Wt n p)]
    (inW : ∀ n p, Fin (nn n p * K n p) ↪ Wt n p) (outW : ∀ n p, Fin (m n p) ↪ Wt n p)
    (pad : ∀ n p, Fin (nn n p) × Fin (Wd n p - K n p) → Wt n p) (work : ∀ n p, Fin (G n p) → Wt n p)
    (dflt : ∀ n p, Wt n p) (xs : ℕ → ℕ → List LE) (o : ∀ n p, Fin (m n p) → ℕ × ℕ)
    (ν : ∀ n p, Wt n p → ℕ) (vS : ℕ → ℕ → List ℤ) (iS : ℕ) (hiS : ∀ n p, iS < (vS n p).length)
    (hS : ∀ n p, (vS n p).getD iS 0 = ((ν n p (dflt n p) : ℕ) : ℤ))
    (hpar : NPTwin fun n p => [(Wd n p : ℤ), (K n p : ℤ), (nn n p : ℤ), (m n p : ℤ), (G n p : ℤ)])
    (hs : NPTwin vS)
    (hD : NPTwin fun n p => encL (List.ofFn fun d : Fin (nn n p * K n p) => ν n p (inW n p d)))
    (hP : NPTwin fun n p => encL ((List.finRange (nn n p)).flatMap fun i =>
      (List.finRange (Wd n p - K n p)).map fun j => ν n p (pad n p (i, j))))
    (hW : NPTwin fun n p => encL (List.ofFn fun g : Fin (G n p) => ν n p (work n p g)))
    (hO : NPTwin fun n p => encL (List.ofFn fun j : Fin (m n p) => ν n p (outW n p j)))
    (hX : NPTwin fun n p => encLEs (xs n p)) (hQ : NPTwin fun n p => TwinRC.encPr (List.ofFn (o n p)))
    (hok : ∀ n p, LLetsOK (xs n p) (nn n p) ∧ 1 ≤ Wd n p ∧
      (∀ q, (o n p q).1 < nn n p + (xs n p).length ∧ (o n p q).2 < Wd n p) ∧ Function.Injective (ν n p))
    (c i : ℕ) (hsz : ∀ n p, nn n p * Wd n p + Wd n p + m n p + G n p ≤ c * (n + p + 1) ^ i) :
    NPTwin fun n p => encC (ECirc.map (ν n p) (RCirc.lower (lwordBenRC (Wd n p) (K n p) (inW n p)
      (outW n p) (pad n p) (work n p) (dflt n p) (xs n p) (o n p)))) := by
  obtain ⟨CXl, jXl, hXl⟩ := np_len hX
  obtain ⟨Tpar, Cpar, jpar, hTpar⟩ := hpar
  obtain ⟨TS, CS, jS, hTS⟩ := hs
  obtain ⟨TD, CD, jD, hTD⟩ := hD
  obtain ⟨TP, CP, jP, hTP⟩ := hP
  obtain ⟨TW, CW, jW, hTW⟩ := hW
  obtain ⟨TO, CO, jO, hTO⟩ := hO
  obtain ⟨TX, CX, jX, hTX⟩ := hX
  obtain ⟨TQ, CQ, jQ, hTQ⟩ := hQ
  obtain ⟨Tb, Cb, jb, hTb⟩ := benT_ex
  have hPo : Poly fun n p => 8 * (Cpar * (n + p + 1) ^ jpar) + 8 * (CS * (n + p + 1) ^ jS) +
      8 * (CD * (n + p + 1) ^ jD) + 8 * (CP * (n + p + 1) ^ jP) + 8 * (CW * (n + p + 1) ^ jW) +
      8 * (CO * (n + p + 1) ^ jO) + 8 * (CX * (n + p + 1) ^ jX) + 8 * (CQ * (n + p + 1) ^ jQ) +
      Cb * (nn n p * Wd n p + Wd n p + m n p + G n p + (encLEs (xs n p)).length + 1) ^ jb + 300 :=
    ((((((((((Poly.np Cpar jpar).mul_const 8).add ((Poly.np CS jS).mul_const 8)).add
      ((Poly.np CD jD).mul_const 8)).add ((Poly.np CP jP).mul_const 8)).add
      ((Poly.np CW jW).mul_const 8)).add ((Poly.np CO jO).mul_const 8)).add
      ((Poly.np CX jX).mul_const 8)).add ((Poly.np CQ jQ).mul_const 8)).add
      (Poly.pow_poly (c + CXl + 1) (i + jXl) Cb jb (fun n p => sum2_le (by omega) (hsz n p) (hXl n p)))).add
      (Poly.const 300)
  refine np_of_chain (T := benP Tpar TS (benInP TD TP TW TO TX TQ Tb) (iS : ℤ)) hPo
    (Cpar + CS + CD + CP + CW + CO + CX + CQ + Cb + 5) fun n p => ?_
  have hB : ∀ C, C ≤ Cpar + CS + CD + CP + CW + CO + CX + CQ + Cb + 5 →
      C * (n + p + 1) ≤ (Cpar + CS + CD + CP + CW + CO + CX + CQ + Cb + 5) * (n + p + 1) :=
    fun C hC => Nat.mul_le_mul_right _ hC
  obtain ⟨h1, h2, h3, h4⟩ := hok n p
  exact ben_chain (Tb := Tb) n p (Wd n p) (K n p) (nn n p) (m n p) (G n p) (Wt n p) (inW n p) (outW n p)
    (pad n p) (work n p) (dflt n p) (xs n p) (o n p) (ν n p) (vS n p) iS (hiS n p) (hS n p)
    (np_at hTpar n p _ (hB _ (by omega))) (np_at hTS n p _ (hB _ (by omega)))
    (np_at hTD n p _ (hB _ (by omega))) (np_at hTP n p _ (hB _ (by omega)))
    (np_at hTW n p _ (hB _ (by omega))) (np_at hTO n p _ (hB _ (by omega)))
    (np_at hTX n p _ (hB _ (by omega))) (np_at hTQ n p _ (hB _ (by omega)))
    hTb (by nlinarith) (by nlinarith) h1 h2 h3 h4

theorem phs_np (Wd K nn G : ℕ → ℕ → ℕ) (Wt : ℕ → ℕ → Type) [∀ n p, DecidableEq (Wt n p)]
    (inW : ∀ n p, Fin (nn n p * K n p) ↪ Wt n p)
    (pad : ∀ n p, Fin (nn n p) × Fin (Wd n p - K n p) → Wt n p) (work : ∀ n p, Fin (G n p) → Wt n p)
    (a : ∀ n p, Wt n p) (xs : ℕ → ℕ → List LE) (ν : ∀ n p, Wt n p → ℕ) (vS : ℕ → ℕ → List ℤ) (iS : ℕ)
    (hiS : ∀ n p, iS < (vS n p).length) (hS : ∀ n p, (vS n p).getD iS 0 = ((ν n p (a n p) : ℕ) : ℤ))
    (hpar : NPTwin fun n p => [(Wd n p : ℤ), (K n p : ℤ), (nn n p : ℤ), (G n p : ℤ)]) (hs : NPTwin vS)
    (hD : NPTwin fun n p => encL (List.ofFn fun d : Fin (nn n p * K n p) => ν n p (inW n p d)))
    (hP : NPTwin fun n p => encL ((List.finRange (nn n p)).flatMap fun i =>
      (List.finRange (Wd n p - K n p)).map fun j => ν n p (pad n p (i, j))))
    (hW : NPTwin fun n p => encL (List.ofFn fun g : Fin (G n p) => ν n p (work n p g)))
    (hX : NPTwin fun n p => encLEs (xs n p))
    (hok : ∀ n p, LLetsOK (xs n p) (nn n p) ∧ 2 ≤ Wd n p ∧ 1 < nn n p + (xs n p).length ∧
      Function.Injective (ν n p))
    (c i : ℕ) (hsz : ∀ n p, nn n p * Wd n p + Wd n p + G n p ≤ c * (n + p + 1) ^ i) :
    NPTwin fun n p => encC (ECirc.map (ν n p) (lwordPhaseC (Wd n p) (K n p) (inW n p) (pad n p)
      (work n p) (a n p) (a n p) (xs n p) (1, 0))) := by
  obtain ⟨CXl, jXl, hXl⟩ := np_len hX
  obtain ⟨Tpar, Cpar, jpar, hTpar⟩ := hpar
  obtain ⟨TS, CS, jS, hTS⟩ := hs
  obtain ⟨TD, CD, jD, hTD⟩ := hD
  obtain ⟨TP, CP, jP, hTP⟩ := hP
  obtain ⟨TW, CW, jW, hTW⟩ := hW
  obtain ⟨TX, CX, jX, hTX⟩ := hX
  obtain ⟨Tph, Cph, jph, hTph⟩ := phsT_ex
  have hPo : Poly fun n p => 8 * (Cpar * (n + p + 1) ^ jpar) + 8 * (CS * (n + p + 1) ^ jS) +
      8 * (CD * (n + p + 1) ^ jD) + 8 * (CP * (n + p + 1) ^ jP) + 8 * (CW * (n + p + 1) ^ jW) +
      8 * (CX * (n + p + 1) ^ jX) +
      Cph * (nn n p * Wd n p + Wd n p + G n p + (encLEs (xs n p)).length + 1) ^ jph + 300 :=
    ((((((((Poly.np Cpar jpar).mul_const 8).add ((Poly.np CS jS).mul_const 8)).add
      ((Poly.np CD jD).mul_const 8)).add ((Poly.np CP jP).mul_const 8)).add
      ((Poly.np CW jW).mul_const 8)).add ((Poly.np CX jX).mul_const 8)).add
      (Poly.pow_poly (c + CXl + 1) (i + jXl) Cph jph (fun n p => sum2_le (by omega) (hsz n p) (hXl n p)))).add
      (Poly.const 300)
  refine np_of_chain (T := phsP Tpar TS (phsInP TD TP TW TX Tph) (iS : ℤ)) hPo
    (Cpar + CS + CD + CP + CW + CX + Cph + 5) fun n p => ?_
  have hB : ∀ C, C ≤ Cpar + CS + CD + CP + CW + CX + Cph + 5 →
      C * (n + p + 1) ≤ (Cpar + CS + CD + CP + CW + CX + Cph + 5) * (n + p + 1) :=
    fun C hC => Nat.mul_le_mul_right _ hC
  obtain ⟨h1, h2, h3, h4⟩ := hok n p
  exact phs_chain (Tph := Tph) n p (Wd n p) (K n p) (nn n p) (G n p) (Wt n p) (inW n p) (pad n p)
    (work n p) (a n p) (xs n p) (ν n p) (vS n p) iS (hiS n p) (hS n p)
    (np_at hTpar n p _ (hB _ (by omega))) (np_at hTS n p _ (hB _ (by omega)))
    (np_at hTD n p _ (hB _ (by omega))) (np_at hTP n p _ (hB _ (by omega)))
    (np_at hTW n p _ (hB _ (by omega))) (np_at hTX n p _ (hB _ (by omega)))
    hTph (by nlinarith) (by nlinarith) h1 h2 h3 h4

theorem perm_np (Wd K nn G : ℕ → ℕ → ℕ) (dflt : ∀ n p, LocW (Wd n p) (K n p) (nn n p) (G n p))
    (xsF xsI : ℕ → ℕ → List LE) (o : ∀ n p, Fin (nn n p * K n p) → ℕ × ℕ)
    (ν : ∀ n p, LocW (Wd n p) (K n p) (nn n p) (G n p) → ℕ)
    (hpar : NPTwin fun n p => [(Wd n p : ℤ), (K n p : ℤ), (nn n p : ℤ), (G n p : ℤ),
      (((Enum.equiv (dflt n p) : Fin (Enum.card (LocW (Wd n p) (K n p) (nn n p) (G n p)))) : ℕ) : ℤ)])
    (hn : NPTwin fun n p => encL ((Enum.labels (LocW (Wd n p) (K n p) (nn n p) (G n p))).map (ν n p)))
    (hf : NPTwin fun n p => encLEs (xsF n p)) (hi : NPTwin fun n p => encLEs (xsI n p))
    (ho : NPTwin fun n p => TwinRC.encPr (List.ofFn (o n p)))
    (hok : ∀ n p, LLetsOK (xsF n p) (nn n p) ∧ LLetsOK (xsI n p) (nn n p) ∧ 1 ≤ Wd n p ∧
      (∀ q, (o n p q).1 < nn n p + (xsF n p).length ∧ (o n p q).2 < Wd n p) ∧
      (∀ q, (o n p q).1 < nn n p + (xsI n p).length ∧ (o n p q).2 < Wd n p))
    (c i : ℕ) (hsz : ∀ n p, nn n p * (Wd n p + K n p) + Wd n p + G n p ≤ c * (n + p + 1) ^ i) :
    NPTwin fun n p => encCz 0 (ECirc.map (ν n p) (lpermCan (Wd n p) (K n p) (nn n p) (G n p) (dflt n p)
      (xsF n p) (xsI n p) (o n p) (o n p))) := by
  obtain ⟨CFl, jFl, hFl⟩ := np_len hf
  obtain ⟨CIl, jIl, hIl⟩ := np_len hi
  obtain ⟨Tpar, Cpar, jpar, hTpar⟩ := hpar
  obtain ⟨Tn, Cn, jn, hTn⟩ := hn
  obtain ⟨Tf, Cf, jf, hTf⟩ := hf
  obtain ⟨Ti, Ci, ji, hTi⟩ := hi
  obtain ⟨To, Co, jo, hTo⟩ := ho
  obtain ⟨Tl, Cl, jl, hTl⟩ := lpermCan_twin
  have hPo : Poly fun n p => 8 * (Cpar * (n + p + 1) ^ jpar) + 8 * (Cn * (n + p + 1) ^ jn) +
      8 * (Cf * (n + p + 1) ^ jf) + 8 * (Ci * (n + p + 1) ^ ji) + 8 * (Co * (n + p + 1) ^ jo) +
      Cl * (nn n p * (Wd n p + K n p) + Wd n p + G n p + (encLEs (xsF n p)).length +
        (encLEs (xsI n p)).length + 0 + 1) ^ jl + 200 :=
    (((((((Poly.np Cpar jpar).mul_const 8).add ((Poly.np Cn jn).mul_const 8)).add
      ((Poly.np Cf jf).mul_const 8)).add ((Poly.np Ci ji).mul_const 8)).add
      ((Poly.np Co jo).mul_const 8)).add
      (Poly.pow_poly (s := fun n p => nn n p * (Wd n p + K n p) + Wd n p + G n p + (encLEs (xsF n p)).length +
        (encLEs (xsI n p)).length + 0 + 1) (c + CFl + CIl + 1) (i + jFl + jIl) Cl jl (fun n p => by
        have := sum3_le (by omega) (hsz n p) (hFl n p) (hIl n p)
        omega))).add (Poly.const 200)
  refine np_of_chain (T := permP Tpar Tn Tf Ti To Tl) hPo (Cpar + Cn + Cf + Ci + Co + Cl + 5) fun n p => ?_
  have hB : ∀ C, C ≤ Cpar + Cn + Cf + Ci + Co + Cl + 5 →
      C * (n + p + 1) ≤ (Cpar + Cn + Cf + Ci + Co + Cl + 5) * (n + p + 1) :=
    fun C hC => Nat.mul_le_mul_right _ hC
  obtain ⟨h1, h2, h3, h4, h5⟩ := hok n p
  exact perm_chain (Tl := Tl) n p (Wd n p) (K n p) (nn n p) (G n p) (dflt n p) (xsF n p) (xsI n p)
    (o n p) (ν n p) (np_at hTpar n p _ (hB _ (by omega))) (np_at hTn n p _ (hB _ (by omega)))
    (np_at hTf n p _ (hB _ (by omega))) (np_at hTi n p _ (hB _ (by omega)))
    (np_at hTo n p _ (hB _ (by omega))) hTl (by nlinarith) (by nlinarith) h1 h2 h3 h4 h5

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
