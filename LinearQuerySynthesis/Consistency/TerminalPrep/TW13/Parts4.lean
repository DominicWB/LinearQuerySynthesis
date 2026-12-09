import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Parts3
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Np
set_option autoImplicit false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 1000000

/-!
The Hadamards on the offset (`off_np`), the two lookups (`lookL_np`, `lookP_np`), the subtraction
exchange (`sub_np`), the flag flip (`flip_np'`), the Hadamards on the low offset bits with the mask
exchange (`hh_np`), at the numbering `νTP`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW Refined.CoefG

noncomputable section

/-! ### Words on the offset wires -/

theorem offW_np (w : List OG) (hw : ∀ g ∈ w, encOG g < 32) :
    NPTwin fun n p => encC (ECirc.map (fun j => νTP n p (Sum.inl (pOffW (MixW (Prm.K₁ n p) 0)
      (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) j)))
      (onWs fun _ : Fin (Prm.qQ n p) => w)) :=
  on_np (fun n p => Prm.qQ n p) w (fun n p j => νTP n p (Sum.inl (pOffW (MixW (Prm.K₁ n p) 0)
      (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) j)))
    ptOffT_twin (word_np w hw) 748 fun n p => (scal_lin n p).2.1

theorem off_np : NPTwin fun n p => prtOff (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) :=
  offW_np [OG.H] (by decide)

/-! ### The lookups -/

theorem lookL_np : NPTwin fun n p => encNU tgP (NOp.look ((0 : Fin (Prm.J n + 1)), (0 : Fin 8))
    (tgtL (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0)
      (νTP n p))) :=
  np_congr (look_np (fun n p => tgtL (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p)) 0 (by norm_num) ptTgLT_twin) fun n p => by
      have h : tgP ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) = 0 := by simp [tgP]
      simp only [encNU, h]
      rfl

theorem lookP_np : NPTwin fun n p => encNU tgP (NOp.look ((0 : Fin (Prm.J n + 1)), (1 : Fin 8))
    (tgtP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0)
      (νTP n p))) :=
  np_congr (look_np (fun n p => tgtP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p)) 1 (by norm_num) ptTgPT_twin) fun n p => by
      have h : tgP ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) = 1 := by simp [tgP]
      simp only [encNU, h]
      rfl

/-! ### The flag flip -/

theorem flip_np' : NPTwin fun n p => prtFlip (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) :=
  np_congr (flip_np (fun n p => νTP n p (Sum.inl (pFlagW (MixW (Prm.K₁ n p) 0)
      (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (P := PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) 0)))
    (fun n p => ptScal (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (MixW (Prm.K₁ n p) 0) (νTP n p))
    (fun n p => by simp [ptScal]) (fun n p => by simp [ptScal]) ptScalT_twin) fun n p => by
      simp [prtFlip, PrepGW.flipC, xW, ECirc.map, EG.map]

/-! ### The subtraction exchange -/

theorem sub_dflt (q : ℕ) :
    ((Enum.equiv (.inr (.inr (.inr ⟨0, sG_pos q⟩)) : LocW (sWd q) q 2 (sG q)) :
      Fin (Enum.card (LocW (sWd q) q 2 (sG q)))) : ℕ) = 4 * q + 6 := by
  simp [Enum.equiv, Enum.card]
  omega

theorem sub_np : NPTwin fun n p => prtSub (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) := by
  refine np_congr (perm_np (fun n p => sWd (Prm.qQ n p)) (fun n p => Prm.qQ n p) (fun _ _ => 2)
    (fun n p => sG (Prm.qQ n p)) (fun n p => .inr (.inr (.inr ⟨0, sG_pos _⟩)))
    (fun n p => subWProg (Prm.qQ n p) true) (fun n p => subWProg (Prm.qQ n p) false)
    (fun n p => subWO (Prm.qQ n p))
    (fun n p => νTP n p ∘ Sum.inl ∘ (Sum.elim (sIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0))
      (Sum.inr ∘ paS (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
        (Prm.D n p + 3)))) : LocW (sWd (Prm.qQ n p)) (Prm.qQ n p) 2 (sG (Prm.qQ n p)) → _))
    (np_congr subPar_np fun n p => by rw [sub_dflt]; simp [sWd, sG])
    ptSubT_twin subT_np subF_np subO_np
    (fun n p => ⟨subWProg_ok _ _, subWProg_ok _ _, by simp [sWd],
      fun j => by have := j.2; unfold subWO; split_ifs <;> simp [subWProg, sWd] <;> omega,
      fun j => by have := j.2; unfold subWO; split_ifs <;> simp [subWProg, sWd] <;> omega⟩)
    20000 1 fun n p => by
      have := (scal_lin n p).2.1; simp only [pow_one, sWd, sG]; nlinarith) fun n p => ?_
  rw [encCz_zero, prtSub, pSubWC0_eq, ecirc_map_map]
  rfl

/-! ### The mask exchange and the Hadamards on the low offset bits -/

theorem xor_dflt (K G : ℕ) (hG : 0 < G) :
    ((Enum.equiv (.inr (.inr (.inr ⟨0, hG⟩)) : LocW 3 1 K G) : Fin (Enum.card (LocW 3 1 K G))) : ℕ) =
      4 * K := by
  simp [Enum.equiv, Enum.card]
  omega

theorem Kh_q (n p : ℕ) : Prm.qQ n p ≤ 2 ^ Prm.Kh n p := by
  have := Nat.le_pow_clog (show 1 < 2 by norm_num) (Prm.qQ n p + 1)
  unfold Prm.Kh
  omega

theorem xor_np : NPTwin fun n p => encC (ECirc.map (νTP n p ∘ Sum.inl)
    (CopyW.lpXorC0 (MixW (Prm.K₁ n p) 0) (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3))
      (paX (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
        (Prm.D n p + 3)))))) := by
  refine np_congr (perm_np (fun _ _ => 3) (fun _ _ => 1) (fun n p => Prm.Kh n p + Prm.qQ n p)
    (fun n p => LHh.lXG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
    (fun n p => .inr (.inr (.inr ⟨0, LHh.lXG_pos _⟩)))
    (fun n p => lxorProg (Prm.Kh n p) (Prm.qQ n p)) (fun n p => lxorProg (Prm.Kh n p) (Prm.qQ n p))
    (fun n p => lxorO (Prm.Kh n p) (Prm.qQ n p))
    (fun n p => νTP n p ∘ Sum.inl ∘ (Sum.elim (LHh.lpXIn (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p)
      (rCh n p) (Prm.D n p + 3)) (MixW (Prm.K₁ n p) 0))
      (Sum.inr ∘ paX (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
        (Prm.D n p + 3)))) : LocW 3 1 (Prm.Kh n p + Prm.qQ n p) _ → _))
    (np_congr xorPar_np fun n p => by rw [xor_dflt]; simp [LHh.lXG])
    ptXorT_twin lxor_np lxor_np lxorO_np
    (fun n p => by
      have hl : (lxorProg (Prm.Kh n p) (Prm.qQ n p)).length = 2 ^ (Prm.Kh n p + 1) - 1 + Prm.qQ n p := by
        simp [lxorProg, thProg_length]
      have h1 := Nat.one_le_two_pow (n := Prm.Kh n p + 1)
      exact ⟨lxorProg_ok (Kh_q n p), lxorProg_ok (Kh_q n p), by norm_num,
        fun j => by have := j.2; unfold lxorO; split_ifs <;> simp [hl] <;> omega,
        fun j => by have := j.2; unfold lxorO; split_ifs <;> simp [hl] <;> omega⟩)
    (2 ^ 20) 1 fun n p => by
      obtain ⟨-, h2, h3, -, h5, -⟩ := scal_lin n p; simp only [pow_one, LHh.lXG]; nlinarith) fun n p => ?_
  rw [encCz_zero, lpXorC0_eq, ecirc_map_map]
  rfl

theorem hh_np : NPTwin fun n p => prtHh (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) :=
  np_congr (npTwin_append (npTwin_append (offW_np (owAdj vWord) (by decide)) xor_np)
    (offW_np vWord (by decide))) fun n p => by
      simp only [prtHh, CopyW.hhC0, CopyW.lpHhC0, emap_append, encC_append, ecirc_map_map,
        List.append_assoc]
      rfl

/-! ### Abbreviations for the gadget parameters -/

abbrev K1 (n p : ℕ) : ℕ := Prm.K₁ n p
abbrev qq (n p : ℕ) : ℕ := Prm.qQ n p
abbrev kh (n p : ℕ) : ℕ := Prm.Kh n p
abbrev rr (n p : ℕ) : ℕ := rCh n p
abbrev bb (n p : ℕ) : ℕ := Prm.D n p + 3
abbrev WTn (n p : ℕ) : Type := MixW (K1 n p) 0
abbrev PAn (n p : ℕ) : Type := PrepA (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p)
abbrev XWn (n p : ℕ) : Type := XWg (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (PAn n p)
abbrev gaT (n p : ℕ) : GPA (qq n p) (rr n p) ↪ PAn n p := paG (Function.Embedding.refl (PAn n p))
abbrev raT (n p : ℕ) : RPA (qq n p) (rr n p) ↪ PAn n p := paR (Function.Embedding.refl (PAn n p))
abbrev gwT (n p : ℕ) : Fin (nW (rr n p)) ↪ XWn n p := gwA (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p)

theorem gψF_inj {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ} (gw : Fin (nW r) ↪ W) :
    Function.Injective (NatW.gψF gw) := by
  rw [← NatW.gψF_eq]; exact (PrepG.gψ gw).injective

end

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
