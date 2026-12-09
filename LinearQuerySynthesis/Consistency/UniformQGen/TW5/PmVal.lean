import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IDefs2
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Eq
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4PermA
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
`perm_val`: the encoded numbered row permutation of stage `i + 1` is the first lookup
`[4, 8 (i + 1) + 6, KE] ++ pTgtT`, the canonical permutation circuit `lpermCan` numbered by `nuP`
(`encCz 0`), and the second lookup `[4, 8 (i + 1) + 7, KE] ++ pTgtT`.
`nu_table`: the table of `nuP` in the enumeration order of the local wires is the first `2 K₁` entries
of `gNT` followed by its entries from `card PW` on.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW Bin NumL

section Defs

variable (n p i : ℕ)

/-- The parameters of the label exchange. -/
noncomputable abbrev ppE : PPar := ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)

/-- The number of labels of the row permutation of stage `i + 1`. -/
noncomputable def DE : ℕ := Enum.card (TgR (Prm.L n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)))

/-- The numbering of the label-exchange wires (the entries of `gNT`). -/
noncomputable def gNf : PW (Fin (Prm.K₁ n p)) (ppE n p) ⊕ LX.LPDecA (ppE n p) → ℕ := fun w =>
  (num : WL n p (i + 1) → ℕ) (poolInl
    (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (Sum.map id (pxDc (ιSE n p)) w))))

/-- The lookup targets (the entries of `pTgtT`). -/
noncomputable def tgtL : List ℕ := List.ofFn fun j => (num : WL n p (i + 1) → ℕ) (poolInl
    (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (pTgtL (Fin (Prm.K₁ n p)) (ppE n p) j))))

/-- The numbering of the local wires of the canonical circuit. -/
noncomputable def nuP : TwinLX.LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p)) → ℕ :=
  gNf n p i ∘ Sum.elim (LX.lpDecIn (ppE n p)) (Sum.inr ∘ Function.Embedding.refl (LX.LPDecA (ppE n p)))

/-- The canonical circuit of the label exchange. -/
noncomputable def lpcE : ECirc (TwinLX.LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p))) :=
  TwinLX.lpermCan (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p))
    (.inr (.inr (.inr ⟨0, LX.lpDecG_pos (ppE n p)⟩))) (LX.ldecProg (Prm.K₁ n p) (DE n p i))
    (LX.ldecProg (Prm.K₁ n p) (DE n p i)) (LX.ldecO (Prm.K₁ n p)) (LX.ldecO (Prm.K₁ n p))

theorem pTgtT_eq : pTgtT n p i = encL (tgtL n p i) := rfl

theorem gNT_eq : gNT n p i = encL ((Enum.labels (PW (Fin (Prm.K₁ n p)) (ppE n p) ⊕ LX.LPDecA (ppE n p))).map
    (gNf n p i)) := rfl

theorem length_tgtL : (tgtL n p i).length = KE n p := by simp only [tgtL, List.length_ofFn]

end Defs

theorem encNLU_cons {T : Type} (tg : T → ℤ) (x : NOp T) (l : List (NOp T)) :
    encNLU tg (x :: l) = encNU tg x ++ encNLU tg l := rfl

theorem encNLU_app {T : Type} (tg : T → ℤ) (a b : List (NOp T)) :
    encNLU tg (a ++ b) = encNLU tg a ++ encNLU tg b := List.flatMap_append

theorem encNLU_nofCirc {T : Type} (tg : T → ℤ) (c : ECirc ℕ) :
    encNLU tg (nofCirc c : List (NOp T)) = TwinLX.encCz 0 c := by
  simp [encNLU, nofCirc, TwinLX.encCz, List.flatMap_map, encNU]

theorem tgP_tgAt {J i : ℕ} (hi : i + 1 ≤ J) (k : Fin 8) :
    tgP (tgAt J i k) = 8 * ((i + 1 : ℕ) : ℤ) + (k : ℕ) := by
  simp only [tgP, tgAt, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- **The value of the row permutation.** -/
theorem perm_val (n p i : ℕ) (hi : i + 1 ≤ Prm.J n) :
    encNLU tgP ((permE n p i).map (EOp.num num)) =
      [4, 8 * ((i + 1 : ℕ) : ℤ) + 6, ((KE n p : ℕ) : ℤ)] ++ pTgtT n p i ++
        TwinLX.encCz 0 (ECirc.map (nuP n p i) (lpcE n p i)) ++
        ([4, 8 * ((i + 1 : ℕ) : ℤ) + 7, ((KE n p : ℕ) : ℤ)] ++ pTgtT n p i) := by
  have h1 : (permE n p i).map (EOp.num (num : WL n p (i + 1) → ℕ)) =
      (permX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
        (WPE n p) (ιSE n p) (tgAt (Prm.J n) i 6) (tgAt (Prm.J n) i 7)).map
        (EOp.num ((num : WL n p (i + 1) → ℕ) ∘ poolInl)) := map_num_map poolInl num _
  have h2 : (permX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
        (WPE n p) (ιSE n p) (tgAt (Prm.J n) i 6) (tgAt (Prm.J n) i 7)).map
        (EOp.num ((num : WL n p (i + 1) → ℕ) ∘ poolInl)) =
      permN (tgAt (Prm.J n) i 6) (tgAt (Prm.J n) i 7) (tgtL n p i) (ppE n p) (DE n p i) (gNf n p i) :=
    permX_num _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [h1, h2]
  simp only [permN, encNLU_cons, encNLU_app, encNLU_nofCirc]
  rw [TwinLX.TW4.lpDecC_eq, TwinLX.TW4.ecirc_map_map]
  have e0 : encNLU tgP ([] : List (NOp (TgE n))) = [] := rfl
  have e6 : (((6 : Fin 8) : ℕ) : ℤ) = 6 := rfl
  have e7 : (((7 : Fin 8) : ℕ) : ℤ) = 7 := rfl
  simp only [encNU, tgP_tgAt hi, List.append_assoc, length_tgtL, pTgtT_eq, encL, e0, e6, e7, List.append_nil]
  rfl

/-! ### The table of the local wires -/

theorem cardS' (α β : Type) [Enum α] [Enum β] : Enum.card (α ⊕ β) = Enum.card α + Enum.card β := rfl

theorem cardF' (k : ℕ) : Enum.card (Fin k) = k := rfl

theorem numEq {α : Type} [Enum α] (a : α) : num a = ((Enum.equiv a : Fin (Enum.card α)) : ℕ) := rfl

theorem ext_getD0 {l₁ l₂ : List ℕ} (h : l₁.length = l₂.length)
    (hg : ∀ k < l₁.length, l₁.getD k 0 = l₂.getD k 0) : l₁ = l₂ :=
  List.ext_getElem h fun k h1 h2 => by
    have := hg k h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem labels_getD' {α : Type} [Enum α] (f : α → ℕ) (a : α) :
    ((Enum.labels α).map f).getD (num a) 0 = f a := TwinLX.TW4.labels_getD f a

theorem exists_num {α : Type} [Enum α] {k : ℕ} (hk : k < Enum.card α) : ∃ a : α, num a = k :=
  ⟨Enum.equiv.symm ⟨k, hk⟩, by simp [numEq]⟩

theorem num_lpDecIn (pp : PPar) (d : Fin (2 * pp.K₁)) :
    num (LX.lpDecIn (P := LX.LPDecA pp) pp d : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp) = d := by
  have hd := d.2
  show num (pDecInF pp ⟨d, _⟩ : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp) = d
  unfold pDecInF
  split_ifs with h
  · simp only [num_inl, num_fin]
  · simp only [num_inl, num_inr, num_fin, cardF']
    have h' : ¬ (d : ℕ) < pp.K₁ := h
    show pp.K₁ + ((d : ℕ) - pp.K₁) = (d : ℕ)
    omega

theorem card_PW_ge (pp : PPar) : 2 * pp.K₁ ≤ Enum.card (PW (Fin pp.K₁) pp) := by
  simp only [PW, cardS', cardF']; omega

/-- **The table of `nuP`**: the first `2 K₁` entries of the table of `gNf`, then its entries from
`card PW` on. -/
theorem nu_table (n p i : ℕ) :
    (Enum.labels (TwinLX.LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p)))).map (nuP n p i) =
      ((Enum.labels (PW (Fin (Prm.K₁ n p)) (ppE n p) ⊕ LX.LPDecA (ppE n p))).map (gNf n p i)).take (2 * Prm.K₁ n p) ++ ((Enum.labels (PW (Fin (Prm.K₁ n p)) (ppE n p) ⊕ LX.LPDecA (ppE n p))).map (gNf n p i)).drop (Enum.card (PW (Fin (Prm.K₁ n p)) (ppE n p))) := by
  have hPW : 2 * Prm.K₁ n p ≤ Enum.card (PW (Fin (Prm.K₁ n p)) (ppE n p)) := card_PW_ge (ppE n p)
  have hL : ((Enum.labels (TwinLX.LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p)))).map (nuP n p i)).length = 2 * Prm.K₁ n p + Enum.card (LX.LPDecA (ppE n p)) :=
    TwinLX.TW4.length_labels_map _
  have hR : ((Enum.labels (PW (Fin (Prm.K₁ n p)) (ppE n p) ⊕ LX.LPDecA (ppE n p))).map (gNf n p i)).length = Enum.card (PW (Fin (Prm.K₁ n p)) (ppE n p)) + Enum.card (LX.LPDecA (ppE n p)) := TwinLX.TW4.length_labels_map _
  refine ext_getD0 (by rw [hL, List.length_append, List.length_take, List.length_drop, hR]; omega)
    (fun k hk => ?_)
  rw [hL] at hk
  obtain ⟨a, rfl⟩ := exists_num (α := TwinLX.LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p))) (k := k) hk
  rw [labels_getD']
  rcases a with d | w
  · have e : num (Sum.inl d : TwinLX.LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p))) = d := by simp only [num_inl, num_fin]
    have hd := d.2
    have hlt : (d : ℕ) < (((Enum.labels (PW (Fin (Prm.K₁ n p)) (ppE n p) ⊕ LX.LPDecA (ppE n p))).map (gNf n p i)).take (2 * Prm.K₁ n p)).length := by rw [List.length_take, hR]; omega
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
      List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, ← num_lpDecIn (ppE n p) d,
      labels_getD']
    rfl
  · have e : num (Sum.inr w : TwinLX.LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p))) = 2 * Prm.K₁ n p + num w := by simp only [num_inr, cardF']
    have e2 : num (Sum.inr w : PW (Fin (Prm.K₁ n p)) (ppE n p) ⊕ LX.LPDecA (ppE n p)) = Enum.card (PW (Fin (Prm.K₁ n p)) (ppE n p)) + num w := by simp only [num_inr]
    have hlen : (((Enum.labels (PW (Fin (Prm.K₁ n p)) (ppE n p) ⊕ LX.LPDecA (ppE n p))).map (gNf n p i)).take (2 * Prm.K₁ n p)).length = 2 * Prm.K₁ n p := by rw [List.length_take, hR]; omega
    have hix : Enum.card (PW (Fin (Prm.K₁ n p)) (ppE n p)) + (2 * Prm.K₁ n p + num w - 2 * Prm.K₁ n p) = num (Sum.inr w : PW (Fin (Prm.K₁ n p)) (ppE n p) ⊕ LX.LPDecA (ppE n p)) := by
      rw [e2]; omega
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, List.getElem?_drop, hix,
      ← List.getD_eq_getElem?_getD, labels_getD']
    rfl

/-! ### The constant parts -/

/-- The let-program of the binary exchange, encoded. -/
theorem encLEs_ldec (K D : ℕ) : TwinLX.encLEs (LX.ldecProg K D) = [1, 0, 0, 0, 1, (D : ℤ), 0, 0, 3, 1, -1, 0,
    5, -1, (K : ℤ), 0, 3, -4, -1, 0, 6, -1, 0, 0, 7, 2, 1, 0, 7, 2, 0, 1] := by
  simp [TwinLX.encLEs, LX.ldecProg, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, SLC.WExp.size]

theorem length_encLEs_ldec (K D : ℕ) : (TwinLX.encLEs (LX.ldecProg K D)).length = 32 := by
  rw [encLEs_ldec]; rfl

/-- The output map of the binary exchange, encoded. -/
theorem encPr_ldecO (K : ℕ) : TwinRC.encPr (List.ofFn (LX.ldecO K)) =
    (List.range K).flatMap (fun q : ℕ => [(3 : ℤ), (q : ℤ)]) ++
      (List.range K).flatMap (fun q : ℕ => [(4 : ℤ), (q : ℤ)]) := by
  have e : List.ofFn (LX.ldecO K) = (List.range K).map (fun q => (3, q)) ++ (List.range K).map (fun q => (4, q)) := by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    by_cases h : j < K
    · rw [List.getElem_append_left (by simpa using h)]; simp [LX.ldecO, h]
    · rw [List.getElem_append_right (by simp; omega)]; simp [LX.ldecO, h]
  rw [e, TwinRC.encPr, List.flatMap_append, List.flatMap_map, List.flatMap_map]
  rfl

theorem dflt_idx (pp : PPar) :
    ((Enum.equiv (Sum.inr (Sum.inr (Sum.inr ⟨0, LX.lpDecG_pos pp⟩)) :
      TwinLX.LocW (pp.K₁ + 2) pp.K₁ 2 (LX.lpDecG pp)) : Fin _) : ℕ) = 4 * pp.K₁ + 4 := by
  rw [← numEq]
  simp only [num_inr, num_fin, cardF']
  show 2 * pp.K₁ + (2 * pp.K₁ + (2 * (pp.K₁ + 2 - pp.K₁) + 0)) = _
  omega

theorem ldecO_bd (K : ℕ) (q : Fin (2 * K)) :
    (LX.ldecO K q).1 < 2 + (LX.ldecProg K 0).length ∧ (LX.ldecO K q).2 < K + 2 := by
  have := q.2
  unfold LX.ldecO
  split_ifs <;> simp [LX.ldecProg] <;> omega

theorem DE_eq (n p i : ℕ) : DE n p i = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p := rfl

theorem length_gNT (n p i : ℕ) : (gNT n p i).length =
    Enum.card (PW (Fin (Prm.K₁ n p)) (ppE n p)) + Enum.card (LX.LPDecA (ppE n p)) := by
  rw [gNT_eq, encL, List.length_map, TwinLX.TW4.length_labels_map]; rfl

theorem card_PW_eq (n p : ℕ) : Enum.card (PW (Fin (Prm.K₁ n p)) (ppE n p)) =
    3 * Prm.K₁ n p + (KE n p - Prm.K₁ n p) + Prm.qQ n p + 1 := by
  simp only [PW, cardS', cardF', cardS']
  show Prm.K₁ n p + (Prm.K₁ n p + ((ppE n p).KW + Prm.K₁ n p)) + ((ppE n p).q + 1) = _
  rw [ppW_KW]
  show _ = 3 * Prm.K₁ n p + (Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) -
    Prm.K₁ n p) + Prm.qQ n p + 1
  have : (ppE n p).q = Prm.qQ n p := rfl
  omega

theorem card_LPDecA (pp : PPar) : Enum.card (LX.LPDecA pp) = 2 * pp.K₁ + 4 + LX.lpDecG pp := by
  simp only [LX.LPDecA, cardS', cardF']
  show 2 * pp.K₁ + (2 * (pp.K₁ + 2 - pp.K₁) + LX.lpDecG pp) = _
  omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis
