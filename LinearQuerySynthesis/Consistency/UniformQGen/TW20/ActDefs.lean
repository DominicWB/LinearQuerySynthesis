import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafCol
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Pw2e
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceC
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Refined.LinW

set_option autoImplicit false
set_option synthInstance.maxSize 262144
set_option synthInstance.maxHeartbeats 1000000

/-!
`prtCr` (`crC0`) and `prtPh` (`phC0`) are `lwordActC`: the lowered Bennett circuit of a let-program,
one gadget round `roundW0 … PK.y` (`PK.ph`) placed by `gψF`, the Bennett circuit again.

* `BenT`, `RndT`: the bodies of TwinLX IfaceC's `lwordBen_twin` and TwinRC's `roundW_twin`
  (at `W: Type`);
* **`prtCr_eq`**, **`prtPh_eq`**: the two parts as `A ++ (R ++ A)`;
* `crAtoms`, `phAtoms`: the let-programs `crProg q r`, `phProg r` encoded, as atom templates over
  `[q, r, q + 1, r + 1, r + 2, 2^r]` and `[r + 1]` (**`crAtoms_ev`**, **`phAtoms_ev`**; read off
  known-answer evaluations at marker values, proved here);
* `oP`, **`oP_twin`**, **`encPr_o4`**: the output maps `crO r`, `phO r` (two loops and four numbers);
* `gψF_inj`: the placement is injective.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW20

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW NatW CopyW

/-! ### The called twins -/

/-- The body of `TwinLX.lwordBen_twin` (IfaceC), at `W : Type`. -/
def BenT (T : LProg) (C j : ℕ) : Prop :=
  ∀ (W : Type) [DecidableEq W]
    (Wd K n m G : ℕ) (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W) (pad : Fin n × Fin (Wd - K) → W)
    (work : Fin G → W) (dflt : W) (xs : List LE) (o : Fin m → ℕ × ℕ) (ν : W → ℕ)
    (aD aP aW aO aX aQ : ℕ),
    IsTwin T 13 (fun ys M => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (m : ℤ), (G : ℤ), ((ν dflt : ℕ) : ℤ),
        (aD : ℤ), (aP : ℤ), (aW : ℤ), (aO : ℤ), (aX : ℤ), ((encLEs xs).length : ℤ), (aQ : ℤ)] ∧
        HeapAt M aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))) ∧
        HeapAt M aP (encL ((List.finRange n).flatMap fun i =>
          (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) ∧
        HeapAt M aW (encL (List.ofFn fun g : Fin G => ν (work g))) ∧
        HeapAt M aO (encL (List.ofFn fun j : Fin m => ν (outW j))) ∧
        HeapAt M aX (encLEs xs) ∧ HeapAt M aQ (TwinRC.encPr (List.ofFn o)) ∧
        LLetsOK xs n ∧ 1 ≤ Wd ∧ (∀ q, (o q).1 < n + xs.length ∧ (o q).2 < Wd) ∧
        Function.Injective ν)
      (fun _ _ => encC (ECirc.map ν (RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o))))
      (fun _ => C * (n * Wd + Wd + m + G + (encLEs xs).length + 1) ^ j) (fun _ => C)

theorem lwordBen_twin' : ∃ (T : LProg) (C j : ℕ), BenT T C j := by
  obtain ⟨T, C, j, h⟩ := TwinLX.lwordBen_twin
  exact ⟨T, C, j, fun W _ => h W⟩

/-- The body of `TwinRC.roundW_twin`. -/
def RndT (T : LProg) (C : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (cw : Fin (2 * r + 5) ↪ X) (k : CoefG.PK) (ρ : CoefG.Wg X r → ℕ) (aC aG : ℕ),
    IsTwin T 4 (fun xs m => xs = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] ∧
        HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
      (fun _ _ => encC (ECirc.map ρ (CoefG.roundW cw k)))
      (fun _ => C * (r + 1)) (fun _ => C)

theorem roundW_twin' : ∃ (T : LProg) (C : ℕ), RndT T C := TwinRC.roundW_twin

/-! ### The placement -/

theorem gψF_inj {W : Type*} [DecidableEq W] {r : ℕ} (gw : Fin (CoefG.nW r) ↪ W) :
    Function.Injective (gψF gw) := by
  rw [← gψF_eq]
  exact (PrepG.gψ gw).injective

/-! ### The two parts, split -/

section Split

variable (K₁ q Kh r β : ℕ) (WT : Type) [Fintype WT] [DecidableEq WT]
  (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ)

/-- The Bennett circuit of the flag rotation, numbered. -/
noncomputable def crBen : List ℤ :=
  encC (ECirc.map ν (RCirc.lower (lwordBenRC (crWd q r) (2 * q + 2 * r + 5) (n := 1)
    (crIn1 K₁ q Kh r β WT (PrepA K₁ q Kh r β))
    (poW K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
    (padCr K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
    (workCr K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))) dfltW (crProg q r) (crO r))))

/-- The Bennett circuit of the phase gate, numbered. -/
noncomputable def phBen : List ℤ :=
  encC (ECirc.map ν (RCirc.lower (lwordBenRC (r + 4) (r + 2) (n := 2)
    (PrepGW.phIn K₁ q Kh r β WT (PrepA K₁ q Kh r β))
    (poW K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
    (padPh K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))
    (workPh K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))) dfltW
    (PrepGW.phProg r) (PrepGW.phO r))))

/-- The gadget round of a part, numbered. -/
noncomputable def rndOf (k : CoefG.PK) : List ℤ :=
  encC (ECirc.map (ν ∘ gψF (gwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))))
    (CoefG.roundW (gcwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))) k))

theorem prtCr_eq : prtCr K₁ q Kh r β WT ν =
    crBen K₁ q Kh r β WT ν ++ (rndOf K₁ q Kh r β WT ν CoefG.PK.y ++ crBen K₁ q Kh r β WT ν) := by
  unfold prtCr crC0 lwordActC crBen rndOf
  rw [emap_append, emap_append, tw3_encC_append, tw3_encC_append, ecirc_map_map, roundW0_eq, List.append_assoc]

theorem prtPh_eq : prtPh K₁ q Kh r β WT ν =
    phBen K₁ q Kh r β WT ν ++ (rndOf K₁ q Kh r β WT ν CoefG.PK.ph ++ phBen K₁ q Kh r β WT ν) := by
  unfold prtPh phC0 lwordActC phBen rndOf
  rw [emap_append, emap_append, tw3_encC_append, tw3_encC_append, ecirc_map_map, roundW0_eq, List.append_assoc]

end Split

/-! ### The let-programs as templates -/

/-- `crProg q r` encoded, over `[q, r, q + 1, r + 1, r + 2, 2^r]`. -/
def crAtoms : List Atom :=
  [.lit 5, .lit 0, .var 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 1, .var 2, .lit 0,
    .lit 3, .lit 0, .lit 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 1, .var 0, .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 4, .var 0, .lit 0, .lit 3, .lit 1, .lit 5, .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 4, .var 4, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .lit 7, .var 4, .lit 0, .lit 3, .lit 4, .lit 8, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 3, .lit 6, .lit 3, .lit 0, .lit 5, .lit (-1), .var 2, .lit 0,
    .lit 3, .lit (-3), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 9, .var 3,
    .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 11, .var 3, .lit 0, .lit 3, .lit 9, .lit 12,
    .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0,
    .lit 0, .lit 3, .lit 13, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 3, .lit 0, .lit 2, .lit (-4),
    .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 2, .lit 11, .lit 14, .lit 0, .lit 5,
    .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 7, .var 3, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 8, .lit 16, .var 3, .lit 0, .lit 3, .lit 7, .lit 17, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 3,
    .lit 18, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 3, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0, .lit 2, .lit 16, .lit 19, .lit 0, .lit 5, .lit (-1), .lit 1,
    .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 5, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0,
    .lit 0, .lit 1, .lit 0, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 7, .lit 10, .lit 13,
    .lit 21, .lit 7, .lit 10, .lit 18, .lit 22, .lit 7, .lit 10, .lit 15, .lit 22, .lit 7, .lit 10,
    .lit 20, .lit 22]

/-- `phProg r` encoded, over `[r + 1]`. -/
def phAtoms : List Atom :=
  [.lit 5, .lit 0, .var 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 2, .var 0, .lit 0,
    .lit 3, .lit 0, .lit 3, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0,
    .lit 1, .lit 1, .lit 0, .lit 0, .lit 3, .lit 4, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0,
    .lit 2, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 2, .lit 2, .lit 5,
    .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 1, .var 0,
    .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 7, .var 0, .lit 0, .lit 3, .lit 1, .lit 8,
    .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0,
    .lit 0, .lit 3, .lit 9, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0, .lit 2, .lit (-4),
    .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 2, .lit 7, .lit 10, .lit 0, .lit 5,
    .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- The parameters of `crAtoms`. -/
def crPar (q r : ℕ) : List ℤ :=
  [(q : ℤ), (r : ℤ), ((q + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ), ((r + 2 : ℕ) : ℤ), ((2 ^ r : ℕ) : ℤ)]

set_option maxRecDepth 200000 in
theorem crAtoms_ev (q r : ℕ) : crAtoms.map (Atom.ev (crPar q r)) = encLEs (crProg q r) := by
  simp [crAtoms, crPar, Atom.ev, encLEs, crProg, encLE, encWE, opd, WExp.size]

set_option maxRecDepth 200000 in
theorem phAtoms_ev (r : ℕ) : phAtoms.map (Atom.ev [((r + 1 : ℕ) : ℤ)]) = encLEs (PrepGW.phProg r) := by
  simp [phAtoms, Atom.ev, encLEs, PrepGW.phProg, encLE, encWE, opd, WExp.size]

set_option maxRecDepth 20000 in
theorem crAtoms_length : crAtoms.length = 224 := rfl

set_option maxRecDepth 20000 in
theorem phAtoms_length : phAtoms.length = 112 := rfl

theorem encLEs_cr_len (q r : ℕ) : (encLEs (crProg q r)).length = 224 := by
  rw [← crAtoms_ev, List.length_map, crAtoms_length]

theorem encLEs_ph_len (r : ℕ) : (encLEs (PrepGW.phProg r)).length = 112 := by
  rw [← phAtoms_ev, List.length_map, phAtoms_length]

set_option maxRecDepth 20000 in
theorem crT_twin (q r B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP crAtoms) 6 (fun xs m => xs = crPar q r ∧ (fun _ => True) m)
      (fun _ _ => encLEs (crProg q r)) (fun _ => 2 * crAtoms.length) (fun _ => B) :=
  outs_K crAtoms (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ)) (crAtoms_ev q r)

set_option maxRecDepth 20000 in
theorem phT_twin (r B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP phAtoms) 1 (fun xs m => xs = [((r + 1 : ℕ) : ℤ)] ∧ (fun _ => True) m)
      (fun _ _ => encLEs (PrepGW.phProg r)) (fun _ => 2 * phAtoms.length) (fun _ => B) :=
  outs_K phAtoms (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ)) (phAtoms_ev r)

/-! ### The output maps -/

/-- The value of an output map of the shape of `crO r`, `phO r`. -/
def o4 (a b c d r : ℕ) (x : ℕ) : ℕ × ℕ :=
  if x < r + 1 then (a, x) else if x < 2 * r + 2 then (b, x - (r + 1)) else if x = 2 * r + 2 then (c, 0)
  else (d, 0)

/-- **An output map of the shape of `crO r`, `phO r`, encoded.** -/
theorem encPr_o4 (a b c d r : ℕ) (f : Fin (2 * r + 4) → ℕ × ℕ) (hf : ∀ j : Fin (2 * r + 4), f j = o4 a b c d r j) :
    TwinRC.encPr (List.ofFn f) = ((List.range (r + 1)).flatMap fun j : ℕ => [(a : ℤ), (j : ℤ)]) ++
      (((List.range (r + 1)).flatMap fun j : ℕ => [(b : ℤ), (j : ℤ)]) ++ [(c : ℤ), 0, (d : ℤ), 0]) := by
  rw [ofFn_eq_range f (o4 a b c d r) hf]
  obtain ⟨K, hK⟩ : ∃ K, K = r + 1 := ⟨_, rfl⟩
  rw [show 2 * r + 4 = K + (K + 2) by omega, ← hK, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, encPr_append]
  congr 1
  · rw [List.map_congr_left (g := fun x : ℕ => (a, x)) (fun x hx => by
      have := List.mem_range.1 hx
      simp only [o4]
      rw [ite_eq_left (by omega)])]
    simp [TwinRC.encPr, List.flatMap_map]
  · congr 1
    · rw [List.map_congr_left (g := fun x : ℕ => (b, x)) (fun x hx => by
        have := List.mem_range.1 hx
        simp only [o4, Function.comp_apply]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1
        omega)]
      simp [TwinRC.encPr, List.flatMap_map]
    · rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil, Function.comp_apply, o4]
      split_ifs <;> first | (exfalso; omega) | simp [TwinRC.encPr]

theorem crO_o4 (r : ℕ) (j : Fin (2 * r + 4)) : crO r j = o4 23 24 25 26 r j := rfl

theorem phO_o4 (r : ℕ) (j : Fin (2 * r + 4)) : PrepGW.phO r j = o4 4 9 6 11 r j := rfl

/-- The writer of an output map of the shape `o4 a b c d r`, over `[r + 1, r + 1]`. -/
def oP (a b c d : ℤ) : LProg :=
  .seq (.loop (.var 0) (outsP [.lit a, .var 2]))
    (.seq (.loop (.var 0) (outsP [.lit b, .var 2])) (outsP [.lit c, .lit 0, .lit d, .lit 0]))

theorem oP_twin (a b c d : ℕ) (ha : a < 32) (hb : b < 32) (hc : c < 32) (hd : d < 32) (K B : ℕ) (hB : 5 ≤ B) :
    IsTwin (oP a b c d) 2 (fun xs _ => xs = [(K : ℤ), (K : ℤ)] ∧ True)
      (fun _ _ => ((List.range K).flatMap fun j : ℕ => [(a : ℤ), (j : ℤ)]) ++
        (((List.range K).flatMap fun j : ℕ => [(b : ℤ), (j : ℤ)]) ++ [(c : ℤ), 0, (d : ℤ), 0]))
      (fun _ => 2 + K * (4 + 2) + (2 + K * (4 + 2) + 8)) (fun _ => B) := by
  have h0 := pairLoop_twin (a : ℤ) (by omega) (v := 0) (by norm_num) [(K : ℤ), (K : ℤ)] rfl K rfl B hB
  have h1 := pairLoop_twin (b : ℤ) (by omega) (v := 0) (by norm_num) [(K : ℤ), (K : ℤ)] rfl K rfl B hB
  have h2 := isTwin_outs (k := 2) (pre := fun xs _ => xs = [(K : ℤ), (K : ℤ)] ∧ True) (B := fun _ => B)
    [.lit (c : ℤ), .lit 0, .lit (d : ℤ), .lit 0] (atoms_ws (by simp [Atom.wsb]))
    (fun _ Z hZ => atoms_lit (by simp [Atom.litb]; omega) Z (le_trans hB hZ))
  have h12 := h1.seq h2 (fun xs m _ hp => hp)
  have h012 := h0.seq h12 (fun xs m _ hp => hp)
  refine h012.mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  intro xs m _ _
  rfl

theorem crO_ok (q r : ℕ) (j : Fin (2 * r + 4)) :
    (crO r j).1 < 1 + (crProg q r).length ∧ (crO r j).2 < crWd q r := by
  have hj := j.2
  rw [crO_o4]
  unfold o4
  simp only [show (crProg q r).length = 26 from rfl, crWd]
  split_ifs <;> simp <;> omega

theorem phO_ok (r : ℕ) (j : Fin (2 * r + 4)) :
    (PrepGW.phO r j).1 < 2 + (PrepGW.phProg r).length ∧ (PrepGW.phO r j).2 < r + 4 := by
  have hj := j.2
  rw [phO_o4]
  unfold o4
  simp only [show (PrepGW.phProg r).length = 10 from rfl]
  split_ifs <;> simp <;> omega

end TW20

end GenA2

end RS

end Refined

end LinearQuerySynthesis
