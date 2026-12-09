/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenParC

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the radices of the address

The radices of the registers of the refined oracle (`Dig.regRads`), from which the address decoder of
the first stage divides, and the number of register values `PrmB.cRTop` (their product).

* `scrD_rads`, `termD_rads`, `encD_rads`, `gridD_rads`: the radices in closed form.
* `gridRadsC`, `encRadsC`, `regRadsC`: their counted construction (`_val`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace Dig

open DigE

theorem card_fun_zmod2 (K : ℕ) : Enum.card (Fin K → ZMod 2) = 2 ^ K := by
  rw [← Enum.card_eq]; simp

theorem scrD_rads (K₁ KW Q : ℕ) : (scrD K₁ KW Q).rads = [2, Q, 2 ^ K₁, 2 ^ KW, 2 ^ K₁] := by
  simp [scrD, DigE.pair, DigE.atom, Enum.card_bool, Enum.card_fin, card_fun_zmod2]

theorem termD_rads (L K₁ KW Q d : ℕ) : (termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d).rads =
    [2, Q, 2 ^ K₁, 2 ^ KW, 2 ^ K₁, 2, 2, d, d + L] := by
  simp [termD, scrD, DigE.pair, DigE.atom, Enum.card_bool, Enum.card_fin, card_fun_zmod2, Enum.card_sum]

theorem encD_rads (L m K₁ KW Q k s : ℕ) : (encD L m K₁ KW Q k s).rads =
    [2, 2, Q, 2 ^ K₁, 2 ^ KW, 2 ^ K₁, 2, Q, 2 ^ K₁, 2 ^ KW, 2 ^ K₁, 2, k, L + 1] ++ (gridD L m).rads ++
      [k + s + L] := by
  simp [encD, scrD, DigE.pair, DigE.atom, Enum.card_bool, Enum.card_fin, card_fun_zmod2, Enum.card_sum]

universe u

theorem piDep_rads (F : ℕ → List ℕ) : ∀ (L : ℕ) (β : Fin L → Type u) [∀ i, Enum (β i)]
    (D : ∀ i, DigE (β i)), (∀ i : Fin L, (D i).rads = F i) →
      (piDep L β D).rads = ((List.range L).reverse.map F).flatten := by
  intro L
  induction L generalizing F with
  | zero => intro β _ D _; rfl
  | succ L ih =>
    intro β _ D hD
    show (piDep L (fun i => β i.succ) (fun i => D i.succ)).rads ++ (D 0).rads = _
    rw [ih (fun i => F (i + 1)) (fun i => β i.succ) (fun i => D i.succ) (fun i => hD i.succ), hD 0,
      List.range_succ_eq_map, List.reverse_cons, List.map_append, List.flatten_append, ← List.map_reverse,
      List.map_map]
    simp [Function.comp_def]

theorem gridD_rads (L m : ℕ) : (gridD L m).rads =
    ((List.range L).reverse.map fun u => List.replicate m (2 ^ eu L (u + 1))).flatten ++ [2 ^ estar L] := by
  have h : (gridD L m).rads = (DigE.piDep L (fun u => Fin m → ZMod (2 ^ eu L (u + 1)))
      (fun u => DigE.piDep m (fun _ => ZMod (2 ^ eu L (u + 1))) (fun _ => DigE.atom _))).rads ++
        [2 ^ estar L] := by
    simp [gridD, DigE.pair, DigE.atom, Enum.card_zmod]
  rw [h, piDep_rads (fun u => List.replicate m (2 ^ eu L (u + 1)))]
  intro u
  rw [piDep_rads (fun _ => [2 ^ eu L ((u : ℕ) + 1)]) m _ _ (fun _ => by simp [DigE.atom, Enum.card_zmod])]
  simp [List.flatten_replicate_singleton]

theorem regRads_eq (L m K₁ KW Q d₀ : ℕ) (s : ℕ → ℕ) : ∀ J, regRads L m K₁ KW Q d₀ s J =
    (termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d₀).rads ++
      ((List.range J).map fun i => (encD L m K₁ KW Q (dimR d₀ s i) (s (i + 1))).rads).flatten
  | 0 => by simp [regRads]
  | J + 1 => by
    rw [regRads, regRads_eq L m K₁ KW Q d₀ s J, List.range_succ, List.map_append, List.flatten_append]
    simp

end Dig

end Refined

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-! ### The small numbers -/

/-- **The small numbers** of the radices, the word length and the field: `L`, `m`, `K₁`, `K_W`, `Q`,
`2^{K₁}`, `2^{K_W}`, `W_h`, `e_*`, `1 + L m`, `2^n`. -/
aeL_def smallE (n p : ℕ) : ([n, p, J n]) ↦
  [L n p, fieldDeg n, K₁ n p, KW n p, Q n p, 2 ^ K₁ n p, 2 ^ KW n p, Bin.PrmB.Wh n p, estar (L n p),
    1 + L n p * fieldDeg n, 2 ^ n]

theorem smallE_ops : opsL smallE = 341 := by decide
theorem smallE_wf : wfL 1 ca0 smallE = true := by decide
theorem smallE_mx : mxL ca0 smallE ≤ 833 := by decide

/-! ### The radices -/

/-- The grid radices of row `u` from the top: `m` digits of radix `2^{eu L (L - u)}`. -/
def gridRowC (L m u : ℕ) : Cnt (List ℕ) := do
  let j ← subN L u
  let q ← divN L j
  let e ← sizeC q
  let e1 ← subN e 1
  let e2 ← addN e1 1
  let x ← pw2C e2
  repC m x

theorem gridRowC_val (L m u : ℕ) : (gridRowC L m u).val = List.replicate m (2 ^ eu L (L - u)) := by
  simp only [gridRowC, val_bind, subN_val, divN_val, sizeC_val, addN_val, pw2C_val, repC_val, eu,
    GenS.FieldC.log2_eq_size_sub_one, Nat.add_comm _ 1]

/-- **The grid radices**, counted. -/
def gridRadsC (L m : ℕ) : Cnt (List ℕ) := do
  let rs ← mapC (gridRowC L m) 0 L
  let L2 ← addN L L
  let L21 ← addN L2 1
  let es ← clogC L21
  let y ← pw2C es
  pure (rs.flatten ++ [y])

theorem map_range_rev (L : ℕ) (F : ℕ → List ℕ) :
    (List.range L).map (fun u => F (L - 1 - u)) = (List.range L).reverse.map F := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]

theorem gridRadsC_val (L m : ℕ) : (gridRadsC L m).val = (Dig.gridD L m).rads := by
  rw [Dig.gridD_rads, ← map_range_rev]
  simp only [gridRadsC, val_bind, val_pure, mapC_val0, gridRowC_val, addN_val, clogC_val, pw2C_val]
  have e1 : (List.range L).map (fun j => List.replicate m (2 ^ eu L (L - j))) =
      (List.range L).map (fun u => List.replicate m (2 ^ eu L (L - 1 - u + 1))) :=
    List.map_congr_left fun u hu => by
      rw [List.mem_range] at hu
      rw [show L - 1 - u + 1 = L - u by omega]
  rw [e1]
  unfold estar
  rw [two_mul]

/-- The radices of an encoder register, counted (`a = 2^{K₁}`, `b = 2^{K_W}`, `G` the grid radices). -/
def encRadsC (L Q a b k s : ℕ) (G : List ℕ) : Cnt (List ℕ) := do
  let L1 ← addN L 1
  let ks ← addN k s
  let ksL ← addN ks L
  pure ([2, 2, Q, a, b, a, 2, Q, a, b, a, 2, k, L1] ++ G ++ [ksL])

theorem encRadsC_val (L m K₁ KW Q k s : ℕ) :
    (encRadsC L Q (2 ^ K₁) (2 ^ KW) k s (Dig.gridD L m).rads).val = (Dig.encD L m K₁ KW Q k s).rads := by
  rw [Dig.encD_rads]
  simp only [encRadsC, val_bind, addN_val, val_pure]

/-- The radices of the terminal register, counted. -/
def termRadsC (L Q a b d : ℕ) : Cnt (List ℕ) := do
  let dL ← addN d L
  pure [2, Q, a, b, a, 2, 2, d, dL]

theorem termRadsC_val (L K₁ KW Q d : ℕ) :
    (termRadsC L Q (2 ^ K₁) (2 ^ KW) d).val = (Dig.termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d).rads := by
  rw [Dig.termD_rads]
  simp only [termRadsC, val_bind, addN_val, val_pure]

/-- **The register radices of the levels `0, …, J`**, counted, from the dimensions `dL` and the sizes `sL`. -/
def regRadsC (L Q a b d₀ J : ℕ) (G sL dL : List ℕ) : Cnt (List ℕ) := do
  let t ← termRadsC L Q a b d₀
  let es ← mapC (fun i => encRadsC L Q a b (dL.getD i 0) (sL.getD (i + 1) 0) G) 0 J
  pure (t ++ es.flatten)

theorem regRadsC_val {L m K₁ KW Q d₀ J : ℕ} {s : ℕ → ℕ} {sL dL : List ℕ}
    (hd : ∀ i < J, dL.getD i 0 = dimR d₀ s i) (hs : ∀ i < J, sL.getD (i + 1) 0 = s (i + 1)) :
    (regRadsC L Q (2 ^ K₁) (2 ^ KW) d₀ J (Dig.gridD L m).rads sL dL).val =
      Dig.regRads L m K₁ KW Q d₀ s J := by
  rw [Dig.regRads_eq]
  simp only [regRadsC, val_bind, val_pure, termRadsC_val, mapC_val0]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [hd i hi, hs i hi, encRadsC_val]

/-- The product of a list, counted. -/
def prodC : List ℕ → Cnt ℕ
  | [] => pure 1
  | x :: xs => do
    let y ← prodC xs
    mulN x y

theorem prodC_val : ∀ xs : List ℕ, (prodC xs).val = xs.prod
  | [] => rfl
  | x :: xs => by simp only [prodC, val_bind, mulN_val, prodC_val xs, List.prod_cons]

/-- **The radices of the address and the number of register values**, counted, from the schedule (`J`, `d₀`, the
sizes `sL` and the dimensions `dL`) and the small numbers `sm`. -/
def radsC (J d₀ : ℕ) (sL dL sm : List ℕ) : Cnt (List ℕ × ℕ) := do
  let G ← gridRadsC (sm.getD 0 0) (sm.getD 1 0)
  let R ← regRadsC (sm.getD 0 0) (sm.getD 4 0) (sm.getD 5 0) (sm.getD 6 0) d₀ J G sL dL
  let c ← prodC R
  let J1 ← addN J 1
  pure (R ++ [sm.getD 10 0, 8, J1], c)

variable (n p : ℕ)

/-- The small numbers. -/
abbrev sms : List ℕ := smallE.map (AE.eval [n, p, J n])

theorem radsC_val : (radsC (J n) (d₀ n) (sLs n) (dLs n) (sms n p)).val =
    (AddrP.rads n p, Bin.PrmB.cRTop n p) := by
  have hd : ∀ i < J n, (dLs n).getD i 0 = dimR (d₀ n) (s n) i := fun i hi => by
    rw [dLs, getD_map_range _ _ (by omega)]
  have hs : ∀ i < J n, (sLs n).getD (i + 1) 0 = s n (i + 1) := fun i hi => by
    rw [sLs, getD_map_range _ _ (by omega)]
  have hR := regRadsC_val (L := L n p) (m := fieldDeg n) (K₁ := K₁ n p) (KW := KW n p) (Q := Q n p)
    (sL := sLs n) (dL := dLs n) hd hs
  simp only [sms, smallE_val, radsC, val_bind, val_pure, List.getD_cons_zero, List.getD_cons_succ,
    gridRadsC_val, hR, prodC_val, addN_val, Dig.regRads_prod]
  rfl

end PrmC

end Gen

end LinearQuerySynthesis
