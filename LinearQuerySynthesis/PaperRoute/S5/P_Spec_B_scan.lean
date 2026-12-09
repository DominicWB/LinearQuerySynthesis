/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Block B (memory scan) of Theorem F.1: `Spec_B_scan`

"Load the original column `C_j` and the transformed column
`Ā_{:,j}` once by scanning the `k` possible indices. For each possible index, compute a flag
testing equality with `j`. For every stored bit equal to one, apply a CNOT from the equality flag
to that bit's destination in the output register. A stored zero requires no gate. Then uncompute
the flag."

The proof follows that sentence. Every gate of the instantiated scan is `X`, CNOT or Toffoli
(`isCl_scanCol`), so by `eval_mul_basisCols` it suffices to run the scan on the clean basis
states `mkState λ (binCode m j) a f 0 0` of `J0` (`clRun`):

* `clRun_mcx`: the Toffoli ladder flips its target exactly when every control is one and
  returns its clean ancillas to zero; `clRun_eqFlag`, `clRun_eqF`: the equality flag
  `X^{c̄} · mcx · X^{c̄}` XORs `[reg = c]` into `anc 0` and restores the register.
* `clRun_fan`: the memory-controlled CNOTs instantiate to a CNOT for every stored bit one, which
  XORs the flag into that bit's destination (distinct destinations, `nodup_wordBits`,
  `nodup_labels`; every output label is scanned, `mem_labels'`).
* `clRun_scanBlock`: one index `j₀` XORs `[j = j₀] · (C_{j₀}, Ā_{:,j₀})` into the zero registers
  and returns the flag to zero; `clRun_scanList`: over the `k` distinct indices the flag fires for
  `j₀ = j` only (`binCode_injective`, `j, j₀ < k ≤ 2^m`), which gives the states `Js`.

Hypotheses: none beyond `k ≤ 2^m` of the interface.
-/

namespace LinearQuerySynthesis

namespace Sec6

namespace Col

open Matrix Gates

namespace BScan

/-! ### Classical runs of the reversible building blocks -/

section Generic

variable {W : Type*} [DecidableEq W]

theorem clRun_nil' (y : W → Bool) : clRun ([] : Circ W) y = y := rfl

theorem clRun_cons' (g : Gate W) (c : Circ W) (y : W → Bool) :
    clRun (g :: c) y = clRun c (clFun g y) := rfl

theorem all_update_of_not_mem {cs : List W} {a : W} (h : a ∉ cs) (y : W → Bool) (v : Bool) :
    cs.all (Function.update y a v) = cs.all y := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, List.all_cons,
      Function.update_of_ne (by rintro rfl; exact h List.mem_cons_self),
      ih (fun hm => h (List.mem_cons_of_mem _ hm))]

/-- **The Toffoli ladder**: `mcx cs t as` flips `t` exactly when every control is one, and
returns its clean ancillas to zero. -/
theorem clRun_mcx (cs : List W) (t : W) (as : List W) (y : W → Bool)
    (hlen : cs.length ≤ as.length + 1) (htc : t ∉ cs) (hnd : as.Nodup)
    (has : ∀ a ∈ as, y a = false ∧ a ∉ cs ∧ a ≠ t) :
    clRun (mcx cs t as) y = Function.update y t (xor (y t) (cs.all y)) := by
  induction as generalizing cs y with
  | nil =>
    match cs, hlen with
    | [], _ =>
      funext w
      simp [mcx, clRun, clFun]
    | [c], _ =>
      funext w
      simp [mcx, clRun, clFun, Gate.cnotFun]
  | cons a as ih =>
    match cs, hlen with
    | [], _ =>
      funext w
      simp [mcx, clRun, clFun]
    | [c], _ =>
      funext w
      simp [mcx, clRun, clFun, Gate.cnotFun]
    | c₁ :: c₂ :: cs, hlen =>
      obtain ⟨hya, hacs, hat⟩ := has a List.mem_cons_self
      obtain ⟨haas, hnd'⟩ := List.nodup_cons.1 hnd
      simp only [List.mem_cons, not_or] at hacs htc
      obtain ⟨hac₁, hac₂, hacs⟩ := hacs
      obtain ⟨htc₁, htc₂, htcs⟩ := htc
      have h1 : clFun (Gate.CCX c₁ c₂ a) y = Function.update y a (xor (y a) (y c₁ && y c₂)) := rfl
      show clRun (Gate.CCX c₁ c₂ a :: (mcx (a :: cs) t as ++ [Gate.CCX c₁ c₂ a])) y = _
      rw [clRun_cons', clRun_append, h1, ih (a :: cs) _ (by simp at hlen ⊢; omega)
        (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hat, htcs⟩) hnd']
      · rw [List.all_cons, all_update_of_not_mem hacs]
        funext w
        simp only [clRun, clFun, Gate.ccxFun, Function.update_apply]
        by_cases hwa : w = a
        · subst hwa
          simp [hat, Ne.symm hac₁, Ne.symm hac₂, Ne.symm htc₁, Ne.symm htc₂, hya]
        · by_cases hwt : w = t
          · subst hwt
            simp [hwa, hya, Bool.and_assoc]
          · simp [hwa, hwt]
      · intro a' ha'
        obtain ⟨hya', ha'cs, ha't⟩ := has a' (List.mem_cons_of_mem _ ha')
        simp only [List.mem_cons, not_or] at ha'cs
        have ha'a : a' ≠ a := fun e => haas (e ▸ ha')
        refine ⟨by rw [Function.update_of_ne ha'a]; exact hya', ?_, ha't⟩
        simp only [List.mem_cons, not_or]
        exact ⟨ha'a, ha'cs.2.2⟩

/-- The `X` gates of `xIfZero` over a list of distinct positions: each wire `reg i` with
`c i = 0` is flipped once. -/
theorem clRun_filterMapX {m : ℕ} (reg : Fin m → W) (hreg : Function.Injective reg)
    (c : Fin m → Bool) : ∀ (L : List (Fin m)), L.Nodup → ∀ y : W → Bool,
    clRun (L.filterMap fun i => if c i then none else some (Gate.X (reg i))) y =
      fun w => xor (y w) (decide (∃ i ∈ L, reg i = w ∧ c i = false))
  | [], _, y => by funext w; simp [clRun]
  | i :: L, hL, y => by
    obtain ⟨hiL, hL⟩ := List.nodup_cons.1 hL
    rw [List.filterMap_cons]
    cases hci : c i
    · simp only [Bool.false_eq_true, ite_false]
      rw [clRun_cons', clRun_filterMapX reg hreg c L hL]
      funext w
      simp only [clFun, Function.update_apply]
      by_cases hw : w = reg i
      · subst hw
        have hex : ¬ ∃ i' ∈ L, reg i' = reg i ∧ c i' = false :=
          fun ⟨i', hi', he, _⟩ => hiL (hreg he ▸ hi')
        simp [hex, hci]
      · simp [hw, Ne.symm hw]
    · simp only [ite_true]
      rw [clRun_filterMapX reg hreg c L hL]
      funext w
      simp [hci]

/-- **`xIfZero`**: every wire `reg i` with `c i = 0` is flipped. -/
theorem clRun_xIfZero {m : ℕ} (reg : Fin m → W) (hreg : Function.Injective reg)
    (c : Fin m → Bool) (y : W → Bool) :
    clRun (xIfZero reg c) y = fun w => xor (y w) (decide (∃ i, reg i = w ∧ c i = false)) := by
  rw [xIfZero, clRun_filterMapX reg hreg c _ (List.nodup_finRange m)]
  simp only [List.mem_finRange, true_and]

/-- **The equality flag**: `eqFlag reg c e anc` XORs `[reg = c]` into `e`, and
restores the register and the clean ancillas. -/
theorem clRun_eqFlag {m : ℕ} (reg : Fin m → W) (hreg : Function.Injective reg)
    (c : Fin m → Bool) (e : W) (anc : List W) (y : W → Bool) (hre : ∀ i, reg i ≠ e)
    (hnd : anc.Nodup) (hlen : m ≤ anc.length + 1)
    (hanc : ∀ a ∈ anc, y a = false ∧ (∀ i, reg i ≠ a) ∧ a ≠ e) :
    clRun (eqFlag reg c e anc) y =
      Function.update y e (xor (y e) (decide (∀ i, y (reg i) = c i))) := by
  have hM : ∀ i, decide (∃ i', reg i' = reg i ∧ c i' = false) = !c i := by
    intro i
    simp only [hreg.eq_iff, exists_eq_left]
    cases c i <;> rfl
  have hMe : decide (∃ i, reg i = e ∧ c i = false) = false := by
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    exact fun i h => absurd h (hre i)
  have htc : e ∉ List.ofFn reg := by
    simp only [List.mem_ofFn, not_exists]
    exact hre
  have has : ∀ a ∈ anc, clRun (xIfZero reg c) y a = false ∧ a ∉ List.ofFn reg ∧ a ≠ e := by
    intro a ha
    obtain ⟨hya, hra, hae⟩ := hanc a ha
    refine ⟨?_, ?_, hae⟩
    · have : decide (∃ i, reg i = a ∧ c i = false) = false := by
        simp only [decide_eq_false_iff_not, not_exists, not_and]
        exact fun i h => absurd h (hra i)
      rw [clRun_xIfZero reg hreg]
      simp only [hya, this, Bool.xor_false]
    · simp only [List.mem_ofFn, not_exists]
      exact hra
  rw [eqFlag, clRun_append, clRun_append,
    clRun_mcx _ _ _ _ (by simpa using hlen) htc hnd has, clRun_xIfZero reg hreg,
    clRun_xIfZero reg hreg]
  · have hall : (List.ofFn reg).all
        (fun w => xor (y w) (decide (∃ i, reg i = w ∧ c i = false))) =
        decide (∀ i, y (reg i) = c i) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
      simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, hM]
      refine forall_congr' fun i => ?_
      cases y (reg i) <;> cases c i <;> simp
    funext w
    by_cases hw : w = e
    · subst hw
      simp only [Function.update_self, hMe, Bool.xor_false, hall]
    · simp only [Function.update_of_ne hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- **A fan of CNOTs** from one control `e` onto distinct targets, each present when its bit is
one: every target with bit one is XORed with `e`. -/
theorem clRun_fan {α : Type*} (tgt : α → W) (htgt : Function.Injective tgt) (bit : α → Bool)
    (e : W) (he : ∀ x, tgt x ≠ e) : ∀ (L : List α), L.Nodup → ∀ y : W → Bool,
    clRun (L.flatMap fun x => if bit x then [Gate.CNOT e (tgt x)] else []) y =
      fun w => xor (y w) (y e && decide (∃ x ∈ L, tgt x = w ∧ bit x = true))
  | [], _, y => by funext w; simp [clRun]
  | x :: L, hL, y => by
    obtain ⟨hxL, hL⟩ := List.nodup_cons.1 hL
    rw [List.flatMap_cons, clRun_append]
    cases hbx : bit x
    · simp only [Bool.false_eq_true, ite_false]
      rw [clRun_nil', clRun_fan tgt htgt bit e he L hL]
      funext w
      simp [hbx]
    · simp only [ite_true]
      rw [clRun_cons', clRun_nil', clRun_fan tgt htgt bit e he L hL]
      have hye : clFun (Gate.CNOT e (tgt x)) y e = y e := by
        simp only [clFun, Gate.cnotFun]
        exact Function.update_of_ne (Ne.symm (he x)) _ _
      funext w
      rw [hye]
      simp only [clFun, Gate.cnotFun, Function.update_apply]
      by_cases hw : w = tgt x
      · subst hw
        have hex : ¬ ∃ x' ∈ L, tgt x' = tgt x ∧ bit x' = true :=
          fun ⟨x', hx', he', _⟩ => hxL (htgt he' ▸ hx')
        simp [hex, hbx]
      · simp [hw, Ne.symm hw]

/-! ### The building blocks are classical -/

omit [DecidableEq W] in
theorem isCl_mcx : ∀ (cs : List W) (t : W) (as : List W), ∀ g ∈ mcx cs t as, IsCl g
  | [], t, _ => by
    intro g hg
    simp only [mcx, List.mem_singleton] at hg
    subst hg; trivial
  | [c], t, _ => by
    intro g hg
    simp only [mcx, List.mem_singleton] at hg
    subst hg; trivial
  | c₁ :: c₂ :: cs, t, a :: as => by
    intro g hg
    simp only [mcx, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | hg | rfl
    · trivial
    · exact isCl_mcx (a :: cs) t as g hg
    · trivial
  | _ :: _ :: _, _, [] => by
    intro g hg
    simp [mcx] at hg

omit [DecidableEq W] in
theorem isCl_xIfZero {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) :
    ∀ g ∈ xIfZero reg c, IsCl g := by
  intro g hg
  simp only [xIfZero, List.mem_filterMap] at hg
  obtain ⟨i, _, hi⟩ := hg
  split at hi
  · exact absurd hi (by simp)
  · simp only [Option.some.injEq] at hi
    subst hi; trivial

omit [DecidableEq W] in
theorem isCl_eqFlag {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) (e : W) (anc : List W) :
    ∀ g ∈ eqFlag reg c e anc, IsCl g := by
  intro g hg
  simp only [eqFlag, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact isCl_xIfZero reg c g hg
  · exact isCl_mcx _ _ _ g hg
  · exact isCl_xIfZero reg c g hg

/-- Corollary of `clRun_fan`: a target with its bit. -/
theorem clRun_fan_tgt {α : Type*} (tgt : α → W) (htgt : Function.Injective tgt)
    (bit : α → Bool) (e : W) (he : ∀ x, tgt x ≠ e) (L : List α) (hL : L.Nodup)
    (y : W → Bool) {x : α} (hx : x ∈ L) :
    clRun (L.flatMap fun x => if bit x then [Gate.CNOT e (tgt x)] else []) y (tgt x) =
      xor (y (tgt x)) (y e && bit x) := by
  rw [clRun_fan tgt htgt bit e he L hL]
  have : (∃ x' ∈ L, tgt x' = tgt x ∧ bit x' = true) ↔ bit x = true :=
    ⟨fun ⟨_, _, he', hb⟩ => htgt he' ▸ hb, fun hb => ⟨x, hx, rfl, hb⟩⟩
  simp only [decide_eq_decide.2 this, Bool.decide_eq_true]

/-- Corollary of `clRun_fan`: a wire that is no target. -/
theorem clRun_fan_off {α : Type*} (tgt : α → W) (htgt : Function.Injective tgt)
    (bit : α → Bool) (e : W) (he : ∀ x, tgt x ≠ e) (L : List α) (hL : L.Nodup)
    (y : W → Bool) {w : W} (hw : ∀ x, tgt x ≠ w) :
    clRun (L.flatMap fun x => if bit x then [Gate.CNOT e (tgt x)] else []) y w = y w := by
  rw [clRun_fan tgt htgt bit e he L hL]
  have : ¬ ∃ x' ∈ L, tgt x' = w ∧ bit x' = true := fun ⟨x', _, he', _⟩ => hw x' he'
  simp only [decide_eq_false this, Bool.and_false, Bool.xor_false]

omit [DecidableEq W] in
theorem isCl_fan {α : Type*} (tgt : α → W) (bit : α → Bool) (e : W) (L : List α) :
    ∀ g ∈ L.flatMap (fun x => if bit x then [Gate.CNOT e (tgt x)] else []), IsCl g := by
  intro g hg
  simp only [List.mem_flatMap] at hg
  obtain ⟨x, _, hx⟩ := hg
  split at hx
  · simp only [List.mem_singleton] at hx
    subst hx; trivial
  · simp at hx

end Generic

/-! ### Lists, templates -/

section Lists

theorem flatMap_flatMap_product {α β γ : Type*} (L₁ : List α) (L₂ : List β)
    (G : α → β → List γ) :
    (L₁.flatMap fun x => L₂.flatMap fun y => G x y) = (L₁ ×ˢ L₂).flatMap fun p => G p.1 p.2 := by
  show _ = (L₁.flatMap fun a => L₂.map (Prod.mk a)).flatMap _
  rw [List.flatMap_assoc]
  simp [List.flatMap_map]

theorem inst_flatMap' {α W M : Type*} (L : List α) (F : α → MCirc W M) (mem : M → Bool) :
    MCirc.inst (L.flatMap F) mem = L.flatMap fun x => (F x).inst mem := by
  simp only [MCirc.inst, List.flatMap_assoc]

theorem inst_map' {α W M : Type*} (L : List α) (F : α → MGate W M) (mem : M → Bool) :
    MCirc.inst (L.map F) mem = L.flatMap fun x => (F x).inst mem := by
  simp only [MCirc.inst, List.flatMap_map]

theorem nodup_wordBits (n : ℕ) : (wordBits n).Nodup := by
  rw [wordBits, List.nodup_append]
  refine ⟨(List.nodup_finRange n).map fun i j h => by simpa using h,
    (List.nodup_finRange n).map fun i j h => by simpa using h, ?_⟩
  intro x hx y hy
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, rfl⟩ := hy
  simp

theorem mem_wordBits (n : ℕ) (c : CWord n) : c ∈ wordBits n := by
  obtain ⟨b, i⟩ := c
  cases b <;> simp [wordBits]

theorem nodup_labels (m : ℕ) : (labels m).Nodup := by
  rw [labels]
  simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap,
    List.map_coe_finRange_eq_range]
  exact List.Nodup.map_on (fun u hu v hv h =>
    binCode_injective (List.mem_range.1 hu) (List.mem_range.1 hv) h) List.nodup_range

theorem mem_labels' (m : ℕ) (a : Fin m → Bool) : a ∈ labels m := by
  have hcard : (labels m).toFinset.card = Fintype.card (Fin m → Bool) := by
    rw [List.toFinset_card_of_nodup (nodup_labels m), length_labels]
    simp
  rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]
  exact Finset.mem_univ a

end Lists

/-! ### The scan on the wires of the template -/

section Scan

variable {b k s h m P t wM wR wP : ℕ}

theorem wJ_injective : Function.Injective (wJ : Fin m → Wire b s h m P t wM wR wP) :=
  fun i j hij => by simpa [wJ] using hij

theorem wJ_ne_wAnc (i : Fin m) (u : Fin (m + 1)) :
    (wJ i : Wire b s h m P t wM wR wP) ≠ wAnc u := by
  simp [wJ, wAnc, wk]

theorem wWd_ne_wAnc (r : WordReg s h m t) (c : CWord (wl P)) (u : Fin (m + 1)) :
    (wWd r c : Wire b s h m P t wM wR wP) ≠ wAnc u := by
  simp [wWd, wAnc, wk]

theorem wWd_ne_wJ (r : WordReg s h m t) (c : CWord (wl P)) (i : Fin m) :
    (wWd r c : Wire b s h m P t wM wR wP) ≠ wJ i := by
  simp [wWd, wJ, wk]

theorem wWd_inj {r r' : WordReg s h m t} {c c' : CWord (wl P)}
    (e : (wWd r c : Wire b s h m P t wM wR wP) = wWd r' c') : r = r' ∧ c = c' := by
  simpa [wWd, wk] using e

/-- The equality flag of the column index, on a state whose ladder ancillas are clean. -/
theorem clRun_eqF (c : Fin m → Bool) (y : Wire b s h m P t wM wR wP → Bool)
    (hy : ∀ u : Fin m, y (wAnc u.succ) = false) :
    clRun (eqF wJ c) y =
      Function.update y (wAnc 0) (xor (y (wAnc 0)) (decide (∀ i, y (wJ i) = c i))) := by
  refine clRun_eqFlag wJ wJ_injective c (wAnc 0) ancs y (fun i => wJ_ne_wAnc i 0) ?_
    (by simp [ancs]) ?_
  · exact (List.nodup_finRange m).map fun u v e => by simpa [wAnc, wk] using e
  · intro a ha
    simp only [ancs, List.mem_map] at ha
    obtain ⟨u, _, rfl⟩ := ha
    exact ⟨hy u, fun i => wJ_ne_wAnc i _, by simp [wAnc, wk, Fin.succ_ne_zero]⟩

/-- The instantiated scan: for each `j₀ < k`, the equality flag, the CNOT fans onto `C_j` and
`Ā_{:,j}` (one CNOT for every stored bit one), and the flag again. -/
theorem inst_scanCol (mem : ColMem k s h m P → Bool) :
    (scanCol : TM b k s h m P t wM wR wP).inst mem = (List.finRange k).flatMap fun j₀ : Fin k =>
      eqF wJ (binCode m j₀) ++
        ((List.finRange s ×ˢ wordBits (wl P)).flatMap fun p =>
          if mem (mBit (eC p.1 j₀) p.2) then [Gate.CNOT (wAnc 0) (wWd (rCj p.1) p.2)] else []) ++
        ((labels m ×ˢ wordBits (wl P)).flatMap fun p =>
          if mem (mBit (eA p.1 j₀) p.2) then [Gate.CNOT (wAnc 0) (wWd (rAj p.1) p.2)] else []) ++
        eqF wJ (binCode m j₀) := by
  rw [scanCol, inst_flatMap']
  congr 1
  funext j₀
  rw [inst_append', inst_append', inst_append', inst_lift, inst_flatMap', inst_flatMap']
  simp only [inst_map']
  rw [flatMap_flatMap_product, flatMap_flatMap_product]
  rfl

theorem mkState_eq_of_not_wd (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (wd wd' : WordReg s h m t → CWord (wl P) → Bool) (pw : Fin s → CWord (P + 2) → Bool)
    (w : Wire b s h m P t wM wR wP) (hw : ∀ r c, w ≠ wWd r c) :
    mkState l jc a f wd pw w = mkState l jc a f wd' pw w := by
  rcases w with w | w | w | w | w | ⟨r, c⟩ | w | w | w | w
  any_goals rfl
  exact absurd rfl (hw r c)

/-- **One step of the scan**, index `j₀`, on a clean input with column code `jc`: the
equality flag `[jc = j₀]` is computed, CNOTs from it write the stored bits of `C_{j₀}` and
`Ā_{:,j₀}` into their registers, and the flag is uncomputed. -/
theorem clRun_scanBlock (mem : ColMem k s h m P → Bool) (j₀ : Fin k) (l : Fin b → Bool)
    (jc a : Fin m → Bool) (f : Bool) (wd : WordReg s h m t → CWord (wl P) → Bool)
    (pw : Fin s → CWord (P + 2) → Bool) :
    clRun (eqF wJ (binCode m j₀) ++
        ((List.finRange s ×ˢ wordBits (wl P)).flatMap fun p =>
          if mem (mBit (eC p.1 j₀) p.2) then [Gate.CNOT (wAnc 0) (wWd (rCj p.1) p.2)] else []) ++
        ((labels m ×ˢ wordBits (wl P)).flatMap fun p =>
          if mem (mBit (eA p.1 j₀) p.2) then [Gate.CNOT (wAnc 0) (wWd (rAj p.1) p.2)] else []) ++
        eqF wJ (binCode m j₀)) (mkState l jc a f wd pw : Wire b s h m P t wM wR wP → Bool) =
      mkState l jc a f
        (fun r c => xor (wd r c) (decide (jc = binCode m j₀) && scWords mem j₀ r c)) pw := by
  set FC : Circ (Wire b s h m P t wM wR wP) :=
    (List.finRange s ×ˢ wordBits (wl P)).flatMap fun p =>
      if mem (mBit (eC p.1 j₀) p.2) then [Gate.CNOT (wAnc 0) (wWd (rCj p.1) p.2)] else []
    with hFC
  set FA : Circ (Wire b s h m P t wM wR wP) :=
    (labels m ×ˢ wordBits (wl P)).flatMap fun p =>
      if mem (mBit (eA p.1 j₀) p.2) then [Gate.CNOT (wAnc 0) (wWd (rAj p.1) p.2)] else []
    with hFA
  have injC : Function.Injective
      (fun p : Fin s × CWord (wl P) => (wWd (rCj p.1) p.2 : Wire b s h m P t wM wR wP)) := by
    intro p q e
    obtain ⟨h1, h2⟩ := wWd_inj e
    exact Prod.ext (by simpa [rCj] using h1) h2
  have injA : Function.Injective
      (fun p : (Fin m → Bool) × CWord (wl P) =>
        (wWd (rAj p.1) p.2 : Wire b s h m P t wM wR wP)) := by
    intro p q e
    obtain ⟨h1, h2⟩ := wWd_inj e
    exact Prod.ext (by simpa [rAj] using h1) h2
  have ndC : (List.finRange s ×ˢ wordBits (wl P)).Nodup :=
    (List.nodup_finRange s).product (nodup_wordBits _)
  have ndA : (labels m ×ˢ wordBits (wl P)).Nodup :=
    (nodup_labels m).product (nodup_wordBits _)
  have offC : ∀ y w, (∀ p : Fin s × CWord (wl P), wWd (rCj p.1) p.2 ≠ w) →
      clRun FC y w = y w := fun y w hw =>
    clRun_fan_off _ injC _ _ (fun _ => wWd_ne_wAnc _ _ _) _ ndC y hw
  have offA : ∀ y w, (∀ p : (Fin m → Bool) × CWord (wl P), wWd (rAj p.1) p.2 ≠ w) →
      clRun FA y w = y w := fun y w hw =>
    clRun_fan_off _ injA _ _ (fun _ => wWd_ne_wAnc _ _ _) _ ndA y hw
  have tgtC : ∀ y (i : Fin s) (c : CWord (wl P)), clRun FC y (wWd (rCj i) c) =
      xor (y (wWd (rCj i) c)) (y (wAnc 0) && mem (mBit (eC i j₀) c)) := fun y i c =>
    clRun_fan_tgt _ injC (fun p => mem (mBit (eC p.1 j₀) p.2)) _ (fun _ => wWd_ne_wAnc _ _ _) _
      ndC y (x := (i, c)) (List.mem_product.2 ⟨List.mem_finRange i, mem_wordBits _ c⟩)
  have tgtA : ∀ y (a' : Fin m → Bool) (c : CWord (wl P)), clRun FA y (wWd (rAj a') c) =
      xor (y (wWd (rAj a') c)) (y (wAnc 0) && mem (mBit (eA a' j₀) c)) := fun y a' c =>
    clRun_fan_tgt _ injA (fun p => mem (mBit (eA p.1 j₀) p.2)) _ (fun _ => wWd_ne_wAnc _ _ _) _
      ndA y (x := (a', c)) (List.mem_product.2 ⟨mem_labels' m a', mem_wordBits _ c⟩)
  rw [clRun_append, clRun_append, clRun_append, clRun_eqF _ (mkState l jc a f wd pw) fun _ => rfl]
  set y0 : Wire b s h m P t wM wR wP → Bool := mkState l jc a f wd pw with hy0
  set v := decide (jc = binCode m j₀) with hv
  have hv' : decide (∀ i, y0 (wJ i) = binCode m j₀ i) = v :=
    decide_eq_decide.2 funext_iff.symm
  have hy0a : y0 (wAnc 0) = false := rfl
  rw [hv', hy0a, Bool.false_xor]
  set y1 := Function.update y0 (wAnc 0) v with hy1
  have h1o : ∀ w, w ≠ wAnc 0 → y1 w = y0 w := fun w hw => Function.update_of_ne hw _ _
  have h1a : y1 (wAnc 0) = v := Function.update_self _ _ _
  have hoff : ∀ w, (∀ r c, (wWd r c : Wire b s h m P t wM wR wP) ≠ w) →
      clRun FA (clRun FC y1) w = y1 w := fun w hw =>
    (offA _ w fun p => hw _ _).trans (offC _ w fun p => hw _ _)
  have h3a : clRun FA (clRun FC y1) (wAnc 0) = v :=
    (hoff _ fun r c => wWd_ne_wAnc r c 0).trans h1a
  have h3j : ∀ i, clRun FA (clRun FC y1) (wJ i) = y0 (wJ i) := fun i =>
    (hoff _ fun r c => wWd_ne_wJ r c i).trans (h1o _ (wJ_ne_wAnc i 0))
  rw [clRun_eqF _ _ fun u =>
    (hoff _ fun r c => wWd_ne_wAnc r c u.succ).trans (h1o _ (by simp [wAnc, wk, Fin.succ_ne_zero]))]
  rw [h3a]
  simp only [h3j, hv', Bool.xor_self]
  funext w
  by_cases hw0 : w = wAnc 0
  · subst hw0
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne hw0]
    by_cases hwd : ∃ r c, w = wWd r c
    · obtain ⟨r, c, rfl⟩ := hwd
      rcases r with i | a' | r
      · change clRun FA (clRun FC y1) (wWd (rCj i) c) =
          xor (wd (rCj i) c) (v && mem (mBit (eC i j₀) c))
        rw [offA _ _ fun p e => by simpa [rAj, rCj] using (wWd_inj e).1, tgtC, h1a,
          h1o _ (wWd_ne_wAnc _ _ _)]
        rfl
      · change clRun FA (clRun FC y1) (wWd (rAj a') c) =
          xor (wd (rAj a') c) (v && mem (mBit (eA a' j₀) c))
        rw [tgtA, offC _ _ fun p e => by simpa [rAj, rCj] using (wWd_inj e).1,
          offC _ _ fun p => wWd_ne_wAnc _ _ _, h1a, h1o _ (wWd_ne_wAnc _ _ _)]
        rfl
      · change clRun FA (clRun FC y1) (wWd (Sum.inr (Sum.inr r)) c) =
          xor (wd (Sum.inr (Sum.inr r)) c) (v && false)
        rw [offA _ _ fun p e => by simpa [rAj] using (wWd_inj e).1,
          offC _ _ fun p e => by simpa [rCj] using (wWd_inj e).1, h1o _ (wWd_ne_wAnc _ _ _),
          Bool.and_false, Bool.xor_false]
        rfl
    · have hwd' : ∀ r c, w ≠ wWd r c := fun r c e => hwd ⟨r, c, e⟩
      rw [hoff _ fun r c e => hwd' r c e.symm, h1o _ hw0]
      exact mkState_eq_of_not_wd _ _ _ _ _ _ _ _ hwd'

/-- **The scan over a list of distinct indices** on a clean input with column `j`: the flag fires
for `j₀ = j` only (`hcode`), so the registers receive the stored words of column `j` exactly when
`j` is in the list. -/
theorem clRun_scanList (mem : ColMem k s h m P → Bool) (j : Fin k)
    (hcode : ∀ j₀ : Fin k, binCode m j = binCode m j₀ → j = j₀) (l : Fin b → Bool)
    (a : Fin m → Bool) (f : Bool) (pw : Fin s → CWord (P + 2) → Bool) :
    ∀ (L : List (Fin k)), L.Nodup → ∀ wd : WordReg s h m t → CWord (wl P) → Bool,
    clRun (L.flatMap fun j₀ : Fin k =>
      eqF wJ (binCode m j₀) ++
        ((List.finRange s ×ˢ wordBits (wl P)).flatMap fun p =>
          if mem (mBit (eC p.1 j₀) p.2) then [Gate.CNOT (wAnc 0) (wWd (rCj p.1) p.2)] else []) ++
        ((labels m ×ˢ wordBits (wl P)).flatMap fun p =>
          if mem (mBit (eA p.1 j₀) p.2) then [Gate.CNOT (wAnc 0) (wWd (rAj p.1) p.2)] else []) ++
        eqF wJ (binCode m j₀))
      (mkState l (binCode m j) a f wd pw : Wire b s h m P t wM wR wP → Bool) =
    mkState l (binCode m j) a f (fun r c => xor (wd r c) (decide (j ∈ L) && scWords mem j r c)) pw
  | [], _, wd => by
    simp only [List.flatMap_nil, List.not_mem_nil, decide_false, Bool.false_and, Bool.xor_false]
    rfl
  | j₀ :: L, hL, wd => by
    obtain ⟨hj₀L, hL⟩ := List.nodup_cons.1 hL
    rw [List.flatMap_cons, clRun_append, clRun_scanBlock, clRun_scanList mem j hcode l a f pw L hL]
    congr 1
    funext r c
    by_cases hj : j = j₀
    · subst hj
      simp [hj₀L]
    · have : decide (binCode m j = binCode m j₀) = false :=
        decide_eq_false fun e => hj (hcode _ e)
      simp [this, hj]

theorem isCl_scanCol (mem : ColMem k s h m P → Bool) :
    ∀ g ∈ (scanCol : TM b k s h m P t wM wR wP).inst mem, IsCl g := by
  rw [inst_scanCol]
  intro g hg
  rw [List.mem_flatMap] at hg
  obtain ⟨j₀, _, hg⟩ := hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact isCl_eqFlag _ _ _ _ g hg
  · exact isCl_fan _ _ _ _ g hg
  · exact isCl_fan _ _ _ _ g hg
  · exact isCl_eqFlag _ _ _ _ g hg

end Scan

end BScan

open BScan in
/-- **Block B (memory scan)**: on every clean input `|λ, j, a, f, 0⟩` with `j < k ≤ 2^m`
the scan loads the stored `C_j` and `Ā_{:,j}` and returns the equality flag and the ladder
ancillas to zero. Every gate is classical (`X`, CNOT, Toffoli), so the circuit maps the basis
columns of `J0` to basis columns, and the run is computed index by index (`clRun_scanList`). -/
theorem Spec_B_scan_holds : Spec_B_scan := by
  intro b k s h m P t wM wR wP mem hk
  have hJ0 : (J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) =
      basisCols (fun p : Sm b k m => mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2
        (fun _ => zw _) (fun _ => zeros _)) := rfl
  have hJs : (Js mem : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) =
      basisCols (fun p : Sm b k m => mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2
        (scWords mem p.1.2) (fun _ => zeros _)) := rfl
  rw [hJ0, hJs, eval_mul_basisCols (isCl_scanCol mem)]
  congr 1
  funext p
  have hcode : ∀ j₀ : Fin k, binCode m p.1.2 = binCode m j₀ → p.1.2 = j₀ := fun j₀ e =>
    Fin.ext (binCode_injective (p.1.2.2.trans_le hk) (j₀.2.trans_le hk) e)
  rw [inst_scanCol, clRun_scanList mem p.1.2 hcode _ _ _ _ _ (List.nodup_finRange k)]
  congr 1
  funext r c
  simp only [List.mem_finRange, decide_true, Bool.true_and]
  exact Bool.false_xor _

end Col

end Sec6

end LinearQuerySynthesis
