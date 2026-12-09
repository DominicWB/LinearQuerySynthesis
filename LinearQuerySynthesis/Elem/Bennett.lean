/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Rev
import LinearQuerySynthesis.SLCircuit

/-!
# Straight-line Boolean circuits as reversible circuits (Bennett's construction)

A straight-line circuit of `SLCircuit.lean` (gate `j` writes wire `k + j`, reading earlier wires)
runs reversibly on qubit wires: its wire `n` is the qubit `pos n`, the inputs `n < k` hold the
input bits and the gate wires `k ≤ n < k + |gs|` start at `0`.

* `gateRC`, `fwdRC`: one gate (`X`, CNOT or Toffoli into its clean wire), and the whole list.
  **`fwdRC_spec`**: on clean gate wires, the forward circuit writes `run` of the circuit on the
  gate wires and changes nothing else.
* `copyRC`: CNOTs from sources to targets; `copyRC_spec`.
* **`bennett`**: compute, copy the chosen output wires into target qubits, uncompute.
  **`bennett_spec`**: on clean gate wires, it adds the outputs to the targets and changes nothing
  else (the gate wires are returned clean). `length_bennett_le`: at most `2|gs| + |outs|`
  reversible gates times two.
-/

namespace LinearQuerySynthesis

namespace Elem

open SLC

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- **One straight-line gate into the clean wire `pos k`.** -/
def gateRC (pos : ℕ → W) (k : ℕ) : Gt → RCirc W
  | .const b => if b = 1 then [RG.X (pos k)] else []
  | .not i => [RG.CNOT (pos i) (pos k), RG.X (pos k)]
  | .and i j => if i = j then [RG.CNOT (pos i) (pos k)] else [RG.CCX (pos i) (pos j) (pos k)]
  | .xor i j => if i = j then [] else [RG.CNOT (pos i) (pos k), RG.CNOT (pos j) (pos k)]

theorem length_gateRC_le (pos : ℕ → W) (k : ℕ) (g : Gt) : (gateRC pos k g).length ≤ 2 := by
  cases g <;> simp only [gateRC] <;> (try split_ifs) <;> simp

/-- Injective on the wires below `n`. -/
def InjBelow (pos : ℕ → W) (n : ℕ) : Prop := ∀ i j, i < n → j < n → pos i = pos j → i = j

theorem InjBelow.mono {pos : ℕ → W} {n m : ℕ} (h : InjBelow pos n) (hm : m ≤ n) : InjBelow pos m :=
  fun i j hi hj e => h i j (by omega) (by omega) e

theorem InjBelow.ne {pos : ℕ → W} {n i j : ℕ} (h : InjBelow pos n) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : pos i ≠ pos j := fun e => hij (h i j hi hj e)

theorem zmod2_zero_add (a : ZMod 2) : 0 + a = a := zero_add a

/-- **One gate**: on a clean wire `pos k`, the gate writes its value there. -/
theorem gateRC_spec {pos : ℕ → W} {k : ℕ} (hinj : InjBelow pos (k + 1)) {g : Gt} (hg : g.Reads k)
    {x : St W} (hx : x (pos k) = 0) :
    RCirc.perm (gateRC pos k g) x = Function.update x (pos k) (g.val fun n => x (pos n)) := by
  have hne : ∀ i, i < k → pos i ≠ pos k := fun i hi => hinj.ne (by omega) (by omega) (by omega)
  cases g with
  | const b =>
    simp only [gateRC, Gt.val]
    rcases Elem.zmod2_cases b with rfl | rfl
    · simp only [zero_ne_one, ite_false, RCirc.perm_nil, Equiv.Perm.one_apply]
      rw [← hx, Function.update_eq_self]
    · simp only [ite_true, RCirc.perm_cons, RCirc.perm_nil, one_mul, RG.perm_X, hx, zero_add]
  | not i =>
    simp only [gateRC, RCirc.perm_cons, RCirc.perm_nil, one_mul, Equiv.Perm.mul_apply, Gt.val]
    rw [RG.perm_CNOT (hne i hg), RG.perm_X, Function.update_self, Function.update_idem, hx,
      zero_add, add_comm]
  | and i j =>
    have hi : i < k := hg.1
    have hj : j < k := hg.2
    simp only [gateRC, Gt.val]
    split_ifs with hij
    · subst hij
      simp only [RCirc.perm_cons, RCirc.perm_nil, one_mul]
      rw [RG.perm_CNOT (hne i hg.1), hx, zero_add]
      congr 1
      generalize x (pos i) = a; revert a; decide
    · simp only [RCirc.perm_cons, RCirc.perm_nil, one_mul]
      rw [RG.perm_CCX (hinj.ne (by omega) (by omega) hij) (hne i hi) (hne j hj), hx, zero_add]
  | xor i j =>
    simp only [gateRC, Gt.val]
    split_ifs with hij
    · subst hij
      simp only [RCirc.perm_nil, Equiv.Perm.one_apply]
      have : x (pos i) + x (pos i) = 0 := by generalize x (pos i) = a; revert a; decide
      rw [this, ← hx, Function.update_eq_self]
    · simp only [RCirc.perm_cons, RCirc.perm_nil, one_mul, Equiv.Perm.mul_apply]
      rw [RG.perm_CNOT (hne i hg.1), RG.perm_CNOT (hne j hg.2), Function.update_self,
        Function.update_idem, Function.update_of_ne (hne j hg.2), hx, zero_add]

/-- **A run depends only on its inputs.** -/
theorem run_congr : ∀ {k : ℕ} {gs : List Gt}, WF k gs → ∀ {v v' : ℕ → ZMod 2},
    (∀ i < k, v i = v' i) → ∀ n, n < k + gs.length → run v k gs n = run v' k gs n
  | k, [], _, v, v', h, n, hn => by simpa [run] using h n (by simpa using hn)
  | k, g :: gs, hwf, v, v', h, n, hn => by
    have hg : g.Reads k := hwf 0 (by simp)
    have hwf' : WF (k + 1) gs := fun j hj => by
      have := hwf (j + 1) (by simpa using hj)
      rw [show k + (j + 1) = k + 1 + j by omega] at this
      exact this
    rw [run_cons, run_cons, Gt.val_congr hg h]
    refine run_congr hwf' (fun i hi => ?_) n (by simp at hn; omega)
    by_cases hik : i = k
    · subst hik; simp
    · rw [Function.update_of_ne hik, Function.update_of_ne hik]; exact h i (by omega)

/-- The forward pass: gate `j` into the clean wire `pos (k + j)`. -/
def fwdRC (pos : ℕ → W) : ℕ → List Gt → RCirc W
  | _, [] => []
  | k, g :: gs => gateRC pos k g ++ fwdRC pos (k + 1) gs

theorem length_fwdRC_le (pos : ℕ → W) : ∀ (k : ℕ) (gs : List Gt),
    (fwdRC pos k gs).length ≤ 2 * gs.length
  | _, [] => by simp [fwdRC]
  | k, g :: gs => by
    rw [fwdRC, List.length_append, List.length_cons]
    have := length_gateRC_le pos k g
    have := length_fwdRC_le pos (k + 1) gs
    omega

/-- The gate wires are clean. -/
def Clean (pos : ℕ → W) (k m : ℕ) (x : St W) : Prop := ∀ n, k ≤ n → n < k + m → x (pos n) = 0

/-- **The forward pass** writes `run` on the gate wires and changes nothing else. -/
theorem fwdRC_spec {pos : ℕ → W} : ∀ {k : ℕ} {gs : List Gt}, InjBelow pos (k + gs.length) →
    WF k gs → ∀ {x : St W}, Clean pos k gs.length x →
      (∀ n, n < k + gs.length → RCirc.perm (fwdRC pos k gs) x (pos n) =
        run (fun i => x (pos i)) k gs n) ∧
      ∀ w, (∀ n, k ≤ n → n < k + gs.length → pos n ≠ w) → RCirc.perm (fwdRC pos k gs) x w = x w
  | k, [], _, _, x, _ => by
    refine ⟨fun n hn => ?_, fun w _ => rfl⟩
    simp [fwdRC, run]
  | k, g :: gs, hinj, hwf, x, hx => by
    have hg : g.Reads k := hwf 0 (by simp)
    have hwf' : WF (k + 1) gs := fun j hj => by
      have := hwf (j + 1) (by simpa using hj)
      rw [show k + (j + 1) = k + 1 + j by omega] at this
      exact this
    have hinj1 : InjBelow pos (k + 1) := hinj.mono (by simp)
    have hinj' : InjBelow pos (k + 1 + gs.length) := hinj.mono (by rw [List.length_cons]; omega)
    have hxk : x (pos k) = 0 := hx k le_rfl (by simp)
    set x₁ := Function.update x (pos k) (g.val fun n => x (pos n)) with hx₁
    have h1 : RCirc.perm (gateRC pos k g) x = x₁ := gateRC_spec hinj1 hg hxk
    have hx₁c : Clean pos (k + 1) gs.length x₁ := fun n hn1 hn2 => by
      rw [hx₁, Function.update_of_ne (hinj.ne (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega) (by omega))]
      exact hx n (by omega) (by rw [List.length_cons]; omega)
    obtain ⟨ih1, ih2⟩ := fwdRC_spec hinj' hwf' hx₁c
    have hP : RCirc.perm (fwdRC pos k (g :: gs)) x = RCirc.perm (fwdRC pos (k + 1) gs) x₁ := by
      rw [fwdRC, RCirc.perm_append, Equiv.Perm.mul_apply, h1]
    have hv : ∀ i < k + 1, x₁ (pos i) = Function.update (fun n => x (pos n)) k
        (g.val fun n => x (pos n)) i := by
      intro i hi
      by_cases hik : i = k
      · subst hik; simp [hx₁]
      · rw [hx₁, Function.update_of_ne hik,
          Function.update_of_ne (hinj.ne (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega) hik)]
    refine ⟨fun n hn => ?_, fun w hw => ?_⟩
    · rw [hP, ih1 n (by simp at hn; omega), run_cons]
      exact run_congr hwf' hv n (by simp at hn; omega)
    · rw [hP, ih2 w (fun n h1 h2 => hw n (by omega) (by rw [List.length_cons]; omega)), hx₁,
        Function.update_of_ne (fun e => hw k le_rfl (by simp) e.symm)]

/-! ### Copying and Bennett's construction -/

/-- **CNOTs from sources to targets.** -/
def copyRC (l : List (W × W)) : RCirc W := l.map fun p => RG.CNOT p.1 p.2

theorem copyRC_spec : ∀ (l : List (W × W)), (l.map Prod.snd).Nodup →
    (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2) → ∀ x : St W,
      (∀ p ∈ l, RCirc.perm (copyRC l) x p.2 = x p.2 + x p.1) ∧
      ∀ w, (∀ p ∈ l, p.2 ≠ w) → RCirc.perm (copyRC l) x w = x w
  | [], _, _, x => ⟨fun p hp => by simp at hp, fun w _ => rfl⟩
  | (s, t) :: l, hnd, hst, x => by
    have hnd' : (l.map Prod.snd).Nodup := (List.nodup_cons.1 (by simpa using hnd)).2
    have hnot : t ∉ l.map Prod.snd := (List.nodup_cons.1 (by simpa using hnd)).1
    have hst' : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2 := fun p hp q hq =>
      hst p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    have hs : s ≠ t := hst (s, t) (by simp) (s, t) (by simp)
    set x' := Function.update x t (x t + x s) with hx'
    have h1 : RCirc.perm (copyRC ((s, t) :: l)) x = RCirc.perm (copyRC l) x' := by
      simp only [copyRC, List.map_cons, RCirc.perm_cons, Equiv.Perm.mul_apply]
      rw [RG.perm_CNOT hs]
    obtain ⟨ih1, ih2⟩ := copyRC_spec l hnd' hst' x'
    have htl : ∀ p ∈ l, p.2 ≠ t := fun p hp e => hnot (List.mem_map.2 ⟨p, hp, e⟩)
    have hsl : ∀ p ∈ l, p.1 ≠ t := fun p hp => hst p (List.mem_cons_of_mem _ hp) (s, t) (by simp)
    refine ⟨fun p hp => ?_, fun w hw => ?_⟩
    · rw [h1]
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [ih2 _ htl, hx', Function.update_self]
      · rw [ih1 p hp, hx', Function.update_of_ne (htl p hp), Function.update_of_ne (hsl p hp)]
    · rw [h1, ih2 w (fun p hp => hw p (List.mem_cons_of_mem _ hp)), hx',
        Function.update_of_ne (fun e => hw (s, t) (by simp) e.symm)]

/-- **Bennett's construction**: compute, copy the output wires `o.1` into the targets `o.2`,
uncompute. -/
def bennett (pos : ℕ → W) (k : ℕ) (gs : List Gt) (l : List (ℕ × W)) : RCirc W :=
  fwdRC pos k gs ++ copyRC (l.map fun o => (pos o.1, o.2)) ++ RCirc.rev (fwdRC pos k gs)

theorem length_bennett_le (pos : ℕ → W) (k : ℕ) (gs : List Gt) (l : List (ℕ × W)) :
    (bennett pos k gs l).length ≤ 4 * gs.length + l.length := by
  have := length_fwdRC_le pos k gs
  simp only [bennett, List.length_append, copyRC, List.length_map, RCirc.rev, List.length_reverse]
  omega

/-- **Bennett's construction is correct**: on clean gate wires, it adds the outputs of the run to
the targets and changes nothing else. -/
theorem bennett_spec {pos : ℕ → W} {k : ℕ} {gs : List Gt} {l : List (ℕ × W)}
    (hinj : InjBelow pos (k + gs.length)) (hwf : WF k gs) (hnd : (l.map Prod.snd).Nodup)
    (hout : ∀ o ∈ l, o.1 < k + gs.length)
    (htgt : ∀ o ∈ l, ∀ n, n < k + gs.length → pos n ≠ o.2) {x : St W}
    (hx : Clean pos k gs.length x) :
    (∀ o ∈ l, RCirc.perm (bennett pos k gs l) x o.2 =
      x o.2 + run (fun i => x (pos i)) k gs o.1) ∧
    ∀ w, (∀ o ∈ l, o.2 ≠ w) → RCirc.perm (bennett pos k gs l) x w = x w := by
  classical
  obtain ⟨F, hF⟩ : ∃ F, RCirc.perm (fwdRC pos k gs) = F := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, RCirc.perm (copyRC (l.map fun o => (pos o.1, o.2))) = C := ⟨_, rfl⟩
  have hP : RCirc.perm (bennett pos k gs l) = F⁻¹ * C * F := by
    rw [bennett, RCirc.perm_append, RCirc.perm_append, RCirc.perm_rev, hF, hC, mul_assoc]
  obtain ⟨hF1, hF2⟩ := fwdRC_spec hinj hwf hx
  rw [hF] at hF1 hF2
  have hndC : ((l.map fun o => (pos o.1, o.2)).map Prod.snd).Nodup := by
    simpa [List.map_map, Function.comp_def] using hnd
  have hstC : ∀ p ∈ l.map (fun o => (pos o.1, o.2)), ∀ q ∈ l.map (fun o => (pos o.1, o.2)),
      p.1 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hq
    exact htgt o' ho' o.1 (hout o ho)
  obtain ⟨hC1, hC2⟩ := copyRC_spec _ hndC hstC (F x)
  rw [hC] at hC1 hC2
  obtain ⟨T, hT⟩ : ∃ T, l.map Prod.snd = T := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : St W, y = fun w => if w ∈ T then C (F x) w else x w := ⟨_, rfl⟩
  -- the targets are not wires of the run
  have hTpos : ∀ n, n < k + gs.length → pos n ∉ T := by
    intro n hn hm
    rw [← hT] at hm
    obtain ⟨o, ho, e⟩ := List.mem_map.1 hm
    exact htgt o ho n hn e.symm
  have hnotT : ∀ w, w ∉ T → ∀ p ∈ l.map (fun o => (pos o.1, o.2)), p.2 ≠ w := by
    intro w hw p hp e
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
    exact hw (hT ▸ List.mem_map.2 ⟨o, ho, e⟩)
  have hyx : ∀ n, n < k + gs.length → y (pos n) = x (pos n) := by
    intro n hn; rw [hy]; dsimp only; rw [ite_eq_right (hTpos n hn)]
  have hyc : Clean pos k gs.length y := fun n h1 h2 => by rw [hyx n (by omega)]; exact hx n h1 h2
  obtain ⟨hG1, hG2⟩ := fwdRC_spec hinj hwf hyc
  rw [hF] at hG1 hG2
  have hrun : ∀ n, n < k + gs.length →
      run (fun i => y (pos i)) k gs n = run (fun i => x (pos i)) k gs n :=
    fun n hn => run_congr hwf (fun i hi => hyx i (by omega)) n hn
  -- `F y = C (F x)`
  have hFy : F y = C (F x) := by
    funext w
    by_cases hw : ∃ n, n < k + gs.length ∧ pos n = w
    · obtain ⟨n, hn, rfl⟩ := hw
      rw [hG1 n hn, hrun n hn, hC2 _ (hnotT _ (hTpos n hn)), hF1 n hn]
    · push Not at hw
      have hw' : ∀ n, k ≤ n → n < k + gs.length → pos n ≠ w := fun n _ h2 => hw n h2
      rw [hG2 w hw', hy]
      dsimp only
      by_cases hwT : w ∈ T
      · rw [ite_eq_left hwT]
      · rw [ite_eq_right hwT, hC2 _ (hnotT _ hwT), hF2 w hw']
  have hres : RCirc.perm (bennett pos k gs l) x = y := by
    rw [hP, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hFy]
    simp
  refine ⟨fun o ho => ?_, fun w hw => ?_⟩
  · have hoT : o.2 ∈ T := hT ▸ List.mem_map.2 ⟨o, ho, rfl⟩
    rw [hres, hy]
    dsimp only
    rw [ite_eq_left hoT]
    have := hC1 (pos o.1, o.2) (List.mem_map.2 ⟨o, ho, rfl⟩)
    simp only at this
    rw [this, hF1 o.1 (hout o ho), hF2 o.2 (fun n _ h2 => htgt o ho n h2)]
  · have hwT : w ∉ T := fun hm => by
      rw [← hT] at hm
      obtain ⟨o, ho, e⟩ := List.mem_map.1 hm
      exact hw o ho e
    rw [hres, hy]
    dsimp only
    rw [ite_eq_right hwT]

end Elem

end LinearQuerySynthesis
