/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.EncGates

/-!
# Permutations of a part from a forward and an inverse Boolean circuit

A classical permutation `σ` of the bits on the wires `inW` is exact with elementary gates, given
straight-line Boolean circuits for `σ` and for `σ⁻¹`: Bennett's construction writes `σ(x)` on the
clean wires `outW`; Bennett's construction of the inverse circuit, reading `outW`, XORs
`σ⁻¹(σ(x)) = x` into `inW`, which clears it; exchanging `inW` and `outW` leaves `σ(x)` on `inW` and
`outW` clean.

* `permRC`, **`permRC_spec`**: on a state with clean work and copy wires, the circuit writes the
  forward outputs on `inW` and changes nothing else.
* `length_permRC_le`.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- **A permutation of the bits on `inW`**: the forward circuit into `outW`, the inverse circuit
into `inW`, the exchange. -/
def permRC {m : ℕ} (inW outW : Fin m ↪ W) (posF : ℕ → W) (kF : ℕ) (gsF : List Gt)
    (oF : Fin m → ℕ) (posI : ℕ → W) (kI : ℕ) (gsI : List Gt) (oI : Fin m → ℕ) : RCirc W :=
  bennett posF kF gsF (List.ofFn fun j => (oF j, outW j)) ++
    bennett posI kI gsI (List.ofFn fun j => (oI j, inW j)) ++
    swapsRC (List.ofFn fun j => (inW j, outW j))

theorem length_permRC_le {m : ℕ} (inW outW : Fin m ↪ W) (posF : ℕ → W) (kF : ℕ) (gsF : List Gt)
    (oF : Fin m → ℕ) (posI : ℕ → W) (kI : ℕ) (gsI : List Gt) (oI : Fin m → ℕ) :
    (permRC inW outW posF kF gsF oF posI kI gsI oI).length ≤
      4 * gsF.length + 4 * gsI.length + 5 * m := by
  have h1 := length_bennett_le posF kF gsF (List.ofFn fun j => (oF j, outW j))
  have h2 := length_bennett_le posI kI gsI (List.ofFn fun j => (oI j, inW j))
  simp only [List.length_ofFn] at h1 h2
  simp only [permRC, List.length_append, length_swapsRC, List.length_ofFn]
  omega

/-- The outputs of a circuit on the wires `pos` of a state. -/
def outs {m : ℕ} (pos : ℕ → W) (k : ℕ) (gs : List Gt) (o : Fin m → ℕ) (x : St W) :
    Fin m → ZMod 2 := fun j => run (fun i => x (pos i)) k gs (o j)

/-- **The permutation circuit**: on a state with clean work wires and clean copy wires `outW`, and
an inverse circuit that recovers the bits of `inW` from the forward outputs on `outW`, the circuit
writes the forward outputs on `inW` and changes nothing else. -/
theorem permRC_spec {m : ℕ} {inW outW : Fin m ↪ W} {posF : ℕ → W} {kF : ℕ} {gsF : List Gt}
    {oF : Fin m → ℕ} {posI : ℕ → W} {kI : ℕ} {gsI : List Gt} {oI : Fin m → ℕ}
    (hdisj : ∀ j j', inW j ≠ outW j')
    (hinjF : InjBelow posF (kF + gsF.length)) (hwfF : WF kF gsF)
    (houtF : ∀ j, oF j < kF + gsF.length)
    (htgtF : ∀ j n, n < kF + gsF.length → posF n ≠ outW j)
    (hinjI : InjBelow posI (kI + gsI.length)) (hwfI : WF kI gsI)
    (houtI : ∀ j, oI j < kI + gsI.length)
    (htgtI : ∀ j n, n < kI + gsI.length → posI n ≠ inW j)
    (hworkI : ∀ j n, kI ≤ n → n < kI + gsI.length → posI n ≠ outW j)
    {x : St W} (hcleanF : Clean posF kF gsF.length x) (hcleanI : Clean posI kI gsI.length x)
    (hout0 : ∀ j, x (outW j) = 0)
    (hinv : ∀ j, outs posI kI gsI oI ((wireLens outW).set x (outs posF kF gsF oF x)) j = x (inW j)) :
    RCirc.perm (permRC inW outW posF kF gsF oF posI kI gsI oI) x =
      (wireLens inW).set x (outs posF kF gsF oF x) := by
  set F := outs posF kF gsF oF x with hF
  -- step 1: the forward outputs on `outW`
  have hndF : ((List.ofFn fun j => (oF j, outW j)).map Prod.snd).Nodup := by
    simp only [List.map_ofFn, Function.comp_def]
    exact List.nodup_ofFn.2 outW.injective
  obtain ⟨a1, a2⟩ := bennett_spec hinjF hwfF hndF
    (fun o ho => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho; exact houtF j)
    (fun o ho n hn => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho; exact htgtF j n hn) hcleanF
  set x₁ := RCirc.perm (bennett posF kF gsF (List.ofFn fun j => (oF j, outW j))) x with hx₁
  have hx₁e : x₁ = (wireLens outW).set x F := by
    funext w
    by_cases hw : ∃ j, outW j = w
    · obtain ⟨j, rfl⟩ := hw
      rw [wireLens_set_tgt, a1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)]
      simp only
      rw [hout0, zero_add]
      rfl
    · push Not at hw
      rw [wireLens_set_of_not hw, a2 w fun o ho => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho; exact hw j]
  -- step 2: the inverse circuit clears `inW`
  have hcl₁ : Clean posI kI gsI.length x₁ := by
    intro n hn1 hn2
    rw [hx₁e, wireLens_set_of_not fun j e => hworkI j n hn1 hn2 e.symm]
    exact hcleanI n hn1 hn2
  have hndI : ((List.ofFn fun j => (oI j, inW j)).map Prod.snd).Nodup := by
    simp only [List.map_ofFn, Function.comp_def]
    exact List.nodup_ofFn.2 inW.injective
  obtain ⟨b1, b2⟩ := bennett_spec hinjI hwfI hndI
    (fun o ho => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho; exact houtI j)
    (fun o ho n hn => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho; exact htgtI j n hn) hcl₁
  set x₂ := RCirc.perm (bennett posI kI gsI (List.ofFn fun j => (oI j, inW j))) x₁ with hx₂
  have hx₂in : ∀ j, x₂ (inW j) = 0 := by
    intro j
    rw [b1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)]
    simp only
    have h := hinv j
    rw [← hx₁e] at h
    rw [show run (fun i => x₁ (posI i)) kI gsI (oI j) = x (inW j) from h, hx₁e,
      wireLens_set_of_not fun j' e => hdisj j j' e.symm]
    generalize x (inW j) = b
    revert b; decide
  have hx₂o : ∀ w, (∀ j, inW j ≠ w) → x₂ w = x₁ w := fun w hw =>
    b2 w fun o ho => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho; exact hw j
  -- step 3: the exchange
  have hP : RCirc.perm (permRC inW outW posF kF gsF oF posI kI gsI oI) x =
      RCirc.perm (swapsRC (List.ofFn fun j => (inW j, outW j))) x₂ := by
    rw [permRC, RCirc.perm_append, RCirc.perm_append, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hf1 : ((List.ofFn fun j => (inW j, outW j)).map Prod.fst).Nodup := by
    simp only [List.map_ofFn, Function.comp_def]
    exact List.nodup_ofFn.2 inW.injective
  have hf2 : ((List.ofFn fun j => (inW j, outW j)).map Prod.snd).Nodup := by
    simp only [List.map_ofFn, Function.comp_def]
    exact List.nodup_ofFn.2 outW.injective
  have hf3 : ∀ p ∈ List.ofFn (fun j => (inW j, outW j)), ∀ q ∈ List.ofFn (fun j => (inW j, outW j)),
      p.1 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    obtain ⟨j', rfl⟩ := List.mem_ofFn.1 hq
    exact hdisj j j'
  obtain ⟨c1, c2⟩ := perm_swapsRC _ hf1 hf2 hf3 x₂
  rw [hP]
  funext w
  by_cases hwi : ∃ j, inW j = w
  · obtain ⟨j, rfl⟩ := hwi
    rw [(c1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)).1, wireLens_set_tgt]
    simp only
    rw [hx₂o _ fun j' e => hdisj j' j e, hx₁e, wireLens_set_tgt]
  · push Not at hwi
    by_cases hwo : ∃ j, outW j = w
    · obtain ⟨j, rfl⟩ := hwo
      rw [(c1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)).2, wireLens_set_of_not hwi, hout0]
      simp only
      exact hx₂in j
    · push Not at hwo
      rw [c2 w fun p hp => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp; exact ⟨fun e => hwi j e.symm, fun e => hwo j e.symm⟩,
        hx₂o w hwi, hx₁e, wireLens_set_of_not hwo, wireLens_set_of_not hwi]

end Elem

end LinearQuerySynthesis
