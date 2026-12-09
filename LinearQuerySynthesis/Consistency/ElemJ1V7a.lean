import LinearQuerySynthesis.Consistency.ElemJ1V6

/-! # Theorem J.1 in elementary gates: generic pieces of the elementary circuit -/

/-!
* `bufAddrW`, `bitQuery_bufAddrW`: the query wires of the address-buffer circuit
  (`Consistency/AddressBuffer.lean`): the `K` word-buffer wires, then the `aw` address wires; a query
  of a Boolean function `f` on them is `Elem.qWordA f`.
* `mem_ecompile`, `look_ecompile_ne`: every lookup of a compiled circuit `Elem.ecompile` XORs into the
  response wire, which is not a query wire.
* `eD`, `dataPort_eD`: the clean data codes on `n` data wires (`Elem.dataSplit`), indexed by
  `Fin d` with `d = 2^n`; they form a `DataPort`.
* **`usesE_of_block`**: a clean block within `2^{-p}/8` of a unitary `U` gives the three output tests
  of `usesE` at `2^{-p}` for the one-call circuit and the three-call circuit `Elem.amp3Ops`
  (`OutputReadout.discard`, `Elem.amp3_clean`, `isometric_channel_error`).
* `count_le'`: a copy of the private `JointOutputSchedule.count_le` (bad-path counting is monotone).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open Matrix Channels Elem

/-! ### The query wires of the address buffer -/

section Buf

variable {W : Type} {K nW Wd G aw : ℕ}

/-- **The query wires**: the `K` word-buffer wires, then the `aw` address wires. -/
def bufAddrW (W : Type) (K nW Wd G aw : ℕ) : Fin (K + aw) ↪ CW W K (AW nW Wd G aw) :=
  ⟨Fin.addCases (fun k => bufW K _ k) (fun j => auxW K (Sum.inr (Sum.inr j))), by
    intro a b h
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.addCases_left, bufW, Sum.inr.injEq, Sum.inl.injEq] at h
        rw [h]
      | right b => simp [bufW, auxW] at h
    | right a =>
      induction b using Fin.addCases with
      | left b => simp [bufW, auxW] at h
      | right b =>
        simp only [Fin.addCases_right, auxW, Sum.inr.injEq, Sum.inl.injEq] at h
        rw [h]⟩

theorem bufAddrW_castAdd (k : Fin K) :
    bufAddrW W K nW Wd G aw (Fin.castAdd aw k) = bufW K _ k := by
  show Fin.addCases (motive := fun _ => CW W K (AW nW Wd G aw)) (fun k => bufW K _ k)
    (fun j => auxW K (Sum.inr (Sum.inr j))) (Fin.castAdd aw k) = _
  exact Fin.addCases_left k

theorem bufAddrW_natAdd (j : Fin aw) :
    bufAddrW W K nW Wd G aw (Fin.natAdd K j) = auxW K (Sum.inr (Sum.inr j)) := by
  show Fin.addCases (motive := fun _ => CW W K (AW nW Wd G aw)) (fun k => bufW K _ k)
    (fun j => auxW K (Sum.inr (Sum.inr j))) (Fin.natAdd K j) = _
  exact Fin.addCases_right j

theorem bitQuery_bufAddrW (f : (Fin (K + aw) → ZMod 2) → ZMod 2) :
    bitQuery (bufAddrW W K nW Wd G aw) f = qWordA f := by
  funext t x i
  show f (fun k => x (bufAddrW W K nW Wd G aw k)) = f (addrBuf x)
  congr 1
  funext k
  induction k using Fin.addCases with
  | left k => rw [bufAddrW_castAdd, addrBuf, Fin.append_left]
  | right j => rw [bufAddrW_natAdd, addrBuf, Fin.append_right]

theorem bufAddrW_ne_resp (j : Fin (K + aw)) :
    respW W K (AW nW Wd G aw) ≠ bufAddrW W K nW Wd G aw j := by
  induction j using Fin.addCases with
  | left k => simp [bufAddrW, respW, bufW]
  | right j => simp [bufAddrW, respW, auxW]

end Buf

/-! ### The lookups of a compiled circuit -/

section Compile

variable {T W : Type*} [DecidableEq W] {K : ℕ} {A : Type*} [DecidableEq A]

/-- Every operation of a compiled circuit is a gate or the query into the response wire. -/
theorem mem_ecompile (conv : T → RCirc (CW W K A)) :
    ∀ (os : List (EOp T K W)), ∀ o ∈ ecompile conv os,
      (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W K A)
  | [] => by simp [ecompile]
  | .g e :: os => by
    intro o ho
    rw [ecompile, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact Or.inl ⟨_, rfl⟩
    · exact mem_ecompile conv os o ho
  | .look t tgt :: os => by
    intro o ho
    rw [ecompile] at ho
    simp only [List.mem_append, List.mem_cons, EOps.ofCirc, List.mem_map] at ho
    rcases ho with ((⟨e, _, rfl⟩ | rfl | ⟨e, _, rfl⟩) | ho)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact mem_ecompile conv os o ho

end Compile

theorem look_ecompile_ne {T W : Type} [DecidableEq W] {K nW Wd G aw : ℕ}
    (conv : T → RCirc (CW W K (AW nW Wd G aw))) (os : List (EOp T K W)) :
    ∀ t tgt, EOp.look t tgt ∈ ecompile conv os → ∀ j, tgt 0 ≠ bufAddrW W K nW Wd G aw j := by
  intro t tgt h j
  rcases mem_ecompile conv os _ h with ⟨e, he⟩ | he
  · cases he
  · cases he
    exact bufAddrW_ne_resp j

/-! ### The clean data codes -/

section Data

variable {X : Type} [DecidableEq X] {n d : ℕ}

/-- **The clean data codes**: data `a` on the data wires `dW`, every other wire `0`. -/
def eD (dW : Fin n ↪ X) (hd : d = 2 ^ n) : Fin d ↪ St X :=
  ⟨fun a => (dataSplit dW).symm (finCongr hd a, 0), fun a b h => by
    have h1 := (dataSplit dW).symm.injective h
    simp only [Prod.mk.injEq, and_true] at h1
    exact (finCongr hd).injective h1⟩

theorem eD_apply (dW : Fin n ↪ X) (hd : d = 2 ^ n) (a : Fin d) :
    eD dW hd a = (dataSplit dW).symm (finCongr hd a, 0) := rfl

theorem dataPort_eD (dW : Fin n ↪ X) (hd : d = 2 ^ n) : DataPort dW (eD dW hd) where
  data a k := by
    rw [eD_apply, dataSplit_symm_zero]
    have hex : ∃ j, dW j = dW k := ⟨k, rfl⟩
    rw [dite_eq_left hex, dW.injective hex.choose_spec]
    rfl
  clean a x hx := by
    rw [eD_apply, dataSplit_symm_zero, dite_eq_right (fun ⟨j, hj⟩ => hx j hj)]

end Data

/-! ### The three output tests from a clean block -/

theorem basisEmb_mul_unitary_iso {Z D : Type*} [Fintype Z] [DecidableEq Z] [Fintype D]
    [DecidableEq D] {f : D → Z} (hf : Function.Injective f) {U : Matrix D D ℂ}
    (hU : U ∈ unitaryGroup D ℂ) : (basisEmb f * U)ᴴ * (basisEmb f * U) = 1 := by
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (basisEmb f)ᴴ,
    basisEmb_isometry hf, Matrix.one_mul, hUU]

/-- **The three output tests from a clean block.** For a circuit `ops` on wires `X` with `n` data
wires `dW` (`d = 2^n` data values), queries of `f` on the wires `aW`, and a unitary `U`: if the
block of `ops` between the clean data codes is within `2^{-p}/8` of `U`, then the one-call
circuit and the three-call circuit `amp3Ops dW ops` (on `X ⊕ Sc dW`, the wires `X` by `Sum.inl`)
pass the three tests of `usesE` at `2^{-p}`. -/
theorem usesE_of_block {X : Type} [Fintype X] [DecidableEq X] {n d A : ℕ} [NeZero d]
    (hd : d = 2 ^ n) (dW : Fin n ↪ X) (aW : Fin A ↪ X) (f : (Fin A → ZMod 2) → ZMod 2)
    (ops : List (EOp Unit 1 X)) (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ unitaryGroup (Fin d) ℂ)
    {p : ℕ} (hB : ‖(Matrix.of fun a a' => EOps.eval (bitQuery aW f) ops (eD dW hd a)
        (eD dW hd a')) - U‖ ≤ (1 / 2 : ℝ) ^ p / 8) :
    usesE f aW (inlEmb (B := Sc dW)) ops (amp3Ops dW ops) (eD dW hd) (eD (dWA dW) hd) U
      ((1 / 2 : ℝ) ^ p) := by
  subst hd
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  set M := EOps.eval (bitQuery aW f) ops with hMdef
  have hM : M ∈ unitaryGroup _ ℂ := EOps.eval_mem_unitaryGroup _ _
  -- one call: the readout
  have h1 : HasDiscardedWorkspaceError (OutputReadout.read (eD dW rfl) 0 M) U ((1 / 2 : ℝ) ^ p) := by
    have he : ‖(basisEmb (eD dW rfl))ᴴ * M * basisEmb (eD dW rfl) - (⟨U, hU⟩ : unitaryGroup _ ℂ).val‖
        ≤ (1 / 2 : ℝ) ^ p / 4 := by
      rw [basisEmb_compress]
      exact hB.trans (by linarith)
    have h := OutputReadout.discard (eD dW rfl) 0 M hM ⟨U, hU⟩ he
    rwa [show 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p by ring] at h
  -- three calls: the clean isometry
  have hblk : ‖(cleanJ dW)ᴴ * cleanV dW M - U‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [cleanJ_mul_cleanV]
    exact hB
  have hcl := amp3_clean dW (bitQuery aW f) ops hU hblk
  set M3 := EOps.eval (bitQuery (aW.trans (inlEmb (B := Sc dW))) f) (amp3Ops dW ops) with hM3def
  have hM3e : EOps.eval (fun t y => bitQuery aW f t (y ∘ Sum.inl)) (amp3Ops dW ops) = M3 := rfl
  rw [hM3e] at hcl
  set σ := (dataSplit (dWA dW)).symm with hσ
  have hP : (basisEmb σ)ᴴ * basisEmb σ = 1 := basisEmb_isometry σ.injective
  have hE : (basisEmb (eD (dWA dW) rfl) : Matrix _ (Fin (2 ^ n)) ℂ) =
      basisEmb σ * cleanJ (dWA dW) := by
    rw [cleanJ, basisEmb_mul_basisEmb]
    rfl
  have hs : M3.submatrix σ σ = (basisEmb σ)ᴴ * M3 * basisEmb σ := by
    rw [basisEmb_compress]
    rfl
  have hZ : cleanV (dWA dW) M3 - cleanJ (dWA dW) * U =
      (basisEmb σ)ᴴ * (M3 * basisEmb (eD (dWA dW) rfl) - basisEmb (eD (dWA dW) rfl) * U) := by
    rw [hE, Matrix.mul_sub, cleanV, hs]
    congr 1
    · simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc (basisEmb σ)ᴴ (basisEmb σ * cleanJ (dWA dW)) U,
        ← Matrix.mul_assoc (basisEmb σ)ᴴ (basisEmb σ) (cleanJ (dWA dW)), hP, Matrix.one_mul]
  have hnorm : ‖M3 * basisEmb (eD (dWA dW) rfl) - basisEmb (eD (dWA dW) rfl) * U‖ =
      ‖cleanV (dWA dW) M3 - cleanJ (dWA dW) * U‖ := by
    rw [hZ, basisEmb_equiv_conjTranspose, norm_isometry_mul (basisEmb_isometry σ.symm.injective)]
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h2 : ‖M3 * basisEmb (eD (dWA dW) rfl) - basisEmb (eD (dWA dW) rfl) * U‖ ≤
      (1 / 2 : ℝ) ^ p / 2 := by
    rw [hnorm]
    refine hcl.trans ?_
    have := mul_le_mul_of_nonneg_right hs2 hp0
    nlinarith
  -- three calls: the joint channel
  have hM3 : M3 ∈ unitaryGroup _ ℂ := EOps.eval_mem_unitaryGroup _ _
  have h3 := isometric_channel_error
    (norm_le_one_of_isometry (isometry_mul_basisEmb hM3 (eD (dWA dW) rfl).injective))
    (norm_le_one_of_isometry (basisEmb_mul_unitary_iso (eD (dWA dW) rfl).injective hU)) h2
  rw [show 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p by ring] at h3
  exact ⟨h1, h2, h3⟩

/-! ### Bad-path counting -/

/-- A copy of the private `JointOutputSchedule.count_le`: the bad paths of a weaker event are at
most those of a stronger one. -/
theorem count_le' (A : List ℕ) (R J : ℕ) (F G : Pipeline.SeedPrefix → Prop)
    (I : ∀ t, t.length = J → F t → G t) (j : ℕ) (v : Pipeline.SeedPrefix) (h : v.length + j = J) :
    Pipeline.paths A R (JointOutputSchedule.bad G) j v ≤
      Pipeline.paths A R (JointOutputSchedule.bad F) j v := by
  classical
  induction j generalizing v with
  | zero =>
    simp only [Pipeline.paths]
    by_cases hf : F v
    · simp [JointOutputSchedule.bad, hf, I v (by simpa using h) hf]
    · by_cases hg : G v <;> simp [JointOutputSchedule.bad, hf, hg, History.bit]
  | succ j ih =>
    exact History.draws_mono _ _ fun w => ih (w :: v) (by simp only [List.length_cons]; omega)

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1
