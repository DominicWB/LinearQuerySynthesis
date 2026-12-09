/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.RefPrep
import LinearQuerySynthesis.Refined.BinEncoderPhysical
import LinearQuerySynthesis.Elem.GridFourier

/-!
# The product Fourier transform of the binary grid in elementary gates (Appendix H.4)

In H.4 each register transform costs `O(e²)` gates and the reversed circuit gives the inverse
transform; with `∑_u e_u² < 6L` from H.3 the entire product transform on an ideal reference state
takes `O((n+1)L)` elementary gates, and the preparation error of the reference is paid twice,
independently of how many transforms are made.

* `Kick E c C'`: on the data with the reference in `|g_E⟩` the circuit `c` acts as `C'`
  (`c · refJ = refJ · C'`). **`Kick.append`**: kickbacks compose; **`Kick.adj`**: the reversed
  circuit acts as `C'†`; **`kick_data`**: any circuit on the data wires alone passes the reference.
  **`refConj_kick_impl`**: whatever the number of transforms in `c`, one preparation of the
  reference (`RefP.refConj`) gives error `2·E·8·2^{-r}` on clean wires.
* `qftP E ls`: the transforms `qftWS` of the registers `ls` on one reference; **`kick_qftP`**: it
  acts as `Elem.fourM ls` (the product of the transforms of disjoint registers); `length_qftP_le`.
* **The binary grid**: the wires `GW L m` (the degree register and the registers `(u, h)`), the
  binary encoding `bgEnc` (every basis state is a code), the registers `bgLists`; **`fourM_bgrid`**:
  on the codes the product of the register transforms is `Bin.fourierMat`, the Fourier transform of
  the grid used by the refined encoders.
* **`refGridQft_impl`**: with the reference of `e_*` qubits prepared by coefficient rotations, the
  product transform implements `Bin.fourierMat` on clean wires to `2·e_*·8·2^{-r}`;
  **`length_refGridQft_le`**: at most `2e_*(2742r + 4587) + 675(e_*² + 6mL) + 618(e_* + 2mL)`
  gates (`Refined.sum_eu_sq_lt`), so `O((n+1)L + r log L)`; `card_gridWf`: at most
  `10e_* + 2mL + 12r + 18` wires.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Refined

namespace GridQ

open Matrix SLC Elem CoefG GradG RefP

/-! ### Kickback through the reference -/

section Kick

variable {X : Type*} [Fintype X] [DecidableEq X] {E : ℕ}

/-- **The reference passes through `c` as `C'`**: on the data with the reference in `|g_E⟩` (and
the copy and gate wires clean), the circuit acts as `C'` on the data. -/
def Kick (E : ℕ) (c : ECirc (Xg X E)) (C' : Matrix (St X) (St X) ℂ) : Prop :=
  c.eval * refJ E = refJ E * C'

theorem Kick.nil : Kick E ([] : ECirc (Xg X E)) 1 := by
  unfold Kick
  rw [ECirc.eval_nil, Matrix.one_mul, Matrix.mul_one]

/-- **Kickbacks compose.** -/
theorem Kick.append {c₁ c₂ : ECirc (Xg X E)} {C₁ C₂ : Matrix (St X) (St X) ℂ}
    (h₁ : Kick E c₁ C₁) (h₂ : Kick E c₂ C₂) : Kick E (c₁ ++ c₂) (C₂ * C₁) := by
  unfold Kick at *
  rw [ECirc.eval_append, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]

/-- **The reversed circuit acts as the inverse**, for a unitary action. -/
theorem Kick.adj {c : ECirc (Xg X E)} {C' : Matrix (St X) (St X) ℂ} (h : Kick E c C')
    (hC' : C' ∈ unitaryGroup (St X) ℂ) : Kick E (ECirc.adj c) C'ᴴ := by
  unfold Kick at *
  have hcc : (c.eval)ᴴ * c.eval = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 (ECirc.eval_mem_unitaryGroup c)
  have hCC : C' * C'ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 hC'
  rw [ECirc.eval_adj]
  have e1 : refJ (X := X) E = c.eval * refJ E * C'ᴴ := by
    rw [h, Matrix.mul_assoc, hCC, Matrix.mul_one]
  conv_lhs => rw [e1]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcc, Matrix.one_mul]

/-- A circuit on the data wires acts on the data, the reference untouched. -/
theorem dataC_mul (d : ECirc X) :
    (d.map (Sum.inl : X → Xg X E)).eval * (gEnc E).emb =
      (gEnc E).emb * (d.eval ⊗ₖ (1 : Matrix (ZMod (2 ^ E)) (ZMod (2 ^ E)) ℂ)) := by
  rw [ECirc.eval_map_inl, Enc.emb, gEnc_eq, submatrix_equiv_mul_basisEmb,
    kron_one_mul_basisEmb_map, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id, basisEmb_submatrix_equiv]

/-- **A circuit on the data wires passes the reference.** -/
theorem kick_data (d : ECirc X) : Kick E (d.map (Sum.inl : X → Xg X E)) d.eval := by
  unfold Kick
  rw [refJ, ← Matrix.mul_assoc, dataC_mul, Matrix.mul_assoc, Gradient.kron_one_mul_refPort,
    ← Matrix.mul_assoc]

theorem kick_qftW {l : List X} (hnd : l.Nodup) (hlen : l.length ≤ E) :
    Kick E (qftW E l) (fourL l) :=
  qftW_mul_refJ hnd hlen

theorem kick_qftWS {l : List X} (hnd : l.Nodup) (hlen : l.length ≤ E) :
    Kick E (qftWS E l) (fourS l) :=
  qftWS_mul_refJ hnd hlen

/-- **The inverse transform on the ideal reference**: the reversed circuit. -/
theorem kick_qftWS_adj {l : List X} (hnd : l.Nodup) (hlen : l.length ≤ E) :
    Kick E (ECirc.adj (qftWS E l)) (fourS l)ᴴ := by
  refine (kick_qftWS hnd hlen).adj ?_
  rw [fourS_eq hnd]
  exact Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) (fourL_mem_unitaryGroup hnd)

/-- **One preparation for any number of transforms**: a circuit on the transforms' wires that acts
as `C'` on the ideal reference, conjugated by one preparation of the reference, implements `C'` on
clean wires to `2·E·8·2^{-r}`. -/
theorem refConj_kick_impl {r : ℕ} {ab : Fin E → ℤ × ℤ} (hab : CoefOK r E ab) {c : ECirc (Xg X E)}
    {C' : Matrix (St X) (St X) ℂ} (h : Kick E c C') (hC' : ‖C'‖ ≤ 1) :
    Impl (dE X E r) (refConj r ab c).eval C' (2 * (E * (8 * (1 / 2 ^ r)))) :=
  refConj_impl hab h hC'

end Kick

/-! ### Several registers on one reference -/

section Product

variable {X : Type*} [Fintype X] [DecidableEq X] {E : ℕ}

/-- **The transforms of the registers `ls` on one reference**, one `qftWS` per register. -/
noncomputable def qftP (E : ℕ) : List (List X) → ECirc (Xg X E)
  | [] => []
  | l :: ls => qftP E ls ++ qftWS E l

/-- **The transforms of disjoint registers act as the product of the transforms.** -/
theorem kick_qftP : ∀ {ls : List (List X)}, ls.flatten.Nodup → (∀ l ∈ ls, l.length ≤ E) →
    Kick E (qftP E ls) (fourM ls)
  | [], _, _ => by rw [qftP, fourM_nil]; exact Kick.nil
  | l :: ls, hnd, hlen => by
    have h' := hnd
    rw [List.flatten_cons, List.nodup_append] at h'
    obtain ⟨hl, hls, hdisj⟩ := h'
    have hd : ∀ l' ∈ ls, ∀ w ∈ l, w ∉ l' := fun l' hl' w hw hw' =>
      hdisj w hw w (List.mem_flatten.2 ⟨l', hl', hw'⟩) rfl
    rw [qftP, fourM_cons hd]
    exact (kick_qftP hls fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')).append
      (kick_qftWS hl (hlen l List.mem_cons_self))

theorem length_qftP_le : ∀ ls : List (List X),
    (qftP E ls).length ≤ (ls.map fun l => 675 * l.length ^ 2 + 618 * l.length).sum
  | [] => by simp [qftP]
  | l :: ls => by
    have h1 := length_qftWS_le (E := E) l
    have h2 := length_qftP_le ls
    rw [qftP, List.length_append, List.map_cons, List.sum_cons]
    nlinarith [h1, h2]

theorem fourM_norm_le {ls : List (List X)} (hnd : ls.flatten.Nodup) : ‖fourM ls‖ ≤ 1 :=
  norm_le_one_of_mem_unitaryGroup (fourM_mem_unitaryGroup hnd)

/-- **The product transform with the prepared reference.** -/
theorem refQftP_impl {r : ℕ} {ab : Fin E → ℤ × ℤ} (hab : CoefOK r E ab) {ls : List (List X)}
    (hnd : ls.flatten.Nodup) (hlen : ∀ l ∈ ls, l.length ≤ E) :
    Impl (dE X E r) (refConj r ab (qftP E ls)).eval (fourM ls) (2 * (E * (8 * (1 / 2 ^ r)))) :=
  refConj_kick_impl hab (kick_qftP hnd hlen) (fourM_norm_le hnd)

end Product

/-! ### The binary grid -/

section Grid

variable (L m : ℕ)

/-- **The wires of the binary grid**: the `e_*` wires of the degree register and the `e_{u+1}`
wires of register `(u, h)`. -/
abbrev GW (L m : ℕ) := Fin (estar L) ⊕ (Σ u : Fin L, Fin m × Fin (eu L (u + 1)))

/-- **The grid in binary**, register by register, the lowest bit first. -/
def bgEnc : Enc (BGrid L m) (GW L m) where
  enc z := Sum.elim (natBits (estar L) z.1.val) fun p => natBits (eu L (p.1 + 1)) (z.2 p.1 p.2.1).val p.2.2
  dec x := (((bitsNat fun j => x (.inl j) : ℕ) : ZMod (2 ^ estar L)),
    fun u h => ((bitsNat fun j => x (.inr ⟨u, (h, j)⟩) : ℕ) : ZMod (2 ^ eu L (u + 1))))
  dec_enc z := by
    obtain ⟨z₀, zs⟩ := z
    refine Prod.ext ?_ ?_
    · show (((bitsNat (natBits (estar L) z₀.val)) : ℕ) : ZMod (2 ^ estar L)) = z₀
      rw [bitsNat_natBits (ZMod.val_lt z₀), ZMod.natCast_zmod_val]
    · funext u h
      show (((bitsNat (natBits (eu L (u + 1)) (zs u h).val)) : ℕ) : ZMod (2 ^ eu L (u + 1))) = zs u h
      rw [bitsNat_natBits (ZMod.val_lt (zs u h)), ZMod.natCast_zmod_val]

/-- **Every basis state of the grid wires is a code.** -/
theorem bgEnc_enc_dec (x : St (GW L m)) : (bgEnc L m).enc ((bgEnc L m).dec x) = x := by
  funext v
  rcases v with j | ⟨u, h, j⟩
  · show natBits (estar L) (((bitsNat fun j => x (.inl j) : ℕ) : ZMod (2 ^ estar L))).val j = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsNat_lt _), natBits_bitsNat]
  · show natBits (eu L (u + 1)) (((bitsNat fun j => x (.inr ⟨u, (h, j)⟩) : ℕ) :
      ZMod (2 ^ eu L (u + 1)))).val j = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsNat_lt _), natBits_bitsNat]

/-- The wires of register `(u, h)`, the lowest bit first. -/
def regW (u : Fin L) (h : Fin m) : List (GW L m) :=
  (List.finRange (eu L (u + 1))).map fun j => Sum.inr ⟨u, (h, j)⟩

/-- **The registers of the grid**: the degree register, then the registers `(u, h)`. -/
def bgLists : List (List (GW L m)) :=
  (List.finRange (estar L)).map Sum.inl :: (List.ofFn fun u : Fin L => List.ofFn fun h : Fin m =>
    regW L m u h).flatten

theorem mem_regW {u : Fin L} {h : Fin m} {v : GW L m} :
    v ∈ regW L m u h ↔ ∃ j, v = Sum.inr ⟨u, (h, j)⟩ := by
  simp only [regW, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩

theorem regW_nodup (u : Fin L) (h : Fin m) : (regW L m u h).Nodup :=
  (List.nodup_finRange _).map fun j j' e => by simpa using e

theorem mem_regsW {l : List (GW L m)} :
    l ∈ (List.ofFn fun u : Fin L => List.ofFn fun h : Fin m => regW L m u h).flatten ↔
      ∃ u h, l = regW L m u h := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l', hl', hl⟩
    obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hl'
    obtain ⟨h, rfl⟩ := List.mem_ofFn.1 hl
    exact ⟨u, h, rfl⟩
  · rintro ⟨u, h, rfl⟩
    exact ⟨_, List.mem_ofFn.2 ⟨u, rfl⟩, List.mem_ofFn.2 ⟨h, rfl⟩⟩

theorem bgLists_nodup : (bgLists L m).flatten.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro v
  rw [List.count_flatten]
  rcases v with j | ⟨u, h, j⟩
  · rw [bgLists, List.map_cons, List.sum_cons]
    have h0 : List.count (Sum.inl j : GW L m) ((List.finRange (estar L)).map Sum.inl) ≤ 1 :=
      (List.nodup_iff_count_le_one.1 ((List.nodup_finRange _).map Sum.inl_injective)) _
    have h1 : ((List.ofFn fun u : Fin L => List.ofFn fun h : Fin m => regW L m u h).flatten.map
        (List.count (Sum.inl j : GW L m))).sum = 0 := by
      refine List.sum_eq_zero fun n hn => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
      obtain ⟨u, h, rfl⟩ := (mem_regsW L m).1 hl
      exact List.count_eq_zero.2 fun hm => by
        obtain ⟨j', hj'⟩ := (mem_regW L m).1 hm
        exact Sum.inl_ne_inr hj'
    omega
  · rw [bgLists, List.map_cons, List.sum_cons]
    have h0 : List.count (Sum.inr ⟨u, (h, j)⟩ : GW L m)
        ((List.finRange (estar L)).map Sum.inl) = 0 :=
      List.count_eq_zero.2 fun hm => by
        obtain ⟨j', _, hj'⟩ := List.mem_map.1 hm
        exact Sum.inl_ne_inr hj'
    rw [h0, zero_add]
    simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rw [Finset.sum_eq_single u, Finset.sum_eq_single h]
    · exact (List.nodup_iff_count_le_one.1 (regW_nodup L m u h)) _
    · intro h' _ hh'
      exact List.count_eq_zero.2 fun hm => by
        obtain ⟨j', hj'⟩ := (mem_regW L m).1 hm
        simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at hj'
        exact hh' hj'.1.symm
    · simp
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun h' _ => List.count_eq_zero.2 fun hm => ?_
      obtain ⟨j', hj'⟩ := (mem_regW L m).1 hm
      simp only [Sum.inr.injEq, Sigma.mk.injEq] at hj'
      exact hu' hj'.1.symm
    · simp

theorem mem_bgLists (v : GW L m) : ∃ l ∈ bgLists L m, v ∈ l := by
  rcases v with j | ⟨u, h, j⟩
  · exact ⟨_, List.mem_cons_self, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩
  · exact ⟨regW L m u h, List.mem_cons_of_mem _ ((mem_regsW L m).2 ⟨u, h, rfl⟩),
      (mem_regW L m).2 ⟨j, rfl⟩⟩

theorem eu_le_estar {u : ℕ} (hu : 1 ≤ u) (huL : u ≤ L) : eu L u ≤ estar L := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 := (lt_eu_iff hu huL (estar L)).1 hlt
  have h2 := two_mul_lt_pow_estar L
  have h3 : 2 ^ estar L ≤ u * 2 ^ estar L := Nat.le_mul_of_pos_left _ hu
  omega

theorem bgLists_length_le : ∀ l ∈ bgLists L m, l.length ≤ estar L := by
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · simp
  · obtain ⟨u, h, rfl⟩ := (mem_regsW L m).1 hl
    simp only [regW, List.length_map, List.length_finRange]
    exact eu_le_estar L (by omega) (by omega)

/-- The numbers on the registers of a code are the coordinates. -/
theorem numL_bgEnc_inl (z : BGrid L m) :
    numL ((List.finRange (estar L)).map Sum.inl) ((bgEnc L m).enc z) = z.1.val := by
  rw [numL_map_finRange]
  show bitsNat (natBits (estar L) z.1.val) = _
  rw [bitsNat_natBits (ZMod.val_lt _)]

theorem numL_bgEnc_reg (z : BGrid L m) (u : Fin L) (h : Fin m) :
    numL (regW L m u h) ((bgEnc L m).enc z) = (z.2 u h).val := by
  rw [regW, numL_map_finRange]
  show bitsNat (natBits (eu L (u + 1)) (z.2 u h).val) = _
  rw [bitsNat_natBits (ZMod.val_lt _)]

theorem card_bgrid :
    Fintype.card (BGrid L m) = 2 ^ (estar L + ∑ u : Fin L, m * eu L (u + 1)) := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_pi, pow_add]
  congr 1
  have e : ∀ u : Fin L, Fintype.card (Fin m → ZMod (2 ^ eu L (u + 1))) = 2 ^ (m * eu L (u + 1)) := by
    intro u
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  rw [Finset.prod_congr rfl fun u _ => e u, Finset.prod_pow_eq_pow_sum]

theorem bgridNorm_eq : Bin.bgridNorm L m = isq (estar L + ∑ u : Fin L, m * eu L (u + 1)) := by
  rw [Bin.bgridNorm, card_bgrid, isq, Nat.cast_pow, Nat.cast_ofNat, sqrt_two_pow, inv_pow,
    Complex.ofReal_pow]

theorem isq_add (a b : ℕ) : isq (a + b) = isq a * isq b := by
  rw [isq, isq, isq, pow_add]

theorem isq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) : isq (∑ i ∈ s, f i) = ∏ i ∈ s, isq (f i) := by
  simp only [isq]
  rw [Finset.prod_pow_eq_pow_sum]

theorem isq_mul (a b : ℕ) : isq (a * b) = isq b ^ a := by
  rw [isq, isq, ← pow_mul, mul_comm]

theorem regW_length (u : Fin L) (h : Fin m) : (regW L m u h).length = eu L (u + 1) := by
  simp [regW]

theorem prod_bgLists {M : Type*} [CommMonoid M] (f : List (GW L m) → M) :
    ((bgLists L m).map f).prod =
      f ((List.finRange (estar L)).map Sum.inl) * ∏ u : Fin L, ∏ h : Fin m, f (regW L m u h) := by
  simp only [bgLists, List.map_cons, List.prod_cons, List.map_flatten, List.prod_flatten,
    List.map_ofFn, List.prod_ofFn, Function.comp_def]

theorem sum_bgLists (f : List (GW L m) → ℕ) :
    ((bgLists L m).map f).sum =
      f ((List.finRange (estar L)).map Sum.inl) + ∑ u : Fin L, ∑ h : Fin m, f (regW L m u h) := by
  simp only [bgLists, List.map_cons, List.sum_cons, List.map_flatten, List.sum_flatten,
    List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- **On the codes, the transforms of the registers are the grid Fourier transform.** -/
theorem fourM_bgrid :
    fourM (bgLists L m) * (bgEnc L m).emb = (bgEnc L m).emb * Bin.fourierMat (L := L) (nR := m) := by
  ext x g
  rw [Matrix.mul_apply, Finset.sum_eq_single ((bgEnc L m).enc g), Matrix.mul_apply,
    Finset.sum_eq_single ((bgEnc L m).dec x)]
  · simp only [Enc.emb, basisEmb, Matrix.of_apply, ite_true, mul_one, one_mul, bgEnc_enc_dec,
      Bin.fourierMat, fourM]
    rw [ite_eq_left fun w hw => absurd (mem_bgLists L m w) (by
      rintro ⟨l, hl, hwl⟩; exact hw l hl hwl)]
    set g' := (bgEnc L m).dec x with hg'
    have hx : x = (bgEnc L m).enc g' := (bgEnc_enc_dec L m x).symm
    rw [hx, prod_bgLists]
    simp only [List.length_map, List.length_finRange, numL_bgEnc_inl, numL_bgEnc_reg, regW_length]
    rw [bgridNorm_eq, chiB, isq_add, isq_sum]
    simp only [stdAddChar_mul_eq_ephase, isq_mul]
    have hreg : ∀ u : Fin L, (∏ h : Fin m, isq (eu L (u + 1)) *
        ephase (eu L (u + 1)) ((g'.2 u h).val * (g.2 u h).val)) =
        isq (eu L (u + 1)) ^ m * ∏ h : Fin m, ephase (eu L (u + 1)) ((g.2 u h).val * (g'.2 u h).val) := by
      intro u
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      exact Finset.prod_congr rfl fun h _ => by rw [Nat.mul_comm]
    rw [Finset.prod_congr rfl fun u _ => hreg u, Finset.prod_mul_distrib, Nat.mul_comm g.1.val]
    ring
  · intro b _ hb
    simp only [Enc.emb, basisEmb, Matrix.of_apply]
    rw [ite_eq_right (fun h => hb (by rw [h, Enc.dec_enc])), zero_mul]
  · simp
  · intro b _ hb
    simp only [Enc.emb, basisEmb, Matrix.of_apply, ite_eq_right hb, mul_zero]
  · simp

/-- **The product transform of the grid on one reference.** -/
noncomputable def bgQft : ECirc (Xg (GW L m) (estar L)) :=
  qftP (estar L) (bgLists L m)

/-- **The grid Fourier transform in elementary gates** (H.4): the reference of `e_*` qubits
prepared by coefficient rotations with coefficients `ab`, the transforms of all registers, and the
reference unprepared, implement `Bin.fourierMat` on clean wires to `2·e_*·8·2^{-r}`. -/
theorem refGridQft_impl {r : ℕ} {ab : Fin (estar L) → ℤ × ℤ} (hab : CoefOK r (estar L) ab) :
    Impl ((dE (GW L m) (estar L) r).comp (bgEnc L m)) (refConj r ab (bgQft L m)).eval
      (Bin.fourierMat (L := L) (nR := m)) (2 * (estar L * (8 * (1 / 2 ^ r)))) :=
  Impl.comp_exact (refQftP_impl hab (bgLists_nodup L m) (bgLists_length_le L m)) (fourM_bgrid L m)

theorem sum_fin_eu (f : ℕ → ℕ) : ∑ u : Fin L, f (eu L (u + 1)) = ∑ u ∈ Finset.Icc 1 L, f (eu L u) := by
  rw [Fin.sum_univ_eq_sum_range (fun u => f (eu L (u + 1))) L, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun u => f (eu L u)) 0 L 1]
  rfl

theorem sum_fin_eu_lt (hL : 1 ≤ L) : ∑ u : Fin L, eu L (u + 1) < 2 * L := by
  have h := sum_fin_eu L (fun e => e)
  rw [h]
  exact sum_eu_lt hL

theorem sum_fin_eu_sq_lt (hL : 1 ≤ L) : ∑ u : Fin L, eu L (u + 1) ^ 2 < 6 * L := by
  have h := sum_fin_eu L (fun e => e ^ 2)
  rw [h]
  exact sum_eu_sq_lt hL

/-- **The gates of the product transform** with its reference: `O(m L + e_*²)` for the transforms
(`Refined.sum_eu_sq_lt`: `∑ e_u² < 6L`) and `O(e_* r)` for preparing and unpreparing the
reference. -/
theorem length_refGridQft_le (r : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (hL : 1 ≤ L) :
    (refConj r ab (bgQft L m)).length ≤
      2 * estar L * (2742 * r + 4587) + 675 * (estar L ^ 2 + 6 * m * L) +
        618 * (estar L + 2 * m * L) := by
  have h1 := length_refConj_le (X := GW L m) (r := r) ab (bgQft L m)
  have h2 := length_qftP_le (E := estar L) (bgLists L m)
  have hsum : ((bgLists L m).map fun l => 675 * l.length ^ 2 + 618 * l.length).sum =
      675 * (estar L ^ 2 + m * ∑ u : Fin L, eu L (u + 1) ^ 2) +
        618 * (estar L + m * ∑ u : Fin L, eu L (u + 1)) := by
    rw [sum_bgLists]
    simp only [regW_length, List.length_map, List.length_finRange, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have e : ∀ x : Fin L, m * (675 * eu L (↑x + 1) ^ 2 + 618 * eu L (↑x + 1)) =
        675 * (m * eu L (↑x + 1) ^ 2) + 618 * (m * eu L (↑x + 1)) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hq := sum_fin_eu_sq_lt L hL
  have hl := sum_fin_eu_lt L hL
  have hq' : m * ∑ u : Fin L, eu L (u + 1) ^ 2 ≤ 6 * m * L := by nlinarith
  have hl' : m * ∑ u : Fin L, eu L (u + 1) ≤ 2 * m * L := by nlinarith
  rw [hsum] at h2
  unfold bgQft at h1 ⊢
  nlinarith

/-- **The wires of the product transform with its reference.** -/
theorem card_gridWf (r : ℕ) (hL : 1 ≤ L) :
    Fintype.card (Wf (GW L m) (estar L) r) ≤ 10 * estar L + 2 * m * L + 12 * r + 18 := by
  rw [card_Wf]
  have hc : Fintype.card (GW L m) = estar L + ∑ u : Fin L, m * eu L (u + 1) := by
    rw [Fintype.card_eq_nat_card, Nat.card_sum, Nat.card_sigma]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  have hl := sum_fin_eu_lt L hL
  have hl' : ∑ u : Fin L, m * eu L (u + 1) ≤ 2 * m * L := by
    rw [← Finset.mul_sum]; nlinarith
  rw [hc]
  omega

end Grid

end GridQ

end Refined

end LinearQuerySynthesis
