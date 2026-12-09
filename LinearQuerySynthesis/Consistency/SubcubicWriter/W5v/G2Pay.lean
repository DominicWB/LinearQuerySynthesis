import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2PayIface
import LinearQuerySynthesis.Consistency.RowLayout.W5bh.Row

set_option autoImplicit false

/-! Supporting definitions and lemmas (`encGt_length`, `encGtL_length`, `out_le_work'`, `lt_two_pow_of_size_le`, `tailX_pos`, `tailWork_eq`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload

/-! ## Generic facts -/

theorem encGt_length (g : Gt) : (encGt g).length = 3 := by cases g <;> rfl

theorem encGtL_length (gs : List Gt) : (encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [encGtL, List.flatMap_cons, List.length_append, encGt_length, List.length_cons] at ih ⊢
    rw [ih]; ring

theorem out_le_work' {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {xs : List ℤ} {m : Mem} (hk : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  have h1 := run_len_work T xs m
  rw [h.run xs m hk hp, List.length_append] at h1
  have := h.work xs m hk hp
  omega

theorem lt_two_pow_of_size_le {v Z : ℕ} (h : v.size ≤ Z) : v < 2 ^ Z :=
  lt_of_lt_of_le (Nat.lt_size_self v) (Nat.pow_le_pow_right (by decide) h)

theorem tailX_pos (C₀ n p i j : ℕ) : 1 ≤ (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ j :=
  Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))

theorem tailWork_eq (C₀ n p i c j : ℕ) :
    tailWork C₀ n p i c j = c * ((dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ j) := by
  unfold tailWork; ring

theorem tailWork_mono {C₀ n p i c c' j j' : ℕ} (hc : c ≤ c') (hj : j ≤ j') :
    tailWork C₀ n p i c j ≤ tailWork C₀ n p i c' j' := by
  unfold tailWork
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc)
    (Nat.pow_le_pow_right (by omega) hj)

theorem const_le_tailWork (C₀ n p i a j : ℕ) : a ≤ tailWork C₀ n p i a j := by
  rw [tailWork_eq]; exact Nat.le_mul_of_pos_right _ (tailX_pos C₀ n p i j)


/-- `blen`, then `L - L₀`, `/ 3`, `b + ·`: the next first wire, from the gate count read off the
output length. -/
theorem stepBase {k iL ib g bv : ℕ} {e : ℕ → List ℤ} {lv : ℕ → ℕ} {Q : ℕ → Mem → Prop}
    {body : LProg} {out : List ℤ} {W B : ℕ}
    (he : ∀ L, (e L).length = k) (hL : ∀ L, (e L).getD iL 0 = (lv L : ℤ))
    (hb : ∀ L, (e L).getD ib 0 = (bv : ℤ)) (hiL : iL < k) (hib : ib < k)
    (hT : IsTwin body (k + 4)
      (fun ys m => ∃ L, ys = e L ++ [((lv L + 3 * g : ℕ) : ℤ), ((3 * g : ℕ) : ℤ), (g : ℤ), ((bv + g : ℕ) : ℤ)] ∧
        m.buf.length = lv L + 3 * g ∧ Q L m)
      (fun _ _ => out) (fun _ => W) (fun _ => B))
    (hv : ∀ Z, B ≤ Z → bv + g < 2 ^ Z) :
    IsTwin (.blen (.bind .sub (.var k) (.var iL) (.bind .div (.var (k + 1)) (.lit 3)
        (.bind .add (.var ib) (.var (k + 2)) body))))
      k (fun xs m => ∃ L, xs = e L ∧ m.buf.length = lv L + 3 * g ∧ Q L m) (fun _ _ => out)
      (fun _ => W + 4) (fun _ => B) := by
  -- level k + 3: `bind add`
  have h3 : IsTwin (.bind .add (.var ib) (.var (k + 2)) body) (k + 3)
      (fun ys m => ∃ L, ys = e L ++ [((lv L + 3 * g : ℕ) : ℤ), ((3 * g : ℕ) : ℤ), (g : ℤ)] ∧
        m.buf.length = lv L + 3 * g ∧ Q L m) (fun _ _ => out) (fun _ => W + 1) (fun _ => B) := by
    refine TW5.bind .add (.var ib) (.var (k + 2)) (by show ib < k + 3; omega) (by show k + 2 < k + 3; omega) hT
      ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_rfl) ?_
    · rintro xs m - ⟨L, rfl, hm, hq⟩
      refine ⟨L, ?_, hm, hq⟩
      have e1 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ), ((3 * g : ℕ) : ℤ), (g : ℤ)]).getD ib 0 = (bv : ℤ) := by
        rw [getD_append_lt (by rw [he]; exact hib)]; exact hb L
      have e2 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ), ((3 * g : ℕ) : ℤ), (g : ℤ)]).getD (k + 2) 0 = (g : ℤ) := by
        simp [List.getD_eq_getElem?_getD, he]
      have v : (bv : ℤ) + (g : ℤ) = ((bv + g : ℕ) : ℤ) := by push_cast; ring
      simp only [Atom.ev, e1, e2, Op.app, v, List.append_assoc, List.cons_append, List.nil_append]
    · rintro Z xs m - ⟨L, rfl, -, -⟩ hBZ - - - -
      have e1 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ), ((3 * g : ℕ) : ℤ), (g : ℤ)]).getD ib 0 = (bv : ℤ) := by
        rw [getD_append_lt (by rw [he]; exact hib)]; exact hb L
      have e2 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ), ((3 * g : ℕ) : ℤ), (g : ℤ)]).getD (k + 2) 0 = (g : ℤ) := by
        simp [List.getD_eq_getElem?_getD, he]
      have v : (bv : ℤ) + (g : ℤ) = ((bv + g : ℕ) : ℤ) := by push_cast; ring
      simp only [Atom.ev, e1, e2, Op.app, v, Int.natAbs_natCast]
      exact hv Z hBZ
  -- level k + 2: `bind div`
  have h2 : IsTwin (.bind .div (.var (k + 1)) (.lit 3) (.bind .add (.var ib) (.var (k + 2)) body)) (k + 2)
      (fun ys m => ∃ L, ys = e L ++ [((lv L + 3 * g : ℕ) : ℤ), ((3 * g : ℕ) : ℤ)] ∧
        m.buf.length = lv L + 3 * g ∧ Q L m) (fun _ _ => out) (fun _ => W + 2) (fun _ => B) := by
    refine TW5.bind .div (.var (k + 1)) (.lit 3) (by show k + 1 < k + 2; omega) trivial h3
      ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_rfl) ?_
    · rintro xs m - ⟨L, rfl, hm, hq⟩
      refine ⟨L, ?_, hm, hq⟩
      have e1 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ), ((3 * g : ℕ) : ℤ)]).getD (k + 1) 0 = ((3 * g : ℕ) : ℤ) := by
        simp [List.getD_eq_getElem?_getD, he]
      have v : ((3 * g : ℕ) : ℤ) / 3 = (g : ℤ) := by push_cast; omega
      simp only [Atom.ev, e1, Op.app, v, List.append_assoc, List.cons_append, List.nil_append]
    · rintro Z xs m - ⟨L, rfl, hm, -⟩ - - hM h1 -
      have e1 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ), ((3 * g : ℕ) : ℤ)]).getD (k + 1) 0 = ((3 * g : ℕ) : ℤ) := by
        simp [List.getD_eq_getElem?_getD, he]
      have v : ((3 * g : ℕ) : ℤ) / 3 = (g : ℤ) := by push_cast; omega
      simp only [Atom.ev, e1, Op.app, v, Int.natAbs_natCast]
      have := hM.2.2.1
      omega
  -- level k + 1: `bind sub`
  have h1 : IsTwin (.bind .sub (.var k) (.var iL) (.bind .div (.var (k + 1)) (.lit 3)
        (.bind .add (.var ib) (.var (k + 2)) body))) (k + 1)
      (fun ys m => ∃ L, ys = e L ++ [((lv L + 3 * g : ℕ) : ℤ)] ∧ m.buf.length = lv L + 3 * g ∧ Q L m)
      (fun _ _ => out) (fun _ => W + 3) (fun _ => B) := by
    refine TW5.bind .sub (.var k) (.var iL) (by show k < k + 1; omega) (by show iL < k + 1; omega) h2
      ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_rfl) ?_
    · rintro xs m - ⟨L, rfl, hm, hq⟩
      refine ⟨L, ?_, hm, hq⟩
      have e1 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ)]).getD k 0 = ((lv L + 3 * g : ℕ) : ℤ) := by
        simp [List.getD_eq_getElem?_getD, he]
      have e2 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ)]).getD iL 0 = (lv L : ℤ) := by
        rw [getD_append_lt (by rw [he]; exact hiL)]; exact hL L
      have v : ((lv L + 3 * g : ℕ) : ℤ) - (lv L : ℤ) = ((3 * g : ℕ) : ℤ) := by push_cast; ring
      simp only [Atom.ev, e1, e2, Op.app, v, List.append_assoc, List.cons_append, List.nil_append]
    · rintro Z xs m - ⟨L, rfl, hm, -⟩ - - hM h1 -
      have e1 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ)]).getD k 0 = ((lv L + 3 * g : ℕ) : ℤ) := by
        simp [List.getD_eq_getElem?_getD, he]
      have e2 : (e L ++ [((lv L + 3 * g : ℕ) : ℤ)]).getD iL 0 = (lv L : ℤ) := by
        rw [getD_append_lt (by rw [he]; exact hiL)]; exact hL L
      have v : ((lv L + 3 * g : ℕ) : ℤ) - (lv L : ℤ) = ((3 * g : ℕ) : ℤ) := by push_cast; ring
      simp only [Atom.ev, e1, e2, Op.app, v, Int.natAbs_natCast]
      have := hM.2.2.1
      omega
  -- level k: `blen`
  refine IsTwin.blen h1 ?_ _ _ (fun _ _ _ _ => by omega) (fun _ _ _ _ _ hBZ _ _ _ _ => hBZ)
  rintro xs m - ⟨L, rfl, hm, hq⟩
  exact ⟨L, by rw [hm], hm, hq⟩

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis
