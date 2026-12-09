import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.LvTop

set_option autoImplicit false

/-!
* **`cpyL A jr o rs`** writes register `rs[k]` into cell `o + k` of array `A` (index register `jr`);
* **`cpyM jr ws`** does this for a list of arrays `ws = [(A, rs), …]` with distinct names;
* **`movL ps`** copies register `r` into register `d` for each pair `(d, r)`.

Each comes with its values, frame and a time linear in the number of cells, the array names' sizes and the
width `W` of the indices and values.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen

/-- **Copy registers `rs` into cells `o, o + 1, …` of array `A`.** -/
def cpyL (A jr : ℕ) : ℕ → List ℕ → Prog
  | _, [] => .skip
  | o, r :: rs => .seq (.ins (.mov (.reg jr) (.imm (o : ℤ))))
      (.seq (.ins (.mov (.idx A jr) (.reg r))) (cpyL A jr (o + 1) rs))

theorem size_le_of_lt {x W : ℕ} (h : x < 2 ^ W) : x.size ≤ W  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Dense.size_le_of_lt, *]

theorem cpyL_spec (A jr W : ℕ) (hjr : jr < 2 ^ W) : ∀ (rs : List ℕ) (o : ℕ) (s : St),
    (∀ r ∈ rs, r ≠ jr ∧ r < 2 ^ W ∧ (s.reg r).natAbs < 2 ^ W) → o + rs.length ≤ 2 ^ W →
    (∀ j, ((cpyL A jr o rs).run s).val.arr A j =
        if o ≤ j ∧ j < o + rs.length then s.reg (rs.getD (j - o) 0) else s.arr A j) ∧
    (∀ B, B ≠ A → ((cpyL A jr o rs).run s).val.arr B = s.arr B) ∧
    (∀ r, r ≠ jr → ((cpyL A jr o rs).run s).val.reg r = s.reg r) ∧
    ((cpyL A jr o rs).run s).val.out = s.out ∧
    ((cpyL A jr o rs).run s).cost ≤ rs.length * (A.size + 9 * W + 5)
  | [], o, s, _, _ => by
    refine ⟨fun j => ?_, fun _ _ => rfl, fun _ _ => rfl, rfl, by simp [cpyL]⟩
    rw [ite_eq_right (by simp)]; rfl
  | r :: rs, o, s, hr, ho => by
    obtain ⟨hrj, hrW, hvW⟩ := hr r (by simp)
    set s1 := s.setReg jr (o : ℤ) with hs1
    have e1r : s1.reg r = s.reg r := by
      rw [hs1]; simp only [St.setReg]; rw [Function.update_of_ne hrj]
    have e1j : s1.reg jr = (o : ℤ) := by rw [hs1]; simp [St.setReg]
    set s2 := s1.setArr A o (s.reg r) with hs2
    have hrun : ((cpyL A jr o (r :: rs)).run s) =
        ⟨((cpyL A jr (o + 1) rs).run s2).val,
          (((o : ℤ).natAbs.size + 1) + acc jr (o : ℤ)) +
            ((acc r (s.reg r) + (acc jr (o : ℤ) + (A.size + acc o (s.reg r)))) +
              ((cpyL A jr (o + 1) rs).run s2).cost)⟩ := by
      show Cnt.mk _ _ = _
      simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost]
      rw [e1r, e1j]
      simp only [Int.toNat_natCast]
      rfl
    have hr' : ∀ r' ∈ rs, r' ≠ jr ∧ r' < 2 ^ W ∧ (s2.reg r').natAbs < 2 ^ W := by
      intro r' hr'
      obtain ⟨a, b, c⟩ := hr r' (by simp [hr'])
      refine ⟨a, b, ?_⟩
      have : s2.reg r' = s.reg r' := by
        rw [hs2]; show s1.reg r' = s.reg r'
        rw [hs1]; simp only [St.setReg]; rw [Function.update_of_ne a]
      rw [this]; exact c
    have ho' : o + 1 + rs.length ≤ 2 ^ W := by simp at ho; omega
    obtain ⟨i1, i2, i3, i4, i5⟩ := cpyL_spec A jr W hjr rs (o + 1) s2 hr' ho'
    rw [hrun]
    refine ⟨fun j => ?_, fun B hB => ?_, fun r' hr' => ?_, ?_, ?_⟩
    · simp only at i1 ⊢
      rw [i1 j]
      by_cases hj : j = o
      · subst hj
        rw [ite_eq_right (by omega), ite_eq_left (by simp)]
        rw [hs2]; simp [St.setArr]
      · have e2 : s2.arr A j = s.arr A j := by
          rw [hs2]; simp only [St.setArr]; rw [Function.update_self, Function.update_of_ne hj]; rfl
        by_cases hk : o + 1 ≤ j ∧ j < o + 1 + rs.length
        · rw [ite_eq_left hk, ite_eq_left (by simp; omega)]
          have : j - o = (j - (o + 1)) + 1 := by omega
          rw [this]
          have e3 : s2.reg (rs.getD (j - (o + 1)) 0) = s.reg (rs.getD (j - (o + 1)) 0) := by
            rw [hs2]; show s1.reg _ = _
            have hm : rs.getD (j - (o + 1)) 0 ∈ rs := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
            rw [hs1]; simp only [St.setReg]; rw [Function.update_of_ne (hr _ (List.mem_cons_of_mem _ hm)).1]
          rw [e3]; simp
        · rw [ite_eq_right hk, ite_eq_right (by simp; omega), e2]
    · simp only at i2 ⊢
      rw [i2 B hB, hs2]; simp only [St.setArr]; rw [Function.update_of_ne hB]; rfl
    · simp only at i3 ⊢
      rw [i3 r' hr', hs2]; show s1.reg r' = s.reg r'
      rw [hs1]; simp only [St.setReg]; rw [Function.update_of_ne hr']
    · simp only at i4 ⊢; rw [i4]; rfl
    · simp only at i5 ⊢
      have ho1 : o < 2 ^ W := by simp at ho; omega
      have h1 : (o : ℤ).natAbs.size ≤ W := by simp only [Int.natAbs_natCast]; exact size_le_of_lt ho1
      have h2 : jr.size ≤ W := size_le_of_lt hjr
      have h3 : r.size ≤ W := size_le_of_lt hrW
      have h4 : (s.reg r).natAbs.size ≤ W := size_le_of_lt hvW
      have h5 : o.size ≤ W := size_le_of_lt ho1
      unfold acc
      simp only [List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Copy a list of register lists into arrays** (distinct names). -/
def cpyM (jr : ℕ) : List (ℕ × List ℕ) → Prog
  | [] => .skip
  | w :: ws => .seq (cpyL w.1 jr 0 w.2) (cpyM jr ws)

theorem cpyM_spec (jr W Am : ℕ) (hjr : jr < 2 ^ W) : ∀ (ws : List (ℕ × List ℕ)) (s : St),
    ws.Pairwise (fun a b => a.1 ≠ b.1) →
    (∀ w ∈ ws, w.1 ≤ Am ∧ w.2.length ≤ 2 ^ W ∧ ∀ r ∈ w.2, r ≠ jr ∧ r < 2 ^ W ∧ (s.reg r).natAbs < 2 ^ W) →
    (∀ w ∈ ws, ∀ j, ((cpyM jr ws).run s).val.arr w.1 j =
        if j < w.2.length then s.reg (w.2.getD j 0) else s.arr w.1 j) ∧
    (∀ B, (∀ w ∈ ws, w.1 ≠ B) → ((cpyM jr ws).run s).val.arr B = s.arr B) ∧
    (∀ r, r ≠ jr → ((cpyM jr ws).run s).val.reg r = s.reg r) ∧
    ((cpyM jr ws).run s).val.out = s.out ∧
    ((cpyM jr ws).run s).cost ≤ (ws.map fun w => w.2.length).sum * (Am.size + 9 * W + 5)
  | [], s, _, _ => ⟨fun w hw => by simp at hw, fun _ _ => rfl, fun _ _ => rfl, rfl, by simp [cpyM]⟩
  | w :: ws, s, hP, hw => by
    rw [List.pairwise_cons] at hP
    obtain ⟨hA, hL, hR⟩ := hw w (by simp)
    obtain ⟨a1, a2, a3, a4, a5⟩ := cpyL_spec w.1 jr W hjr w.2 0 s hR (by omega)
    set s1 := ((cpyL w.1 jr 0 w.2).run s).val with hs1
    have hw' : ∀ w' ∈ ws, w'.1 ≤ Am ∧ w'.2.length ≤ 2 ^ W ∧
        ∀ r ∈ w'.2, r ≠ jr ∧ r < 2 ^ W ∧ (s1.reg r).natAbs < 2 ^ W := by
      intro w' hw'
      obtain ⟨b1, b2, b3⟩ := hw w' (by simp [hw'])
      exact ⟨b1, b2, fun r hr => ⟨(b3 r hr).1, (b3 r hr).2.1, by rw [a3 r (b3 r hr).1]; exact (b3 r hr).2.2⟩⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := cpyM_spec jr W Am hjr ws s1 hP.2 hw'
    have hrun : (cpyM jr (w :: ws)).run s = ⟨((cpyM jr ws).run s1).val,
        ((cpyL w.1 jr 0 w.2).run s).cost + ((cpyM jr ws).run s1).cost⟩ := rfl
    rw [hrun]
    refine ⟨fun w' hw' j => ?_, fun B hB => ?_, fun r hr => ?_, ?_, ?_⟩
    · simp only
      rcases List.mem_cons.1 hw' with h | h
      · subst h
        rw [c2 w'.1 (fun x hx => (hP.1 x hx).symm), a1 j]
        simp
      · rw [c1 w' h j]
        have hne : w'.1 ≠ w.1 := (hP.1 w' h).symm
        rw [a2 _ hne]
        by_cases hj : j < w'.2.length
        · rw [ite_eq_left hj, ite_eq_left hj]
          have hm : w'.2.getD j 0 ∈ w'.2 := by
            rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
          rw [a3 _ ((hw w' (by simp [h])).2.2 _ hm).1]
        · rw [ite_eq_right hj, ite_eq_right hj]
    · simp only
      rw [c2 B (fun x hx => hB x (by simp [hx])), a2 B (fun h => hB w (by simp) h.symm)]
    · simp only; rw [c3 r hr, a3 r hr]
    · simp only; rw [c4, a4]
    · simp only
      have hsz : w.1.size ≤ Am.size := Nat.size_le_size hA
      have e : (cpyL w.1 jr 0 w.2).run s = ⟨s1, ((cpyL w.1 jr 0 w.2).run s).cost⟩ := rfl
      have a5' : ((cpyL w.1 jr 0 w.2).run s).cost ≤ w.2.length * (Am.size + 9 * W + 5) :=
        a5.trans (Nat.mul_le_mul_left _ (by omega))
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mul]
      omega

/-- **Copy registers into registers.** -/
def movL : List (ℕ × ℕ) → Prog
  | [] => .skip
  | x :: ps => .seq (.ins (.mov (.reg x.1) (.reg x.2))) (movL ps)

theorem movL_spec (W : ℕ) : ∀ (ps : List (ℕ × ℕ)) (s : St),
    ps.Pairwise (fun a b => a.1 ≠ b.1) → (∀ x ∈ ps, ∀ y ∈ ps, x.1 ≠ y.2) →
    (∀ x ∈ ps, x.1 < 2 ^ W ∧ x.2 < 2 ^ W ∧ (s.reg x.2).natAbs < 2 ^ W) →
    (∀ x ∈ ps, ((movL ps).run s).val.reg x.1 = s.reg x.2) ∧
    (∀ r, (∀ x ∈ ps, x.1 ≠ r) → ((movL ps).run s).val.reg r = s.reg r) ∧
    ((movL ps).run s).val.arr = s.arr ∧ ((movL ps).run s).val.out = s.out ∧
    ((movL ps).run s).cost ≤ ps.length * (4 * W + 2)
  | [], s, _, _, _ => ⟨fun x hx => by simp at hx, fun _ _ => rfl, rfl, rfl, by simp [movL]⟩
  | x :: ps, s, hP, hD, hB => by
    rw [List.pairwise_cons] at hP
    set s1 := s.setReg x.1 (s.reg x.2) with hs1
    have e1 : ∀ r, r ≠ x.1 → s1.reg r = s.reg r := by
      intro r hr; rw [hs1]; simp only [St.setReg]; rw [Function.update_of_ne hr]
    have hB' : ∀ y ∈ ps, y.1 < 2 ^ W ∧ y.2 < 2 ^ W ∧ (s1.reg y.2).natAbs < 2 ^ W := by
      intro y hy
      obtain ⟨b1, b2, b3⟩ := hB y (by simp [hy])
      exact ⟨b1, b2, by rw [e1 _ (hD x (by simp) y (by simp [hy])).symm]; exact b3⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := movL_spec W ps s1 hP.2
      (fun a ha b hb => hD a (by simp [ha]) b (by simp [hb])) hB'
    have hrun : (movL (x :: ps)).run s = ⟨((movL ps).run s1).val,
        (acc x.2 (s.reg x.2) + acc x.1 (s.reg x.2)) + ((movL ps).run s1).cost⟩ := rfl
    rw [hrun]
    refine ⟨fun y hy => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
    · simp only
      rcases List.mem_cons.1 hy with h | h
      · subst h
        rw [c2 y.1 (fun z hz => (hP.1 z hz).symm), hs1]; simp [St.setReg]
      · rw [c1 y h, e1 _ (hD x (by simp) y (by simp [h])).symm]
    · simp only
      rw [c2 r (fun z hz => hr z (by simp [hz])), e1 r (fun h => hr x (by simp) h.symm)]
    · simp only; rw [c3]; rfl
    · simp only; rw [c4]; rfl
    · simp only
      obtain ⟨b1, b2, b3⟩ := hB x (by simp)
      have := size_le_of_lt b1
      have := size_le_of_lt b2
      have := size_le_of_lt b3
      unfold acc
      simp only [List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

end W1z

end IBC

end LinearQuerySynthesis

