import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadCmp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.AllInDW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.Gd
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadArg
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun

/-!
# G: the field gadgets at gate level

* `fmulS m rd x y h = ⊕_{d < 2m-1, rd d h = 1} ⊕_{u ≤ d, d - u < m} x_u y_{d-u}`: the schoolbook value;
* `compL_fmulL`: output `h < m` of `fmulL m rd a b` holds `fmulS` of the bits on `a`, `b`;
  `compL_faddMulL`: output `h` of `faddMulL` holds `c_h + fmulS`; `comp1_fsqL`: `fsqL` is the parity
  `⊕_{u < m, rt u u h = 1} a_u`;
* the blocks of the decoder: `bcH_fmulL_eval` (`ivBD`, `nrBD`), `bcH_faddMulL_eval` (`elBD`),
  `bc1_fsqL_eval` (`ivBD`, `sBD`): their values on the bit `0` of the argument variables.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YC

open SLC

/-- **The schoolbook value** (over `𝔽₂`) of output `h` of the field product: `⊕_d [rd d h = 1] ⊕_{u+v=d}
x_u y_v`. -/
def fmulS (m : ℕ) (rd : ℕ → ℕ → ℤ) (x y : ℕ → ZMod 2) (h : ℕ) : ZMod 2 :=
  (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map fun d =>
    (((List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)).map fun u => x u * y (d - u)).sum).sum

theorem CompL.congr_val {b : Bld (List ℕ)} {ins : List ℕ} {n : ℕ} {V : ℕ → (ℕ → ZMod 2) → ZMod 2}
    (h : CompL b ins n V) {V' : ℕ → (ℕ → ZMod 2) → ZMod 2} (hV : ∀ i < n, ∀ w, V i w = V' i w) :
    CompL b ins n V' :=
  ⟨fun i hi w w' hw => by rw [← hV i hi, ← hV i hi]; exact h.1 i hi w w' hw, fun k hk => by
    obtain ⟨h1, h2, h3, h4⟩ := h.2 k hk
    exact ⟨h1, h2, h3, fun w i hi => by rw [h4 w i hi, hV i hi]⟩⟩

theorem idx_lt {m u v : ℕ} (hu : u < m) (hv : v < m) : u * m + v < m * m := by
  have : u * m + v < (u + 1) * m := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))

/-- **The field product at gate level**: output `h < m` of `fmulL m rd a b` holds the schoolbook value of
the bits on the wires `a u`, `b v` (`u, v < m`). -/
theorem compL_fmulL (m : ℕ) (rd : ℕ → ℕ → ℤ) (a b : ℕ → ℕ) :
    CompL (fmulL m rd a b) ((List.range m).map a ++ (List.range m).map b) m
      (fun h w => fmulS m rd (fun u => w (a u)) (fun v => w (b v)) h) := by
  -- stage 1: the `m²` bit products
  have hP : CompL ((List.range (m * m)).mapM fun i => andG (a (i / m)) (b (i % m)))
      ((List.range m).map a ++ (List.range m).map b) (m * m)
      (fun i w => w (a (i / m)) * w (b (i % m))) := by
    refine Comp1.mapM_range (fun i _ => comp1_andG _ _) fun i hi x hx => ?_
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hi
      · exact h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map.2 ⟨i / m, List.mem_range.2
        ((Nat.div_lt_iff_lt_mul hm).2 hi), rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨i % m, List.mem_range.2 (Nat.mod_lt _ hm), rfl⟩)
  -- stage 2: the `2m - 1` coefficients, reading the products
  have hC : ∀ P : List ℕ, P.length = m * m →
      CompL ((List.range (2 * m - 1)).mapM fun d =>
          xorL (((List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)).map fun u =>
            P.getD (u * m + (d - u)) 0))
        (P ++ []) (2 * m - 1)
        (fun d w => (((List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)).map fun u =>
          w (P.getD (u * m + (d - u)) 0)).sum) := by
    intro P hPl
    refine (Comp1.mapM_range (fun d _ => comp1_xorL _) fun d _ x hx => ?_).congr_val fun d _ w => ?_
    · rw [List.append_nil]
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
      rw [List.getD_eq_getElem _ _ (by rw [hPl]; exact idx_lt hu.1 hu.2.2)]
      exact List.getElem_mem _
    · rw [List.map_map]; rfl
  -- stage 3: the reduction
  have hO : ∀ C : List ℕ, C.length = 2 * m - 1 →
      CompL ((List.range m).mapM fun h =>
          xorL (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map fun d => C.getD d 0))
        (C ++ []) m
        (fun h w => (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map fun d =>
          w (C.getD d 0)).sum) := by
    intro C hCl
    refine (Comp1.mapM_range (fun h _ => comp1_xorL _) fun h _ x hx => ?_).congr_val fun h _ w => ?_
    · rw [List.append_nil]
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      simp only [List.mem_filter, List.mem_range] at hd
      rw [List.getD_eq_getElem _ _ (by rw [hCl]; exact hd.1)]
      exact List.getElem_mem _
    · rw [List.map_map]; rfl
  -- the composition
  have hin : ∀ P : List ℕ, P.length = m * m →
      CompL ((List.range (2 * m - 1)).mapM (fun d =>
          xorL (((List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)).map fun u =>
            P.getD (u * m + (d - u)) 0)) >>= fun C => (List.range m).mapM fun h =>
          xorL (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map fun d => C.getD d 0))
        (P ++ []) m
        (fun h w => (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map fun d =>
          (((List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)).map fun u =>
            w (P.getD (u * m + (d - u)) 0)).sum).sum) := by
    intro P hPl
    have h := (hC P hPl).bindL (ins2 := [])
      (U := fun h f _ => (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map f).sum)
      (fun j _ f f' w hff => by
        rw [List.map_congr_left fun d hd => hff d (List.mem_range.1 (List.mem_filter.1 hd).1)])
      (fun _ _ _ _ _ _ => rfl) hO
    rw [List.append_nil] at h
    exact h
  have h := hP.bindL (ins2 := [])
    (U := fun h f _ => (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map fun d =>
      (((List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)).map fun u =>
        f (u * m + (d - u))).sum).sum)
    (fun j _ f f' w hff => by
      refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
      exact hff _ (idx_lt hu.1 hu.2.2))
    (fun _ _ _ _ _ _ => rfl) hin
  rw [List.append_nil] at h
  refine h.congr_val fun h _ w => ?_
  unfold fmulS
  refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
  have hm : 0 < m := by omega
  beta_reduce
  have e1 : (u * m + (d - u)) / m = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hu.2.2, zero_add]
  have e2 : (u * m + (d - u)) % m = d - u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu.2.2]
  rw [e1, e2]

/-- **`c + a b` at gate level**: output `h < m` of `faddMulL` holds `c_h + fmulS`. -/
theorem compL_faddMulL (m : ℕ) (rd : ℕ → ℕ → ℤ) (c a b : ℕ → ℕ) :
    CompL (faddMulL m rd c a b) ((List.range m).map a ++ (List.range m).map b ++ (List.range m).map c) m
      (fun h w => w (c h) + fmulS m rd (fun u => w (a u)) (fun v => w (b v)) h) := by
  have h := (compL_fmulL m rd a b).bindL (ins2 := (List.range m).map c)
    (U := fun h f w => w (c h) + f h)
    (fun j hj f f' w hff => by rw [hff j hj])
    (fun j hj f w w' hw => by rw [hw (c j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)])
    (fun P hPl => (Comp1.mapM_range (fun h _ => comp1_xorG (c h) (P.getD h 0)) fun h hh x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.mem_append_right _ (List.mem_map.2 ⟨h, List.mem_range.2 hh, rfl⟩)
      · rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_append_left _ (List.getElem_mem _)))
  exact h

/-- **A bit of a square** is the parity `⊕_{u < m, rt u u h = 1} a_u`. -/
theorem comp1_fsqL (m : ℕ) (rt : ℕ → ℕ → ℕ → ℤ) (a : ℕ → ℕ) (h : ℕ) :
    Comp1 (fsqL m rt a h) ((List.range m).map a)
      (fun w => (((List.range m).filter fun u => decide (rt u u h = 1)).map fun u => w (a u)).sum) :=
  ((comp1_xorL _).mono fun x hx => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨u, (List.mem_filter.1 hu).1, rfl⟩).congr_val fun w => by
      rw [List.map_map]; rfl

/-! ## The field blocks of the decoder -/

theorem argW_varsA2_left (G : ℕ → ℤ) {m : ℕ} (pa pb : ℕ → ℕ) {u : ℕ} (hu : u < m) :
    argW G (varsA m pa ++ varsA m pb) u = bitZ (G (pa u)) 0 := by
  rw [argW_append_left _ _ (by rw [varsA_length]; exact hu), argW_varsA_eval _ hu]

theorem argW_varsA2_right (G : ℕ → ℤ) {m : ℕ} (pa pb : ℕ → ℕ) {v : ℕ} (hv : v < m) :
    argW G (varsA m pa ++ varsA m pb) (m + v) = bitZ (G (pb v)) 0 := by
  have := argW_append_right G (varsA m pa) (varsA m pb) v
  rw [varsA_length] at this
  rw [this, argW_varsA_eval _ hv]

/-- **The block of a field product** (`ivBD`, `nrBD`): output `h < m` is the schoolbook value of bit `0`
of the variables `pa u`, `pb v`. -/
theorem bcH_fmulL_eval (m : ℕ) (rd : ℕ → ℕ → ℤ) (pa pb : ℕ → ℕ) (G : ℕ → ℤ) {h : ℕ} (hh : h < m) :
    (bcH (varsA m pa ++ varsA m pb) (fmulL m rd id (m + ·)) h).eval G =
      ((fmulS m rd (fun u => bitZ (G (pa u)) 0) (fun v => bitZ (G (pb v)) 0) h).val : ℤ) := by
  have hins : Below (varsA m pa ++ varsA m pb).length ((List.range m).map id ++ (List.range m).map (m + ·)) := by
    intro x hx
    simp only [List.length_append, varsA_length, List.mem_append, List.mem_map, List.mem_range, id] at hx ⊢
    omega
  rw [(compL_fmulL m rd id (m + ·)).bcH_eval hins hh]
  congr 2
  unfold fmulS
  refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
  simp only [id]
  rw [argW_varsA2_left G pa pb hu.1, argW_varsA2_right G pa pb hu.2.2]

/-- **The block of an eliminated row** (`elBD`): output `h < m` is bit `0` of `pc h` plus the schoolbook
value of bit `0` of the variables `pa u`, `pb v`. -/
theorem bcH_faddMulL_eval (m : ℕ) (rd : ℕ → ℕ → ℤ) (pc pa pb : ℕ → ℕ) (G : ℕ → ℤ) {h : ℕ} (hh : h < m) :
    (bcH (varsA m pc ++ varsA m pa ++ varsA m pb) (faddMulL m rd id (m + ·) (2 * m + ·)) h).eval G =
      ((bitZ (G (pc h)) 0 + fmulS m rd (fun u => bitZ (G (pa u)) 0) (fun v => bitZ (G (pb v)) 0) h).val
        : ℤ) := by
  have hins : Below (varsA m pc ++ varsA m pa ++ varsA m pb).length
      ((List.range m).map (m + ·) ++ (List.range m).map (2 * m + ·) ++ (List.range m).map id) := by
    intro x hx
    simp only [List.length_append, varsA_length, List.mem_append, List.mem_map, List.mem_range, id] at hx ⊢
    omega
  rw [(compL_faddMulL m rd id (m + ·) (2 * m + ·)).bcH_eval hins hh]
  have hc : ∀ v < m, argW G (varsA m pc ++ varsA m pa ++ varsA m pb) v = bitZ (G (pc v)) 0 := by
    intro v hv
    rw [argW_append_left _ _ (by simp [varsA_length]; omega), argW_varsA2_left G pc pa hv]
  have ha : ∀ u < m, argW G (varsA m pc ++ varsA m pa ++ varsA m pb) (m + u) = bitZ (G (pa u)) 0 := by
    intro u hu
    rw [argW_append_left _ _ (by simp [varsA_length]; omega), argW_varsA2_right G pc pa hu]
  have hb : ∀ v < m, argW G (varsA m pc ++ varsA m pa ++ varsA m pb) (2 * m + v) = bitZ (G (pb v)) 0 := by
    intro v hv
    have := argW_append_right G (varsA m pc ++ varsA m pa) (varsA m pb) v
    simp only [List.length_append, varsA_length] at this
    rw [show 2 * m + v = m + m + v by omega, this, argW_varsA_eval _ hv]
  congr 2
  simp only [id]
  rw [hc h hh]
  congr 1
  unfold fmulS
  refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
  beta_reduce
  rw [ha u hu.1, hb _ hu.2.2]

/-- **The block of a square bit** (`ivBD`, `sBD`): the parity of bit `0` of the variables `pa u` with
`rt u u h = 1`. -/
theorem bc1_fsqL_eval (m : ℕ) (rt : ℕ → ℕ → ℕ → ℤ) (pa : ℕ → ℕ) (G : ℕ → ℤ) (h : ℕ) :
    (bc1 (varsA m pa) (fsqL m rt id h)).eval G =
      (((((List.range m).filter fun u => decide (rt u u h = 1)).map fun u => bitZ (G (pa u)) 0).sum).val
        : ℤ) := by
  have hins : Below (varsA m pa).length ((List.range m).map id) := by
    intro x hx
    simp only [varsA_length, List.mem_map, List.mem_range, id] at hx ⊢
    omega
  rw [(comp1_fsqL m rt id h).bc1_eval hins]
  congr 2
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  simp only [List.mem_filter, List.mem_range] at hu
  simp only [id]
  rw [argW_varsA_eval _ hu.1]

end YC
end Refined
end LinearQuerySynthesis
