import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Refined.DecOK
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun

/-!
# Well-formed builders and `YLetsOK` tools

Helpers for `LevD_ok` (`CampW11c.OkD`) and `LevD_allIn` (`CampW11c.AllInD`):

* `YC.Gd b k P`: the builder `b`, run from the first free wire `k`, has gates reading earlier wires (`WF`)
  and a result satisfying `P` at the next free wire; `gd_bind`, `gd_mapM`, `gd_foldlM`;
* `Gd` of every gadget `LevD` uses (inputs below `k`): `xorL`, `andL`, `orL`, `norL`, `selSum`, `linL`,
  `addC`, `notL`, `subL`, `addL`, `subsL`, `addsL`, `zerosL`, `negL`, `constL`, `eqConstL`, `incL`,
  `sumExtL`, `leConstL`, `fmulL`, `faddMulL`, `fsqL`;
* `VarsLt` of the entries `bc1`, `bcE`, `bcH`; `YLetsOK` append/shift/`ofFn`;
* the output lengths of `negL`, `incL`, `sumExtL` (for `AllIn`).

Hand-written (no package proof covers the Boolean blocks); the `addSum` bound copies `SLC.addSum_lt`'s
induction without its equal-length hypothesis.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace YC

open SLC XC

/-! ### Well-formed builders -/

/-- **A well-formed builder** at the first free wire `k`: its gates read earlier wires, and its result
satisfies `P` at the next free wire. -/
def Gd {α : Type} (b : Bld α) (k : ℕ) (P : ℕ → α → Prop) : Prop :=
  WF k (b.run k).1 ∧ P (k + (b.run k).1.length) (b.run k).2

/-- A result wire below the next free wire. -/
def Lt1 (k : ℕ) (a : ℕ) : Prop := a < k

/-- Result wires below the next free wire. -/
def LtL (k : ℕ) (os : List ℕ) : Prop := ∀ o ∈ os, o < k

theorem gd_pure {α : Type} {a : α} {k : ℕ} {P : ℕ → α → Prop} (h : P k a) : Gd (pure a) k P := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [run_pure] at hj; exact absurd hj (Nat.not_lt_zero _)
  · rw [run_pure]; simpa using h

theorem gd_gate {g : Gt} {k : ℕ} (hg : g.Reads k) : Gd (gate g) k Lt1 := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj0 : j = 0 := by
      have : j < 1 := hj
      omega
    subst hj0
    exact hg
  · show k < k + 1
    omega

theorem gd_bind {α β : Type} {f : Bld α} {g : α → Bld β} {k : ℕ} {Q : ℕ → α → Prop}
    {P : ℕ → β → Prop} (hf : Gd f k Q) (hg : ∀ k' a, k ≤ k' → Q k' a → Gd (g a) k' P) :
    Gd (f >>= g) k P := by
  obtain ⟨h1, h2⟩ := hf
  obtain ⟨h3, h4⟩ := hg _ _ (Nat.le_add_right _ _) h2
  rw [Gd, run_bind]
  refine ⟨WF_append h1 h3, ?_⟩
  simp only [List.length_append]
  rwa [← Nat.add_assoc]

theorem gd_mapM {β : Type} (f : β → Bld ℕ) (l : List β) (k : ℕ)
    (hf : ∀ x ∈ l, ∀ k', k ≤ k' → Gd (f x) k' Lt1) : Gd (l.mapM f) k LtL := by
  have key : ∀ (l : List β) (bs : List ℕ) (k : ℕ), (∀ x ∈ l, ∀ k', k ≤ k' → Gd (f x) k' Lt1) →
      (∀ b ∈ bs, b < k) → Gd (List.mapM.loop f l bs) k LtL := by
    intro l
    induction l with
    | nil =>
      intro bs k _ hb
      exact gd_pure fun o ho => hb o (List.mem_reverse.1 ho)
    | cons x xs ih =>
      intro bs k hf hb
      show Gd (f x >>= fun b => List.mapM.loop f xs (b :: bs)) k LtL
      refine gd_bind (hf x List.mem_cons_self k le_rfl) fun k' b hk (hb' : b < k') => ?_
      refine ih (b :: bs) k' (fun y hy k'' hk'' => hf y (List.mem_cons_of_mem _ hy) k'' (by omega))
        fun c hc => ?_
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hb'
      · exact lt_of_lt_of_le (hb c hc) hk
  exact key l [] k hf fun _ h => absurd h List.not_mem_nil

theorem gd_foldlM {β : Type} (f : List ℕ → β → Bld (List ℕ)) :
    ∀ (l : List β) (init : List ℕ) (k : ℕ), LtL k init →
      (∀ x ∈ l, ∀ acc k', k ≤ k' → LtL k' acc → Gd (f acc x) k' LtL) → Gd (l.foldlM f init) k LtL
  | [], _, _, hi, _ => gd_pure hi
  | x :: xs, init, k, hi, hf => by
    show Gd (f init x >>= fun s' => xs.foldlM f s') k LtL
    exact gd_bind (hf x List.mem_cons_self init k le_rfl hi) fun k' a hk ha =>
      gd_foldlM f xs a k' ha fun y hy acc k'' hk'' hacc =>
        hf y (List.mem_cons_of_mem _ hy) acc k'' (by omega) hacc

theorem getD_lt {l : List ℕ} {i k : ℕ} (hl : ∀ o ∈ l, o < k) (h0 : 0 < k) : l.getD i 0 < k := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simpa using h0
  | some x => simpa using hl x (List.mem_of_getElem? h)

/-! ### The gadgets -/

theorem gd_cst0 (k : ℕ) : Gd cst0 k Lt1 := gd_gate trivial
theorem gd_cst1 (k : ℕ) : Gd cst1 k Lt1 := gd_gate trivial
theorem gd_notG {a k : ℕ} (ha : a < k) : Gd (notG a) k Lt1 := gd_gate ha
theorem gd_andG {a b k : ℕ} (ha : a < k) (hb : b < k) : Gd (andG a b) k Lt1 := gd_gate ⟨ha, hb⟩
theorem gd_xorG {a b k : ℕ} (ha : a < k) (hb : b < k) : Gd (xorG a b) k Lt1 := gd_gate ⟨ha, hb⟩

theorem gd_orG {a b k : ℕ} (ha : a < k) (hb : b < k) : Gd (orG a b) k Lt1 := by
  unfold orG
  exact gd_bind (gd_andG ha hb) fun k1 c h1 (hc : c < k1) =>
    gd_bind (gd_xorG (by omega) (by omega)) fun k2 d h2 (hd : d < k2) => gd_xorG (by omega) hd

theorem gd_muxG {f a b k : ℕ} (hf : f < k) (ha : a < k) (hb : b < k) : Gd (muxG f a b) k Lt1 := by
  unfold muxG
  exact gd_bind (gd_xorG ha hb) fun k1 d h1 (hd : d < k1) =>
    gd_bind (gd_andG (by omega) hd) fun k2 e h2 (he : e < k2) => gd_xorG (by omega) he

theorem gd_xorAcc : ∀ (bs : List ℕ) (acc k : ℕ), acc < k → (∀ b ∈ bs, b < k) → Gd (xorAcc acc bs) k Lt1
  | [], _, _, ha, _ => gd_pure ha
  | b :: bs, acc, k, ha, hb => by
    show Gd (xorG acc b >>= fun c => xorAcc c bs) k Lt1
    exact gd_bind (gd_xorG ha (hb b List.mem_cons_self)) fun k1 c h1 (hc : c < k1) =>
      gd_xorAcc bs c k1 hc fun b' hb' => by have := hb b' (List.mem_cons_of_mem _ hb'); omega

theorem gd_xorL {ws : List ℕ} {k : ℕ} (hw : ∀ w ∈ ws, w < k) : Gd (xorL ws) k Lt1 := by
  cases ws with
  | nil => exact gd_cst0 k
  | cons a as =>
    exact gd_xorAcc as a k (hw a List.mem_cons_self) fun b hb => hw b (List.mem_cons_of_mem _ hb)

theorem gd_andAcc : ∀ (bs : List ℕ) (acc k : ℕ), acc < k → (∀ b ∈ bs, b < k) → Gd (andAcc acc bs) k Lt1
  | [], _, _, ha, _ => gd_pure ha
  | b :: bs, acc, k, ha, hb => by
    show Gd (andG acc b >>= fun c => andAcc c bs) k Lt1
    exact gd_bind (gd_andG ha (hb b List.mem_cons_self)) fun k1 c h1 (hc : c < k1) =>
      gd_andAcc bs c k1 hc fun b' hb' => by have := hb b' (List.mem_cons_of_mem _ hb'); omega

theorem gd_andL {ws : List ℕ} {k : ℕ} (hw : ∀ w ∈ ws, w < k) : Gd (andL ws) k Lt1 := by
  cases ws with
  | nil => exact gd_cst1 k
  | cons a as =>
    exact gd_andAcc as a k (hw a List.mem_cons_self) fun b hb => hw b (List.mem_cons_of_mem _ hb)

theorem gd_orAcc : ∀ (bs : List ℕ) (acc k : ℕ), acc < k → (∀ b ∈ bs, b < k) → Gd (orAcc acc bs) k Lt1
  | [], _, _, ha, _ => gd_pure ha
  | b :: bs, acc, k, ha, hb => by
    show Gd (orG acc b >>= fun c => orAcc c bs) k Lt1
    exact gd_bind (gd_orG ha (hb b List.mem_cons_self)) fun k1 c h1 (hc : c < k1) =>
      gd_orAcc bs c k1 hc fun b' hb' => by have := hb b' (List.mem_cons_of_mem _ hb'); omega

theorem gd_orL {ws : List ℕ} {k : ℕ} (hw : ∀ w ∈ ws, w < k) : Gd (orL ws) k Lt1 := by
  cases ws with
  | nil => exact gd_cst0 k
  | cons a as =>
    exact gd_orAcc as a k (hw a List.mem_cons_self) fun b hb => hw b (List.mem_cons_of_mem _ hb)

theorem gd_norL {ws : List ℕ} {k : ℕ} (hw : ∀ w ∈ ws, w < k) : Gd (norL ws) k Lt1 := by
  unfold norL
  exact gd_bind (gd_orL hw) fun k1 r _ (hr : r < k1) => gd_notG hr

theorem gd_selSum {fs ys : List ℕ} {k : ℕ} (hf : ∀ w ∈ fs, w < k) (hy : ∀ w ∈ ys, w < k) :
    Gd (selSum fs ys) k Lt1 := by
  unfold selSum
  refine gd_bind (gd_mapM _ _ k fun q hq k' hk => gd_andG ?_ ?_) fun k1 ps _ hps => gd_xorL hps
  · have := hf _ (List.of_mem_zip (a := q.1) (b := q.2) hq).1; omega
  · have := hy _ (List.of_mem_zip (a := q.1) (b := q.2) hq).2; omega

theorem gd_linL (c₀ : ℤ) {ws : List ℕ} {k : ℕ} (hw : ∀ w ∈ ws, w < k) : Gd (linL c₀ ws) k Lt1 := by
  unfold linL
  refine gd_bind (gd_xorL hw) fun k1 r _ (hr : r < k1) => ?_
  show Gd (if c₀ = 1 then notG r else pure r) k1 Lt1
  split_ifs
  · exact gd_notG hr
  · exact gd_pure hr

/-! ### Low-bit integer gadgets -/

/-- The sum wires of `addW` are below its last wire (no equal-length hypothesis). -/
theorem addSum_lt' : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ),
    ∀ i ∈ addSum k as bs c, i < k + (addW k as bs c).length
  | k, a :: as, b :: bs, c, i, hi => by
    simp only [addSum, List.mem_cons] at hi
    simp only [addW, List.length_append, fullAdd_length]
    rcases hi with h | h
    · omega
    · have := addSum_lt' (k + 5) as bs (k + 4) i h; omega
  | k, [], _, c, i, hi => by simp [addSum] at hi
  | k, _ :: _, [], c, i, hi => by simp [addSum] at hi

theorem addSum_length_le : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), (addSum k as bs c).length ≤ as.length
  | k, a :: as, b :: bs, c => by
    simp only [addSum, List.length_cons]
    have := addSum_length_le (k + 5) as bs (k + 4); omega
  | k, [], _, c => by simp [addSum]
  | k, _ :: _, [], c => by simp [addSum]

theorem gd_addC {xs ys : List ℕ} {c k : ℕ} (hx : ∀ w ∈ xs, w < k) (hy : ∀ w ∈ ys, w < k) (hc : c < k) :
    Gd (addC xs ys c) k LtL :=
  ⟨addW_WF k xs ys c hx hy hc, addSum_lt' k xs ys c⟩

theorem gd_notL {xs : List ℕ} {k : ℕ} (hx : ∀ w ∈ xs, w < k) : Gd (notL xs) k LtL := by
  refine ⟨notW_WF k xs hx, fun o ho => ?_⟩
  have h1 : o ∈ List.range' k xs.length := ho
  have h2 : (notW k xs).length = xs.length := notW_length k xs
  rw [List.mem_range'_1] at h1
  show o < k + (notW k xs).length
  omega

theorem gd_subL {xs ys : List ℕ} {k : ℕ} (hx : ∀ w ∈ xs, w < k) (hy : ∀ w ∈ ys, w < k) :
    Gd (subL xs ys) k LtL := by
  unfold subL
  exact gd_bind (gd_cst1 k) fun k1 o h1 (ho : o < k1) =>
    gd_bind (gd_notL fun w hw => by have := hy w hw; omega) fun k2 ny h2 hny =>
      gd_addC (fun w hw => by have := hx w hw; omega) hny (by omega)

theorem gd_addL {xs ys : List ℕ} {k : ℕ} (hx : ∀ w ∈ xs, w < k) (hy : ∀ w ∈ ys, w < k) :
    Gd (addL xs ys) k LtL := by
  unfold addL
  exact gd_bind (gd_cst0 k) fun k1 z h1 (hz : z < k1) =>
    gd_addC (fun w hw => by have := hx w hw; omega) (fun w hw => by have := hy w hw; omega) hz

theorem gd_subsL {x : List ℕ} {ys : List (List ℕ)} {k : ℕ} (hx : ∀ w ∈ x, w < k)
    (hy : ∀ y ∈ ys, ∀ w ∈ y, w < k) : Gd (subsL x ys) k LtL :=
  gd_foldlM subL ys x k hx fun y hy' acc k' hk hacc =>
    gd_subL hacc fun w hw => by have := hy y hy' w hw; omega

theorem gd_addsL {x : List ℕ} {ys : List (List ℕ)} {k : ℕ} (hx : ∀ w ∈ x, w < k)
    (hy : ∀ y ∈ ys, ∀ w ∈ y, w < k) : Gd (addsL x ys) k LtL :=
  gd_foldlM addL ys x k hx fun y hy' acc k' hk hacc =>
    gd_addL hacc fun w hw => by have := hy y hy' w hw; omega

theorem gd_zerosL (B k : ℕ) : Gd (zerosL B) k LtL := by
  unfold zerosL
  exact gd_bind (gd_cst0 k) fun k1 z _ (hz : z < k1) =>
    gd_pure fun o ho => by rw [List.eq_of_mem_replicate ho]; exact hz

theorem gd_negL {xs : List ℕ} {k : ℕ} (hx : ∀ w ∈ xs, w < k) : Gd (negL xs) k LtL := by
  unfold negL
  exact gd_bind (gd_zerosL _ k) fun k1 zs h1 hzs => gd_subL hzs fun w hw => by have := hx w hw; omega

theorem gd_constL (B x k : ℕ) : Gd (constL B x) k LtL :=
  gd_mapM _ _ k fun _ _ _ _ => gd_gate trivial

theorem gd_eqConstL {xs : List ℕ} {x k : ℕ} (hx : ∀ w ∈ xs, w < k) : Gd (eqConstL xs x) k Lt1 := by
  unfold eqConstL
  refine gd_bind (gd_mapM _ _ k fun q hq k' hk => ?_) fun k1 ls _ hls => gd_andL hls
  have hq' : q < xs.length := List.mem_range.1 hq
  have hg : xs.getD q 0 < k' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq']
    have := hx _ (List.getElem_mem hq')
    simp only [Option.getD_some]
    omega
  show Gd (if x.testBit q then pure (xs.getD q 0) else notG (xs.getD q 0)) k' Lt1
  split_ifs
  · exact gd_pure hg
  · exact gd_notG hg

theorem gd_incL {xs : List ℕ} {f k : ℕ} (hx : ∀ w ∈ xs, w < k) (hf : f < k) : Gd (incL xs f) k LtL := by
  unfold incL
  exact gd_bind (gd_zerosL _ k) fun k1 zs h1 hzs =>
    gd_addC (fun w hw => by have := hx w hw; omega) hzs (by omega)

theorem gd_sumExtL {B : ℕ} {ops : List (List ℕ)} {k : ℕ} (hops : ∀ op ∈ ops, ∀ w ∈ op, w < k) :
    Gd (sumExtL B ops) k LtL := by
  unfold sumExtL
  refine gd_bind (gd_cst0 k) fun k1 z h1 (hz : z < k1) => ?_
  refine gd_foldlM _ ops _ k1 (fun o ho => by rw [List.eq_of_mem_replicate ho]; exact hz) ?_
  intro op hop acc k' hk hacc
  refine gd_addC hacc (fun w hw => ?_) (by omega)
  rcases List.mem_append.1 hw with hw | hw
  · have := hops op hop w hw; omega
  · rw [List.eq_of_mem_replicate hw]; omega

theorem gd_leConstL {xs : List ℕ} {x k : ℕ} (hx : ∀ w ∈ xs, w < k) : Gd (leConstL xs x) k Lt1 := by
  unfold leConstL
  refine gd_bind (gd_constL _ x k) fun k1 cs h1 hcs => ?_
  refine gd_bind (gd_cst0 k1) fun k2 z h2 (hz : z < k2) => ?_
  refine gd_bind (gd_subL (fun w hw => hcs w hw |>.trans_le h2) fun w hw => ?_) fun k3 r h3 hr => ?_
  · rcases List.mem_append.1 hw with hw | hw
    · have := hx w hw; omega
    · rw [List.mem_singleton.1 hw]; exact hz
  · exact gd_notG (getD_lt hr (by omega))

/-! ### Field gadgets -/

theorem gd_fmulL {m : ℕ} {rd : ℕ → ℕ → ℤ} {a b : ℕ → ℕ} {k : ℕ} (ha : ∀ u < m, a u < k)
    (hb : ∀ v < m, b v < k) (hk : 0 < k) : Gd (fmulL m rd a b) k LtL := by
  unfold fmulL
  refine gd_bind (gd_mapM _ _ k fun w hw k' hk' => ?_) fun k1 P h1 hP => ?_
  · have hw' : w < m * m := List.mem_range.1 hw
    have hm : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e] at hw'; simp at hw'
    have e1 := ha _ (Nat.div_lt_of_lt_mul hw')
    have e2 := hb _ (Nat.mod_lt w hm)
    exact gd_andG (by omega) (by omega)
  refine gd_bind (gd_mapM _ _ k1 fun d _ k' hk' => gd_xorL fun w hw => ?_) fun k2 C h2 hC => ?_
  · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hw
    exact lt_of_lt_of_le (getD_lt hP (by omega)) hk'
  refine gd_mapM _ _ k2 fun h _ k' hk' => gd_xorL fun w hw => ?_
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hw
  exact lt_of_lt_of_le (getD_lt hC (by omega)) hk'

theorem gd_faddMulL {m : ℕ} {rd : ℕ → ℕ → ℤ} {c a b : ℕ → ℕ} {k : ℕ} (hc : ∀ v < m, c v < k)
    (ha : ∀ u < m, a u < k) (hb : ∀ v < m, b v < k) (hk : 0 < k) :
    Gd (faddMulL m rd c a b) k LtL := by
  unfold faddMulL
  refine gd_bind (gd_fmulL ha hb hk) fun k1 P h1 hP => gd_mapM _ _ k1 fun h hh k' hk' => ?_
  have := hc h (List.mem_range.1 hh)
  exact gd_xorG (by omega) (lt_of_lt_of_le (getD_lt hP (by omega)) hk')

theorem gd_fsqL {m : ℕ} {rt : ℕ → ℕ → ℕ → ℤ} {a : ℕ → ℕ} {h k : ℕ} (ha : ∀ u < m, a u < k) :
    Gd (fsqL m rt a h) k Lt1 := by
  unfold fsqL
  refine gd_xorL fun w hw => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
  exact ha u (List.mem_range.1 (List.mem_filter.1 hu).1)

/-! ### Output lengths (for `AllIn`) -/

theorem run_bind_snd {α β : Type} (f : Bld α) (g : α → Bld β) (k : ℕ) :
    ((f >>= g).run k).2 = ((g (f.run k).2).run (k + (f.run k).1.length)).2 := rfl

theorem addC_len (xs ys : List ℕ) (c k : ℕ) : ((addC xs ys c).run k).2.length ≤ xs.length :=
  addSum_length_le k xs ys c

theorem zerosL_snd (B k : ℕ) : ((zerosL B).run k).2 = List.replicate B k := rfl

theorem subL_len (xs ys : List ℕ) (k : ℕ) : ((subL xs ys).run k).2.length ≤ xs.length := by
  unfold subL
  rw [run_bind_snd, run_bind_snd]
  exact addC_len _ _ _ _

theorem negL_len (xs : List ℕ) (k : ℕ) : ((negL xs).run k).2.length ≤ xs.length := by
  unfold negL
  rw [run_bind_snd]
  refine (subL_len _ _ _).trans ?_
  rw [zerosL_snd, List.length_replicate]

theorem incL_len (xs : List ℕ) (f k : ℕ) : ((incL xs f).run k).2.length ≤ xs.length := by
  unfold incL
  rw [run_bind_snd]
  exact addC_len _ _ _ _

theorem foldlM_len {β : Type} (f : List ℕ → β → Bld (List ℕ)) (B : ℕ)
    (hf : ∀ acc x k, acc.length ≤ B → ((f acc x).run k).2.length ≤ B) :
    ∀ (l : List β) (init : List ℕ) (k : ℕ), init.length ≤ B → ((l.foldlM f init).run k).2.length ≤ B
  | [], _, _, hi => hi
  | x :: xs, init, k, hi => by
    show ((f init x >>= fun s' => xs.foldlM f s').run k).2.length ≤ B
    rw [run_bind_snd]
    exact foldlM_len f B hf xs _ _ (hf init x k hi)

theorem sumExtL_len (B : ℕ) (ops : List (List ℕ)) (k : ℕ) : ((sumExtL B ops).run k).2.length ≤ B := by
  unfold sumExtL
  rw [run_bind_snd]
  refine foldlM_len _ B (fun acc op k' h => (addC_len _ _ _ _).trans h) ops _ _ ?_
  rw [List.length_replicate]

/-! ### Entries and let-programs -/

theorem bitsA_length (x B : ℕ) : (bitsA x B).length = B := by simp [bitsA]
theorem varsA_length (k : ℕ) (p : ℕ → ℕ) : (varsA k p).length = k := by simp [varsA]

theorem mem_bitsA {x B : ℕ} {a : ℕ × ℕ} (h : a ∈ bitsA x B) : a.1 = x ∧ a.2 < B := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
  exact ⟨rfl, List.mem_range.1 hq⟩

theorem mem_varsA {k : ℕ} {p : ℕ → ℕ} {a : ℕ × ℕ} (h : a ∈ varsA k p) : ∃ i < k, a.1 = p i ∧ a.2 = 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact ⟨i, List.mem_range.1 hi, rfl, rfl⟩

theorem length_flatMap_const {α γ : Type} (f : α → List γ) (c : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      length_flatMap_const f c xs fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons]
    ring

/-- Argument indices below `t`. -/
def ArgLt (t : ℕ) (args : List (ℕ × ℕ)) : Prop := ∀ a ∈ args, a.1 < t

theorem argLt_bitsA {x B t : ℕ} (h : x < t) : ArgLt t (bitsA x B) := fun a ha => by
  rw [(mem_bitsA ha).1]; exact h

theorem argLt_varsA {k t : ℕ} {p : ℕ → ℕ} (h : ∀ i < k, p i < t) : ArgLt t (varsA k p) := fun a ha => by
  obtain ⟨i, hi, e, _⟩ := mem_varsA ha
  rw [e]; exact h i hi

theorem argLt_append {t : ℕ} {l₁ l₂ : List (ℕ × ℕ)} (h₁ : ArgLt t l₁) (h₂ : ArgLt t l₂) :
    ArgLt t (l₁ ++ l₂) := fun a ha => by
  rcases List.mem_append.1 ha with h | h
  · exact h₁ a h
  · exact h₂ a h

theorem argLt_nil (t : ℕ) : ArgLt t [] := fun _ h => absurd h List.not_mem_nil

theorem argLt_cons {t x q : ℕ} {l : List (ℕ × ℕ)} (h₁ : x < t) (h₂ : ArgLt t l) : ArgLt t ((x, q) :: l) :=
  fun a ha => by
    rcases List.mem_cons.1 ha with rfl | h
    · exact h₁
    · exact h₂ a h

theorem argLt_flatMap {α : Type} {t : ℕ} {l : List α} {f : α → List (ℕ × ℕ)}
    (h : ∀ x ∈ l, ArgLt t (f x)) : ArgLt t (l.flatMap f) := fun a ha => by
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
  exact h x hx a ha

theorem bc1_varsLt {args : List (ℕ × ℕ)} {b : Bld ℕ} {t : ℕ} (hA : ArgLt t args)
    (hb : Gd b args.length Lt1) : (bc1 args b).VarsLt t :=
  ⟨hA, hb.1, fun o ho => by rw [List.mem_singleton] at ho; subst ho; exact hb.2⟩

theorem bcE_varsLt {args : List (ℕ × ℕ)} {b : Bld (List ℕ)} {t : ℕ} (hA : ArgLt t args)
    (hb : Gd b args.length LtL) : (bcE args b).VarsLt t :=
  ⟨hA, hb.1, hb.2⟩

theorem bcH_varsLt {args : List (ℕ × ℕ)} {b : Bld (List ℕ)} {h t : ℕ} (hA : ArgLt t args)
    (hb : Gd b args.length LtL) (h0 : 0 < args.length) : (bcH args b h).VarsLt t :=
  ⟨hA, hb.1, fun o ho => by
    rw [List.mem_singleton] at ho; subst ho; exact getD_lt hb.2 (by omega)⟩

theorem yLetsOK_append {l₁ l₂ : List YE} {t : ℕ} (h₁ : YLetsOK l₁ t)
    (h₂ : YLetsOK l₂ (t + l₁.length)) : YLetsOK (l₁ ++ l₂) t := by
  intro j hj
  by_cases hj1 : j < l₁.length
  · rw [List.getElem_append_left hj1]
    exact h₁ j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (j - l₁.length) (by simp at hj; omega)
    rwa [show t + l₁.length + (j - l₁.length) = t + j by omega] at this

theorem yOkBase {l : List YE} {t t' : ℕ} (h : YLetsOK l t) (e : t = t') : YLetsOK l t' := e ▸ h

theorem yLetsOK_ofFn {n t : ℕ} {f : Fin n → YE} (h : ∀ u : Fin n, (f u).VarsLt (t + u)) :
    YLetsOK (List.ofFn f) t := fun j hj => by
  have hj' : j < n := by simpa using hj
  simpa using h ⟨j, hj'⟩

theorem yLetsOK_single {e : YE} {t : ℕ} (h : e.VarsLt t) : YLetsOK [e] t := fun j hj => by
  have : j = 0 := by simpa using hj
  subst this
  simpa using h

end YC

end Refined

end LinearQuerySynthesis
