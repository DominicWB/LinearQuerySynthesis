import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dSub

set_option autoImplicit false

/-! Supporting definitions and lemmas (`zeroI`, `cstsI`, `csts_append`, `size_zeroCst`, `comp_zeroCst`, `csts_comp`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PK

open IBC IBC.LP SLC TwinRC Elem OracleRecords WordNumerics HornerTwin
open RowsTwin (zeroCst patch)

/-! ## Zeroing constants -/

/-- A word instruction with its constant zeroed. -/
def zeroI : WIns → WIns
  | .cst _ => .cst 0
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j
  | .sar i c => .sar i c

/-- The constants of a word program, in order. -/
def cstsI : List WIns → List ℤ
  | [] => []
  | .cst c :: is => c :: cstsI is
  | .add _ _ :: is => cstsI is
  | .sub _ _ :: is => cstsI is
  | .mul _ _ :: is => cstsI is
  | .sar _ _ :: is => cstsI is

theorem csts_append : ∀ (p q : List WIns), cstsI (p ++ q) = cstsI p ++ cstsI q
  | [], _ => rfl
  | .cst c :: p, q => by simp [cstsI, csts_append p q]
  | .add _ _ :: p, q => by simp [cstsI, csts_append p q]
  | .sub _ _ :: p, q => by simp [cstsI, csts_append p q]
  | .mul _ _ :: p, q => by simp [cstsI, csts_append p q]
  | .sar _ _ :: p, q => by simp [cstsI, csts_append p q]

theorem size_zeroCst : ∀ e : WExp, (zeroCst e).size = e.size
  | .var _ => rfl
  | .cst _ => rfl
  | .add a b => by simp [zeroCst, WExp.size, size_zeroCst a, size_zeroCst b]
  | .sub a b => by simp [zeroCst, WExp.size, size_zeroCst a, size_zeroCst b]
  | .mul a b => by simp [zeroCst, WExp.size, size_zeroCst a, size_zeroCst b]
  | .sar a _ => by simp [zeroCst, WExp.size, size_zeroCst a]

theorem comp_zeroCst (env : ℕ → ℕ) : ∀ (e : WExp) (n : ℕ),
    (zeroCst e).comp env n = (((e.comp env n).1.map zeroI), (e.comp env n).2)
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add a b, n => by
    simp only [zeroCst, WExp.comp, comp_zeroCst env a, comp_zeroCst env b, List.length_map,
      List.map_append, List.map_cons, List.map_nil, zeroI]
  | .sub a b, n => by
    simp only [zeroCst, WExp.comp, comp_zeroCst env a, comp_zeroCst env b, List.length_map,
      List.map_append, List.map_cons, List.map_nil, zeroI]
  | .mul a b, n => by
    simp only [zeroCst, WExp.comp, comp_zeroCst env a, comp_zeroCst env b, List.length_map,
      List.map_append, List.map_cons, List.map_nil, zeroI]
  | .sar a c, n => by
    simp only [zeroCst, WExp.comp, comp_zeroCst env a, List.length_map, List.map_append,
      List.map_cons, List.map_nil, zeroI]

theorem csts_comp (env : ℕ → ℕ) : ∀ (e : WExp) (n : ℕ), cstsI (e.comp env n).1 = csts e
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add a b, n => by
    simp only [WExp.comp, csts_append, csts_comp env a, csts_comp env b, csts, cstsI, List.append_nil]
  | .sub a b, n => by
    simp only [WExp.comp, csts_append, csts_comp env a, csts_comp env b, csts, cstsI, List.append_nil]
  | .mul a b, n => by
    simp only [WExp.comp, csts_append, csts_comp env a, csts_comp env b, csts, cstsI, List.append_nil]
  | .sar a c, n => by
    simp only [WExp.comp, csts_append, csts_comp env a, csts, cstsI, List.append_nil]

theorem letsComp_zeroCst : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    letsComp (es.map zeroCst) env t n = ((letsComp es env t n).1.map zeroI, (letsComp es env t n).2)
  | [], _, _, _ => rfl
  | e :: es, env, t, n => by
    simp only [List.map_cons, letsComp, comp_zeroCst env e n, List.length_map,
      letsComp_zeroCst es, List.map_append]

theorem csts_letsComp : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    cstsI (letsComp es env t n).1 = es.flatMap csts
  | [], _, _, _ => rfl
  | e :: es, env, t, n => by
    simp only [letsComp, csts_append, csts_comp, csts_letsComp es, List.flatMap_cons]

theorem letsProg_zeroCst (n : ℕ) (es : List WExp) :
    letsProg n (es.map zeroCst) = (letsProg n es).map zeroI := by
  simp only [letsProg, letsComp_zeroCst]

theorem letsReg_zeroCst (n : ℕ) (es : List WExp) : letsReg n (es.map zeroCst) = letsReg n es := by
  funext u; simp only [letsReg, letsComp_zeroCst]

/-! ## Constant gates -/

/-- A constant gate. -/
def isC : Gt → Bool
  | .const _ => true
  | .not _ => false
  | .and _ _ => false
  | .xor _ _ => false

/-- No constant gate. -/
def NoC (gs : List Gt) : Prop := ∀ g ∈ gs, isC g = false

theorem patch_noC (f : ℕ → ZMod 2) : ∀ (gs : List Gt) (j : ℕ), NoC gs → patch f j gs = gs
  | [], _, _ => rfl
  | .const a :: _, _, h => by have := h (.const a) (by simp); simp [isC] at this
  | .not a :: gs, j, h => by
    simp only [patch, patch_noC f gs j (fun g hg => h g (by simp [hg]))]
  | .and a b :: gs, j, h => by
    simp only [patch, patch_noC f gs j (fun g hg => h g (by simp [hg]))]
  | .xor a b :: gs, j, h => by
    simp only [patch, patch_noC f gs j (fun g hg => h g (by simp [hg]))]

theorem patch_append_noC (f : ℕ → ZMod 2) : ∀ (gs hs : List Gt) (j : ℕ), NoC gs →
    patch f j (gs ++ hs) = gs ++ patch f j hs
  | [], _, _, _ => rfl
  | .const a :: _, _, _, h => by have := h (.const a) (by simp); simp [isC] at this
  | .not a :: gs, hs, j, h => by
    simp only [List.cons_append, patch, patch_append_noC f gs hs j (fun g hg => h g (by simp [hg]))]
  | .and a b :: gs, hs, j, h => by
    simp only [List.cons_append, patch, patch_append_noC f gs hs j (fun g hg => h g (by simp [hg]))]
  | .xor a b :: gs, hs, j, h => by
    simp only [List.cons_append, patch, patch_append_noC f gs hs j (fun g hg => h g (by simp [hg]))]

theorem noC_append {gs hs : List Gt} (h1 : NoC gs) (h2 : NoC hs) : NoC (gs ++ hs) := by
  intro g hg; rcases List.mem_append.mp hg with h | h
  exacts [h1 g h, h2 g h]

theorem noC_fullAdd (k a b c : ℕ) : NoC (fullAdd k a b c) := by
  intro g hg; simp only [fullAdd, List.mem_cons, List.not_mem_nil] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | h <;> simp_all [isC]

theorem noC_addW : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), NoC (addW k as bs c)
  | _, [], _, _ => by intro g hg; simp [addW] at hg
  | _, _ :: _, [], _ => by intro g hg; simp [addW] at hg
  | k, a :: as, b :: bs, c => by
    simp only [addW]; exact noC_append (noC_fullAdd _ _ _ _) (noC_addW _ as bs _)

theorem noC_notW : ∀ (k : ℕ) (as : List ℕ), NoC (notW k as)
  | _, [] => by intro g hg; simp [notW] at hg
  | k, a :: as => by
    intro g hg; simp only [notW, List.mem_cons] at hg
    rcases hg with rfl | h
    · rfl
    · exact noC_notW _ as g h

theorem noC_andG (b : ℕ) (as : List ℕ) : NoC (andG b as) := by
  intro g hg; simp only [andG, List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; rfl

theorem noC_mulAux (W z0 : ℕ) (as : List ℕ) : ∀ (bs : List ℕ) (k : ℕ) (acc : List ℕ) (j : ℕ),
    NoC (mulAux W z0 as k acc j bs).1
  | [], _, _, _ => by intro g hg; simp [mulAux] at hg
  | b :: bs, k, acc, j => by
    simp only [mulAux]
    exact noC_append (noC_append (noC_andG _ _) (noC_addW _ _ _ _)) (noC_mulAux W z0 as bs _ _ _)

theorem noC_compIns (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (ins : WIns) (h : ∀ c, ins ≠ .cst c) :
    NoC (compIns W z0 z1 k R ins).1 := by
  cases ins with
  | cst c => exact absurd rfl (h c)
  | add i j => exact noC_addW _ _ _ _
  | sub i j => exact noC_append (noC_notW _ _) (noC_addW _ _ _ _)
  | mul i j => exact noC_mulAux _ _ _ _ _ _ _
  | sar i c => intro g hg; simp [compIns] at hg

/-- Bit `s` of the `W`-bit two's complement of `c`. -/
def cbit (W : ℕ) (c : ℤ) (s : ℕ) : ZMod 2 := (((c % 2 ^ W).toNat / 2 ^ s % 2 : ℕ) : ZMod 2)

theorem natG_eq : ∀ (W x : ℕ), natG W x = (List.range W).map fun t => Gt.const ((x / 2 ^ t % 2 : ℕ) : ZMod 2)
  | 0, _ => rfl
  | W + 1, x => by
    rw [natG, natG_eq W (x / 2), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · congr 1; funext t; simp [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

theorem patch_natG (f : ℕ → ZMod 2) : ∀ (W x j : ℕ) (hs : List Gt),
    patch f j (natG W x ++ hs) = ((List.range W).map fun t => Gt.const (f (j + t))) ++ patch f (j + W) hs
  | 0, _, j, hs => by simp [natG]
  | W + 1, x, j, hs => by
    rw [natG, List.cons_append, patch, patch_natG f W (x / 2) (j + 1) hs, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons_append]
    congr 2
    · refine List.map_congr_left (fun t _ => ?_)
      simp only [Function.comp_apply]
      congr 2; omega
    · congr 1; omega

theorem comp_snd_zero (W z0 z1 : ℕ) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (SLC.comp W z0 z1 k R n (prog.map zeroI)).2 = (SLC.comp W z0 z1 k R n prog).2
  | [], _, _, _ => rfl
  | .cst c :: is, k, R, n => by
    simp only [List.map_cons, zeroI, SLC.comp, compIns, natG_length, comp_snd_zero W z0 z1 is]
  | .add a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]
  | .sub a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]
  | .mul a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]
  | .sar a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]

theorem comp_patch (W z0 z1 : ℕ) (f : ℕ → ZMod 2) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ)
    (n j : ℕ), (∀ t < W * (cstsI prog).length, f (j + t) = cbit W ((cstsI prog).getD (t / W) 0) (t % W)) →
    (SLC.comp W z0 z1 k R n prog).1 = patch f j (SLC.comp W z0 z1 k R n (prog.map zeroI)).1
  | [], _, _, _, _, _ => rfl
  | .cst c :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp, compIns, natG_length]
    rw [patch_natG, natG_eq]
    have hW : ∀ t < W, f (j + t) = cbit W c t := by
      intro t ht
      have := hf t (by simp only [cstsI, List.length_cons]; nlinarith)
      rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht] at this
      simpa [cstsI] using this
    congr 1
    · apply List.map_congr_left; intro t ht
      rw [hW t (List.mem_range.mp ht)]; rfl
    · apply comp_patch W z0 z1 f is
      intro t ht
      have hpos : 0 < W := by
        rcases Nat.eq_zero_or_pos W with h | h
        · simp [h] at ht
        · exact h
      have := hf (W + t) (by simp only [cstsI, List.length_cons]; nlinarith)
      rw [Nat.add_comm W t, Nat.add_div_right _ hpos, Nat.add_mod_right] at this
      rw [show j + W + t = j + (t + W) by omega, this]
      simp [cstsI]
  | .add a b :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [patch_append_noC _ _ _ _ (noC_compIns _ _ _ _ _ _ (by simp))]
    congr 1; exact comp_patch W z0 z1 f is _ _ _ _ hf
  | .sub a b :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [patch_append_noC _ _ _ _ (noC_compIns _ _ _ _ _ _ (by simp))]
    congr 1; exact comp_patch W z0 z1 f is _ _ _ _ hf
  | .mul a b :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [patch_append_noC _ _ _ _ (noC_compIns _ _ _ _ _ _ (by simp))]
    congr 1; exact comp_patch W z0 z1 f is _ _ _ _ hf
  | .sar a b :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [patch_append_noC _ _ _ _ (noC_compIns _ _ _ _ _ _ (by simp))]
    congr 1; exact comp_patch W z0 z1 f is _ _ _ _ hf

end PK

open IBC IBC.LP SLC TwinRC
open RowsTwin (zeroCst patch)

namespace PK

/-- Blocks of one length `W`: entry `t` of `l.flatMap g` is entry `t % W` of block `t / W`. -/
theorem flatMap_block_getD (g : ℤ → List ℕ) (W : ℕ) (hg : ∀ x, (g x).length = W) :
    ∀ (l : List ℤ) (t : ℕ), t < W * l.length →
      (l.flatMap g).getD t 0 = (g (l.getD (t / W) 0)).getD (t % W) 0
  | [], t, h => by simp at h
  | x :: l, t, h => by
    have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h0 | h0
      · simp [h0] at h
      · exact h0
    rw [List.flatMap_cons]
    rcases Nat.lt_or_ge t W with ht | ht
    · rw [List.getD_append _ _ _ _ (by rw [hg]; exact ht), Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
      simp
    · obtain ⟨s, rfl⟩ : ∃ s, t = W + s := ⟨t - W, by omega⟩
      have hs : s < W * l.length := by
        simp only [List.length_cons, Nat.mul_succ] at h; omega
      rw [List.getD_append_right _ _ _ _ (by rw [hg]; omega), hg, Nat.add_sub_cancel_left,
        flatMap_block_getD g W hg l s hs, Nat.add_comm W s, Nat.add_div_right _ hW, Nat.add_mod_right]
      simp

theorem cbits_length (W : ℕ) (c : ℤ) : (cbits W c).length = W := by simp [cbits]

theorem cbits_getD (W : ℕ) (c : ℤ) (s : ℕ) (hs : s < W) :
    (cbits W c).getD s 0 = (c % 2 ^ W).toNat / 2 ^ s % 2 := by
  simp [cbits, hs]

/-- The patch bits after the two constant wires: the bits of the constants, block by block. -/
theorem wbits_getD (W : ℕ) (es : List WExp) (t : ℕ) :
    (wbits W es).getD (2 + t) 0 = ((es.flatMap csts).flatMap (cbits W)).getD t 0 := by
  rw [wbits, List.getD_append_right _ _ _ _ (by simp), List.flatMap_assoc]
  simp

end PK

open PK

/-- **Constant-patching identity `wcirc_patch_pf`**. -/
theorem wcirc_patch_pf (W n : ℕ) (es : List WExp) :
    wcirc W n (letsProg n es) =
      RowsTwin.patch (fun j => (((wbits W es).getD j 0 : ℕ) : ZMod 2)) 0
        (wcirc W n (letsProg n (es.map RowsTwin.zeroCst))) := by
  rw [letsProg_zeroCst]
  simp only [wcirc, RowsTwin.patch]
  have h0 : (((wbits W es).getD 0 0 : ℕ) : ZMod 2) = 0 := by simp [wbits]
  have h1 : (((wbits W es).getD 1 0 : ℕ) : ZMod 2) = 1 := by simp [wbits]
  rw [h0, h1]
  congr 2
  apply comp_patch
  intro t ht
  have hc : cstsI (letsProg n es) = es.flatMap csts := csts_letsComp es id n n
  rw [hc] at ht ⊢
  have hW : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · simp [h] at ht
    · exact h
  rw [show 0 + 1 + 1 + t = 2 + t by omega, wbits_getD,
    flatMap_block_getD (cbits W) W (cbits_length W) _ t ht, cbits_getD _ _ _ (Nat.mod_lt _ hW)]
  rfl

/-- **Register-word invariance under constant zeroing (`wout_zeroCst_pf`)**. -/
theorem wout_zeroCst_pf (W n : ℕ) (es : List WExp) (u : ℕ) :
    wout W n (letsProg n (es.map RowsTwin.zeroCst)) (letsReg n (es.map RowsTwin.zeroCst) u) =
      wout W n (letsProg n es) (letsReg n es u) := by
  simp only [wout, letsProg_zeroCst, letsReg_zeroCst, comp_snd_zero]

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

