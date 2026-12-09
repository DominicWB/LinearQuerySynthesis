import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fold
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.ToolB

set_option autoImplicit false

/-!
# The loop of program templates

`loopP_spec`: the loop `loopP L d m body` over `u < m` compiles the concatenation `pre ch M` of the chunks
`ch u` (`M` the value of `m`), if the body compiles each chunk from any compile state; the cost is the sum of
the body costs plus the count, the loop variable and the per-iteration charges. Used by `XPOfFn`
(chunks of one entry) and `XPLoop` (chunks of a program template).
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

variable {Y : Lay} {F : Fx} {KN KZ KB : ℕ}

/-- The concatenation of the first `u` chunks. -/
def pre (ch : ℕ → List XE) (u : ℕ) : List XE := ((List.range u).map ch).flatten

@[simp] theorem pre_zero (ch : ℕ → List XE) : pre ch 0 = [] := rfl

theorem pre_succ (ch : ℕ → List XE) (u : ℕ) : pre ch (u + 1) = pre ch u ++ ch u := by
  simp [pre, List.range_succ]

theorem pre_prefix (ch : ℕ → List XE) {u : ℕ} : ∀ M, u ≤ M → ∃ R, pre ch M = pre ch u ++ R
  | 0, h => ⟨[], by rw [show u = 0 by omega]; simp⟩
  | M + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · obtain ⟨R, hR⟩ := pre_prefix ch (u := u) M (by omega)
      exact ⟨R ++ ch M, by rw [pre_succ, hR, List.append_assoc]⟩
    · exact ⟨[], by rw [h']; simp⟩


theorem next_mono (cs : CS) (xs : List XE) :
    cs.k ≤ (cs.next F xs).k ∧ cs.nv ≤ (cs.next F xs).nv ∧ cs.t ≤ (cs.next F xs).t := by
  simp only [CS.next]; omega

theorem fit_pre {ch : ℕ → List XE} {cs : CS} {u M : ℕ} (h : u ≤ M) (hf : Fit F (cs.next F (pre ch M))) :
    Fit F (cs.next F (pre ch u)) := by
  obtain ⟨R, hR⟩ := pre_prefix ch M h
  rw [hR, (cc_append F cs _ R).2.2.2] at hf
  obtain ⟨a, b, c⟩ := next_mono (F := F) (cs.next F (pre ch u)) R
  exact Fit.mono F hf a b c

theorem nv_pre {ch : ℕ → List XE} {cs : CS} {u M : ℕ} (h : u ≤ M) :
    (cs.next F (pre ch u)).nv ≤ (cs.next F (pre ch M)).nv := by
  obtain ⟨R, hR⟩ := pre_prefix ch M h
  rw [hR, (cc_append F cs _ R).2.2.2]
  exact (next_mono (F := F) _ R).2.1

theorem ok_chunk {ch : ℕ → List XE} {cs : CS} {u M : ℕ} (h : u < M) (hok : XLetsOK (pre ch M) cs.t) :
    XLetsOK (ch u) (cs.next F (pre ch u)).t := by
  obtain ⟨R, hR⟩ := pre_prefix ch M (show u + 1 ≤ M by omega)
  rw [hR, pre_succ, List.append_assoc] at hok
  have := (_root_.LinearQuerySynthesis.IBC.W1k.XLetsOK_split (_root_.LinearQuerySynthesis.IBC.W1k.XLetsOK_split hok).2).1
  simpa using this

/-- **The compile of the prefix is the sum over the chunks.** -/
theorem cc_pre (ch : ℕ → List XE) (cs : CS) : ∀ n,
    (cs.cc F (pre ch n)).cost = ∑ u ∈ Finset.range n, ((cs.next F (pre ch u)).cc F (ch u)).cost ∧
    (cs.cc F (pre ch n)).val.1.1.length =
      ∑ u ∈ Finset.range n, ((cs.next F (pre ch u)).cc F (ch u)).val.1.1.length ∧
    (cs.cc F (pre ch n)).val.2.1.length =
      ∑ u ∈ Finset.range n, ((cs.next F (pre ch u)).cc F (ch u)).val.2.1.length
  | 0 => by
    obtain ⟨a, b, c, -⟩ := cc_nil F cs
    simp [a, b, c]
  | n + 1 => by
    obtain ⟨i1, i2, i3⟩ := cc_pre ch cs n
    obtain ⟨a, b, c, -⟩ := cc_append F cs (pre ch n) (ch n)
    rw [pre_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, a, b, c,
      List.length_append, List.length_append, i1, i2, i3]
    exact ⟨rfl, rfl, rfl⟩

/-- `Rel` under a register change from `b + 8` on and the arrays from `a` on, from the hypotheses. -/
theorem Rel.keep (H : Hyp Y F KN KZ KB) {cs : CS} {s s' : St} {Ch : ℕ → Prop} (h : Rel Y F cs s)
    (hr : ∀ j < Y.BB, ¬ Ch j → s'.reg j = s.reg j) (ha : ∀ A < Y.a, s'.arr A = s.arr A)
    (hC : ∀ j, Ch j → Y.b + 8 ≤ j) : Rel Y F cs s' :=
  Rel.of_frame h hr ha hC (by have := H.b8; omega) (by have := H.ga; have := H.g3; omega) H.ga

theorem flatten_map_single {α : Type} (f : ℕ → α) : ∀ l : List ℕ, (l.map fun u => [f u]).flatten = l.map f
  | [] => rfl
  | a :: l => by simp [flatten_map_single f l]

/-- **The traffic of a loop node**: the body shares, the count, the loop variable and the per-iteration
charges fit in the node's share `K · sz · (ob + 1)`. -/
theorem loop_arith {K KN A Q M V mob o G I W P c : ℕ} (hK1 : 9 ≤ K) (hK2 : 2 * KN + 18 ≤ K) (hMV : M ≤ V)
    (hcP : c ≤ P) :
    K * (M * (Q * (o + 1)) + G + I * (W + 1)) * P + (2 * KN * A + 18 + 9 * M) * c ≤
      K * ((A + Q + 1) * (mob + V * (o + 1) + 1) + G + I * (W + 1)) * P := by
  have e1 : (A + Q + 1) * (mob + V * (o + 1) + 1) = Q * V * (o + 1) + V * (o + 1) + (A + 1) +
      (A * mob + A * V * (o + 1) + Q * mob + Q + mob) := by ring
  have h1 : M * (Q * (o + 1)) ≤ Q * V * (o + 1) := by
    calc M * (Q * (o + 1)) ≤ V * (Q * (o + 1)) := Nat.mul_le_mul_right _ hMV
      _ = Q * V * (o + 1) := by ring
  have h2 : 9 * M ≤ K * (V * (o + 1)) := by
    have a := Nat.mul_le_mul hK1 hMV
    have b : V ≤ V * (o + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.mul_le_mul_left K b
    omega
  have h3 : 2 * KN * A + 18 ≤ K * (A + 1) := by
    have a := Nat.mul_le_mul_right (A + 1) hK2
    have b : (2 * KN + 18) * (A + 1) = 2 * KN * A + 2 * KN + 18 * A + 18 := by ring
    omega
  have h4 := Nat.mul_le_mul_left K h1
  have id4 : K * (Q * V * (o + 1) + V * (o + 1) + (A + 1) + (A * mob + A * V * (o + 1) + Q * mob + Q + mob)) =
      K * (Q * V * (o + 1)) + K * (V * (o + 1)) + K * (A + 1) +
        K * (A * mob + A * V * (o + 1) + Q * mob + Q + mob) := by ring
  have hX : K * (M * (Q * (o + 1))) + (2 * KN * A + 18 + 9 * M) ≤ K * ((A + Q + 1) * (mob + V * (o + 1) + 1)) := by
    rw [e1, id4]; omega
  have step := Nat.mul_le_mul_right P hX
  have hc := Nat.mul_le_mul_left (2 * KN * A + 18 + 9 * M) hcP
  have id1 : K * (M * (Q * (o + 1)) + G + I * (W + 1)) * P =
      K * (M * (Q * (o + 1))) * P + K * (G + I * (W + 1)) * P := by ring
  have id2 : K * ((A + Q + 1) * (mob + V * (o + 1) + 1) + G + I * (W + 1)) * P =
      K * ((A + Q + 1) * (mob + V * (o + 1) + 1)) * P + K * (G + I * (W + 1)) * P := by ring
  have id3 : (K * (M * (Q * (o + 1))) + (2 * KN * A + 18 + 9 * M)) * P =
      K * (M * (Q * (o + 1))) * P + (2 * KN * A + 18 + 9 * M) * P := by ring
  omega

/-- **The loop.** -/
theorem loopP_spec (H : Hyp Y F KN KZ KB) (Kx : ℕ) {L d : ℕ} (m : NE) (body : Prog) (ch : ℕ → List XE)
    (Cb Sb : ℕ → ℕ) {ctx : List ℕ} {cs : CS} {s : St}
    (hL : L < Y.D) (hd : d < Y.D) (hctx : ctx.length = L) (hm : m.Lt F.E ctx F.Z) (hsz : szNE m ≤ Y.D)
    (hbody : ∀ u < m.eval F.E ctx, ∀ (cs' : CS) (s' : St), Rel Y F cs' s' → Good F cs' →
        CtxAt s' Y.CB (ctx ++ [u]) → XLetsOK (ch u) cs'.t → Fit F (cs'.next F (ch u)) →
        Rel Y F (cs'.next F (ch u)) (body.run s').val ∧ Good F (cs'.next F (ch u)) ∧
        (body.run s').val.out = s'.out ++ tp F (cs'.cc F (ch u)).val.1.1 ∧
        Fr Y (L + 1) (d + 1) s' (body.run s').val ∧
        Win F.W cs'.nv (cs'.next F (ch u)).nv s' (body.run s').val ∧
        (body.run s').cost ≤ Cb u + (cs'.cc F (ch u)).cost +
          Kx * (Sb u + (cs'.cc F (ch u)).val.1.1.length + (cs'.cc F (ch u)).val.2.1.length * (F.W + 1)) *
            (F.v + cB F.Z))
    (hok : XLetsOK (pre ch (m.eval F.E ctx)) cs.t) (hg : Good F cs)
    (hfit : Fit F (cs.next F (pre ch (m.eval F.E ctx)))) (hrel : Rel Y F cs s) (hc : CtxAt s Y.CB ctx) :
    Rel Y F (cs.next F (pre ch (m.eval F.E ctx))) ((Y.loopP L d m body).run s).val ∧
    Good F (cs.next F (pre ch (m.eval F.E ctx))) ∧
    ((Y.loopP L d m body).run s).val.out = s.out ++ tp F (cs.cc F (pre ch (m.eval F.E ctx))).val.1.1 ∧
    Fr Y L d s ((Y.loopP L d m body).run s).val ∧
    Win F.W cs.nv (cs.next F (pre ch (m.eval F.E ctx))).nv s ((Y.loopP L d m body).run s).val ∧
    ((Y.loopP L d m body).run s).cost ≤ (m.evalC F.E ctx).cost +
      ∑ u ∈ Finset.range (m.eval F.E ctx), Cb u + (cs.cc F (pre ch (m.eval F.E ctx))).cost +
      Kx * (∑ u ∈ Finset.range (m.eval F.E ctx), Sb u + (cs.cc F (pre ch (m.eval F.E ctx))).val.1.1.length +
        (cs.cc F (pre ch (m.eval F.E ctx))).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z) +
      (2 * KN * szNE m + 18 + 9 * m.eval F.E ctx) * cB F.Z := by
  set M := m.eval F.E ctx with hM
  have hfr := H.fr
  have hb8 := H.b8
  have hWZ := H.WZ
  have hW1 := H.W1
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSCd : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hSC : Y.SC d < Y.BB := by omega
  have hCL : Y.CB + L < Y.BB := by omega
  have hne : Y.SC d ≠ Y.CB + L := by omega
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hMZ : M < 2 ^ F.Z := NE.lt_root hm
  have hZ1 : 1 ≤ F.Z := by omega
  have fSC : Free Y L d (Y.SC d) := free_SC Y (le_of_lt hL)
  have fCL : Free Y L d (Y.CB + L) := free_CB Y hL
  -- the count
  obtain ⟨k1, v1, c1⟩ := callN_spec H m (r := Y.SC d) (le_of_lt hL) hctx hm hsz hrel.env hc hSC
  set s1 := ((Y.callN L m (Y.SC d)).run s).val with hs1
  -- the loop variable
  set s2 := ((mvi (Y.CB + L) 0).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.CB + L) 0 := rfl
  have c2 := mvi_cost_le (Z := F.Z) (s := s1) (d := Y.CB + L) (k := 0) (by omega) (by simp)
  have k2 : KeepR Y (fun j => j = Y.SC d ∨ j = Y.CB + L) s s2 := by
    rw [e2]; exact KeepR.trans k1 (keepR_setReg s1 _ _)
  have fr2 : Fr Y L d s s2 := fr_of_keepR (le_of_lt hL) (le_of_lt hd) k2
    (fun j hj => by rcases hj with h | h <;> (subst h; assumption))
  have rel2 : Rel Y F cs s2 := Rel.keep H hrel k2.1 (fun A _ => by rw [k2.2.1])
    (fun j hj => by rcases hj with h | h <;> (subst h; omega))
  have r2L : s2.reg (Y.CB + L) = 0 := by rw [e2, sR_self]
  have r2C : s2.reg (Y.SC d) = M := by rw [e2, sR_ne _ _ hne, v1]
  -- the invariant
  let I : ℕ → St → Prop := fun u s' =>
    Rel Y F (cs.next F (pre ch u)) s' ∧ Good F (cs.next F (pre ch u)) ∧
      s'.out = s.out ++ tp F (cs.cc F (pre ch u)).val.1.1 ∧ Fr Y L d s s' ∧
      Win F.W cs.nv (cs.next F (pre ch u)).nv s s' ∧ s'.reg (Y.CB + L) = u ∧ s'.reg (Y.SC d) = M ∧
      CtxAt s' Y.CB ctx
  let C : ℕ → ℕ := fun u => Cb u + ((cs.next F (pre ch u)).cc F (ch u)).cost +
    Kx * (Sb u + ((cs.next F (pre ch u)).cc F (ch u)).val.1.1.length +
      ((cs.next F (pre ch u)).cc F (ch u)).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z) + 8 * cB F.Z
  have h0 : I 0 s2 := by
    obtain ⟨a, -, -, e⟩ := cc_nil F cs
    simp only [I, pre_zero, e, a, tp_nil, List.append_nil]
    exact ⟨rel2, hg, k2.2.2, fr2, Win.of_arr (by rw [k2.2.1]), r2L, r2C, CtxAt.of_fr hc hctx fr2⟩
  have hstep : ∀ u < M, ∀ s', I u s' →
      I (u + 1) ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').val ∧
        ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').cost ≤ C u := by
    intro u hu s' hI
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hI
    obtain ⟨a1, a2, a3, a4⟩ := cc_append F cs (pre ch u) (ch u)
    have hfit' : Fit F ((cs.next F (pre ch u)).next F (ch u)) := by
      rw [← a4, ← pre_succ]; exact fit_pre (by omega) hfit
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbody u hu (cs.next F (pre ch u)) s' i1 i2
      (ctxAt_snoc i8 (by rw [hctx]; exact i6)) (ok_chunk hu hok) hfit'
    set s'' := (body.run s').val with hs''
    have r''L : s''.reg (Y.CB + L) = u := by rw [b4.2.1 L (by omega)]; exact i6
    have r''C : s''.reg (Y.SC d) = M := by
      rw [show Y.SC d = Y.SB + (4 * d + 2) from rfl, b4.2.2.1 _ (by omega)]; exact i7
    set s3 := ((opi .add (Y.CB + L) (Y.CB + L) 1).run s'').val with hs3
    have e3 : s3 = s''.setReg (Y.CB + L) (s''.reg (Y.CB + L) + 1) := rfl
    have k3 : KeepR Y (· = Y.CB + L) s'' s3 := by rw [e3]; exact keepR_setReg s'' _ _
    have fr3 : Fr Y L d s'' s3 := fr_of_keepR (le_of_lt hL) (le_of_lt hd) k3 (fun j hj => by subst hj; exact fCL)
    have fr' : Fr Y L d s s3 := Fr.trans (Fr.trans i4 (Fr.mono b4 (by omega) (by omega))) fr3
    have hfitu := fit_pre (ch := ch) (cs := cs) (F := F) (u := u + 1) (by omega) hfit
    rw [pre_succ, a4] at hfitu
    have huZ : u + 1 < 2 ^ F.Z := by omega
    refine ⟨?_, ?_⟩
    swap
    · have c3 := opi_cost_le (Z := F.Z) (s := s'') (o := .add) (d := Y.CB + L) (x := Y.CB + L) (k := 1) hZ1
        (by omega) (by omega) (by norm_num) (by rw [r''L]; simp only [Int.natAbs_natCast]; omega)
        (by rw [r''L]; show ((u : ℤ) + 1).natAbs < _; omega)
      have ec : ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').cost =
          (body.run s').cost + ((opi .add (Y.CB + L) (Y.CB + L) 1).run s'').cost := rfl
      simp only [C]
      omega
    show I (u + 1) s3
    refine ⟨?_, ?_, ?_, fr', ?_, ?_, ?_, CtxAt.of_fr hc hctx fr'⟩
    · rw [pre_succ, a4]
      exact Rel.keep H b1 k3.1 (fun A _ => by rw [k3.2.1]) (fun j hj => by subst hj; omega)
    · rw [pre_succ, a4]; exact b2
    · rw [k3.2.2, b3, i3, pre_succ, a1, tp_append, List.append_assoc]
    · rw [pre_succ, a4]
      have m1 := (next_mono (F := F) cs (pre ch u)).2.1
      have m2 := (next_mono (F := F) (cs.next F (pre ch u)) (ch u)).2.1
      exact Win.trans (Win.trans i5 b5 m1 m2) (Win.of_arr (by rw [k3.2.1])) (by omega) le_rfl
    · show s3.reg (Y.CB + L) = ((u + 1 : ℕ) : ℤ)
      rw [e3, sR_self, r''L]; push_cast; ring
    · show s3.reg (Y.SC d) = M
      rw [e3, sR_ne _ _ hne, r''C]
  obtain ⟨iM, ic⟩ := rep_spec (Y.SC d) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)) I C s2 M r2C hstep h0
  obtain ⟨j1, j2, j3, j4, j5, -, -, -⟩ := iM
  have eval : ((Y.loopP L d m body).run s).val =
      ((Prog.rep (.reg (Y.SC d)) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1))).run s2).val := rfl
  rw [eval]
  refine ⟨j1, j2, j3, j4, j5, ?_⟩
  -- the cost
  have ecost : ((Y.loopP L d m body).run s).cost = ((Y.callN L m (Y.SC d)).run s).cost +
      (((mvi (Y.CB + L) 0).run s1).cost +
        ((Prog.rep (.reg (Y.SC d)) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1))).run s2).cost) := rfl
  rw [ecost]
  obtain ⟨p1, p2, p3⟩ := cc_pre (F := F) ch cs M
  have hacc : acc (Y.SC d) M ≤ cB F.Z := acc_le (by omega) (by simp only [Int.natAbs_natCast]; omega)
  have hcN : cN M 1 ≤ cB F.Z := cN_le_cB hMZ (one_lt_two_pow hZ1)
  have hone := one_le_cB F.Z
  have hsum : ∑ u ∈ Finset.range M, (cN M 1 + C u) = M * cN M 1 + ∑ u ∈ Finset.range M, Cb u +
      ∑ u ∈ Finset.range M, ((cs.next F (pre ch u)).cc F (ch u)).cost +
      Kx * (∑ u ∈ Finset.range M, Sb u +
        ∑ u ∈ Finset.range M, ((cs.next F (pre ch u)).cc F (ch u)).val.1.1.length +
        (∑ u ∈ Finset.range M, ((cs.next F (pre ch u)).cc F (ch u)).val.2.1.length) * (F.W + 1)) *
        (F.v + cB F.Z) + M * (8 * cB F.Z) := by
    have hK : ∑ u ∈ Finset.range M, Kx * (Sb u + ((cs.next F (pre ch u)).cc F (ch u)).val.1.1.length +
        ((cs.next F (pre ch u)).cc F (ch u)).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z) =
        Kx * (∑ u ∈ Finset.range M, Sb u +
          ∑ u ∈ Finset.range M, ((cs.next F (pre ch u)).cc F (ch u)).val.1.1.length +
          (∑ u ∈ Finset.range M, ((cs.next F (pre ch u)).cc F (ch u)).val.2.1.length) * (F.W + 1)) *
          (F.v + cB F.Z) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [C, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hK]
    ring
  rw [← p1, ← p2, ← p3] at hsum
  have hM1 : M * cN M 1 ≤ M * cB F.Z := Nat.mul_le_mul_left _ hcN
  have e9 : (2 * KN * szNE m + 18 + 9 * M) * cB F.Z = (2 * KN * szNE m + 8) * cB F.Z + 8 * cB F.Z +
      2 * cB F.Z + M * cB F.Z + M * (8 * cB F.Z) := by ring
  rw [e9]
  omega

end F1bW1l

end IBC

end LinearQuerySynthesis

