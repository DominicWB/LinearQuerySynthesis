import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.TwoW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

/-!
# The compile-state algebra of the template compiler (pure Lean)

* `CS.wc`, `CS.adv` over appended instruction lists (`wc_append`, `adv_append`) and one instruction
 (`wc_one`, `adv_one`).
* The instructions of a word expression by constructor (`ins_var`, `ins_cst`, `ins_add`, `ins_sub`,
 `ins_mul`, `ins_sar`), the left-nested sum (`XC.sumF` is `add` by definition) and the right-nested sum
 (`ins_sumE`: the terms in order, the constant `0`, then the additions from the last term back).
* The entry compile `CS.cc`, `CS.next` over appended entry lists (`cc_append`) and one entry (`cc_e`,
 `cc_div`, `cc_sqrt`).
* **The rows stay below the next wire** (`row_below`): every wire of the row an instruction writes is below
 `k + |gates|`, if the rows it reads (width `W ≥ 1`) and the zero wire are below `k` (the open point;
 syntactic, no value hypothesis; the one wire is not needed). Hence `Good` is kept (`good_adv1`, `good_bind`).
* The counted loops as sums (`flatRC_cost`, `sumFC_cost`; see `mapRC_cost_sum` in `W12g/A/Loop.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

variable (F : Fx)

/-! ## Instruction lists -/

@[simp] theorem adv_vm (cs : CS) (is : List XIns) : (cs.adv F is).vm = cs.vm := rfl
@[simp] theorem adv_t (cs : CS) (is : List XIns) : (cs.adv F is).t = cs.t := rfl
@[simp] theorem adv_nv (cs : CS) (is : List XIns) : (cs.adv F is).nv = cs.nv + is.length := rfl
@[simp] theorem adv_k (cs : CS) (is : List XIns) : (cs.adv F is).k = cs.k + (cs.wc F is).val.1.length := rfl
@[simp] theorem adv_R (cs : CS) (is : List XIns) : (cs.adv F is).R = (cs.wc F is).val.2 := rfl

theorem wc_nil (cs : CS) : (cs.wc F []).val = ([], cs.R) ∧ (cs.wc F []).cost = 0 := ⟨rfl, rfl⟩

theorem adv_nil (cs : CS) : cs.adv F [] = cs := by
  cases cs; simp [CS.adv, CS.wc, GenX.xcompWC]

theorem wc_append (cs : CS) (is js : List XIns) :
    (cs.wc F (is ++ js)).val.1 = (cs.wc F is).val.1 ++ ((cs.adv F is).wc F js).val.1 ∧
    (cs.wc F (is ++ js)).val.2 = ((cs.adv F is).wc F js).val.2 ∧
    (cs.wc F (is ++ js)).cost = (cs.wc F is).cost + ((cs.adv F is).wc F js).cost := by
  obtain ⟨h1, h2⟩ := xcompWC_append F.W F.z0 F.z1 (2 ^ F.W) is js cs.k cs.R cs.nv
  exact ⟨by rw [CS.wc, h1]; rfl, by rw [CS.wc, h1]; rfl, h2⟩

theorem adv_append (cs : CS) (is js : List XIns) : cs.adv F (is ++ js) = (cs.adv F is).adv F js := by
  obtain ⟨h1, h2, -⟩ := wc_append F cs is js
  simp only [CS.adv, h1, h2, List.length_append, Nat.add_assoc]

/-- The counted instruction of the compile state. -/
def CS.xi (cs : CS) (ins : XIns) : Cnt (List Gt × List ℕ) :=
  GenX.xcompInsC F.W F.z0 F.z1 (2 ^ F.W) cs.k cs.R ins

theorem wc_one (cs : CS) (ins : XIns) :
    (cs.wc F [ins]).val.1 = (cs.xi F ins).val.1 ∧
    (cs.wc F [ins]).val.2 = Function.update cs.R cs.nv (cs.xi F ins).val.2 ∧
    (cs.xi F ins).cost ≤ (cs.wc F [ins]).cost := by
  refine ⟨?_, ?_, ?_⟩
  · simp [CS.wc, CS.xi, GenX.xcompWC]
  · simp [CS.wc, CS.xi, GenX.xcompWC]
  · simp only [CS.wc, CS.xi, GenX.xcompWC, cost_bind, cost_pure]
    omega

theorem adv_one (cs : CS) (ins : XIns) :
    cs.adv F [ins] = ⟨cs.k + (cs.xi F ins).val.1.length, Function.update cs.R cs.nv (cs.xi F ins).val.2,
      cs.vm, cs.t, cs.nv + 1⟩ := by
  obtain ⟨h1, h2, -⟩ := wc_one F cs ins
  simp only [CS.adv, h1, h2, List.length_singleton]

theorem xi_val (cs : CS) (ins : XIns) : (cs.xi F ins).val = xcompIns F.W F.z0 F.z1 cs.k cs.R ins :=
  GenX.xcompInsC_val F.W F.z0 F.z1 cs.k cs.R ins

/-! ## The instructions of a word expression -/

@[simp] theorem nextE_vm (cs : CS) (w : WExp) : (cs.nextE F w).vm = cs.vm := rfl
@[simp] theorem nextE_t (cs : CS) (w : WExp) : (cs.nextE F w).t = cs.t := rfl
@[simp] theorem nextE_nv (cs : CS) (w : WExp) : (cs.nextE F w).nv = cs.nv + (cs.ins w).length := rfl

theorem ins_length (cs : CS) (w : WExp) : (compEC cs.vm w cs.nv).val.2.2 = cs.nv + (cs.ins w).length := by
  obtain ⟨h1, -, h3⟩ := compEC_val cs.vm w cs.nv
  rw [h3, CS.ins, List.length_map, h1]

theorem ins_var (cs : CS) (u : ℕ) : cs.ins (.var u) = [] ∧ cs.res (.var u) = cs.vm u := ⟨rfl, rfl⟩

theorem nextE_var (cs : CS) (u : ℕ) : cs.nextE F (.var u) = cs := adv_nil F cs

theorem ins_cst (cs : CS) (c : ℤ) : cs.ins (.cst c) = [.w (.cst c)] ∧ cs.res (.cst c) = cs.nv := ⟨rfl, rfl⟩

/-- The two operands of a binary node are compiled in order, then the instruction. -/
theorem ins_bin (cs : CS) (mk : WExp → WExp → WExp) (op : ℕ → ℕ → WIns)
    (hmk : ∀ (env : ℕ → ℕ) (a b : WExp) (n : ℕ), compEC env (mk a b) n =
      (compEC env a n >>= fun ra => compEC env b ra.2.2 >>= fun rb => addN rb.2.2 1 >>= fun n1 =>
        pure (ra.1 ++ rb.1 ++ [op ra.2.1 rb.2.1], rb.2.2, n1)))
    (a b : WExp) :
    cs.ins (mk a b) = cs.ins a ++ (cs.nextE F a).ins b ++ [.w (op (cs.res a) ((cs.nextE F a).res b))] ∧
    cs.res (mk a b) = ((cs.nextE F a).nextE F b).nv := by
  have ha := ins_length cs a
  have hb := ins_length (cs.nextE F a) b
  simp only [nextE_vm, nextE_nv] at hb
  refine ⟨?_, ?_⟩
  · simp only [CS.ins, hmk, val_bind, val_pure, List.map_append, List.map_cons, List.map_nil]
    rw [ha]; rfl
  · simp only [CS.res, hmk, val_bind, val_pure, nextE_nv]
    rw [ha]
    simp only [CS.ins] at hb ⊢
    rw [hb, Nat.add_assoc]

theorem ins_add (cs : CS) (a b : WExp) :
    cs.ins (.add a b) = cs.ins a ++ (cs.nextE F a).ins b ++ [.w (.add (cs.res a) ((cs.nextE F a).res b))] ∧
    cs.res (.add a b) = ((cs.nextE F a).nextE F b).nv :=
  ins_bin F cs WExp.add WIns.add (fun _ _ _ _ => rfl) a b

theorem ins_sub (cs : CS) (a b : WExp) :
    cs.ins (.sub a b) = cs.ins a ++ (cs.nextE F a).ins b ++ [.w (.sub (cs.res a) ((cs.nextE F a).res b))] ∧
    cs.res (.sub a b) = ((cs.nextE F a).nextE F b).nv :=
  ins_bin F cs WExp.sub WIns.sub (fun _ _ _ _ => rfl) a b

theorem ins_mul (cs : CS) (a b : WExp) :
    cs.ins (.mul a b) = cs.ins a ++ (cs.nextE F a).ins b ++ [.w (.mul (cs.res a) ((cs.nextE F a).res b))] ∧
    cs.res (.mul a b) = ((cs.nextE F a).nextE F b).nv :=
  ins_bin F cs WExp.mul WIns.mul (fun _ _ _ _ => rfl) a b

theorem ins_sar (cs : CS) (a : WExp) (c : ℕ) :
    cs.ins (.sar a c) = cs.ins a ++ [.w (.sar (cs.res a) c)] ∧ cs.res (.sar a c) = (cs.nextE F a).nv := by
  have ha := ins_length cs a
  refine ⟨?_, ?_⟩
  · simp only [CS.ins, compEC, val_bind, val_pure, List.map_append, List.map_cons, List.map_nil]; rfl
  · simp only [CS.res, compEC, val_bind, val_pure, nextE_nv]
    exact ha

/-! ## The right-nested sum: terms in order, the constant `0`, the additions backwards -/

/-- The compile state after the terms `f 0, …, f (u - 1)`. -/
def fS (cs : CS) (f : ℕ → WExp) : ℕ → CS
  | 0 => cs
  | u + 1 => (fS cs f u).nextE F (f u)

/-- The instructions of the terms `f 0, …, f (u - 1)`. -/
def fI (cs : CS) (f : ℕ → WExp) : ℕ → List XIns
  | 0 => []
  | u + 1 => fI cs f u ++ (fS F cs f u).ins (f u)

theorem adv_fI (cs : CS) (f : ℕ → WExp) : ∀ u, cs.adv F (fI F cs f u) = fS F cs f u
  | 0 => adv_nil F cs
  | u + 1 => by rw [fI, adv_append, adv_fI cs f u]; rfl

theorem fS_vm (cs : CS) (f : ℕ → WExp) : ∀ u, (fS F cs f u).vm = cs.vm
  | 0 => rfl
  | u + 1 => by rw [fS, nextE_vm, fS_vm cs f u]

theorem fS_succ (cs : CS) (f : ℕ → WExp) :
    ∀ u, fS F (cs.nextE F (f 0)) (fun r => f (r + 1)) u = fS F cs f (u + 1)
  | 0 => rfl
  | u + 1 => by rw [fS, fS_succ cs f u]; rfl

theorem fI_succ (cs : CS) (f : ℕ → WExp) :
    ∀ u, cs.ins (f 0) ++ fI F (cs.nextE F (f 0)) (fun r => f (r + 1)) u = fI F cs f (u + 1)
  | 0 => by simp [fI, fS]
  | u + 1 => by rw [fI, ← List.append_assoc, fI_succ cs f u, fS_succ F cs f u]; rfl

/-- The additions of the right-nested sum, from the last term back. -/
def bwdI (cs : CS) (f : ℕ → WExp) (k : ℕ) : List XIns :=
  (List.range k).map fun j => .w (.add ((fS F cs f (k - 1 - j)).res (f (k - 1 - j))) ((fS F cs f k).nv + j))

/-- **The right-nested sum** `f 0 + (f 1 + (⋯ + (f (k-1) + 0)))`: the terms in order, the constant `0`
(register `(fS k).nv`), then the additions from the last term back; the value in register
`(fS k).nv + k`. -/
theorem ins_sumE (f : ℕ → WExp) : ∀ (k : ℕ) (cs : CS),
    cs.ins (WExp.sumE ((List.range k).map f)) = fI F cs f k ++ [.w (.cst 0)] ++ bwdI F cs f k ∧
    cs.res (WExp.sumE ((List.range k).map f)) = (fS F cs f k).nv + k
  | 0, cs => by simp [WExp.sumE, ins_cst, fI, fS, bwdI]
  | k + 1, cs => by
    have hl : (List.range (k + 1)).map f = f 0 :: (List.range k).map fun r => f (r + 1) := by
      rw [List.range_succ_eq_map]; simp
    obtain ⟨i1, i2⟩ := ins_sumE (fun r => f (r + 1)) k (cs.nextE F (f 0))
    obtain ⟨b1, b2⟩ := ins_add F cs (f 0) (WExp.sumE ((List.range k).map fun r => f (r + 1)))
    rw [hl, WExp.sumE]
    have hb : bwdI F cs f (k + 1) = bwdI F (cs.nextE F (f 0)) (fun r => f (r + 1)) k ++
        [.w (.add (cs.res (f 0)) ((fS F cs f (k + 1)).nv + k))] := by
      simp only [bwdI, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      congr 1
      · refine List.map_congr_left fun j hj => ?_
        rw [List.mem_range] at hj
        have e : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        simp only [e, fS_succ]
      · simp [fS]
    have hn : (fS F cs f (k + 1)).nv = (cs.nextE F (f 0)).nv +
        (fI F (cs.nextE F (f 0)) (fun r => f (r + 1)) k).length := by
      rw [← fS_succ, ← adv_fI]; rfl
    refine ⟨?_, ?_⟩
    · rw [b1, i1, i2, fS_succ, hb, ← fI_succ]
      simp only [List.append_assoc]
    · rw [b2, nextE_nv, i1]
      simp only [List.length_append, List.length_singleton, bwdI, List.length_map, List.length_range, hn]
      omega

/-! ## The entries -/

@[simp] theorem next_t (cs : CS) (xs : List XE) : (cs.next F xs).t = cs.t + xs.length := rfl

theorem cc_append (cs : CS) (xs ys : List XE) :
    (cs.cc F (xs ++ ys)).val.1.1 = (cs.cc F xs).val.1.1 ++ ((cs.next F xs).cc F ys).val.1.1 ∧
    (cs.cc F (xs ++ ys)).val.2.1 = (cs.cc F xs).val.2.1 ++ ((cs.next F xs).cc F ys).val.2.1 ∧
    (cs.cc F (xs ++ ys)).cost = (cs.cc F xs).cost + ((cs.next F xs).cc F ys).cost ∧
    cs.next F (xs ++ ys) = (cs.next F xs).next F ys := by
  obtain ⟨h1, h2⟩ := compC_append xs ys F.W F.z0 F.z1 (2 ^ F.W) cs.k cs.R cs.vm cs.t cs.nv
  have e1 : (cs.cc F (xs ++ ys)).val.1.1 = (cs.cc F xs).val.1.1 ++ ((cs.next F xs).cc F ys).val.1.1 := by
    rw [CS.cc, h1]; rfl
  have e2 : (cs.cc F (xs ++ ys)).val.2.1 = (cs.cc F xs).val.2.1 ++ ((cs.next F xs).cc F ys).val.2.1 := by
    rw [CS.cc, h1]; rfl
  refine ⟨e1, e2, h2, ?_⟩
  have e3 : (cs.cc F (xs ++ ys)).val.1.2 = ((cs.next F xs).cc F ys).val.1.2 := by rw [CS.cc, h1]; rfl
  have e4 : (cs.cc F (xs ++ ys)).val.2.2 = ((cs.next F xs).cc F ys).val.2.2 := by rw [CS.cc, h1]; rfl
  simp only [CS.next, e1, e2, e3, e4, List.length_append, Nat.add_assoc]

theorem cc_nil (cs : CS) : (cs.cc F []).val.1.1 = [] ∧ (cs.cc F []).val.2.1 = [] ∧ (cs.cc F []).cost = 0 ∧
    cs.next F [] = cs := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases cs; simp [CS.next, CS.cc, compC, GenX.xletsCompC, GenX.xcompWC]

/-- **One expression entry**: its instructions and gates are those of the word expression; the variable
`t` is bound to the register of its value. -/
theorem cc_e (cs : CS) (w : WExp) :
    (cs.cc F [.e w]).val.1.1 = (cs.wc F (cs.ins w)).val.1 ∧ (cs.cc F [.e w]).val.2.1 = cs.ins w ∧
    (cs.wc F (cs.ins w)).cost + cN cs.t 1 ≤ (cs.cc F [.e w]).cost ∧
    cs.next F [.e w] = ⟨(cs.nextE F w).k, (cs.nextE F w).R, Function.update cs.vm cs.t (cs.res w), cs.t + 1,
      (cs.nextE F w).nv⟩ := by
  have e1 : (cs.cc F [.e w]).val.2.1 = cs.ins w := by
    simp [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC, CS.ins]
  have e0 : (cs.cc F [.e w]).val.1 = (cs.wc F (cs.ins w)).val := by
    simp [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC, CS.ins, CS.wc]
  have e2 : (cs.cc F [.e w]).val.2.2 = Function.update cs.vm cs.t (cs.res w) := by
    simp [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC, CS.res]
  refine ⟨by rw [e0], e1, ?_, ?_⟩
  · simp only [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC, cost_bind, val_bind, cost_pure, val_pure,
      addN_cost, List.append_nil, CS.wc, CS.ins]
    omega
  · simp only [CS.next, e0, e1, e2, CS.nextE, CS.adv, List.length_singleton]

/-- **One division entry.** -/
theorem cc_div (cs : CS) (a c : ℕ) :
    (cs.cc F [.div a c]).val.1.1 = (cs.wc F [.div (cs.vm a) (cs.vm c)]).val.1 ∧
    (cs.cc F [.div a c]).val.2.1 = [.div (cs.vm a) (cs.vm c)] ∧
    (cs.wc F [.div (cs.vm a) (cs.vm c)]).cost + cN cs.t 1 ≤ (cs.cc F [.div a c]).cost ∧
    cs.next F [.div a c] = ⟨(cs.adv F [.div (cs.vm a) (cs.vm c)]).k, (cs.adv F [.div (cs.vm a) (cs.vm c)]).R,
      Function.update cs.vm cs.t cs.nv, cs.t + 1, cs.nv + 1⟩ := by
  have e1 : (cs.cc F [.div a c]).val.2.1 = [.div (cs.vm a) (cs.vm c)] := by
    simp [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC]
  have e0 : (cs.cc F [.div a c]).val.1 = (cs.wc F [.div (cs.vm a) (cs.vm c)]).val := by
    simp [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC, CS.wc]
  have e2 : (cs.cc F [.div a c]).val.2.2 = Function.update cs.vm cs.t cs.nv := by
    simp [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC]
  refine ⟨by rw [e0], e1, ?_, ?_⟩
  · simp only [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC, cost_bind, val_bind, cost_pure, val_pure,
      addN_cost, List.singleton_append, CS.wc]
    omega
  · simp only [CS.next, e0, e1, e2, CS.adv, List.length_singleton]

/-- **One square-root entry.** -/
theorem cc_sqrt (cs : CS) (a : ℕ) :
    (cs.cc F [.sqrt a]).val.1.1 = (cs.wc F [.sqrt (cs.vm a)]).val.1 ∧
    (cs.cc F [.sqrt a]).val.2.1 = [.sqrt (cs.vm a)] ∧
    (cs.wc F [.sqrt (cs.vm a)]).cost + cN cs.t 1 ≤ (cs.cc F [.sqrt a]).cost ∧
    cs.next F [.sqrt a] = ⟨(cs.adv F [.sqrt (cs.vm a)]).k, (cs.adv F [.sqrt (cs.vm a)]).R,
      Function.update cs.vm cs.t cs.nv, cs.t + 1, cs.nv + 1⟩ := by
  have e1 : (cs.cc F [.sqrt a]).val.2.1 = [.sqrt (cs.vm a)] := by
    simp [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC]
  have e0 : (cs.cc F [.sqrt a]).val.1 = (cs.wc F [.sqrt (cs.vm a)]).val := by
    simp [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC, CS.wc]
  have e2 : (cs.cc F [.sqrt a]).val.2.2 = Function.update cs.vm cs.t cs.nv := by
    simp [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC]
  refine ⟨by rw [e0], e1, ?_, ?_⟩
  · simp only [CS.cc, compC, GenX.xletsCompC, GenX.xcompEC, cost_bind, val_bind, cost_pure, val_pure,
      addN_cost, List.singleton_append, CS.wc]
    omega
  · simp only [CS.next, e0, e1, e2, CS.adv, List.length_singleton]

/-! ## The rows stay below the next wire -/

theorem numW_zero : ∀ ws : List ℕ, numW (fun _ => (0 : ZMod 2)) ws = 0
  | [] => rfl
  | _ :: ws => by simp [numW, numW_zero ws]

/-- **The row an instruction writes is below the next wire** `k + |gates|`, if the rows it reads have
width `W ≥ 1` and are below `k`, and the constant wires are below `k`. Syntactic: no value hypothesis. -/
theorem row_below {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} (hW : 1 ≤ W) (hz0 : z0 < k)
    (hlen : ∀ l < n, (R l).length = W) (hR : ∀ l < n, ∀ x ∈ R l, x < k) {ins : XIns} (hins : ins.Reads n) :
    ∀ x ∈ (xcompIns W z0 z1 k R ins).2, x < k + (xcompIns W z0 z1 k R ins).1.length := by
  cases ins with
  | w ins =>
    cases ins with
    | cst c =>
      intro x hx
      simp only [xcompIns, compIns, natG_length, List.mem_range'_1] at hx ⊢
      omega
    | add i j =>
      obtain ⟨hi, hj⟩ := hins
      have hl : (R i).length = (R j).length := by rw [hlen i hi, hlen j hj]
      intro x hx
      simp only [xcompIns, compIns, addW_length _ _ _ _ hl] at hx ⊢
      have := addSum_lt k (R i) (R j) z0 hl x hx; omega
    | sub i j =>
      obtain ⟨hi, hj⟩ := hins
      have hl : (R i).length = (R j).length := by rw [hlen i hi, hlen j hj]
      exact subOut_below hl
    | mul i j =>
      obtain ⟨hi, hj⟩ := hins
      have h0 : ∀ l < n, Holds (fun _ => (0 : ZMod 2)) (R l) W 0 := fun l hl =>
        ⟨hlen l hl, by rw [numW_zero]; simp⟩
      exact (mulG_spec (fun _ => 0) (h0 i hi) (h0 j hj) (hR i hi) (hR j hj) hz0 rfl).2.1
    | sar i c =>
      have hi : i < n := hins
      have hne : R i ≠ [] := fun h => by have := hlen i hi; rw [h] at this; simp at this; omega
      intro x hx
      simp only [xcompIns, compIns, List.length_nil, add_zero] at hx ⊢
      exact sarW_below hne (hR i hi) c x hx
  | div i j =>
    obtain ⟨hi, hj⟩ := hins
    have hB : 1 ≤ numW (fun _ => (1 : ZMod 2)) (R j) := by
      have h := hlen j hj
      cases hRj : R j with
      | nil => rw [hRj] at h; simp at h; omega
      | cons x xs => simp only [numW]; have : (1 : ZMod 2).val = 1 := rfl; omega
    exact (udiv_spec (fun _ => 1) (hR i hi) (hR j hj) hB).2.2.1
  | sqrt i =>
    have hi : i < n := hins
    obtain ⟨-, -, u3, -, -⟩ := usqrt_spec (fun _ => 0) (hR i hi)
    intro x hx
    simp only [xcompIns, List.mem_append] at hx
    rcases hx with hx | hx
    · exact u3 x hx
    · rw [List.eq_of_mem_replicate hx]; simp only [xcompIns]; omega

/-- **One instruction keeps `Good`** (with the width of the rows from the machine's `Rows`). -/
theorem good_adv1 {cs : CS} (hg : Good F cs) (hW : 1 ≤ F.W) (hlen : ∀ l < cs.nv, (cs.R l).length = F.W)
    {ins : XIns} (hins : ins.Reads cs.nv) : Good F (cs.adv F [ins]) := by
  rw [adv_one]
  have hb := row_below (z1 := F.z1) hW hg.z0 hlen hg.below hins
  rw [← xi_val] at hb
  refine ⟨fun u hu => by have := hg.vm u hu; simp only at hu ⊢; omega, fun l hl x hx => ?_,
    by simp only; have := hg.z0; omega, by simp only; have := hg.z1; omega⟩
  simp only at hl hx ⊢
  by_cases e : l = cs.nv
  · subst e; rw [Function.update_self] at hx; exact hb x hx
  · rw [Function.update_of_ne e] at hx
    have := hg.below l (by omega) x hx; omega

/-- **Binding the next variable keeps `Good`**, if its register is compiled. -/
theorem good_bind {k : ℕ} {R : ℕ → List ℕ} {vm : ℕ → ℕ} {t nv r : ℕ} (hg : Good F ⟨k, R, vm, t, nv⟩)
    (hr : r < nv) : Good F ⟨k, R, Function.update vm t r, t + 1, nv⟩ := by
  refine ⟨fun u hu => ?_, hg.below, hg.z0, hg.z1⟩
  simp only at hu ⊢
  by_cases e : u = t
  · subst e; rw [Function.update_self]; exact hr
  · rw [Function.update_of_ne e]; exact hg.vm u (show u < t by omega)

theorem Fit.mono {cs cs' : CS} (h : Fit F cs') (hk : cs.k ≤ cs'.k) (hn : cs.nv ≤ cs'.nv) (ht : cs.t ≤ cs'.t) :
    Fit F cs := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by omega⟩
  have : (cs.nv + 2) * (F.W + 1) ≤ (cs'.nv + 2) * (F.W + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## The counted loops as sums -/


theorem flatRC_cost (f : ℕ → Cnt (List XE)) : ∀ u k,
    (RT.XP.flatRC f u k).cost = ∑ r ∈ Finset.range k, ((f (u + r)).cost + cN (u + r) 1)
  | _, 0 => rfl
  | u, k + 1 => by
    rw [Finset.sum_range_succ']
    have e : ∑ r ∈ Finset.range k, ((f (u + 1 + r)).cost + cN (u + 1 + r) 1) =
        ∑ r ∈ Finset.range k, ((f (u + (r + 1))).cost + cN (u + (r + 1)) 1) :=
      Finset.sum_congr rfl fun r _ => by rw [show u + 1 + r = u + (r + 1) by omega]
    simp only [RT.XP.flatRC, cost_bind, addN_val, addN_cost, cost_pure, flatRC_cost f (u + 1) k,
      e, add_zero]
    omega

theorem sumFC_cost (f : ℕ → Cnt WExp) : ∀ u k acc,
    (RT.sumFC f u k acc).cost = ∑ r ∈ Finset.range k, ((f (u + r)).cost + cN (u + r) 1)
  | _, 0, _ => rfl
  | u, k + 1, acc => by
    rw [Finset.sum_range_succ']
    have e : ∑ r ∈ Finset.range k, ((f (u + 1 + r)).cost + cN (u + 1 + r) 1) =
        ∑ r ∈ Finset.range k, ((f (u + (r + 1))).cost + cN (u + (r + 1)) 1) :=
      Finset.sum_congr rfl fun r _ => by rw [show u + 1 + r = u + (r + 1) by omega]
    simp only [RT.sumFC, cost_bind, addN_val, addN_cost, sumFC_cost f (u + 1) k, e, add_zero]
    omega

/-! ## Template sizes -/

theorem neSz_le : ∀ e : NE, neSz e ≤ szNE e
  | .lit _ => by simp [neSz, szNE]
  | .prm _ => le_rfl
  | .lv _ => by simp [neSz, szNE]
  | .tab _ i => by have := neSz_le i; simp only [neSz, szNE]; omega
  | .add a b => by have := neSz_le a; have := neSz_le b; simp only [neSz, szNE]; omega
  | .sub a b => by have := neSz_le a; have := neSz_le b; simp only [neSz, szNE]; omega
  | .mul a b => by have := neSz_le a; have := neSz_le b; simp only [neSz, szNE]; omega
  | .div a b => by have := neSz_le a; have := neSz_le b; simp only [neSz, szNE]; omega
  | .mod a b => by have := neSz_le a; have := neSz_le b; simp only [neSz, szNE]; omega
  | .min a b => by have := neSz_le a; have := neSz_le b; simp only [neSz, szNE]; omega
  | .ite _ x y a b => by
    have := neSz_le x; have := neSz_le y; have := neSz_le a; have := neSz_le b
    simp only [neSz, szNE]; omega

theorem zeSz_le : ∀ e : ZE, zeSz e ≤ szZE e
  | .ofN a => by have := neSz_le a; simp only [zeSz, szZE]; omega
  | .prm _ => le_rfl
  | .tab _ i => by have := neSz_le i; simp only [zeSz, szZE]; omega
  | .add a b => by have := zeSz_le a; have := zeSz_le b; simp only [zeSz, szZE]; omega
  | .sub a b => by have := zeSz_le a; have := zeSz_le b; simp only [zeSz, szZE]; omega
  | .mul a b => by have := zeSz_le a; have := zeSz_le b; simp only [zeSz, szZE]; omega
  | .ite _ x y a b => by
    have := neSz_le x; have := neSz_le y; have := zeSz_le a; have := zeSz_le b
    simp only [zeSz, szZE]; omega

theorem one_le_szNE : ∀ e : NE, 1 ≤ szNE e  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.D12.W12e.szNE_pos, *]
theorem one_le_szZE : ∀ e : ZE, 1 ≤ szZE e := by intro e; cases e <;> simp [szZE]
theorem one_le_szRE : ∀ e : RT.RE, 1 ≤ szRE e  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.D12.W12e.szRE_pos, *]
theorem one_le_szXT : ∀ e : RT.XT, 1 ≤ szXT e  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.D12.W12e.szXT_pos, *]
theorem one_le_szXP : ∀ e : RT.XP, 1 ≤ szXP e  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.D12.W12e.szXP_pos, *]

end F1bW1l

end IBC

end LinearQuerySynthesis

