import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.RegReloc
open Exec Gen

/-- Logical state seen by a program whose register names have been relocated. -/
def view (f : ℕ → ℕ) (s : St) : St := ⟨s.reg ∘ f, s.arr, s.out⟩

def arg (f : ℕ → ℕ) : Arg → Arg
  | .imm k => .imm k
  | .reg r => .reg (f r)
  | .idx a r => .idx a (f r)

def dst (f : ℕ → ℕ) : Dst → Dst
  | .reg r => .reg (f r)
  | .idx a r => .idx a (f r)

def ins (f : ℕ → ℕ) : Ins → Ins
  | .mov d x => .mov (dst f d) (arg f x)
  | .op o d x y => .op o (dst f d) (arg f x) (arg f y)
  | .emit w x => .emit (arg f w) (arg f x)

def prog (f : ℕ → ℕ) : Prog → Prog
  | .ins i => .ins (ins f i)
  | .skip => .skip
  | .seq p q => .seq (prog f p) (prog f q)
  | .ite c p q => .ite (arg f c) (prog f p) (prog f q)
  | .rep k p => .rep (arg f k) (prog f p)

def argFits (f : ℕ → ℕ) : Arg → Prop
  | .imm _ => True
  | .reg r | .idx _ r => (f r).size ≤ r.size

def dstFits (f : ℕ → ℕ) : Dst → Prop
  | .reg r | .idx _ r => (f r).size ≤ r.size

def insFits (f : ℕ → ℕ) : Ins → Prop
  | .mov d x => dstFits f d ∧ argFits f x
  | .op _ d x y => dstFits f d ∧ argFits f x ∧ argFits f y
  | .emit w x => argFits f w ∧ argFits f x

def fits (f : ℕ → ℕ) : Prog → Prop
  | .ins i => insFits f i
  | .skip => True
  | .seq p q => fits f p ∧ fits f q
  | .ite c p q => argFits f c ∧ fits f p ∧ fits f q
  | .rep k p => argFits f k ∧ fits f p

private theorem arg_val (f : ℕ → ℕ) (s : St) (x : Arg) :
    (arg f x).val s = x.val (view f s) := by cases x <;> rfl

private theorem arg_cost (f : ℕ → ℕ) (s : St) (x : Arg) (h : argFits f x) :
    (arg f x).cost s ≤ x.cost (view f s) := by
  cases x <;> simp only [argFits, arg, Arg.cost, acc, view, Function.comp_apply] at * <;> omega

private theorem dst_cost (f : ℕ → ℕ) (s : St) (d : Dst) (v : ℤ) (h : dstFits f d) :
    (dst f d).cost s v ≤ d.cost (view f s) v := by
  cases d <;> simp only [dstFits, dst, Dst.cost, acc, view, Function.comp_apply] at * <;> omega

private theorem update_view (f : ℕ → ℕ) (hf : Function.Injective f) (s : St) (r : ℕ) (v : ℤ) :
    view f (s.setReg (f r) v) = (view f s).setReg r v := by
  suffices eqr : (Function.update s.reg (f r) v) ∘ f = Function.update (s.reg ∘ f) r v by
    simpa only [view, St.setReg, St.mk.injEq, and_true] using eqr
  funext i
  by_cases e : i = r
  · subst i
    simp
  · simp [Function.update_of_ne e, Function.update_of_ne (hf.ne e)]

private theorem dst_put (f : ℕ → ℕ) (hf : Function.Injective f) (s : St) (d : Dst) (v : ℤ) :
    view f ((dst f d).put s v) = d.put (view f s) v := by
  cases d with
  | reg r => exact update_view f hf s r v
  | idx a r => rfl

private theorem ins_run (f : ℕ → ℕ) (hf : Function.Injective f) (s : St) (i : Ins) (h : insFits f i) :
    view f ((ins f i).run s).val = (i.run (view f s)).val ∧
      ((ins f i).run s).cost ≤ (i.run (view f s)).cost := by
  cases i with
  | mov d x =>
    refine ⟨?_, ?_⟩
    · simp only [ins, Ins.run, arg_val, dst_put f hf]
    · simpa only [ins, Ins.run, arg_val] using
        Nat.add_le_add (arg_cost f s x h.2) (dst_cost f s d (x.val (view f s)) h.1)
  | op o d x y =>
    constructor
    · simp only [ins, Ins.run, arg_val, dst_put f hf]
    · simp only [ins, Ins.run, arg_val]
      have := arg_cost f s x h.2.1
      have := arg_cost f s y h.2.2
      have := dst_cost f s d (o.app (x.val (view f s)) (y.val (view f s))) h.1
      omega
  | emit w x =>
    constructor
    · simp only [ins, Ins.run, arg_val, view]
    · simp only [ins, Ins.run, arg_val]
      have := arg_cost f s w h.1
      have := arg_cost f s x h.2
      omega

private theorem iter_run (f : ℕ → ℕ) (phys virt : St → Cnt St) (c : ℕ)
    (h : ∀ s, view f (phys s).val = (virt (view f s)).val ∧ (phys s).cost ≤ (virt (view f s)).cost)
    (k : ℕ) (s : St) :
    view f (iter phys c k s).val = (iter virt c k (view f s)).val ∧
    (iter phys c k s).cost ≤ (iter virt c k (view f s)).cost := by
  induction k generalizing s with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ k ih =>
    have a := h s
    have b := ih (phys s).val
    rw [a.1] at b
    exact ⟨b.1, Nat.add_le_add (Nat.add_le_add_left a.2 c) b.2⟩

/-- Renaming costs no extra operation and preserves the entire observable machine state. -/
theorem run (f : ℕ → ℕ) (hf : Function.Injective f) (p : Prog) (hp : fits f p) (s : St) :
    view f (((prog f p).run s).val) = (p.run (view f s)).val ∧
      ((prog f p).run s).cost ≤ (p.run (view f s)).cost := by
  induction p generalizing s with
  | ins i => exact ins_run f hf s i hp
  | skip => exact ⟨rfl, le_rfl⟩
  | seq p q ihp ihq =>
    have a := ihp hp.1 s
    have b := ihq hp.2 ((prog f p).run s).val
    rw [a.1] at b
    exact ⟨b.1, Nat.add_le_add a.2 b.2⟩
  | ite c p q ihp ihq =>
    simp only [prog, Prog.run, arg_val]
    split
    · have a := ihp hp.2.1 s
      exact ⟨a.1, Nat.add_le_add (Nat.add_le_add_right (arg_cost f s c hp.1) 1) a.2⟩
    · have a := ihq hp.2.2 s
      exact ⟨a.1, Nat.add_le_add (Nat.add_le_add_right (arg_cost f s c hp.1) 1) a.2⟩
  | rep k p ih =>
    simp only [prog, Prog.run, arg_val]
    have a := iter_run f (prog f p).run p.run (cN (k.val (view f s)).toNat 1) (ih hp.2)
      (k.val (view f s)).toNat s
    exact ⟨a.1, Nat.add_le_add (Nat.add_le_add_right (arg_cost f s k hp.1) 1) a.2⟩
end LinearQuerySynthesis.IBC.RegReloc
