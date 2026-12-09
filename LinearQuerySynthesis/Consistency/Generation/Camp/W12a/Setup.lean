import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Math

set_option autoImplicit false

/-!  # Phase (0), the setup -/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC

/-- Every instruction of the block costs at most `U R V` where it runs. -/
def Blk (R V : ℕ) : St → List Prog → Prop
  | _, [] => True
  | s, p :: ps => (p.run s).cost ≤ U R V ∧ Blk R V (p.run s).val ps

theorem blk_cost {R V : ℕ} : ∀ (ps : List Prog) (s : St), Blk R V s ps →
    ((Prog.seqs ps).run s).cost ≤ ps.length * U R V
  | [], _, _ => by simp
  | p :: ps, s, ⟨h1, h2⟩ => by
    rw [seqs_cost, List.length_cons, Nat.succ_mul]
    have := blk_cost ps _ h2
    omega

theorem sz_le {z : ℤ} {V : ℕ} (h : z.natAbs < 2 ^ V) : z.natAbs.size ≤ V := Nat.size_le.2 h

theorem nsz {x R : ℕ} (h : x < 2 ^ R) : x.size ≤ R  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Dense.size_le_of_lt, *]

theorem sgn_abs (c : ℤ) : c * (1 - ((if c < 0 then 1 else 0) + (if c < 0 then 1 else 0))) = (c.natAbs : ℤ) := by
  split
  · next h => rw [Int.ofNat_natAbs_of_nonpos h.le]; ring
  · next h => rw [Int.natAbs_of_nonneg (by omega)]; ring

theorem sz_c_le {c : ℤ} {V : ℕ} (h : c.natAbs.size ≤ V) : c.natAbs < 2 ^ V := Nat.size_le.1 h

/-- **Phase (0)**: the sign, `|c|`, the ladder start. -/
theorem setup_spec {b a R : ℕ} (hbR : b + 30 < 2 ^ R) (haR : a + 2 < 2 ^ R) {s : St} {c : ℤ} {W : ℕ}
    (hc : s.reg (b + 8) = c) (hW : s.reg (b + 1) = W) (hWR : W + 1 < 2 ^ R) :
    ((setup b a).run s).val.reg (b + 9) = (if c < 0 then 1 else 0) ∧
    ((setup b a).run s).val.reg (b + 10) = (c.natAbs : ℤ) ∧
    ((setup b a).run s).val.reg (b + 11) = 2 ∧ ((setup b a).run s).val.reg (b + 12) = 1 ∧
    ((setup b a).run s).val.reg (b + 13) = 0 ∧ ((setup b a).run s).val.reg (b + 14) = 1 ∧
    ((setup b a).run s).val.reg (b + 16) = ((W + 1 : ℕ) : ℤ) ∧ ((setup b a).run s).val.arr a 0 = 2 ∧
    ((setup b a).run s).cost ≤ 10 * U R (R + c.natAbs.size + 2) := by
  have hR2 : 30 < 2 ^ R := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [setup, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne, hc, Op.app]
  · simp (disch := omega) only [setup, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne, hc, Op.app]
    exact sgn_abs c
  · simp (disch := omega) only [setup, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne]
  · simp (disch := omega) only [setup, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne]
  · simp (disch := omega) only [setup, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne]
  · simp (disch := omega) only [setup, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne]
  · simp (disch := omega) only [setup, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne, hW, Op.app]
    push_cast; ring
  · simp (disch := omega) only [setup, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, sR_self, sR_ne]
    simp
  · have hcV : c.natAbs < 2 ^ (R + c.natAbs.size + 2) := by
      have := Nat.lt_size_self c.natAbs
      have : 2 ^ c.natAbs.size ≤ 2 ^ (R + c.natAbs.size + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hRV : 2 ^ R ≤ 2 ^ (R + c.natAbs.size + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hg : ∀ p : Prop, [Decidable p] → (if p then (1 : ℤ) else 0).natAbs < 2 ^ (R + c.natAbs.size + 2) := by
      intro p _; split <;> simp
    have hg2 : ∀ p : Prop, [Decidable p] →
        (1 - ((if p then (1 : ℤ) else 0) + (if p then 1 else 0))).natAbs < 2 ^ (R + c.natAbs.size + 2) := by
      intro p _; split <;> simp
    refine (blk_cost (R := R) (V := R + c.natAbs.size + 2) _ s ?_).trans (by simp)
    simp only [Blk]
    refine ⟨opI_cost ?_ ?_ ?_ ?_, opR_cost ?_ ?_ ?_ ?_ ?_, opIR_cost ?_ ?_ ?_ ?_, opR_cost ?_ ?_ ?_ ?_ ?_,
      mvI_cost ?_ ?_, mvI_cost ?_ ?_, mvI_cost ?_ ?_, mvI_cost ?_ ?_, opI_cost ?_ ?_ ?_ ?_, wrA_cost ?_ ?_ ?_ ?_ ?_,
      trivial⟩
    all_goals first
      | exact nsz (by omega)
      | (apply sz_le
         simp (disch := omega) only [opI_run, opR_run, opIR_run, mvI_run, sR_self, sR_ne, hc, hW, Op.app]
         first
           | exact hcV
           | exact hg _
           | exact hg2 _
           | (simp only [Int.natAbs_natCast]; omega)
           | (simp; omega)
           | omega)

end CstW12a

end IBC

end LinearQuerySynthesis
