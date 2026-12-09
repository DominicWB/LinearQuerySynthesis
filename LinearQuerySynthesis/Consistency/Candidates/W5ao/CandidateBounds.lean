import LinearQuerySynthesis.Consistency.Candidates.W5ao.Candidate
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section

variable {Cf : Config} (L : WiredRowsCandidate.Layout Cf)
def count (g : ℕ) := (g+1)*(Cf.K₁+Cf.K₂+L.d*L.d+L.s*L.s+1)
def bits := L.W+L.V+1

theorem elpBound (d g t : ℕ) (ht : t≤g) :
    elpW d t ≤ 330*((g+1)*(d*d+1)) := by
  have dd : d ≤ d*d+1 := by cases d with | zero => decide | succ d => nlinarith
  have mg := Nat.mul_le_mul_right (d*d+1) ht
  have md := Nat.mul_le_mul_left t dd
  have e : elpW d t = 10+22*t+34*(t*d)+117*(t*(d*d))+4*d+122*(d*d) := by unfold elpW; ring
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at mg md ⊢
  omega

theorem bounds {m g w₀ : ℕ} {src : ℕ→List ℕ} (h : CandOK L m g w₀ src) :
    let S := count L g
    let F := candWork L g
    let V := bits L
    1≤S ∧ 1≤V ∧ 1≤F ∧ S≤F ∧ V≤F ∧
    (g+1)*(Cf.K₁+Cf.K₂+1)≤S ∧ (L.d*L.d+1)≤S ∧ L.s*L.s+1≤S ∧ L.d≤S ∧ L.s≤S ∧
    L.rs.length≤g ∧ (g+1)*(L.d*L.d+1)≤S ∧ elpW L.d L.rs.length≤330*S ∧
    cells L+(program L).length+(usC L).length+1≤337*S := by
  have t := (rows_len L h).le.trans (GateFields.decode_length m g L.code)
  have bd : (g+1)*(L.d*L.d+1)≤count L g := Nat.mul_le_mul_left _ (by omega)
  have bk : (g+1)*(Cf.K₁+Cf.K₂+1)≤count L g := Nat.mul_le_mul_left _ (by omega)
  have bs : L.s*L.s+1 ≤ count L g := (show _≤Cf.K₁+Cf.K₂+L.d*L.d+L.s*L.s+1 by omega).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have ds : L.d*L.d+1≤ count L g := (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans bd
  have dd : L.d≤L.d*L.d+1 := by have hd : 1≤L.d := (Nat.one_le_two_pow).trans h.pow; have := Nat.le_mul_of_pos_right L.d hd; omega
  have ss : L.s≤L.s*L.s+1 := by
    by_cases hs : L.s=0
    · simp [hs]
    · have := Nat.le_mul_of_pos_right L.s (Nat.pos_of_ne_zero hs); omega
  have s1 : 1≤count L g := by omega
  have v1 : 1≤bits L := Nat.succ_pos _
  have v3 : bits L≤bits L^3 := by simpa using Nat.pow_le_pow_right v1 (by decide : 1≤3)
  have f1 : count L g≤candWork L g := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ v1)
  have f2 : bits L≤candWork L g := v3.trans (Nat.le_mul_of_pos_left _ s1)
  have ee := (elpBound L.d g L.rs.length t).trans (Nat.mul_le_mul_left 330 bd)
  have ps := (prog_size L h).trans ee
  have clen : cells L = 4*(L.d*L.d) := by unfold cells WiredRows.cells; ring
  have ulen : (usC L).length = 2*(L.s*L.s) := (usC_length L).trans (by ring)
  exact ⟨s1,v1,s1.trans f1,f1,f2,bk,ds,bs,dd.trans ds,ss.trans bs,t,bd,ee,by omega⟩

end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
