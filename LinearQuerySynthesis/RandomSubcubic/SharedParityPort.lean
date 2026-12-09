import LinearQuerySynthesis.OracleBit
import LinearQuerySynthesis.Transport

/-! # Two different payload widths, one Boolean parity oracle

The old record words keep exactly their original preparation domain. A
disjoint family of basis tags may store longer words. Only the external
parity mask is widened to the maximum of the two payload widths; high
mask bits do not affect a short record, even off the encoded subspace.
Transport of an ordinary compiled query circuit is along an address
injection and costs the same number of queries. Its fixed-gate lowering
is not a consequence of this query-model theorem. -/
namespace LinearQuerySynthesis.RandomSubcubic.SharedParityPort
open scoped Matrix

abbrev Word (k : ℕ) := Fin k → ZMod 2

def pad {k m : ℕ} (_h : k ≤ m) (w : Word k) : Word m :=
  fun j => if hj : j.val < k then w ⟨j.val,hj⟩ else 0

def low {k m : ℕ} (h : k ≤ m) (v : Word m) : Word k := fun i => v (Fin.castLE h i)

theorem low_pad {k m : ℕ} (h : k ≤ m) (w : Word k) : low h (pad h w) = w := by
  funext i
  simp [low,pad,i.isLt]

theorem pad_injective {k m : ℕ} (h : k ≤ m) : Function.Injective (pad h) :=
  fun x y eq => by simpa only [low_pad] using congrArg (low h) eq

theorem dot_pad {k m : ℕ} (h : k ≤ m) (w : Word k) (v : Word m) :
    dot (pad h w) v = dot w (low h v) := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold dot
  rw [Fin.sum_univ_add]
  have hi (j : Fin k) : pad h w (Fin.castAdd z j) = w j := by simp [pad,j.isLt]
  have hz (j : Fin z) : pad h w (Fin.natAdd k j) = 0 := by
    simp [pad]
  simp only [hi,hz,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

/-- An old record retains its actual little-endian binary representation;
this is stronger than the assertion that both encodings are injective. -/
theorem natBits_pad {k m v : ℕ} (h : k ≤ m) (hv : v < 2^k) :
    natBits m v = pad h (natBits k v) := by
  funext j
  rw [natBits_eq_fast]
  by_cases hj : j.val < k
  · simp [pad, hj, natBitsFast]
  · have zero := Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right
        (by decide : 0 < 2) (Nat.le_of_not_gt hj)))
    simp [pad,hj,natBitsFast,zero]

theorem recCode_pad {k m Q B : ℕ} (h : k ≤ m) (cap : (Q+1)*(Q+1)*B ≤ 2^k)
    (x : RecT Q B) : recCode m Q B x = pad h (recCode k Q B x) := by
  apply natBits_pad
  exact (Enum.equiv x).isLt.trans_le (by
    change (Q+1)*((Q+1)*B) ≤ 2^k
    rwa [← Nat.mul_assoc])

/-- If the existing implementation requires K₁+K₂, it is sufficient
to enlarge only K₂. The label width K₁ and all preparation sizes fitted
to 2^K₁ stay as they were. -/
theorem record_field_width (k₁ k₂ b : ℕ) :
    k₁ + max k₂ (b-k₁) = max (k₁+k₂) b := by omega

/-- The same raw mixed-radix address is used on both sides. This includes
invalid tag values: they still return zero, regardless of high mask bits. -/
theorem raw_records {J N cR k m : ℕ} (h : k ≤ m)
    (G : Fin (J+1) × Fin 8 → ℕ → Word k) (v : Word m) (b : Word (addrW J N cR)) :
    oracleN J m N cR (fun t y => pad h (G t y)) (Fin.append v b) =
      oracleN J k N cR G (Fin.append (low h v) b) := by
  simp only [oracleN, Fin.append_right, Fin.append_left]
  split <;> simp only [dot_pad]

variable {T S Y : Type} {k w : ℕ}

def family (G : T → Y → Word k) (B : S → Y → Word w) : T ⊕ S → Y → Word (max k w)
  | .inl t, y => pad (Nat.le_max_left k w) (G t y)
  | .inr t, y => pad (Nat.le_max_right k w) (B t y)

/-- No change to the logical data or to the number of original record or
basis labels. Only the external mask and its tagged site are embedded. -/
def addr {A D : Type} {n m : ℕ} (h : n ≤ m) (ι : A ↪ D) :
    CAddr A n Y → CAddr D m Y :=
  fun x => (pad h x.1, (x.2.1.map ι, x.2.2))

private theorem addr_injective {A D : Type} {n m : ℕ} (h : n ≤ m) (ι : A ↪ D) :
    Function.Injective (addr (Y := Y) h ι) := by
  rintro ⟨p,t,y⟩ ⟨p',t',y'⟩ eq
  simp only [addr, Prod.mk.injEq] at eq
  obtain ⟨hp,ht,hy⟩ := eq
  have htag : t = t' := by
    cases t <;> cases t' <;> simp_all [ι.injective.eq_iff]
  rw [pad_injective h hp, htag, hy]

/-- Transport any circuit for a family of shorter records through the
padded tag. This works for idle queries and arbitrary quantum inputs. -/
theorem transport_port {A D : Type} {n m : ℕ}
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [Fintype Y] [DecidableEq Y] (h : n ≤ m) (ι : A ↪ D)
    (F : D → Y → Word m) (G : A → Y → Word n)
    (copy : ∀ t y, F (ι t) y = pad h (G t y))
    (C : OCirc (CAddr A n Y) Unit) :
    let e := addr (Y := Y) h ι
    (C.transport e).queries = C.queries ∧
    (C.IsUnitary → (C.transport e).IsUnitary) ∧
    (C.transport e).eval (tagOracle F) * regE e = regE e * C.eval (tagOracle G) := by
  dsimp only
  have hinj := addr_injective (Y := Y) h ι
  have restrictF : tagOracle F ∘ addr (Y := Y) h ι = tagOracle G := by
    funext x
    obtain ⟨m0,t,y⟩ := x
    cases t with
    | none => simp [Function.comp_apply, addr,tagOracle,wordFn,tagWord,dot_zero_left]
    | some t => simp [Function.comp_apply, addr,tagOracle,wordFn,tagWord,copy,dot_pad,low_pad]
  exact ⟨transport_queries _ _, transport_isUnitary hinj,
    (transport_eval hinj (tagOracle F) C).trans (by rw [restrictF])⟩

/-- Both transported physical circuits use literally the same Boolean
function. Their types need not have had the same word width. -/
theorem max_shared [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
    [Fintype Y] [DecidableEq Y] (G : T → Y → Word k) (B : S → Y → Word w)
    (C : OCirc (CAddr T k Y) Unit) (C' : OCirc (CAddr S w Y) Unit) :
    let f := tagOracle (family G B)
    let e := addr (Y := Y) (Nat.le_max_left k w) (Function.Embedding.inl (β := S))
    let e' := addr (Y := Y) (Nat.le_max_right k w) (Function.Embedding.inr (α := T))
    (C.transport e).queries = C.queries ∧ (C'.transport e').queries = C'.queries ∧
      (C.transport e).eval f * regE e = regE e * C.eval (tagOracle G) ∧
      (C'.transport e').eval f * regE e' = regE e' * C'.eval (tagOracle B) := by
  have hl := transport_port (Nat.le_max_left k w) (Function.Embedding.inl (β := S))
    (family G B) G (fun _ _ => rfl) C
  have hr := transport_port (Nat.le_max_right k w) (Function.Embedding.inr (α := T))
    (family G B) B (fun _ _ => rfl) C'
  exact ⟨hl.1,hr.1,hl.2.2,hr.2.2⟩

/-- The two site types have a common idle state in the large register. -/
theorem port_clean {A D : Type} {n m : ℕ} [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    (h : n ≤ m) (ι : A ↪ D) :
    regE (addr (Y := Y) h ι) * cleanEmb (T := A) (K := n) =
        cleanEmb (T := D) (K := m) := by
  rw [regE,cleanEmb,← basisEmb_comp,cleanEmb]
  congr 1
  funext y
  have hz : pad h (0 : Word n) = 0 := by funext j; simp [pad]
  simp [Function.comp_apply, regMap, addr, cleanPt, hz]

theorem compiled_port {A D : Type} {n m : ℕ}
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [Fintype Y] [DecidableEq Y] (h : n ≤ m) (ι : A ↪ D)
    (F : D → Y → Word m) (G : A → Y → Word n)
    (copy : ∀ t y, F (ι t) y = pad h (G t y)) (C : WCirc A n Y) :
    let c := (compile C).transport (addr (Y := Y) h ι)
    c.queries = C.queries ∧
      c.eval (tagOracle F) * cleanEmb (T := D) (K := m) =
        cleanEmb (T := D) (K := m) * C.evalW G := by
  have hC := transport_port h ι F G copy (compile C)
  refine ⟨hC.1.trans (queries_compile C),?_⟩
  rw [← port_clean (Y := Y) h ι, ← Matrix.mul_assoc, hC.2.2, Matrix.mul_assoc, compile_correct,
    ← Matrix.mul_assoc]

/-- Concatenation on *one physical clean buffer*, not two unrelated matrix
restrictions: after the first component the second receives the same
restored buffer. The number of Boolean queries is exactly additive. -/
theorem sequential [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
    [Fintype Y] [DecidableEq Y] (G : T → Y → Word k) (B : S → Y → Word w)
    (C : WCirc T k Y) (C' : WCirc S w Y) :
    let e := addr (Y := Y) (Nat.le_max_left k w) (Function.Embedding.inl (β := S))
    let e' := addr (Y := Y) (Nat.le_max_right k w) (Function.Embedding.inr (α := T))
    let joint := OCirc.seq ((compile C).transport e) ((compile C').transport e')
    let E := cleanEmb (Y := Y) (T := T ⊕ S) (K := max k w)
    joint.queries = C.queries+C'.queries ∧
      joint.eval (tagOracle (family G B)) * E = E * (C'.evalW B * C.evalW G) := by
  have hl := compiled_port (Nat.le_max_left k w) (Function.Embedding.inl (β := S))
    (family G B) G (fun _ _ => rfl) C
  have hr := compiled_port (Nat.le_max_right k w) (Function.Embedding.inr (α := T))
    (family G B) B (fun _ _ => rfl) C'
  refine ⟨congrArg₂ Nat.add hl.1 hr.1, ?_⟩
  simp only [OCirc.eval]
  rw [Matrix.mul_assoc, hl.2, ← Matrix.mul_assoc, hr.2, Matrix.mul_assoc]

end LinearQuerySynthesis.RandomSubcubic.SharedParityPort
