import LinearQuerySynthesis.Assembly

/-! # Depth of the randomised public dimension schedule
The fraction can be any rational a/b in (0,1], including the fixed
dyadic value in the appendix. The terminal cutoff may be increased to
meet the design and Haar requirements. Neither parameter depends on n. -/

namespace LinearQuerySynthesis.RandomSubcubic.Depth

/-- The dyadic block of rows carrying the word. -/
def rows (d : ℕ) := 2 ^ d.log2

/-- Integer floor of (a/b) times the number of rows. -/
def removed (a b d : ℕ) := (a * rows d) / b

/-- Below or at the cutoff, the dimension is frozen. -/
def next (a b cut d : ℕ) := if cut < d then d - removed a b d else d

theorem rows_window {d : ℕ} (hd : 0 < d) : rows d ≤ d ∧ d < 2 * rows d := by
  constructor
  · exact (Nat.le_log2 hd.ne').mp (Nat.le_refl _)
  · simpa [rows, pow_succ, Nat.mul_comm] using Nat.lt_log2_self (n := d)

theorem removed_le_rows {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) (d : ℕ) :
    removed a b d ≤ rows d := by
  apply Nat.le_of_mul_le_mul_left _ hb
  exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_right _ hab)

/-- The actual floor obeys s ≥ (a/b)d/4, in integer arithmetic. -/
theorem floor_fraction {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 2*b ≤ d) :
    a*d ≤ 4*b*removed a b d := by
  have hwindow := (rows_window (d := d) (by omega)).2
  have hbr : b ≤ rows d := by omega
  have habr : rows d ≤ a * rows d := Nat.le_mul_of_pos_left _ ha
  have hs : 0 < removed a b d := Nat.div_pos (hbr.trans habr) hb
  have hround := Nat.lt_mul_div_succ (a * rows d) hb
  change a * rows d < b * (removed a b d + 1) at hround
  calc
    a*d ≤ a*(2*rows d) := Nat.mul_le_mul_left _ hwindow.le
    _ = 2*(a*rows d) := by ring
    _ ≤ 2*(b*(removed a b d + 1)) := Nat.mul_le_mul_left _ hround.le
    _ ≤ 2*(b*(2*removed a b d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem next_le (a b cut d : ℕ) : next a b cut d ≤ d := by
  unfold next
  split <;> omega

/-- During an active step, the decrement is at least d/(4b). -/
theorem active_progress {a b cut : ℕ} (ha : 0 < a) (hab : a ≤ b) (hcut : 2*b ≤ cut)
    {d : ℕ} (hd : cut < d) : d ≤ (4*b)*(d - next a b cut d) := by
  have hb : 0 < b := ha.trans_le hab
  have hpos : 0 < d := by omega
  have hs := (removed_le_rows hab hb d).trans (rows_window hpos).1
  have he : d - next a b cut d = removed a b d := by
    simp only [next, ite_eq_left hd]
    omega
  rw [he]
  exact (Nat.le_mul_of_pos_left d ha).trans (floor_fraction ha hb (by omega))

/-- Any decreasing integer schedule with d ≤ K times its decrement above
the cutoff drops below L in at most K steps if it starts at most 2L. -/
theorem halve {f : ℕ → ℕ} {K cut L d : ℕ} (hK : 0 < K) (hcut : cut ≤ L)
    (hn : ∀ x, f x ≤ x) (hp : ∀ x, cut < x → x ≤ K*(x-f x)) (hd : d ≤ 2*L) :
    f^[K] d ≤ L := by
  have inv (i : ℕ) :
      f^[i] d ≤ L ∨ K * (f^[i] d) + i * L ≤ K * (2*L) := by
    induction i with
    | zero => exact Or.inr (by simpa using Nat.mul_le_mul_left K hd)
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hi | hi
      · exact Or.inl ((hn _).trans hi)
      · by_cases h : f^[i] d ≤ L
        · exact Or.inl ((hn _).trans h)
        · right
          let x := f^[i] d
          have hL : L ≤ K * (x - f x) :=
            (by omega : L ≤ f^[i] d).trans (hp x (by dsimp [x]; omega))
          have heq : K*(x-f x) + K*f x = K*x := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (hn x)]
          change K * x + i * L ≤ _ at hi
          change K * f x + (i+1)*L ≤ _
          rw [Nat.add_mul]
          omega
  rcases inv K with h | h
  · exact h
  · have heq : K * (2*L) = K*L + K*L := by ring
    exact Nat.le_of_mul_le_mul_left (by omega) hK

/-- A fixed constant times n steps suffices for every initial d ≤ 2^n.
In particular this holds for the manuscript's N = 2^n, with any
sufficiently large fixed cutoff. -/
theorem reaches {a b cut : ℕ} (ha : 0 < a) (hab : a ≤ b) (hcut : 2*b ≤ cut) (n : ℕ)
    {d : ℕ} (hd : d ≤ 2^n) : (next a b cut)^[(4*b)*n] d ≤ cut := by
  have hb : 0 < b := ha.trans_le hab
  have hC : 0 < cut := by omega
  have hk : 0 < 4*b := by omega
  have aux (j x : ℕ) (hx : x ≤ 2^j * cut) : (next a b cut)^[(4*b)*j] x ≤ cut := by
    induction j generalizing x with
    | zero => simpa using hx
    | succ j ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply]
      apply ih
      apply halve hk (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))
        (next_le a b cut) (fun _ h => active_progress ha hab hcut h)
      calc
        x ≤ 2^(j+1) * cut := hx
        _ = 2*(2^j*cut) := by ring
  exact aux n d (hd.trans (Nat.le_mul_of_pos_right _ hC))

/-- If ordinary stage work uses at most q queries, loading and erasing one
selected word adds two Boolean parity-lookups per stage. A fixed terminal
charge t remains constant; no candidate-list length appears. -/
theorem query_bound {a b cut : ℕ} (ha : 0 < a) (hab : a ≤ b) (hcut : 2*b ≤ cut)
    (n q t : ℕ) :
    (next a b cut)^[(4*b)*n] (2^n) ≤ cut ∧
    t + ((4*b)*n)*(q+2) ≤ (t + (4*b)*(q+2))*(n+1) := by
  refine ⟨reaches ha hab hcut n (le_refl _), ?_⟩
  calc
    _ ≤ t*(n+1) + ((4*b)*(q+2))*(n+1) := by
      have h1 : t ≤ t*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : ((4*b)*n)*(q+2) ≤ ((4*b)*(q+2))*(n+1) := by
        calc
          _ = ((4*b)*(q+2))*n := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      exact Nat.add_le_add h1 h2
    _ = _ := (Nat.add_mul _ _ _).symm

end LinearQuerySynthesis.RandomSubcubic.Depth
