import LinearQuerySynthesis.Consistency.RowLayout.W5af.TCP
set_option autoImplicit false

/-!
# A decision procedure for well-scopedness

`wsB d P`: every variable of `P` is bound at depth `d` (Boolean); `wsB_sound`: it implies `P.WS d`.
For a concrete program (a compiled template at fixed levels) `wsB` is checked by `decide`, as is
`LProg.lmax` for the literals.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

/-- An atom bound at depth `d`. -/
def aWS (d : ℕ) : Atom → Bool
  | .lit _ => true
  | .var i => decide (i < d)

/-- **Well scoped at depth `d`**, as a Boolean. -/
def wsB : ℕ → LProg → Bool
  | _, .skip => true
  | d, .seq p q => wsB d p && wsB d q
  | d, .out a => aWS d a
  | d, .push a => aWS d a
  | d, .bind _ a b body => aWS d a && aWS d b && wsB (d + 1) body
  | d, .loop c body => aWS d c && wsB (d + 1) body
  | d, .ite c p q => aWS d c && wsB d p && wsB d q
  | d, .hget a body => aWS d a && wsB (d + 1) body
  | d, .count p body => wsB (d + 1) p && wsB (d + 1) body
  | d, .hlen body => wsB (d + 1) body
  | d, .blen body => wsB (d + 1) body
  | d, .bget a body => aWS d a && wsB (d + 1) body

theorem aWS_sound {d : ℕ} : ∀ {a : Atom}, aWS d a = true → a.WS d
  | .lit _, _ => trivial
  | .var _, h => by simpa [aWS, Atom.WS] using h

theorem wsB_sound (P : LProg) : ∀ {d : ℕ}, wsB d P = true → P.WS d := by
  induction P with
  | skip => intro _ _; trivial
  | seq p q ihp ihq =>
    intro d h; simp only [wsB, Bool.and_eq_true] at h; exact ⟨ihp h.1, ihq h.2⟩
  | out a => intro d h; exact aWS_sound h
  | push a => intro d h; exact aWS_sound h
  | bind o a b body ih =>
    intro d h; simp only [wsB, Bool.and_eq_true] at h; exact ⟨aWS_sound h.1.1, aWS_sound h.1.2, ih h.2⟩
  | loop c body ih =>
    intro d h; simp only [wsB, Bool.and_eq_true] at h; exact ⟨aWS_sound h.1, ih h.2⟩
  | ite c p q ihp ihq =>
    intro d h; simp only [wsB, Bool.and_eq_true] at h; exact ⟨aWS_sound h.1.1, ihp h.1.2, ihq h.2⟩
  | hget a body ih =>
    intro d h; simp only [wsB, Bool.and_eq_true] at h; exact ⟨aWS_sound h.1, ih h.2⟩
  | count p body ihp ihb =>
    intro d h; simp only [wsB, Bool.and_eq_true] at h; exact ⟨ihp h.1, ihb h.2⟩
  | hlen body ih => intro d h; exact ih h
  | blen body ih => intro d h; exact ih h
  | bget a body ih =>
    intro d h; simp only [wsB, Bool.and_eq_true] at h; exact ⟨aWS_sound h.1, ih h.2⟩

end TC

end LP

end IBC

end LinearQuerySynthesis
