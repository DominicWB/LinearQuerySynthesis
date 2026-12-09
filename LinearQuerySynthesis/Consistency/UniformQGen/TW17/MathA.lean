import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Defs

set_option autoImplicit false

/-!
* `lower_map_loc`: the lowering commutes with a relabelling that is injective on the wires of every
  gate (no global injectivity: the data and workspace wires of a transform are numbered by
  `fN E O`, injective only when the data wires avoid `O, …, O + gW E - 1`).
* `AllW`: every wire of a reversible circuit has a property; closed under the constructors of
  `permRC`.
* **`blk_eq`**: one Hadamard step of `qftW`, numbered, is `blkN`.
* Downstream in `TW17/MathB.lean`: `ws_eq` (the numbered transform `qftWS` equals `wsN` under `SepR`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open Elem Elem.GenQ SLC

/-! ### Lowering under a locally injective relabelling -/

section Low

variable {W W' : Type*}

/-- The wires of a reversible gate. -/
def rgW : RG W → List W
  | .X i => [i]
  | .CNOT c t => [c, t]
  | .CCX a b t => [a, b, t]

theorem lower_map_loc [DecidableEq W] [DecidableEq W'] (f : W → W') :
    ∀ c : RCirc W, (∀ g ∈ c, ∀ a ∈ rgW g, ∀ b ∈ rgW g, f a = f b → a = b) →
      ECirc.map f (RCirc.lower c) = RCirc.lower (c.map (RG.map f))
  | [], _ => rfl
  | g :: c, h => by
    have ih := lower_map_loc f c (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    have hg := h g List.mem_cons_self
    have e1 : RCirc.lower (g :: c) = g.lower ++ RCirc.lower c := by simp [RCirc.lower]
    have e2 : RCirc.lower ((g :: c).map (RG.map f)) = (RG.map f g).lower ++ RCirc.lower (c.map (RG.map f)) := by
      simp [RCirc.lower]
    rw [e1, e2, map_append, ih]
    congr 1
    cases g with
    | X i => rfl
    | CNOT c t => rfl
    | CCX a b t =>
      have iat : f a = f t → a = t := hg a (by simp [rgW]) t (by simp [rgW])
      have ibt : f b = f t → b = t := hg b (by simp [rgW]) t (by simp [rgW])
      have iab : f a = f b → a = b := hg a (by simp [rgW]) b (by simp [rgW])
      simp only [RG.lower, RG.map]
      by_cases hc : a ≠ t ∧ b ≠ t ∧ a ≠ b
      · have hc' : f a ≠ f t ∧ f b ≠ f t ∧ f a ≠ f b :=
          ⟨fun e => hc.1 (iat e), fun e => hc.2.1 (ibt e), fun e => hc.2.2 (iab e)⟩
        rw [ite_eq_left hc, ite_eq_left hc']
        rfl
      · have hc' : ¬ (f a ≠ f t ∧ f b ≠ f t ∧ f a ≠ f b) := fun h' =>
          hc ⟨fun e => h'.1 (by rw [e]), fun e => h'.2.1 (by rw [e]), fun e => h'.2.2 (by rw [e])⟩
        rw [ite_eq_right hc, ite_eq_right hc']
        rfl

/-- **Every wire of every gate has the property `P`.** -/
def AllW (P : W → Prop) (c : RCirc W) : Prop := ∀ g ∈ c, ∀ a ∈ rgW g, P a

variable {P : W → Prop}

theorem allW_nil : AllW P ([] : RCirc W) := fun _ h => by simp at h

theorem allW_cons {g : RG W} {c : RCirc W} : AllW P (g :: c) ↔ (∀ a ∈ rgW g, P a) ∧ AllW P c := by
  constructor
  · intro h
    exact ⟨h g List.mem_cons_self, fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩
  · rintro ⟨h1, h2⟩ g' hg'
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact h1
    · exact h2 g' hg'

theorem allW_append {c₁ c₂ : RCirc W} (h1 : AllW P c₁) (h2 : AllW P c₂) : AllW P (c₁ ++ c₂) := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact h1 g h
  · exact h2 g h

theorem allW_reverse {c : RCirc W} (h : AllW P c) : AllW P c.reverse :=
  fun g hg => h g (List.mem_reverse.1 hg)

theorem allW_gateRC {pos : ℕ → W} (hp : ∀ n, P (pos n)) (k : ℕ) (g : Gt) : AllW P (gateRC pos k g) := by
  cases g <;> simp only [gateRC] <;> (try split_ifs) <;>
    simp [allW_cons, allW_nil, rgW, hp]

theorem allW_fwdRC {pos : ℕ → W} (hp : ∀ n, P (pos n)) : ∀ (k : ℕ) (gs : List Gt), AllW P (fwdRC pos k gs)
  | _, [] => allW_nil
  | k, g :: gs => allW_append (allW_gateRC hp k g) (allW_fwdRC hp (k + 1) gs)

theorem allW_copyRC : ∀ (l : List (W × W)), (∀ q ∈ l, P q.1 ∧ P q.2) → AllW P (copyRC l)
  | [], _ => allW_nil
  | q :: l, h => by
    have h1 := h q List.mem_cons_self
    refine allW_cons.2 ⟨?_, allW_copyRC l fun q' hq' => h q' (List.mem_cons_of_mem _ hq')⟩
    simp [rgW, h1.1, h1.2]

theorem allW_bennett {pos : ℕ → W} (hp : ∀ n, P (pos n)) (k : ℕ) (gs : List Gt) (l : List (ℕ × W))
    (hl : ∀ o ∈ l, P o.2) : AllW P (bennett pos k gs l) := by
  refine allW_append (allW_append (allW_fwdRC hp k gs) (allW_copyRC _ ?_)) (allW_reverse (allW_fwdRC hp k gs))
  intro q hq
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
  exact ⟨hp _, hl o ho⟩

theorem allW_swapsRC : ∀ (l : List (W × W)), (∀ q ∈ l, P q.1 ∧ P q.2) → AllW P (swapsRC l)
  | [], _ => allW_nil
  | q :: l, h => by
    have h1 := h q List.mem_cons_self
    refine allW_append ?_ (allW_swapsRC l fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    simp [swapRC, allW_cons, allW_nil, rgW, h1.1, h1.2]

theorem allW_permRC {m : ℕ} {inW outW : Fin m ↪ W} {posF : ℕ → W} {kF : ℕ} {gsF : List Gt}
    {oF : Fin m → ℕ} {posI : ℕ → W} {kI : ℕ} {gsI : List Gt} {oI : Fin m → ℕ}
    (hF : ∀ n, P (posF n)) (hI : ∀ n, P (posI n)) (hin : ∀ j, P (inW j)) (hout : ∀ j, P (outW j)) :
    AllW P (permRC inW outW posF kF gsF oF posI kI gsI oI) := by
  refine allW_append (allW_append (allW_bennett hF _ _ _ ?_) (allW_bennett hI _ _ _ ?_)) (allW_swapsRC _ ?_)
  · intro o ho
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
    exact hout j
  · intro o ho
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
    exact hin j
  · intro o ho
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
    exact ⟨hin j, hout j⟩

theorem lower_map_allW [DecidableEq W] [DecidableEq W'] (f : W → W') {c : RCirc W} (h : AllW P c)
    (hinj : ∀ a b, P a → P b → f a = f b → a = b) :
    ECirc.map f (RCirc.lower c) = RCirc.lower (c.map (RG.map f)) :=
  lower_map_loc f c fun g hg a ha b hb => hinj a b (h g hg a ha) (h g hg b hb)

/-- **`permRC` relabelled** (any relabelling; the new embeddings given by their values). -/
theorem permRC_map' (F : W → W') {m : ℕ} (inW outW : Fin m ↪ W) (inW' outW' : Fin m ↪ W')
    (hin : ∀ j, inW' j = F (inW j)) (hout : ∀ j, outW' j = F (outW j)) (posF : ℕ → W) (kF : ℕ)
    (gsF : List Gt) (oF : Fin m → ℕ) (posI : ℕ → W) (kI : ℕ) (gsI : List Gt) (oI : Fin m → ℕ) :
    (permRC inW outW posF kF gsF oF posI kI gsI oI).map (RG.map F) =
      permRC inW' outW' (F ∘ posF) kF gsF oF (F ∘ posI) kI gsI oI := by
  simp only [permRC, List.map_append, bennett_map, GenQX.swapsRC_map, List.map_ofFn]
  congr 3
  all_goals (congr 1; funext j; simp [hin, hout])

end Low

/-! ### One Hadamard step -/

theorem getD_mem_or {α : Type*} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some x => left; exact List.mem_of_getElem? h

/-- The register `s, …, s + len - 1` avoids the workspace numbers `O, …, O + gW E - 1`. -/
def SepR (E O s len : ℕ) : Prop := ∀ x, s ≤ x → x < s + len → ∀ j < GradG.gW E, x ≠ O + j

/-- The wires of the adder of the Hadamard on `w`: the data `w, l` and the workspace. -/
def Pd {E : ℕ} (w : ℕ) (l : List ℕ) : GradG.Xg ℕ E → Prop := Sum.elim (fun a => a = w ∨ a ∈ l) fun _ => True

theorem pd_posF (E w : ℕ) (l : List ℕ) (n : ℕ) : Pd (E := E) w l (GradG.posF E w l n) := by
  unfold GradG.posF
  split_ifs
  · simp [Pd, GradG.wsW]
  · simp [Pd]
  · simp only [Pd, Sum.elim_inl]
    rcases getD_mem_or l.reverse (n - (l.length + 2)) w with h | h
    · exact Or.inr (List.mem_reverse.1 h)
    · exact Or.inl h
  · simp [Pd, GradG.wsW]

theorem pd_posI (E w : ℕ) (l : List ℕ) (n : ℕ) : Pd (E := E) w l (GradG.posI E w l n) := by
  unfold GradG.posI
  split_ifs
  · simp [Pd, GradG.wsW]
  · exact pd_posF E w l n

theorem fN_inj (E O w m : ℕ) (hS : SepR E O w (m + 1)) :
    ∀ a b : GradG.Xg ℕ E, Pd w (List.range' (w + 1) m) a → Pd w (List.range' (w + 1) m) b →
      fN E O a = fN E O b → a = b := by
  have key : ∀ (x : ℕ) (j : Fin (GradG.gW E)), (x = w ∨ x ∈ List.range' (w + 1) m) → x ≠ O + j := by
    intro x j hx
    rw [List.mem_range'_1] at hx
    exact hS x (by omega) (by omega) j j.2
  rintro (a | a) (b | b) ha hb e
  · simp only [fN, Sum.elim_inl, id] at e
    rw [e]
  · exact absurd e (key a b ha)
  · exact absurd e.symm (key b a hb)
  · simp only [fN, Sum.elim_inr] at e
    rw [Fin.ext (by omega : (a : ℕ) = b)]

/-- **One Hadamard step of `qftW`, numbered.** -/
theorem blk_eq (E O w m : ℕ) (hS : SepR E O w (m + 1)) :
    ECirc.map (fN E O) (RCirc.lower (GradG.addRC E w (List.range' (w + 1) m)) ++ [EG.H (.inl w)]) =
      blkN E O w m := by
  rw [map_append]
  have hH : ECirc.map (fN E O) [EG.H (.inl w : GradG.Xg ℕ E)] = [EG.H w] := rfl
  rw [hH, blkN]
  congr 1
  unfold GradG.addRC
  have hlen : (List.range' (w + 1) m).length = m := List.length_range'
  by_cases hE : m + 1 ≤ E
  · have hE' : (List.range' (w + 1) m).length + 1 ≤ E := by rw [hlen]; exact hE
    simp only [hE', hE, ↓reduceDIte, ↓reduceIte]
    have hall : AllW (Pd (E := E) w (List.range' (w + 1) m))
        (permRC (GradG.inW (List.range' (w + 1) m) hE') (GradG.outW (List.range' (w + 1) m) hE')
          (GradG.posF E w (List.range' (w + 1) m)) (2 * (List.range' (w + 1) m).length + 2)
          (GradG.fwdG (List.range' (w + 1) m).length)
          (fun j => (GradG.fwdOut (List.range' (w + 1) m).length).getD j 0)
          (GradG.posI E w (List.range' (w + 1) m)) (2 * (List.range' (w + 1) m).length + 2)
          (GradG.invG (List.range' (w + 1) m).length)
          (fun j => (GradG.invOut (List.range' (w + 1) m).length).getD j 0)) :=
      allW_permRC (pd_posF E w _) (pd_posI E w _) (fun j => by simp [Pd, GradG.inW_apply])
        (fun j => by simp [Pd, GradG.outW_apply])
    rw [lower_map_allW (fN E O) hall (fN_inj E O w m hS)]
    rw [permRC_map' (fN E O) _ _ (inWN E O (List.range' (w + 1) m).length)
      (outWN E O (List.range' (w + 1) m).length)
      (fun j => by simp [inWN, fN, GradG.inW_apply, Nat.add_assoc])
      (fun j => by simp [outWN, fN, GradG.outW_apply, Nat.add_assoc])]
    have key : ∀ X (hX : X = m), (permRC (inWN E O X) (outWN E O X)
        (fN E O ∘ GradG.posF E w (List.range' (w + 1) m)) (2 * X + 2) (GradG.fwdG X)
        (fun j => (GradG.fwdOut X).getD j 0) (fN E O ∘ GradG.posI E w (List.range' (w + 1) m))
        (2 * X + 2) (GradG.invG X) (fun j => (GradG.invOut X).getD j 0)).lower = (permN E O w m).lower := by
      intro X hX
      subst hX
      rfl
    exact key _ hlen
  · have hE' : ¬ (List.range' (w + 1) m).length + 1 ≤ E := by rw [hlen]; exact hE
    simp only [hE', hE, ↓reduceDIte, ↓reduceIte]
    rfl

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
