import Mathlib

namespace RoundSeven.Compression

def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def Below : (n : ℕ) → Cube n → Cube n → Prop
  | 0, _, _ => True
  | n+1, (b,x), (c,y) => (b = true → c = true) ∧ Below n x y

def compress : (n : ℕ) → (Cube n → Prop) → Cube n → Prop
  | 0, Z, _ => Z ()
  | n+1, Z, (false,x) => compress n (fun y => Z (false,y) ∨ Z (true,y)) x
  | n+1, Z, (true,x) => compress n (fun y => Z (false,y) ∧ Z (true,y)) x

theorem monotone (n : ℕ) (V W : Cube n → Prop) (h : ∀ x, V x → W x) :
    ∀ a, compress n V a → compress n W a := by
  induction n with
  | zero => exact fun _ hx => h () hx
  | succ n ih =>
    rintro ⟨b,a⟩
    cases b
    · exact ih _ _ (fun x => Or.imp (h (false,x)) (h (true,x))) a
    · exact ih _ _ (fun x => And.imp (h (false,x)) (h (true,x))) a

theorem hereditary (n : ℕ) (Z : Cube n → Prop) (a b : Cube n)
    (ha : Below n a b) (hb : compress n Z b) : compress n Z a := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    obtain ⟨a,x⟩ := a
    obtain ⟨b,y⟩ := b
    obtain ⟨hab,hxy⟩ := ha
    cases a <;> cases b
    · exact ih _ x y hxy hb
    · apply ih _ x y hxy
      exact monotone n _ _ (fun z (h : Z (false,z) ∧ Z (true,z)) => Or.inl h.1) y hb
    · exact False.elim (by simpa using hab rfl)
    · exact ih _ x y hxy hb

noncomputable def mass : (n : ℕ) → (Cube n → Prop) → ℕ
  | 0, Z => by classical exact if Z () then 1 else 0
  | n+1, Z => mass n (fun x => Z (false,x)) + mass n (fun x => Z (true,x))

theorem inclusionExclusion (n : ℕ) (V W : Cube n → Prop) :
    mass n (fun x => V x ∨ W x) + mass n (fun x => V x ∧ W x) = mass n V + mass n W := by
  induction n with
  | zero =>
    classical
    by_cases h : V () <;> by_cases j : W () <;> simp [mass,h,j]
  | succ n ih =>
    simp only [mass]
    have a := ih (fun x => V (false,x)) (fun x => W (false,x))
    have b := ih (fun x => V (true,x)) (fun x => W (true,x))
    omega

theorem mass_eq (n : ℕ) (Z : Cube n → Prop) : mass n (compress n Z) = mass n Z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mass n (compress n _) + mass n (compress n _) = _
    rw [ih, ih]
    exact inclusionExclusion n (fun x => Z (false,x)) (fun x => Z (true,x))

/-- Squarefree expansion recursively writes the coefficient table as A + X B. -/
def ev : (n : ℕ) → (Cube n → ZMod 2) → Cube n → ZMod 2
  | 0, c, _ => c ()
  | n+1, c, (false,x) => ev n (fun a => c (false,a)) x
  | n+1, c, (true,x) => ev n (fun a => c (false,a)) x + ev n (fun a => c (true,a)) x

theorem independence (n : ℕ) (Z : Cube n → Prop) (c : Cube n → ZMod 2)
    (hs : ∀ a, ¬compress n Z a → c a = 0) (hz : ∀ x, Z x → ev n c x = 0) :
    ∀ a, c a = 0 := by
  induction n with
  | zero =>
    intro a
    cases a
    by_cases h : Z ()
    · exact hz () h
    · exact hs () h
  | succ n ih =>
    let U : Cube n → Prop := fun x => Z (false,x) ∨ Z (true,x)
    let I : Cube n → Prop := fun x => Z (false,x) ∧ Z (true,x)
    have bz : ∀ a, c (true,a) = 0 := by
      apply ih I _ (fun a h => hs (true,a) h)
      intro x hx
      have h₀ : ev n (fun a => c (false,a)) x = 0 := hz (false,x) hx.1
      have h₁ : ev n (fun a => c (false,a)) x + ev n (fun a => c (true,a)) x = 0 :=
        hz (true,x) hx.2
      simpa [h₀] using h₁
    have evZero (j : ℕ) (x : Cube j) : ev j (fun _ => 0) x = 0 := by
      induction j with
      | zero => rfl
      | succ j hj =>
        obtain ⟨b,y⟩ := x
        cases b <;> simp [ev,hj]
    have eb (x : Cube n) : ev n (fun a => c (true,a)) x = 0 := by
      rw [show (fun a => c (true,a)) = (fun _ => 0) from funext bz]
      exact evZero n x
    have az : ∀ a, c (false,a) = 0 := by
      apply ih U _ (fun a h => hs (false,a) h)
      intro x hx
      rcases hx with h | h
      · exact hz (false,x) h
      · have he := hz (true,x) h
        change ev n (fun a => c (false,a)) x + ev n (fun a => c (true,a)) x = 0 at he
        simpa [eb] using he
    rintro ⟨b,a⟩
    cases b
    · exact az a
    · exact bz a

/-- Independent degree-layer columns consume a dimension each in the training row space.
    Here A evaluates all degree-d monomials on the common zero set. -/
theorem rankBudget {F I X D : Type*} [Field F] [Fintype I] [Fintype X] [Fintype D]
    (A : Matrix X I F) (inc : D → I) (W : Submodule F (I → F))
    (rows : ∀ x, A.row x ∈ W) (indep : LinearIndependent F (A.col ∘ inc)) :
    Fintype.card D ≤ Module.finrank F W := by
  classical
  have sub : Submodule.span F (Set.range (A.col ∘ inc)) ≤ Submodule.span F (Set.range A.col) :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨inc i,rfl⟩)
  have all : Submodule.span F (Set.range A.row) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact rows i
  calc
    _ = Module.finrank F (Submodule.span F (Set.range (A.col ∘ inc))) := by
      exact linearIndependent_iff_card_eq_finrank_span.mp indep
    _ ≤ Module.finrank F (Submodule.span F (Set.range A.col)) := Submodule.finrank_mono sub
    _ = A.rank := A.rank_eq_finrank_span_cols.symm
    _ = _ := A.rank_eq_finrank_span_row
    _ ≤ _ := Submodule.finrank_mono all

end RoundSeven.Compression

#print axioms RoundSeven.Compression.monotone
#print axioms RoundSeven.Compression.hereditary
#print axioms RoundSeven.Compression.inclusionExclusion
#print axioms RoundSeven.Compression.mass_eq
#print axioms RoundSeven.Compression.independence
#print axioms RoundSeven.Compression.rankBudget
