import Mathlib

namespace RoundSixConstruction
open Finset
open scoped BigOperators

/-- Each of the four values on a two-coordinate fiber of a Boolean quadratic. -/
theorem mixedParity (a b c : ZMod 2) :
    c + (a+c) + (b+c) + (1+a+b+c) = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- A mixed term forces a nonzero value for every setting of the other coordinates. -/
theorem mixedFibers {A : Type*} [Fintype A] (f : A → Bool → Bool → ZMod 2)
    (h : ∀ a, f a false false + f a true false + f a false true + f a true true = 1) :
    Fintype.card A ≤ Nat.card {z : A × Bool × Bool // f z.1 z.2.1 z.2.2 ≠ 0} := by
  classical
  have hits : ∀ a, ∃ b : Bool × Bool, f a b.1 b.2 ≠ 0 := by
    intro a
    by_contra! none
    have eq := h a
    rw [none (false,false),none (true,false),none (false,true),none (true,true)] at eq
    norm_num at eq
  choose point ok using hits
  let pick (a : A) : {z : A × Bool × Bool // f z.1 z.2.1 z.2.2 ≠ 0} :=
    ⟨(a, point a), ok a⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective pick (fun _ _ h => congrArg (fun x => x.1.1) h)

/-- The principal minors of the diagonal target matrices interpolate unit vectors. -/
theorem diagonalMinor {α : Type*} [DecidableEq α] (S T : Finset α) (hcard : S.card = T.card) :
    Matrix.det (Matrix.diagonal (fun i : S => if i.1 ∈ T then (1 : ZMod 2) else 0)) =
      if S = T then 1 else 0 := by
  classical
  rw [Matrix.det_diagonal]
  split_ifs with h
  · subst T
    simp
  · have hn : ¬ S ⊆ T := fun hs => h (eq_of_subset_of_card_le hs hcard.ge)
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hn
    exact Finset.prod_eq_zero (i := (⟨i,hi⟩ : S)) (mem_univ _) (ite_eq_right hni)

/-- The scalar images of single-target separators interpolate all held values. -/
theorem scalarInterpolation {ι V K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [AddCommGroup V] [Module K V] (A : Submodule K V) (E : V →ₗ[K] (ι → K))
    (units : ∀ i, ∃ f ∈ A, E f = Pi.single i 1) : A.map E = ⊤ := by
  classical
  apply top_unique
  intro v _
  choose f hf ev using units
  refine ⟨∑ i, v i • f i, A.sum_mem (fun i _ => A.smul_mem _ (hf i)), ?_⟩
  ext j
  simp [map_sum, ev, Finset.sum_apply, Pi.single_apply]

/-- The exact counting obstruction for disjoint non-target supports of the linear factors. -/
theorem separatedSupports {α ι : Type*} [DecidableEq α] (ground : Finset α)
    (factors : Finset ι) (B : ι → Finset α) (δ : ℕ)
    (inside : ∀ i ∈ factors, B i ⊆ ground)
    (disj : (factors : Set ι).PairwiseDisjoint B)
    (large : ∀ i ∈ factors, δ-1 ≤ (B i).card) :
    factors.card * (δ-1) ≤ ground.card := by
  calc
    _ = ∑ _i ∈ factors, (δ-1) := by simp
    _ ≤ ∑ i ∈ factors, (B i).card := Finset.sum_le_sum large
    _ = (factors.biUnion B).card := (Finset.card_biUnion disj).symm
    _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.mpr inside)

end RoundSixConstruction

#print axioms RoundSixConstruction.mixedParity
#print axioms RoundSixConstruction.mixedFibers
#print axioms RoundSixConstruction.diagonalMinor
#print axioms RoundSixConstruction.scalarInterpolation
#print axioms RoundSixConstruction.separatedSupports
