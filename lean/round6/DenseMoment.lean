import Incidence
import Counting

namespace RoundSixDense
open Finset Polynomial RoundSixIncidence RoundSixCounting
open scoped Polynomial BigOperators

variable {K : Type*} [Field K] [Finite K] [CharP K 2] [DecidableEq K]

noncomputable def supportPoly (T : Finset K) : K[X] := ∏ a ∈ T, (X-C a)

noncomputable def wordCount (S : Finset K) (g : K[X]) : ℕ := by
  classical
  exact 1+∑ T ∈ S.powerset.erase ∅, if g ∣ (supportPoly T).derivative then 1 else 0

/-- The all-weight, integer version of the dense-support first-moment bound,
    for any family of distinct monic irreducibles of the same degree. -/
theorem supportMass (S : Finset K) (G : Finset (K[X])) (t : ℕ)
    (mon : ∀ g ∈ G, g.Monic) (irr : ∀ g ∈ G, Irreducible g)
    (degree : ∀ g ∈ G, g.natDegree=t) :
    (2*t)*(∑ g ∈ G, wordCount S g) + (S.powerset.erase ∅).card ≤
      (2*t)*G.card + S.card*2^(S.card-1) := by
  classical
  let fac (T : Finset K) := G.filter fun g => g ∣ (supportPoly T).derivative
  have bound (T : Finset K) (hT : T ∈ S.powerset.erase ∅) :
      (2*t)*(fac T).card+1 ≤ T.card := by
    have nonempty := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1
    obtain ⟨Q,hQ⟩ := derivativeSquare (supportPoly T)
    have nz : Q ≠ 0 := by
      intro h
      exact supportDerivativeNe T nonempty (by simpa [h, supportPoly] using hQ.symm)
    have inside : ∀ g ∈ fac T, g ∈ G := fun g h => (mem_filter.mp h).1
    have hm : ∀ g ∈ fac T, g.Monic := fun g h => mon g (inside g h)
    have hi : ∀ g ∈ fac T, Irreducible g := fun g h => irr g (inside g h)
    have hc : (fac T : Set (K[X])).Pairwise fun f g => IsCoprime f g := by
      intro f hf g hg neq
      exact ((hi f hf).isCoprime_or_dvd g).resolve_right fun dvd =>
        neq (eq_of_monic_of_associated (hm f hf) (hm g hg) ((hi f hf).associated_of_dvd (hi g hg) dvd))
    have hd : ∀ g ∈ fac T, g ∣ Q := fun g h =>
      (primeSquareTest (hi g h) hQ).mp (mem_filter.mp h).2
    have budget := distinctFactorBudget (fac T) nz hm (fun g h => degree g (inside g h)) hc hd
    have deg := halfDegree hQ
    have positive := Finset.card_pos.mpr nonempty
    rw [Nat.mul_comm (fac T).card t] at budget
    rw [Nat.mul_assoc]
    omega
  have count : ∑ g ∈ G, wordCount S g = G.card +
      ∑ T ∈ S.powerset.erase ∅, (fac T).card := by
    simp only [wordCount, incidence]
    simp [fac]
  rw [count, Nat.mul_add, Nat.add_assoc]
  exact Nat.add_le_add_left (divisorSumCap S t (fun T => (fac T).card) bound) _

end RoundSixDense
#print axioms RoundSixDense.supportMass
