import Mathlib

namespace RoundSeven.Incidence
open Finset Polynomial
open scoped BigOperators Polynomial

theorem centeredCount {G : Type*} (S : Finset G) (D : G → ℕ) (gap : ℕ) :
    (∑ g ∈ S, ((2:ℤ)^(gap+D g)-1)) - (S.card:ℤ)*(2^gap-1) =
        2^gap * ∑ g ∈ S, ((2:ℤ)^(D g)-1) := by
  simp [pow_add, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem nonnegativeExcess {G : Type*} (S : Finset G) (D : G → ℕ) :
    0 ≤ ∑ g ∈ S, ((2:ℤ)^(D g)-1) := by
  exact Finset.sum_nonneg fun g _ => sub_nonneg.mpr (one_le_pow₀ (by decide))

variable {K : Type*} [Field K]

theorem surrogateDerivative [CharP K 2] (Q : K[X]) : (X*Q^2+1).derivative = Q^2 := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero _ 2
  simp [derivative_mul, derivative_pow, h]

theorem surrogateSeparable [CharP K 2] (Q : K[X]) : (X*Q^2+1).Separable := by
  rw [Polynomial.separable_def',surrogateDerivative]
  exact ⟨1,-X,by ring⟩

theorem surrogateDegree (Q : K[X]) (hQ : Q ≠ 0) :
    (X*Q^2+1).natDegree = 2*Q.natDegree+1 := by
  have h : (X*Q^2).natDegree = 2*Q.natDegree+1 := by
    rw [natDegree_mul (by simp) (pow_ne_zero _ hQ), natDegree_X, natDegree_pow]
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp [h]),h]

theorem actualFactors (Q B : K[X]) (A : Finset (K[X])) (eqn : Q=(∏ a ∈ A, a)*B) :
    ∀ a ∈ A, a ∣ Q := by
  intro a ha
  rw [eqn]
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id ha) _

/-- The remaining factor can absorb the residue modulo t without introducing base-field roots. -/
theorem degreeAllocation (e t : ℕ) (ht : 0<t) (h : t≤e) :
    ∃ a b : ℕ, a=e/t-1 ∧ t≤b ∧ b<2*t ∧ a*t+b=e := by
  have nonzero : 0<e/t := (Nat.le_div_iff_mul_le ht).mpr (by simpa)
  have decomp := Nat.mod_add_div e t
  have remain := Nat.mod_lt e ht
  refine ⟨e/t-1,t+e%t,rfl,by omega,by omega,?_⟩
  have eqn : (e/t-1)*t+t=(e/t)*t := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  rw [Nat.mul_comm t (e/t)] at decomp
  omega
end RoundSeven.Incidence

#print axioms RoundSeven.Incidence.centeredCount
#print axioms RoundSeven.Incidence.nonnegativeExcess
#print axioms RoundSeven.Incidence.surrogateDerivative
#print axioms RoundSeven.Incidence.surrogateSeparable
#print axioms RoundSeven.Incidence.surrogateDegree
#print axioms RoundSeven.Incidence.actualFactors
#print axioms RoundSeven.Incidence.degreeAllocation
