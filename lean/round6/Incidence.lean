import Mathlib

namespace RoundSixIncidence
open Finset Polynomial
open scoped Polynomial BigOperators Function

variable {K : Type*} [Field K]

theorem secondDerivative [CharP K 2] (P : K[X]) : P.derivative.derivative = 0 := by
  have two : (1:K) + 1 = 0 := by
    simpa only [one_add_one_eq_two, Nat.cast_ofNat] using (CharP.cast_eq_zero K 2)
  have bit (n : ℕ) : (n:K) = 0 ∨ (n:K) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain h | h := ih
      · exact Or.inr (by simp [Nat.cast_succ, h])
      · exact Or.inl (by simpa only [Nat.cast_succ, h] using two)
  ext n
  rw [coeff_derivative, coeff_derivative, coeff_zero, Nat.cast_add, Nat.cast_one]
  rcases bit n with h | h <;> simp [h, two]

theorem derivativeSquare [Finite K] [CharP K 2] (P : K[X]) :
    ∃ Q : K[X], Q^2 = P.derivative := by
  let C₀ := contract 2 P.derivative
  let Q := C₀.map (frobeniusEquiv K 2).symm.toRingHom
  refine ⟨Q, ?_⟩
  rw [← map_frobenius_expand, map_expand]
  have hc : Q.map (frobenius K 2) = C₀ := by
    change (C₀.map _).map _ = C₀
    ext i
    rw [coeff_map, coeff_map]
    exact frobenius_apply_frobeniusEquiv_symm K 2 _
  rw [hc]
  exact expand_contract 2 (secondDerivative P) (by decide)

theorem supportDerivativeNe [DecidableEq K] (S : Finset K) (hs : S.Nonempty) :
    (∏ a ∈ S, (X-C a : K[X])).derivative ≠ 0 := by
  obtain ⟨x,hx⟩ := hs
  rw [← Finset.prod_erase_mul S _ hx, derivative_mul, derivative_X_sub_C, mul_one]
  intro eq
  have ev := congrArg (fun p : K[X] => p.eval x) eq
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add,
    eval_zero, eval_prod] at ev
  exact (Finset.prod_ne_zero_iff.mpr (fun a ha => sub_ne_zero.mpr
    (Finset.ne_of_mem_erase ha).symm)) ev

theorem derivativeResidue [DecidableEq K] {E : Type*} [Field E] (ι : K →+* E)
    (S : Finset K) (β : E) (h : ∀ a ∈ S, β - ι a ≠ 0) :
    eval₂ ι β ((∏ a ∈ S, (X-C a : K[X])).derivative) =
      (∏ a ∈ S, (β-ι a)) * ∑ a ∈ S, (β-ι a)⁻¹ := by
  classical
  simp only [derivative_prod_finset, derivative_X_sub_C, mul_one, eval₂_finsetSum,
    eval₂_finsetProd, eval₂_sub, eval₂_X, eval₂_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.prod_erase_mul S (fun b => β-ι b) ha, mul_assoc, mul_inv_cancel₀ (h a ha), mul_one]

theorem primeSquareTest {g P Q : K[X]} (hg : Irreducible g) (hq : Q^2 = P.derivative) :
    g ∣ P.derivative ↔ g ∣ Q := by
  rw [← hq, pow_two, hg.prime.dvd_mul]
  simp

theorem halfDegree [DecidableEq K] {S : Finset K} {Q : K[X]}
    (hq : Q^2 = (∏ a ∈ S, (X-C a : K[X])).derivative) :
    2 * Q.natDegree ≤ S.card-1 := by
  have bound := natDegree_derivative_le (∏ a ∈ S, (X-C a : K[X]))
  rw [← hq, natDegree_pow, natDegree_finsetProd_X_sub_C_eq_card] at bound
  simpa only [Nat.mul_comm] using bound

theorem distinctFactorBudget (D : Finset (K[X])) {Q : K[X]} {t : ℕ}
    (hQ : Q ≠ 0) (mon : ∀ f ∈ D, f.Monic) (deg : ∀ f ∈ D, f.natDegree = t)
    (cop : (D : Set (K[X])).Pairwise fun f g => IsCoprime f g)
    (divides : ∀ f ∈ D, f ∣ Q) : D.card*t ≤ Q.natDegree := by
  have h := natDegree_le_of_dvd (Finset.prod_dvd_of_coprime (s := id) cop divides) hQ
  rw [natDegree_prod_of_monic D id mon] at h
  simpa [Finset.sum_congr rfl deg] using h

end RoundSixIncidence

#print axioms RoundSixIncidence.secondDerivative
#print axioms RoundSixIncidence.derivativeSquare
#print axioms RoundSixIncidence.supportDerivativeNe
#print axioms RoundSixIncidence.derivativeResidue
#print axioms RoundSixIncidence.primeSquareTest
#print axioms RoundSixIncidence.halfDegree
#print axioms RoundSixIncidence.distinctFactorBudget
