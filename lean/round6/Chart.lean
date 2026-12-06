import Mathlib

namespace RoundSixChart
open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def axis (i j : ι) : ZMod 2 := if j=i then 1 else 0
def transverse (i : ι) (a : ι → ℕ) (j : ι) : ℕ := if j=i then 0 else a j

/-- The ordinary Hasse coefficient of a monomial, including its binomial factor. -/
def factor (a b : ℕ) (x : ZMod 2) : ZMod 2 :=
  if b ≤ a then (a.choose b : ZMod 2)*x^(a-b) else 0

def monomialJet (e b : ι → ℕ) (x : ι → ZMod 2) : ZMod 2 :=
  ∏ j, factor (e j) (b j) (x j)

theorem transverseTotal (i : ι) (a : ι → ℕ) :
    a i + (∑ j, transverse i a j) = ∑ j, a j := by
  classical
  have rhs := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
  have lhs := Finset.add_sum_erase Finset.univ (transverse i a) (Finset.mem_univ i)
  rw [← rhs, ← lhs]
  simp only [transverse, ite_true, zero_add]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj))

theorem degreeUnique (i : ι) {a e : ι → ℕ} (degree : ∑ j, e j = ∑ j, a j)
    (off : ∀ j, j ≠ i → e j = a j) : e = a := by
  funext j
  by_cases h : j=i
  · subst j
    have agree : transverse i e = transverse i a := by
      funext j
      by_cases hi : j=i
      · simp [transverse, hi]
      · simp [transverse, hi, off j hi]
    have x := transverseTotal i e
    have y := transverseTotal i a
    rw [agree] at x
    omega
  · exact off j h

theorem factorZero (a b : ℕ) : factor a b 0 = if a=b then 1 else 0 := by
  by_cases h : a=b
  · subst b
    simp [factor]
  · by_cases le : b ≤ a
    · have hn : a-b ≠ 0 := by omega
      simp [h, factor, le, hn]
    · simp [h, factor, le]

theorem axisMonomial (i : ι) (a e : ι → ℕ) (degree : ∑ j, e j = ∑ j, a j) :
    monomialJet e (transverse i a) (axis i) = if e=a then 1 else 0 := by
  classical
  by_cases eq : e=a
  · subst e
    rw [ite_eq_left (rfl : a = a)]
    apply Finset.prod_eq_one
    intro j _
    by_cases h : j=i
    · simp [h, axis, transverse, factor]
    · simp [h, axis, transverse, factorZero]
  · have diff : ∃ j, j ≠ i ∧ e j ≠ a j := by
      by_contra! h
      exact eq (degreeUnique i degree h)
    obtain ⟨j,hj,neq⟩ := diff
    rw [ite_eq_right eq]
    exact Finset.prod_eq_zero (i := j) (Finset.mem_univ j)
      (by simp [axis, transverse, hj, factorZero, neq])

/-- Multiplicity d-1 at the entire coordinate basis kills every non-squarefree
    coefficient of an ordinary homogeneous degree-d polynomial. -/
theorem chartSquarefree (M : Finset (ι → ℕ)) (coeff : (ι → ℕ) → ZMod 2) (d : ℕ)
    (hom : ∀ e ∈ M, (∑ j, e j) = d)
    (jets : ∀ i b, (∑ j, b j) < d-1 →
      ∑ e ∈ M, coeff e * monomialJet e b (axis i) = 0) :
    ∀ a ∈ M, coeff a ≠ 0 → ∀ i, a i ≤ 1 := by
  classical
  intro a ha support i
  by_contra! large
  have total := transverseTotal i a
  rw [hom a ha] at total
  have small : (∑ j, transverse i a j) < d-1 := by omega
  have zero := jets i (transverse i a) small
  have el : ∀ e ∈ M, coeff e * monomialJet e (transverse i a) (axis i) =
      if e = a then coeff a else 0 := by
    intro e he
    rw [axisMonomial i a e ((hom e he).trans (hom a ha).symm)]
    split_ifs with h
    · simp [h]
    · simp
  rw [Finset.sum_congr rfl el] at zero
  exact support (by simpa [ha] using zero)

end RoundSixChart
#print axioms RoundSixChart.transverseTotal
#print axioms RoundSixChart.degreeUnique
#print axioms RoundSixChart.factorZero
#print axioms RoundSixChart.axisMonomial
#print axioms RoundSixChart.chartSquarefree
