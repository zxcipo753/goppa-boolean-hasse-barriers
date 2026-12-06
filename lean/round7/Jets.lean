import Mathlib

namespace RoundSeven.Jets
open MvPolynomial Finset
open scoped BigOperators

variable {K : Type*} [Field K] {α β : Type*}

theorem pullbackPower {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) (J : Ideal B) (incl : Ideal.map f I ≤ J)
    (u : ℕ) {p : A} (hp : p ∈ I^u) : f p ∈ J^u := by
  have mem := Ideal.mem_map_of_mem f hp
  rw [Ideal.map_pow] at mem
  exact (pow_le_pow_left' incl u) mem

theorem normalOfRename (i : β) (Q : MvPolynomial α K) :
    pderiv (Sum.inr i) (rename (Sum.inl : α → α ⊕ β) Q) = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j ih => simp [ih]

noncomputable def term (j : β) (Q : MvPolynomial α K) : MvPolynomial (α ⊕ β) K :=
  X (Sum.inr j) * rename Sum.inl Q

theorem normalValue [DecidableEq β] (i j : β) (Q : MvPolynomial α K) (x : α → K) (y : β → K) :
    eval (Sum.elim x y) (pderiv (Sum.inr i) (term j Q)) = if i=j then eval x Q else 0 := by
  classical
  by_cases hi : i=j
  · subst j
    simp [term,normalOfRename,eval_rename,Function.comp_def]
  · have ne : (Sum.inr j : α ⊕ β) ≠ Sum.inr i := fun h => hi (Sum.inr.inj h).symm
    simp [term,normalOfRename,ne,hi]

theorem tangentValue (i : α) (j : β) (Q : MvPolynomial α K) (x : α → K) (y : β → K) :
    eval (Sum.elim x y) (pderiv (Sum.inl i) (term j Q)) = y j * eval x (pderiv i Q) := by
  classical
  simp [term,pderiv_rename Sum.inl_injective,eval_rename,Function.comp_def]

theorem correctionOffCore (i : α ⊕ β) (j : β) (Q : MvPolynomial α K)
    (qzero : eval (0 : α → K) Q = 0)
    (linzero : ∀ a, eval (0 : α → K) (pderiv a Q) = 0) (y : β → K) :
    eval (Sum.elim (0 : α → K) y) (pderiv i (term j Q)) = 0 := by
  classical
  cases i with
  | inl a => rw [tangentValue,linzero,mul_zero]
  | inr b => rw [normalValue,qzero,ite_self]

/-- Prescribe all normal components by a sum of the lifted quadrics. -/
theorem normalLift [Fintype β] (Q : β → MvPolynomial α K) (x : α → K) (y : β → K) (i : β) :
    eval (Sum.elim x y) (pderiv (Sum.inr i) (∑ j, term j (Q j))) = eval x (Q i) := by
  classical
  simp only [map_sum, normalValue]
  simp

/-- Surjectivity of the triangular tangential-normal gradient prescription. -/
theorem triangular {V T N : Type*} [AddCommGroup V] [AddCommGroup T] [AddCommGroup N]
    (a : V →+ T) (b : V →+ N)
    (tangent : ∀ t, ∃ v, a v=t ∧ b v=0) (normal : Function.Surjective b) :
    Function.Surjective (fun v => (a v,b v)) := by
  rintro ⟨t,n⟩
  obtain ⟨x,hx⟩ := normal n
  obtain ⟨y,hy,hz⟩ := tangent (t-a x)
  exact ⟨y+x, by simp [hy,hz,hx]⟩

end RoundSeven.Jets

#print axioms RoundSeven.Jets.pullbackPower
#print axioms RoundSeven.Jets.normalOfRename
#print axioms RoundSeven.Jets.normalValue
#print axioms RoundSeven.Jets.tangentValue
#print axioms RoundSeven.Jets.correctionOffCore
#print axioms RoundSeven.Jets.normalLift
#print axioms RoundSeven.Jets.triangular
