import Mathlib

namespace RoundSeven.Alternant
open Finset Matrix
open scoped BigOperators

/-- Fixing t distinct evaluation points and the other multiplier choices uniquely
    determines any compatible t-tuple of multipliers. -/
theorem multiplierUnique {K : Type*} [Field K] {t : ℕ} (a : Fin t → K)
    (inj : Function.Injective a) (x y : Fin t → Kˣ)
    (same : ∀ i : Fin t, (∑ j, (x j : K)*a j^(i:ℕ)) = ∑ j, (y j : K)*a j^(i:ℕ)) :
    x=y := by
  have hz : (fun j => ((x j:K)-(y j:K))) = (0 : Fin t → K) := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro i
    simp only [sub_mul,Finset.sum_sub_distrib,same i,sub_self]
  funext j
  exact Units.ext (sub_eq_zero.mp (congrFun hz j))

/-- A compatibility relation with at most one completion has at most one tuple
    per assignment of all unrestricted multipliers. -/
theorem fiberBound {Y X : Type*} [Fintype Y] [Fintype X] (ok : Y × X → Prop)
    [DecidablePred ok] (unique : ∀ y x z, ok (y,x) → ok (y,z) → x=z) :
    (univ.filter ok).card ≤ Fintype.card Y := by
  classical
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn Prod.fst (by simp [Set.MapsTo])
  rintro ⟨y,x⟩ h ⟨z,w⟩ h' eq
  change y=z at eq
  subst z
  exact Prod.ext rfl (unique y x w (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2)

/-- Costs of the single-deletion block and the remaining full blocks. -/
theorem blockCost {γ L B : ℝ} : L*(γ*2)/(2^L)+B*γ/(2^L) = γ*(2*L+B)/(2^L) := by ring

end RoundSeven.Alternant

#print axioms RoundSeven.Alternant.multiplierUnique
#print axioms RoundSeven.Alternant.fiberBound
#print axioms RoundSeven.Alternant.blockCost
