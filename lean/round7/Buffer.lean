import Mathlib

namespace RoundSeven.Buffer
open Finset Submodule
open scoped BigOperators

section Rank
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
open scoped Classical

theorem rankIncrement [FiniteDimensional K V] (U : Submodule K V) (v : V) :
    Module.finrank K (U ⊔ span K {v} : Submodule K V) =
      Module.finrank K U + (if v ∈ U then 0 else 1) := by
  classical
  by_cases h : v ∈ U
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v U).mpr h)]
    simp [h]
  · simpa [h] using (Submodule.finrank_sup_span_singleton h)

theorem diminished {U W : Submodule K V} (incl : U ≤ W) (v : V) :
    (if v ∈ W then 0 else 1 : ℕ) ≤ (if v ∈ U then 0 else 1) := by
  classical
  by_cases h : v ∈ U
  · simp [h,incl h]
  · split_ifs <;> omega

/-- Average over the interchange of the next two entries of the random ordering. -/
theorem swapAverage {Ω : Type*} [Fintype Ω] (e : Equiv.Perm Ω)
    (x y : Ω → V) (U W : Ω → Submodule K V)
    (inclusion : ∀ a, U a ≤ W a) (old : ∀ a, U (e a)=U a)
    (next : ∀ a, x (e a)=y a) :
    (∑ a, (if y a ∈ W a then 0 else 1 : ℕ)) ≤
      ∑ a, (if x a ∈ U a then 0 else 1 : ℕ) := by
  calc
    _ ≤ ∑ a, (if y a ∈ U a then 0 else 1 : ℕ) :=
      Finset.sum_le_sum fun a _ => diminished (inclusion a) (y a)
    _ = _ := by
      simpa only [next,old] using Equiv.sum_comp e (fun a => (if x a ∈ U a then 0 else 1 : ℕ))
end Rank

/-- Summing the decreasing rank increments between the reference and buffered lengths. -/
theorem bufferSlack (f : ℕ → ℝ) (r b : ℕ) {v : ℝ}
    (h : ∀ i < b, v ≤ f (r+i)-f (r+i+1)) :
    b*v ≤ f r-f (r+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have prev := ih (fun i hi => h i (by omega))
    have last := h b (by omega)
    simp only [Nat.cast_succ,Nat.add_succ]
    linarith

theorem targetMixture {p old next : ℝ} (hq : p ≤ 1) (mono : next ≤ old) :
    p*old + (1-p)*next ≤ old := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr mono)]

theorem onePartition {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty) (fail : Ω → ℕ)
    (bound : ℝ) (mean : (∑ a ∈ S, (fail a : ℝ)) ≤ S.card*bound) :
    ∃ a ∈ S, (fail a : ℝ) ≤ bound := by
  by_contra! h
  have strict := Finset.sum_lt_sum_of_nonempty hS h
  simp only [sum_const,nsmul_eq_mul] at strict
  linarith

/-- Union bound for an arbitrary joint draw of physical blocks. -/
theorem blockUnion {I A : Type*} [DecidableEq A] (blocks : Finset I) (bad : I → Finset A) :
    (blocks.biUnion bad).card ≤ ∑ j ∈ blocks, (bad j).card := Finset.card_biUnion_le

end RoundSeven.Buffer

#print axioms RoundSeven.Buffer.rankIncrement
#print axioms RoundSeven.Buffer.diminished
#print axioms RoundSeven.Buffer.swapAverage
#print axioms RoundSeven.Buffer.bufferSlack
#print axioms RoundSeven.Buffer.targetMixture
#print axioms RoundSeven.Buffer.onePartition
#print axioms RoundSeven.Buffer.blockUnion
