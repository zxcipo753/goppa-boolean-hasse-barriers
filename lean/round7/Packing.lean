import Mathlib

namespace RoundSeven.Packing
open Finset Submodule
open scoped BigOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Only columns outside W can increase the rank of a sampled block. -/
theorem auditRank {ι : Type*} [Fintype ι] (v : ι → V) (W : Submodule K V)
    (O : Finset ι) (inside : ∀ i, i ∉ O → v i ∈ W) :
    Module.finrank K (span K (Set.range v)) ≤ Module.finrank K W + O.card := by
  classical
  let out : O → V := fun i => v i.1
  let U := span K (Set.range out)
  have incl : span K (Set.range v) ≤ W ⊔ U := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i ∈ O
    · exact (show U ≤ W ⊔ U from le_sup_right) (subset_span ⟨⟨i,h⟩,rfl⟩)
    · exact (show W ≤ W ⊔ U from le_sup_left) (inside i h)
  have bound : Module.finrank K U ≤ O.card := by
    simpa [U,Set.finrank] using (finrank_range_le_card (R := K) out)
  have eqn := Submodule.finrank_sup_add_finrank_inf_eq W U
  have mono := Submodule.finrank_mono incl
  omega

theorem ambientComparison (n inside r w rate : ℝ) (h : n-rate*r ≤ inside-rate*w) :
    n-inside ≤ rate*(r-w) := by linarith

theorem afterDeletion (s d h : ℕ) (rate : ℝ) (strict : (s:ℝ)<rate) (hd : 0<d)
    (score : rate*d ≤ h) : s*d ≤ h-1 := by
  have lt : (s:ℝ)*d < h := lt_of_lt_of_le (mul_lt_mul_of_pos_right strict (by positivity)) score
  have hn : s*d < h := by exact_mod_cast lt
  omega

theorem auditExpectation {ι : Type*} (J : Finset ι) (p X D : ι → ℝ) (c rate f : ℝ)
    (pos : ∀ i ∈ J, 0 ≤ p i) (total : ∑ i ∈ J, p i = 1)
    (rankBound : ∀ i ∈ J, c-X i ≤ D i) (outside : ∑ i ∈ J, p i*X i ≤ f*(rate*c)) :
    (1-rate*f)*c ≤ ∑ i ∈ J, p i*D i := by
  have lower := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (rankBound i hi) (pos i hi))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,total,one_mul] at lower
  nlinarith

theorem auditExponential {ι : Type*} (J : Finset ι) (p D : ι → ℝ) (c : ℝ)
    (pos : ∀ i ∈ J, 0 ≤ p i) (total : ∑ i ∈ J, p i = 1)
    (lower : c ≤ ∑ i ∈ J, p i*D i) :
    (2:ℝ)^c ≤ ∑ i ∈ J, p i*(2:ℝ)^(D i) := by
  apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) lower)
  simpa only [smul_eq_mul] using
    (convexOn_rpow_left (by norm_num : (0:ℝ)<2)).map_sum_le
      pos total (fun i (_ : i ∈ J) => Set.mem_univ (D i))

theorem tail {ι : Type*} (S : Finset ι) (p c : ι → ℝ) {η j : ℝ} (hη : 0 ≤ η)
    (pos : ∀ i ∈ S, 0 ≤ p i) :
    (∑ i ∈ S.filter (fun i => j ≤ c i), p i) * (2:ℝ)^(η*j) ≤
    ∑ i ∈ S, p i*(2:ℝ)^(η*c i) := by
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum (g := fun i => p i*(2:ℝ)^(η*c i)) ?_).trans
  · exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i hi _ => mul_nonneg (pos i hi) (by positivity))
  · intro i hi
    obtain ⟨hm,le⟩ := mem_filter.mp hi
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left le hη)) (pos i hm)

open scoped Classical

noncomputable def insideCount {ι : Type*} [Fintype ι] (v : ι → V) (W : Submodule K V) : ℕ :=
  (univ.filter (fun i => v i ∈ W)).card

omit [FiniteDimensional K V] in
/-- One maximizing subspace meets the ambient and all internal packing inequalities. -/
theorem maximizingCore [Finite V] {ι : Type*} [Fintype ι] (v : ι → V) (rate : ℝ) :
    ∃ W : Submodule K V,
      (Fintype.card ι : ℝ)-insideCount v W ≤ rate*((Module.finrank K V : ℝ)-Module.finrank K W) ∧
      ∀ U : Submodule K V, (insideCount v W : ℝ)-insideCount v U ≥
        rate*((Module.finrank K W : ℝ)-Module.finrank K U) := by
  classical
  let _ := Fintype.ofFinite (Submodule K V)
  let score := fun W : Submodule K V => (insideCount v W : ℝ)-rate*Module.finrank K W
  obtain ⟨W,_,hw⟩ := Finset.exists_max_image univ score Finset.univ_nonempty
  have all (U : Submodule K V) := hw U (Finset.mem_univ U)
  have top := all ⊤
  simp [score,insideCount] at top
  refine ⟨W,?_,?_⟩
  · apply ambientComparison
    simpa [insideCount] using top
  · intro U
    have bound := all U
    dsimp [score] at bound
    linarith

/-- A uniformly drawn label hits a specified exceptional set with this incidence count.
    Each label is retained in the same number of held sets. -/
theorem heldHits {Ω ι : Type*} [DecidableEq ι] (choices : Finset Ω) (bad : Finset ι)
    (held : Ω → Finset ι) (freq : ℕ)
    (regular : ∀ i ∈ bad, (choices.filter fun ω => i ∈ held ω).card = freq) :
    (choices.filter (fun ω => (bad ∩ held ω).Nonempty)).card ≤ bad.card*freq := by
  classical
  calc
    _ = ∑ ω ∈ choices, (if (bad ∩ held ω).Nonempty then 1 else 0 : ℕ) := by simp
    _ ≤ ∑ ω ∈ choices, ∑ i ∈ bad, (if i ∈ held ω then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro ω _
      rw [Finset.sum_boole]
      split_ifs with h
      · obtain ⟨i,hi⟩ := h
        exact Finset.card_pos.mpr ⟨i,mem_filter.mpr (mem_inter.mp hi)⟩
      · exact Nat.zero_le _
    _ = ∑ i ∈ bad, (choices.filter fun ω => i ∈ held ω).card := by rw [Finset.sum_comm]; simp
    _ = _ := by rw [Finset.sum_congr rfl regular]; simp

/-- An infinitesimal dimension penalty can be implemented with rational slack.
    Rounding the outside count removes that slack from the final bound. -/
theorem integerSlack (s c r e : ℕ) (dim : c ≤ r)
    (bound : (e:ℝ) ≤ ((s:ℝ)+1/((r:ℝ)+1))*c) : e ≤ s*c := by
  have pos : (0:ℝ)<(r:ℝ)+1 := by positivity
  have frac : (c:ℝ)/((r:ℝ)+1)<1 :=
    (div_lt_one pos).mpr (by exact_mod_cast Nat.lt_succ_of_le dim)
  have h : (e:ℝ) < s*c+1 := by
    calc
      _ ≤ _ := bound
      _ = (s:ℝ)*c+c/(r+1) := by ring
      _ < _ := by linarith
  have hn : e < s*c+1 := by exact_mod_cast h
  omega

end RoundSeven.Packing

#print axioms RoundSeven.Packing.auditRank
#print axioms RoundSeven.Packing.ambientComparison
#print axioms RoundSeven.Packing.afterDeletion
#print axioms RoundSeven.Packing.auditExpectation
#print axioms RoundSeven.Packing.auditExponential
#print axioms RoundSeven.Packing.tail
#print axioms RoundSeven.Packing.maximizingCore
#print axioms RoundSeven.Packing.heldHits
#print axioms RoundSeven.Packing.integerSlack
