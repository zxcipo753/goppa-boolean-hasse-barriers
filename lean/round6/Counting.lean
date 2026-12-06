import Mathlib

namespace RoundSixCounting
open Finset
open scoped BigOperators

/-- The number of pairs in the two orders of counting, including the empty support. -/
theorem incidence {G T : Type*} (g : Finset G) (t : Finset T) (f : G → T → ℕ) :
    (∑ x ∈ g, (1 + ∑ y ∈ t, f x y)) = g.card + ∑ y ∈ t, ∑ x ∈ g, f x y := by
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp

/-- Convert the support-kernel size to the coefficient-kernel size. -/
theorem twoKernels (r L s : ℕ) (ha : s ≤ L) (hb : s ≤ r) :
    2^(r-s) * 2^L = (2:ℕ)^r * 2^(L-s) := by
  rw [← Nat.pow_add, ← Nat.pow_add]
  congr 1
  omega

theorem rankTail {α : Type*} (s : Finset α) (D : α → ℕ) (j : ℕ) :
    (s.filter fun x => j ≤ D x).card * 2^j ≤ ∑ x ∈ s, 2^(D x) := by
  classical
  let a := s.filter fun x => j ≤ D x
  calc
    a.card * 2^j = ∑ _x ∈ a, (2:ℕ)^j := by simp
    _ ≤ ∑ x ∈ a, 2^(D x) := Finset.sum_le_sum fun x hx =>
      Nat.pow_le_pow_right (by decide) (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)

theorem totalSupportWeight {α : Type*} (S : Finset α) :
    ∑ T ∈ S.powerset, T.card = S.card * 2^(S.card-1) := by
  rw [Finset.sum_powerset_apply_card (fun j : ℕ => j)]
  simpa [nsmul_eq_mul, Nat.mul_comm] using Nat.sum_range_mul_choose S.card

theorem divisorSumCap {α : Type*} [DecidableEq α] (S : Finset α)
    (t : ℕ) (v : Finset α → ℕ)
    (bound : ∀ T ∈ S.powerset.erase ∅, (2*t)*v T + 1 ≤ T.card) :
    (2*t)*(∑ T ∈ S.powerset.erase ∅, v T) + (S.powerset.erase ∅).card ≤
      S.card * 2^(S.card-1) := by
  calc
    _ = ∑ T ∈ S.powerset.erase ∅, ((2*t)*v T+1) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ T ∈ S.powerset.erase ∅, T.card := Finset.sum_le_sum bound
    _ ≤ ∑ T ∈ S.powerset, T.card := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := totalSupportWeight S

/-- The upper estimate on the count of nonzero polynomials vanishing on j fixed points. -/
theorem rootFraction {q : ℝ} (hq : 1 ≤ q) (t j : ℕ) (hj : j ≤ t) :
    (q ^ (t-j) - 1) * q ^ j ≤ q ^ t - 1 := by
  have hpow : q^(t-j) * q^j = q^t := by rw [← pow_add, Nat.sub_add_cancel hj]
  have h1 : 1 ≤ q^j := one_le_pow₀ hq
  nlinarith

/-- Binomial averaging over zero positions with a finite bound on each intersection. -/
theorem binomialEnvelope (L : ℕ) (w : ℕ → ℝ) (M a b : ℝ)
    (hb : 0 ≤ b) (h : ∀ j ≤ L, w j ≤ M * a^j) :
    (∑ j ∈ range (L+1), w j * b^(L-j) * (L.choose j : ℝ)) ≤ M*(a+b)^L := by
  rw [add_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have le := h j (by simpa [Nat.lt_succ_iff] using mem_range.mp hj)
  have ht : 0 ≤ b^(L-j) * (L.choose j : ℝ) := by positivity
  calc
    _ = w j * (b^(L-j) * (L.choose j : ℝ)) := by ring
    _ ≤ (M*a^j) * (b^(L-j) * (L.choose j : ℝ)) := mul_le_mul_of_nonneg_right le ht
    _ = _ := by ring

theorem traceProbability {q : ℝ} (hq : 1 < q) :
    (q/2-1)/(q-1) + (1-(q/2-1)/(q-1))/q = 1/2 := by
  field_simp [ne_of_gt (lt_trans zero_lt_one hq), ne_of_gt (sub_pos.mpr hq)]
  ring

/-- The discrete collision inequality for a random coefficient subspace hitting
    the nonzero annihilators. M is the number of choices containing any one vector. -/
theorem projectionHits {Ω V : Type*} [DecidableEq V] (choices : Finset Ω)
    (ann : Finset V) (members : Ω → Finset V) (M : ℕ)
    (usage : ∀ v ∈ ann, (choices.filter fun c => v ∈ members c).card ≤ M) :
    (choices.filter fun c => (ann ∩ members c).Nonempty).card ≤ ann.card*M := by
  classical
  calc
    _ = ∑ c ∈ choices, (if (ann ∩ members c).Nonempty then 1 else 0 : ℕ) := by simp
    _ ≤ ∑ c ∈ choices, ∑ v ∈ ann, (if v ∈ members c then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro c _
      rw [Finset.sum_boole]
      split_ifs with h
      · obtain ⟨v,hv⟩ := h
        exact Finset.card_pos.mpr ⟨v,mem_filter.mpr (mem_inter.mp hv)⟩
      · exact Nat.zero_le _
    _ = ∑ v ∈ ann, (choices.filter fun c => v ∈ members c).card := by
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ _v ∈ ann, M := Finset.sum_le_sum usage
    _ = _ := by simp

/-- Counting the extra squarefree-degree coefficient of a single derivative row. -/
theorem rowMonomial {α : Type*} [DecidableEq α] (A S P : Finset α) :
    (S ⊆ A ∧ A \ S ⊆ P) ↔
      ∃ B ⊆ P, Disjoint S B ∧ S ∪ B = A := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨A \ S, h', Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h⟩
  · rintro ⟨B, h, _, rfl⟩
    exact ⟨Finset.subset_union_left, (by grind : (S ∪ B) \ S ⊆ B).trans h⟩

/-- A derivative row fixes exactly the coordinates outside its support block. -/
theorem blockRow {α : Type*} [DecidableEq α] (A S P : Finset α) :
    (S ⊆ A ∧ A \ S ⊆ P) ↔ (A \ P = S \ P ∧ S ∩ P ⊆ A ∩ P) := by
  constructor
  · rintro ⟨sa, missing⟩
    constructor
    · ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨ha,hp⟩
        exact ⟨by by_contra hs; exact hp (missing (Finset.mem_sdiff.mpr ⟨ha,hs⟩)), hp⟩
      · exact fun ⟨hs,hp⟩ => ⟨sa hs,hp⟩
    · exact Finset.inter_subset_inter_right sa
  · rintro ⟨outside,inside⟩
    constructor
    · intro x hx
      by_cases h : x ∈ P
      · exact (Finset.mem_inter.mp (inside (Finset.mem_inter.mpr ⟨hx,h⟩))).1
      · exact (Finset.mem_sdiff.mp (outside ▸ (Finset.mem_sdiff.mpr ⟨hx,h⟩))).1
    · intro x hx
      obtain ⟨ha,hs⟩ := Finset.mem_sdiff.mp hx
      by_contra hp
      exact hs (Finset.mem_sdiff.mp (outside ▸ (show x ∈ A \ P from Finset.mem_sdiff.mpr ⟨ha,hp⟩))).1

/-- With the two factors in separate variable blocks the quotient tensor has product rank. -/
theorem quotientTensorRank {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (A : Submodule K V) (B : Submodule K W) :
    Module.finrank K (LinearMap.range (TensorProduct.map A.mkQ B.mkQ)) =
      Module.finrank K (V ⧸ A) * Module.finrank K (W ⧸ B) := by
  rw [LinearMap.range_eq_top.mpr (TensorProduct.map_surjective A.mkQ_surjective B.mkQ_surjective)]
  simp

theorem independentBlockQuotient {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (A : Submodule K V) (B : Submodule K W) :
    Module.finrank K ((TensorProduct K V W) ⧸
      (LinearMap.range (TensorProduct.map A.subtype (LinearMap.id : W →ₗ[K] W)) ⊔
       LinearMap.range (TensorProduct.map (LinearMap.id : V →ₗ[K] V) B.subtype))) =
      Module.finrank K (V ⧸ A) * Module.finrank K (W ⧸ B) := by
  rw [← (TensorProduct.quotientTensorQuotientEquiv A B).finrank_eq]
  simp

/-- Convolution of the degree pieces after taking two independent block quotients. -/
theorem blockHilbertCoefficient {K : Type*} [Field K] (d : ℕ) (V W : ℕ → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, FiniteDimensional K (W i)]
    (p q : Polynomial ℕ) (hp : ∀ i, Module.finrank K (V i) = p.coeff i)
    (hq : ∀ i, Module.finrank K (W i) = q.coeff i) :
    Module.finrank K ((i : ↥(Finset.HasAntidiagonal.antidiagonal d)) →
      TensorProduct K (V i.1.1) (W i.1.2)) = (p*q).coeff d := by
  classical
  rw [Module.finrank_pi_fintype, Polynomial.coeff_mul]
  simp only [Module.finrank_tensorProduct, hp, hq]
  exact Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal d)
    (fun z : ℕ × ℕ => p.coeff z.1 * q.coeff z.2)

theorem quarticOverlap (a b c : ℕ) :
    (a+b+c).choose 2 = a.choose 2 + b.choose 2 + c.choose 2 + a*b + a*c + b*c := by
  have pair (x y : ℕ) : (x+y).choose 2 = x.choose 2 + y.choose 2 + x*y := by
    induction y with
    | zero => simp
    | succ y ih =>
      simp only [Nat.add_succ, Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_succ, ih]
      change x + y + (x.choose 2 + y.choose 2 + x * y) =
        x.choose 2 + (y + y.choose 2) + (x * y + x)
      omega
  rw [pair, pair]
  ring
end RoundSixCounting

#print axioms RoundSixCounting.incidence
#print axioms RoundSixCounting.twoKernels
#print axioms RoundSixCounting.rankTail
#print axioms RoundSixCounting.totalSupportWeight
#print axioms RoundSixCounting.divisorSumCap
#print axioms RoundSixCounting.rootFraction
#print axioms RoundSixCounting.binomialEnvelope
#print axioms RoundSixCounting.traceProbability
#print axioms RoundSixCounting.projectionHits
#print axioms RoundSixCounting.rowMonomial
#print axioms RoundSixCounting.blockRow
#print axioms RoundSixCounting.quotientTensorRank
#print axioms RoundSixCounting.independentBlockQuotient
#print axioms RoundSixCounting.blockHilbertCoefficient
#print axioms RoundSixCounting.quarticOverlap
