import Mathlib

namespace RoundSix
open Finset
open scoped BigOperators

section VC
variable {α : Type*} [DecidableEq α]

/-- A shattered coordinate set supplies each unit vector in the projected uniform lift. -/
theorem liftUnit {Z : Finset (Finset α)} {S D : Finset α} {d : ℕ}
    (hs : Z.Shatters S) (hd : D ∈ S.powersetCard d) :
    ∃ p ∈ Z, ∀ A ∈ S.powersetCard d, (A ⊆ p ↔ A = D) := by
  obtain ⟨p, hp, hit⟩ := hs (mem_powersetCard.mp hd).1
  refine ⟨p, hp, ?_⟩
  intro A ha
  obtain ⟨hAS, hsize⟩ := mem_powersetCard.mp ha
  constructor
  · intro hAp
    have hAD : A ⊆ D := hit ▸ (show A ⊆ S ∩ p from subset_inter hAS hAp)
    exact eq_of_subset_of_card_le hAD (by rw [hsize, (mem_powersetCard.mp hd).2])
  · rintro rfl
    exact hit ▸ inter_subset_right

abbrev Layer (S : Finset α) (d : ℕ) := ↥(S.powersetCard d)

noncomputable def liftRow (S : Finset α) (d : ℕ) (p : Finset α) :
    Layer S d → ZMod 2 := fun a => if a.1 ⊆ p then 1 else 0

theorem shatteredSpan {Z : Finset (Finset α)} {S : Finset α} {d : ℕ}
    (hs : Z.Shatters S) (W : Submodule (ZMod 2) (Layer S d → ZMod 2))
    (rows : ∀ p ∈ Z, liftRow S d p ∈ W) :
    W = ⊤ := by
  classical
  apply top_unique
  intro v _
  have units (a : Layer S d) : Pi.single a (1 : ZMod 2) ∈ W := by
    obtain ⟨p,hp,ht⟩ := liftUnit hs a.2
    have he : liftRow S d p = Pi.single a 1 := by
      funext b
      by_cases eq : b = a
      · subst b
        simp [liftRow, (ht a.1 a.2).2 rfl]
      · have hn : ¬ b.1 ⊆ p := fun hb => eq (Subtype.ext ((ht b.1 b.2).1 hb))
        simp [liftRow,hn,Pi.single_eq_of_ne eq]
    exact he ▸ rows p hp
  have h : (∑ a, v a • Pi.single a (1 : ZMod 2)) ∈ W :=
    W.sum_mem fun a _ => W.smul_mem _ (units a)
  convert h using 1
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem shadowBound [Fintype α] (Z : Finset (Finset α)) (v : ℕ)
    (limit : ∀ S, Z.Shatters S → S.card ≤ v) :
    Z.card ≤ ∑ j ∈ Finset.Iic v, (Fintype.card α).choose j := by
  have hvc : Z.vcDim ≤ v := Finset.sup_le fun S h => limit S (mem_shatterer.mp h)
  exact (card_le_card_shatterer Z).trans (card_shatterer_le_sum_vcDim.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hvc)
      (fun _ _ _ => Nat.zero_le _)))

theorem liftDimension {Z : Finset (Finset α)} {S : Finset α} {d : ℕ}
    (hs : Z.Shatters S) (W : Submodule (ZMod 2) (Layer S d → ZMod 2))
    (rows : ∀ p ∈ Z, liftRow S d p ∈ W) :
    Module.finrank (ZMod 2) W = S.card.choose d := by
  rw [shatteredSpan hs W rows, finrank_top, Module.finrank_pi]
  change Fintype.card ↥(S.powersetCard d) = _
  rw [Fintype.card_coe, Finset.card_powersetCard]

theorem projectionLower [Fintype α] {Z : Finset (Finset α)} {S : Finset α} {d : ℕ}
    (hs : Z.Shatters S) (W : Submodule (ZMod 2) (Layer (univ : Finset α) d → ZMod 2))
    (rows : ∀ p ∈ Z, liftRow univ d p ∈ W) :
    S.card.choose d ≤ Module.finrank (ZMod 2) W := by
  classical
  let includeIndex (i : Layer S d) : Layer (univ : Finset α) d :=
    ⟨i.1, mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp i.2).2⟩⟩
  let proj : (Layer (univ : Finset α) d → ZMod 2) →ₗ[ZMod 2] (Layer S d → ZMod 2) :=
    { toFun := fun f i => f (includeIndex i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eq := liftDimension hs (W.map proj) (fun p hp => ⟨_, rows p hp, rfl⟩)
  rw [← eq]
  exact Submodule.finrank_map_le proj W

/-- Finite base-locus upper bound with an arbitrary subspace of row constraints. -/
theorem baseLocusBound [Fintype α] (Z : Finset (Finset α)) (v d : ℕ)
    (W : Submodule (ZMod 2) (Layer (univ : Finset α) d → ZMod 2))
    (rows : ∀ p ∈ Z, liftRow univ d p ∈ W)
    (small : Module.finrank (ZMod 2) W < (v+1).choose d) :
    Z.card ≤ ∑ j ∈ Finset.Iic v, (Fintype.card α).choose j := by
  apply shadowBound
  intro S hs
  by_contra! h
  exact (Nat.not_lt_of_ge ((Nat.choose_le_choose d h).trans (projectionLower hs W rows))) small

theorem finiteUniformGap :
    (131072-1)*(∑ j ∈ Finset.range 5, (32768:ℕ).choose j) = 6296056365700692598783 ∧
    (13312:ℕ).choose 6 = 7720366641882441490944 ∧
    6296056365700692598783 < (7720366641882441490944:ℕ) ∧
    6*(26215-1) > (131072-1:ℕ) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide

/-- Sum the base-locus counts over arbitrary training data; a held vector is
    uniform in the cube independently of a fixed training sample. -/
theorem conditionalBaseLocus {Ω : Type*} [Fintype α] (samples : Finset Ω) (v d : ℕ)
    (Z : Ω → Finset (Finset α))
    (W : Ω → Submodule (ZMod 2) (Layer (univ : Finset α) d → ZMod 2))
    (rows : ∀ c ∈ samples, ∀ p ∈ Z c, liftRow univ d p ∈ W c)
    (bounds : ∀ c ∈ samples, Module.finrank (ZMod 2) (W c) < (v+1).choose d) :
    (∑ c ∈ samples, (Z c).card) ≤
      samples.card * (∑ j ∈ Finset.Iic v, (Fintype.card α).choose j) := by
  simpa using Finset.sum_le_sum (s := samples)
    (fun c hc => baseLocusBound (Z c) v d (W c) (rows c hc) (bounds c hc))
end VC

section Det
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The rows outside s are copies of the same vector. -/
theorem repeatRows (s : Finset ι) (Y : Matrix ι ι R) (v : ι → R)
    (h : s.card + 1 < Fintype.card ι) :
    Matrix.det (s.piecewise Y (fun _ => v)) = 0 := by
  classical
  have hc : 1 < sᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hc
  exact Matrix.det_zero_of_row_eq hij (by
    simp [Finset.piecewise, Finset.mem_compl.mp hi, Finset.mem_compl.mp hj])

/-- Over any commutative coefficient ring, the determinant at a rank-one center
    plus a scalar times a general perturbation has the required factor. Taking
    the scalar to be a formal indeterminate gives the multivariate jet statement. -/
theorem determinantPower (z : R) (Y : Matrix ι ι R) (u v : ι → R) :
    z ^ (Fintype.card ι - 1) ∣
      Matrix.det ((fun i j => z * Y i j) + (fun i j => u i * v j) : Matrix ι ι R) := by
  classical
  change _ ∣ (Matrix.detRowAlternating.toMultilinearMap :
    MultilinearMap R (fun _ : ι => ι → R) R)
    ((fun i j => z * Y i j) + (fun i j => u i * v j))
  rw [MultilinearMap.map_add_univ]
  apply Finset.dvd_sum
  intro s _
  let A : Matrix ι ι R := s.piecewise Y (fun _ => v)
  let c : ι → R := fun i => if i ∈ s then z else u i
  have eq : (s.piecewise (fun i j => z * Y i j) (fun i j => u i * v j) : Matrix ι ι R) =
      (Matrix.diagonal c * A : Matrix ι ι R) := by
    funext i j
    rw [Matrix.diagonal_mul]
    by_cases h : i ∈ s <;> simp [A, c, Finset.piecewise, h]
  change _ ∣ Matrix.det _
  rw [eq, Matrix.det_mul, Matrix.det_diagonal]
  by_cases h : s.card + 1 < Fintype.card ι
  · rw [show A.det = 0 from repeatRows s Y v h, mul_zero]
    exact dvd_zero _
  · have hpow : z^(Fintype.card ι-1) ∣ z^s.card := pow_dvd_pow z (by omega)
    have hc : (∏ i, c i) = z^s.card * ∏ i ∈ sᶜ, u i := by
      rw [← Finset.prod_mul_prod_compl s c]
      simp [c,Finset.prod_ite_of_true,Finset.prod_ite_of_false]
    rw [hc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _

end Det

end RoundSix

#print axioms RoundSix.liftUnit
#print axioms RoundSix.shatteredSpan
#print axioms RoundSix.shadowBound
#print axioms RoundSix.liftDimension
#print axioms RoundSix.projectionLower
#print axioms RoundSix.baseLocusBound
#print axioms RoundSix.finiteUniformGap
#print axioms RoundSix.conditionalBaseLocus
#print axioms RoundSix.repeatRows
#print axioms RoundSix.determinantPower
