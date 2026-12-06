import Mathlib

namespace RoundSeven.Transfer
open Finset
open scoped BigOperators

abbrev Bit := ZMod 2
def zsign (b : Bit) : ℤ := if b = 0 then 1 else -1
noncomputable def sign (b : Bit) : ℝ := zsign b

theorem sign_add (x y : Bit) : sign (x+y) = sign x * sign y := by
  have h : ∀ x y : Bit, zsign (x+y) = zsign x * zsign y := by decide
  unfold sign
  exact_mod_cast h x y

theorem sign_sum {α : Type*} (s : Finset α) (v : α → Bit) :
    sign (∑ i ∈ s, v i) = ∏ i ∈ s, sign (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign,zsign]
  | insert a s ha ih => simp [ha,sign_add,ih]

theorem orthogonality {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Bit) :
    (∑ a : ι → Bit, ∏ i, sign (a i * v i)) =
      (if v=0 then (2:ℝ)^Fintype.card ι else 0) := by
  classical
  rw [← Fintype.prod_sum (fun i b => sign (b*v i))]
  have single (x : Bit) : (∑ b : Bit, sign (b*x)) = if x=0 then 2 else 0 := by
    have intEq : ∀ x : Bit, (∑ b : Bit, zsign (b*x)) = if x=0 then 2 else 0 := by decide
    unfold sign
    rw [← Int.cast_sum, intEq x]
    split_ifs <;> norm_num
  simp_rw [single]
  split_ifs with zero
  · simp [zero]
  · obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by simpa [funext_iff] using zero
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Factorization of an expectation over independently drawn columns. -/
theorem productAverage {ι H : Type*} [Fintype ι] [DecidableEq ι] [Fintype H] (mass : H → ℝ)
    (test : ι → H → ℝ) :
    (∑ h : ι → H, (∏ i, mass (h i))*(∏ i, test i (h i))) =
      ∏ i, ∑ b, mass b*test i b := by
  classical
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => mass b * test i b).symm

/-- A nonzero coefficient row forces at least w nonzero character arguments. -/
theorem supportOfTest {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]
    (Y : β → ι → Bit) (A : γ → β → Bit) (nonzero : A ≠ 0) (w : ℕ)
    (thick : ∀ b : β → Bit, b ≠ 0 →
      w ≤ (univ.filter (fun i => ∑ j, b j * Y j i ≠ 0)).card) :
    w ≤ (univ.filter (fun i => (fun a => ∑ j, A a j * Y j i) ≠ (0 : γ → Bit))).card := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, A a ≠ 0 := by
    by_contra! h
    exact nonzero (funext h)
  apply (thick (A a) ha).trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hm,hv⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hm,fun e => hv (congrFun e a)⟩

theorem biasedProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) (s : Finset ι)
    {ε : ℝ} {w : ℕ} (hε : 0 ≤ ε) (he : ε ≤ 1) (hw : w ≤ s.card)
    (hb : ∀ i ∈ s, |v i| ≤ ε) (hu : ∀ i, |v i| ≤ 1) :
    |∏ i, v i| ≤ ε^w := by
  classical
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i, (if i ∈ s then ε else 1) := by
      have single (i : ι) : |v i| ≤ (if i ∈ s then ε else 1) := by
        split_ifs with h
        · exact hb i h
        · exact hu i
      have all (T : Finset ι) : (∏ i ∈ T, |v i|) ≤ ∏ i ∈ T, (if i ∈ s then ε else 1) := by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          simp only [Finset.prod_insert ha]
          exact mul_le_mul (single a) ih (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
            ((abs_nonneg _).trans (single a))
      exact all univ
    _ = ε^s.card := by rw [Finset.prod_ite_mem_eq]; simp
    _ ≤ _ := pow_le_pow_of_le_one hε he hw

theorem fourierEnvelope {A : Type*} [Fintype A] [Zero A] (x : A → ℝ) {v : ℝ}
    (zero : x 0 = 1) (rest : ∀ a, a ≠ 0 → |x a| ≤ v) :
    (∑ a, x a) ≤ 1 + ((Fintype.card A : ℝ)-1)*v := by
  classical
  rw [← Finset.add_sum_erase univ x (mem_univ (0:A)), zero]
  apply add_le_add_right
  calc
    _ ≤ ∑ _a ∈ univ.erase (0:A), v := Finset.sum_le_sum fun a ha =>
      (le_abs_self _).trans (rest a (ne_of_mem_erase ha))
    _ = _ := by
      simp [card_erase_of_mem, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨(0:A)⟩)]

theorem badMass {Y : Type*} (bad : Finset Y) (thick : Y → Prop) [DecidablePred thick]
    (p : Y → ℝ) (cap thin : ℝ) (dom : ∀ y ∈ bad, thick y → p y ≤ cap)
    (exc : ∑ y ∈ bad.filter (fun y => ¬ thick y), p y ≤ thin) (hcap : 0 ≤ cap) :
    (∑ y ∈ bad, p y) ≤ thin + bad.card*cap := by
  rw [← Finset.sum_filter_add_sum_filter_not bad thick p]
  have good : (∑ y ∈ bad.filter thick, p y) ≤ bad.card*cap := by
    calc
      _ ≤ ∑ _y ∈ bad.filter thick, cap := Finset.sum_le_sum fun y hy =>
        dom y (mem_filter.mp hy).1 (mem_filter.mp hy).2
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le bad thick) hcap
  linarith

theorem lawSupport {C Y : Type*} [DecidableEq Y] (codes : Finset C) (rows : C → Finset Y)
    (cap : ℕ) (bound : ∀ c ∈ codes, (rows c).card ≤ cap) :
    (codes.biUnion rows).card ≤ codes.card*cap :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum bound).trans_eq (by simp))

/-- Fourier inversion for the entire zero-syndrome event under independent columns. -/
theorem fourierIdentity {ι H J : Type*} [Fintype ι] [DecidableEq ι] [Fintype H]
    [Fintype J] [DecidableEq J] (μ : H → ℝ) (v : ι → H → J → Bit) :
    (∑ h : ι → H, (∏ i, μ (h i)) *
      (if (fun j => ∑ i, v i (h i) j) = (0 : J → Bit)
       then (2:ℝ)^Fintype.card J else 0)) =
    ∑ a : J → Bit, ∏ i, ∑ b, μ b * ∏ j, sign (a j*v i b j) := by
  classical
  have char (h : ι → H) (a : J → Bit) :
      (∏ j, sign (a j * ∑ i, v i (h i) j)) = ∏ i, ∏ j, sign (a j*v i (h i) j) := by
    simp_rw [Finset.mul_sum,sign_sum]
    exact Finset.prod_comm
  have inv (h : ι → H) :=
    (orthogonality (fun j => ∑ i, v i (h i) j)).symm
  simp_rw [inv, char, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => productAverage μ (fun i b => ∏ j, sign (a j*v i b j)))

/-- A nonempty sum of iid uniform group elements has the exact uniform marginal. -/
theorem uniformRowSum {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [AddCommGroup C]
    (I : Finset ι) (hI : I.Nonempty) (f : C → ℕ) :
    (∑ v : ι → C, f (∑ j ∈ I, v j)) * Fintype.card C =
      Fintype.card (ι → C) * ∑ c, f c := by
  classical
  obtain ⟨j,hj⟩ := hI
  have translate (c : C) :
      (∑ v : ι → C, f ((∑ i ∈ I, v i)+c)) = ∑ v : ι → C, f (∑ i ∈ I, v i) := by
    let e := Equiv.addRight (Pi.single j c : ι → C)
    have key (v : ι → C) : (∑ i ∈ I, (e v) i) = (∑ i ∈ I, v i) + c := by
      change (∑ i ∈ I, (v i + (Pi.single j c : ι → C) i)) = _
      simp [Finset.sum_add_distrib,Pi.single_apply, hj]
    simpa only [key] using Equiv.sum_comp e (fun v : ι → C => f (∑ i ∈ I, v i))
  have shift (v : ι → C) : (∑ c, f ((∑ i ∈ I, v i)+c)) = ∑ c, f c :=
    Equiv.sum_comp (Equiv.addLeft (∑ i ∈ I, v i)) f
  calc
    _ = ∑ c : C, ∑ v : ι → C, f ((∑ i ∈ I, v i)+c) := by simp [translate, Nat.mul_comm]
    _ = ∑ v : ι → C, ∑ c : C, f ((∑ i ∈ I, v i)+c) := Finset.sum_comm
    _ = _ := by simp [shift]

end RoundSeven.Transfer

#print axioms RoundSeven.Transfer.sign_add
#print axioms RoundSeven.Transfer.sign_sum
#print axioms RoundSeven.Transfer.orthogonality
#print axioms RoundSeven.Transfer.productAverage
#print axioms RoundSeven.Transfer.supportOfTest
#print axioms RoundSeven.Transfer.biasedProduct
#print axioms RoundSeven.Transfer.fourierEnvelope
#print axioms RoundSeven.Transfer.badMass
#print axioms RoundSeven.Transfer.lawSupport
#print axioms RoundSeven.Transfer.fourierIdentity
#print axioms RoundSeven.Transfer.uniformRowSum
