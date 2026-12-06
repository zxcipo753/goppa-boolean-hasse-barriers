import Mathlib

namespace RoundSeven.Layers
open Finset
open scoped BigOperators

/-- Independent small subsets always fit into a single prescribed-size large subset. -/
theorem completion {α : Type*} [DecidableEq α] [Fintype α] {l d j : ℕ}
    (A : Fin l → Finset α) (h : ∀ i, (A i).card = d) (fit : l*d ≤ j)
    (hj : j ≤ Fintype.card α) : ∃ J : Finset α, J.card = j ∧ ∀ i, A i ⊆ J := by
  have le : (univ.biUnion A).card ≤ l*d := by
    calc
      _ ≤ ∑ i, (A i).card := card_biUnion_le
      _ = _ := by simp [h]
  obtain ⟨J, hJ, size⟩ := Finset.exists_superset_card_eq (le.trans fit) hj
  exact ⟨J, size, fun i x hx => hJ (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩)⟩

/-- Count the left marginal by group action, without assumptions on the choice of completion. -/
theorem orbitAverage {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (f : X → ℕ) (x : X) :
    (∑ g : G, f (g • x)) * Fintype.card X = Fintype.card G * ∑ y, f y := by
  classical
  have const (y : X) : (∑ g : G, f (g • y)) = ∑ g : G, f (g • x) := by
    obtain ⟨a,rfl⟩ := MulAction.exists_smul_eq G x y
    simpa only [Equiv.coe_mulRight, mul_smul] using Equiv.sum_comp (Equiv.mulRight a) (fun g : G => f (g • x))
  calc
    _ = ∑ y : X, ∑ g : G, f (g • y) := by simp [const, Nat.mul_comm]
    _ = ∑ g : G, ∑ y : X, f (g • y) := Finset.sum_comm
    _ = _ := by
      have v (g : G) : (∑ y : X, f (g • y)) = ∑ y, f y :=
        Equiv.sum_comp (MulAction.toPerm g) f
      simp [v]

/-- Averaging over re-labellings gives the independent-layer inequality in integers. -/
theorem independentLayers {G X Y : Type*} [Group G] [Fintype G]
    [Fintype X] [Fintype Y] [MulAction G X] [MulAction G Y]
    [MulAction.IsPretransitive G X] (l : ℕ) (finish : (Fin l → Y) → X)
    (D : Finset X) (A : Finset Y)
    (down : ∀ (g : G) (v : Fin l → Y), g • finish v ∈ D → ∀ i, g • v i ∈ A) :
    D.card * Fintype.card Y ^ l ≤ Fintype.card X * A.card ^ l := by
  classical
  let f : X → ℕ := fun x => if x ∈ D then 1 else 0
  let ok : (Fin l → Y) → ℕ := fun v => if ∀ i, v i ∈ A then 1 else 0
  have sf : (∑ x, f x) = D.card := by simp [f]
  have sok : (∑ v, ok v) = A.card ^ l := by
    have eq : (univ.filter (fun v : Fin l → Y => ∀ i, v i ∈ A)) =
        Fintype.piFinset (fun _ : Fin l => A) := by ext; simp
    simp [ok, Finset.sum_boole, eq]
  have rotated (g : G) : (∑ v : Fin l → Y, ok (fun i => g • v i)) = A.card^l := by
    let e : (Fin l → Y) ≃ (Fin l → Y) := Equiv.piCongrRight (fun _ => MulAction.toPerm g)
    exact (e.sum_comp ok).trans sok
  have bound : (∑ v : Fin l → Y, ∑ g : G, f (g • finish v)) ≤
      Fintype.card G * A.card^l := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ g : G, ∑ v : Fin l → Y, ok (fun i => g • v i) := by
        apply Finset.sum_le_sum
        intro g _
        apply Finset.sum_le_sum
        intro v _
        by_cases h : g • finish v ∈ D
        · simp [f,ok,h,down g v h]
        · simp [f,h]
      _ = _ := by simp [rotated]
  have scaled := Nat.mul_le_mul_right (Fintype.card X) bound
  rw [Finset.sum_mul] at scaled
  simp_rw [orbitAverage f, sf] at scaled
  have pos : 0 < Fintype.card G := Fintype.card_pos
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    (show Fintype.card G * (D.card * Fintype.card Y^l) ≤
          Fintype.card G * (Fintype.card X*A.card^l) from by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using scaled)
      |> (Nat.le_of_mul_le_mul_left · pos)

/-- Probability of a bad point after conditioning on an independent training draw. -/
theorem conditionalFailures {A X : Type*} (S : Finset A) (Q : Finset X)
    (bad : A → X → Prop) [∀ a, DecidablePred (bad a)] (cap : ℕ)
    (h : ∀ a ∈ S, (Q.filter (bad a)).card ≤ cap) :
    (∑ a ∈ S, (Q.filter (bad a)).card) ≤ S.card*cap := by
  exact (Finset.sum_le_sum h).trans_eq (by simp)

open scoped Pointwise

theorem subsetLayer {α : Type*} [Fintype α] [DecidableEq α] (l d j : ℕ)
    (fit : l*d ≤ j) (hj : j ≤ Fintype.card α) (D : Finset α → Prop) [DecidablePred D]
    (down : ∀ {S T : Finset α}, S ⊆ T → D T → D S) :
    (univ.filter (fun x : Set.powersetCard α j => D x.1)).card *
      Fintype.card (Set.powersetCard α d)^l ≤
    Fintype.card (Set.powersetCard α j) *
      (univ.filter (fun x : Set.powersetCard α d => D x.1)).card^l := by
  classical
  let : MulAction.IsPretransitive (Equiv.Perm α) (Set.powersetCard α j) :=
    Set.powersetCard.isPretransitive (α := α) (n := j)
  have ex (v : Fin l → Set.powersetCard α d) :
      ∃ J : Set.powersetCard α j, ∀ i, (v i).1 ⊆ J.1 := by
    obtain ⟨J,sz,sub⟩ := completion (fun i => (v i).1) (fun i => (v i).prop) fit hj
    exact ⟨⟨J,sz⟩,sub⟩
  let finish := fun v => (ex v).choose
  apply independentLayers (G := Equiv.Perm α) l finish
  intro g v hv i
  apply mem_filter.mpr
  refine ⟨mem_univ _,down ?_ (mem_filter.mp hv).2⟩
  exact Finset.smul_finset_subset_smul_finset ((ex v).choose_spec i)

end RoundSeven.Layers

#print axioms RoundSeven.Layers.completion
#print axioms RoundSeven.Layers.orbitAverage
#print axioms RoundSeven.Layers.independentLayers
#print axioms RoundSeven.Layers.conditionalFailures
#print axioms RoundSeven.Layers.subsetLayer
