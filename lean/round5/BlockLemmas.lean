import Std

namespace HoldOut

/-- On the chart x_i = 1 the transverse degree is d - exponent_i. -/
theorem coordinateMultiplicity (u a : Nat) (ha : a ≤ u + 1) :
    u ≤ u + 1 - a ↔ a ≤ 1 := by
  omega

/-- If g kills the kernel of a nonzero binary linear functional f, then g = c f.
    Only the additive identities needed in the proof are assumed. -/
theorem proportionalOnBlock {V : Type} (add : V → V → V) (f g : V → Bool)
    (fadd : ∀ x y, f (add x y) = Bool.xor (f x) (f y))
    (gadd : ∀ x y, g (add x y) = Bool.xor (g x) (g y))
    (z : V) (hz : f z = true)
    (kills : ∀ x, f x = false → g x = false) :
    ∃ c : Bool, ∀ x, g x = (c && f x) := by
  refine ⟨g z, ?_⟩
  intro x
  cases hx : f x with
  | false => simpa using kills x hx
  | true =>
    have h : f (add x z) = false := by rw [fadd, hx, hz]; decide
    have h' := kills (add x z) h
    rw [gadd] at h'
    cases h₁ : g x <;> cases h₂ : g z <;> simp_all

/-- Mixed block degrees (2,1,0) and (2,0,1) eliminate the two radial coefficients;
    a (1,1,1) test then eliminates the last one. -/
theorem mixedEuler (a b c : Bool)
    (h : Bool.xor (Bool.xor a b) c = false) (hb : b = false) (hc : c = false) :
    a = false := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The possible weight-three relations are parametrized by two free bits. -/
theorem weightThree (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = false ↔ c = Bool.xor a b := by
  cases a <;> cases b <;> cases c <;> decide

def sumOn {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: tail => f x + sumOn tail f

private theorem sumZero {α : Type} (xs : List α) :
    sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [sumOn, ih]

private theorem sumAdd {α : Type} (xs : List α) (f g : α → Nat) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumOn, ih]; omega

private theorem swapSums {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumOn xs (fun x => sumOn ys (f x)) =
      sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumOn, sumZero]
  | cons x xs ih =>
    change sumOn ys (f x) + sumOn xs (fun a => sumOn ys (f a)) =
      sumOn ys (fun y => f x y + sumOn xs (fun a => f a y))
    rw [ih, sumAdd]

private theorem sumLower {α : Type} (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ xs, b ≤ f x) : xs.length * b ≤ sumOn xs f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    have h₁ := h x (List.mem_cons_self ..)
    have h₂ := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    simp only [List.length_cons, Nat.succ_mul, sumOn]
    omega

private theorem sumUpperOne {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ 1) : sumOn xs f ≤ xs.length := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    have h₁ := h x (List.mem_cons_self ..)
    have h₂ := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    simp only [List.length_cons, sumOn]
    omega

/-- Sum incidences off the target coordinate in both orders. Each factor uses at
    least b sites and each site can belong to at most one factor. -/
theorem supportBudget {α β : Type} (factors : List α) (sites : List β)
    (incidence : α → β → Nat) (b : Nat)
    (row : ∀ a ∈ factors, b ≤ sumOn sites (incidence a))
    (col : ∀ x ∈ sites, sumOn factors (fun a => incidence a x) ≤ 1) :
    factors.length * b ≤ sites.length := by
  calc
    _ ≤ sumOn factors (fun a => sumOn sites (incidence a)) := sumLower _ _ _ row
    _ = sumOn sites (fun x => sumOn factors (fun a => incidence a x)) := swapSums .. 
    _ ≤ sites.length := sumUpperOne _ _ col

end HoldOut

#print axioms HoldOut.coordinateMultiplicity
#print axioms HoldOut.proportionalOnBlock
#print axioms HoldOut.mixedEuler
#print axioms HoldOut.weightThree
#print axioms HoldOut.supportBudget
