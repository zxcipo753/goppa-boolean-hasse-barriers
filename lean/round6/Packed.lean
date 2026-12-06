import Mathlib

namespace RoundSixPacked
open Finset
open scoped BigOperators

def bit (x j : ℕ) : ZMod 2 := if x.testBit j then 1 else 0

theorem bitXor (x y j : ℕ) : bit (x ^^^ y) j = bit x j + bit y j := by
  simp only [bit, Nat.testBit_xor]
  cases x.testBit j <;> cases y.testBit j <;> decide

def xorSum : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 ^^^ xorSum n (fun i => f i.succ)

theorem bitSum (n : ℕ) (f : Fin n → ℕ) (j : ℕ) :
    bit (xorSum n f) j = ∑ i, bit (f i) j := by
  induction n with
  | zero => simp [xorSum, bit]
  | succ n ih => rw [xorSum, bitXor, ih, Fin.sum_univ_succ]

def packedProduct {r : ℕ} (a : ℕ) (B : Fin r → ℕ) : ℕ :=
  xorSum r fun i => if a.testBit i then B i else 0

def unpack {m : ℕ} (n : ℕ) (a : Fin m → ℕ) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => bit (a i) j

theorem unpackProduct {m r n : ℕ} (a : Fin m → ℕ) (b : Fin r → ℕ) :
    unpack n (fun i => packedProduct (a i) b) = unpack r a * unpack n b := by
  ext i j
  change bit (xorSum r _) j = _
  rw [bitSum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : (a i).testBit l <;> simp [h, unpack, bit]

/-- A packed factorization both ways establishes equality of row spaces.
    The pivot submatrix of the smaller matrix provides the rank lower bound. -/
theorem rankByRows {m n r : ℕ} (a : Fin m → ℕ) (b : Fin m → ℕ) (c l : Fin r → ℕ)
    (piv : Fin r → Fin n) (up : ∀ i, packedProduct (b i) c = a i)
    (low : ∀ i, packedProduct (l i) a = c i)
    (unit : ∀ i j : Fin r, (c i).testBit (piv j) = decide (i=j)) :
    (unpack n a).rank = r := by
  have u : unpack n a = unpack r b * unpack n c := by
    rw [← unpackProduct]
    exact congrArg (unpack n) (funext up).symm
  have v : unpack n c = unpack m l * unpack n a := by
    rw [← unpackProduct]
    exact congrArg (unpack n) (funext low).symm
  have eye : (unpack n c).submatrix id piv = 1 := by
    ext i j
    simp [Matrix.submatrix, unpack, bit, unit, Matrix.one_apply]
  apply le_antisymm
  · rw [u]
    exact (Matrix.rank_mul_le_left _ _).trans (unpack r b).rank_le_width
  · calc
      r = (1 : Matrix (Fin r) (Fin r) (ZMod 2)).rank := by simp
      _ = ((unpack n c).submatrix id piv).rank := congrArg Matrix.rank eye.symm
      _ ≤ (unpack n c).rank := Matrix.rank_submatrix_le _ _ _
      _ ≤ (unpack n a).rank := by rw [v]; exact Matrix.rank_mul_le_right _ _

end RoundSixPacked

#print axioms RoundSixPacked.bitXor
#print axioms RoundSixPacked.bitSum
#print axioms RoundSixPacked.unpackProduct
#print axioms RoundSixPacked.rankByRows
