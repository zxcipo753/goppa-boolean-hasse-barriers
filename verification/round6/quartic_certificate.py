"""Generate row combinations for the two 7-variable quartic examples. Lean checks every identity."""
from pathlib import Path

root = Path(__file__).resolve().parent
monomials = [x for x in range(128) if bin(x).count("1") == 4]
derivatives = [x for x in range(128) if bin(x).count("1") <= 2]


def certificates(p, q):
    rows = [sum(1 << j for j, term in enumerate(monomials)
                if s & term == s and ((term ^ s) & center) == (term ^ s))
            for center in (p, q) for s in derivatives]
    pivots = {}
    for i, row in enumerate(rows):
        word, origins = row, 1 << i
        for bit in sorted(pivots, reverse=True):
            if word >> bit & 1:
                v, w = pivots[bit]
                word ^= v
                origins ^= w
        if word:
            bit = word.bit_length()-1
            for j, (v, w) in list(pivots.items()):
                if v >> bit & 1:
                    pivots[j] = (v ^ word, w ^ origins)
            pivots[bit] = word, origins
    piv = sorted(pivots)
    coords = [sum(((x >> j) & 1) << i for i, j in enumerate(piv)) for x in rows]
    return rows, coords, [pivots[j][0] for j in piv], [pivots[j][1] for j in piv], piv


def nat_array(values):
    return "#[" + ", ".join(map(str, values)) + "]"


start = """import Packed

namespace RoundSixQuartic
open RoundSixPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def get {m : ℕ} (data : Array ℕ) (i : Fin m) : ℕ := data[i.val]?.getD 0

def weight7 (x : ℕ) : ℕ := ((List.range 7).filter fun i => x.testBit i).length
def terms : Array ℕ := ((List.range 128).filter fun a => weight7 a = 4).toArray
def derivs : Array ℕ := ((List.range 128).filter fun s => weight7 s ≤ 2).toArray

theorem sizes : terms.size = 35 ∧ derivs.size = 29 := by decide

-- These are the coefficients of the squarefree Hasse monomial rows at the two supports.
def hasseEntry (q : ℕ) (i : Fin 58) (j : Fin 35) : Bool :=
  let p := if i.val < 29 then 7 else q
  let a := get terms j
  let s := derivs[i.val % 29]?.getD 0
  (a &&& s) == s && ((a ^^^ s) &&& p) == (a ^^^ s)

def jets (q : ℕ) : Matrix (Fin 58) (Fin 35) (ZMod 2) :=
  fun i j => if hasseEntry q i j then 1 else 0

"""
out = [start]
for name, q in (("one", 121), ("two", 59)):
    rows, coords, reduced, origins, piv = certificates(7, q)
    r = len(piv)
    out.append(f"namespace {name}\n")
    for symbol, data, size in (("a",rows,58),("b",coords,58),("c",reduced,r),("l",origins,r)):
        out.append(f"def {symbol} : Fin {size} → ℕ := get {nat_array(data)}\n")
    out.append(f"def piv (i : Fin {r}) : Fin 35 := ⟨get {nat_array(piv)} i % 35, Nat.mod_lt _ (by decide)⟩\n")
    out.append(f"""
theorem quarticRank : (jets {q}).rank = {r} := by
  have up : ∀ i, packedProduct (b i) c = a i := by decide
  have low : ∀ i, packedProduct (l i) a = c i := by decide
  have unit : ∀ i j, (c i).testBit (piv j) = decide (i=j) := by decide
  have data : ∀ i j, (a i).testBit j.val = hasseEntry {q} i j := by decide
  have actual : jets {q} = unpack 35 a := by
    ext i j
    simp only [jets, unpack, bit, data]
  rw [actual]
  exact rankByRows a b c l piv up low unit
end {name}

""")
out.append("end RoundSixQuartic\n\n#print axioms RoundSixQuartic.sizes\n"
           "#print axioms RoundSixQuartic.one.quarticRank\n#print axioms RoundSixQuartic.two.quarticRank\n")
(root / "Quartic.lean").write_text("".join(out))
