import Packed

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

namespace one
def a : Fin 58 → ℕ := get #[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 28, 32, 32, 32, 32, 448, 3584, 32768, 32768, 32768, 32768, 458752, 3670016, 234881024, 19599986688, 2420117504, 4874379844, 34144836, 9748759688, 68289672, 136612147, 17452503040, 272633856, 545333316, 1090666632, 19331551232, 2151682048, 4303888900, 8607777800, 17184067584, 19595792384, 2415923200, 4865401408, 9730802816, 17448308736, 19327356928, 19599982592, 2420113408, 4874371072, 9748742144, 17452498944, 19331547136, 19595788288]
def b : Fin 58 → ℕ := get #[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 4, 8, 8, 8, 8, 16, 32, 512, 512, 512, 512, 1024, 2048, 229376, 19140672, 2363456, 4759680, 32768, 9519360, 65536, 134719, 17043520, 266304, 532608, 1065216, 18878528, 2101312, 4202624, 8405248, 16781376, 19136576, 2359360, 4751488, 9502976, 17039424, 18874432, 19140608, 2363392, 4759552, 9519104, 17043456, 18878464, 19136512]
def c : Fin 25 → ℕ := get #[1, 2, 28, 32, 448, 3584, 4096, 8772, 17544, 32768, 458752, 3670016, 4194304, 8978436, 17956872, 34144836, 68289672, 135988940, 268435456, 537395716, 1074791432, 2147483648, 4295032900, 8590065800, 17179869184]
def l : Fin 25 → ℕ := get #[128, 2048, 32768, 65536, 1048576, 2097152, 36354213806080, 145414707740672, 290838005415936, 4194304, 67108864, 134217728, 35184908959744, 140739635838976, 281483566645248, 4294967296, 17179869184, 21743271936, 1100048498688, 4404488962048, 8821862825984, 69256347648, 281320357888, 575525617664, 1610612736]
def piv (i : Fin 25) : Fin 35 := ⟨get #[0, 1, 4, 5, 8, 11, 12, 13, 14, 15, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] i % 35, Nat.mod_lt _ (by decide)⟩

theorem quarticRank : (jets 121).rank = 25 := by
  have up : ∀ i, packedProduct (b i) c = a i := by decide
  have low : ∀ i, packedProduct (l i) a = c i := by decide
  have unit : ∀ i j, (c i).testBit (piv j) = decide (i=j) := by decide
  have data : ∀ i j, (a i).testBit j.val = hasseEntry 121 i j := by decide
  have actual : jets 121 = unpack 35 a := by
    ext i j
    simp only [jets, unpack, bit, data]
  rw [actual]
  exact rankByRows a b c l piv up low unit
end one

namespace two
def a : Fin 58 → ℕ := get #[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 28, 32, 32, 32, 32, 448, 3584, 32768, 32768, 32768, 32768, 458752, 3670016, 234881024, 12868, 4676, 8772, 580, 19899, 1195, 2355, 12356, 4164, 8260, 16793, 12804, 4612, 8708, 19482, 12292, 12864, 4672, 8768, 19872, 12352, 12800, 24474353664, 2454257664, 4874371072, 9885351936, 17997824000, 23635427328, 24461180928]
def b : Fin 58 → ℕ := get #[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 12, 16, 16, 16, 16, 96, 896, 8192, 8192, 8192, 8192, 16384, 32768, 131072, 3236, 1188, 2212, 164, 4955, 275, 603, 3108, 1060, 2084, 4169, 3204, 1156, 2180, 4874, 3076, 3232, 1184, 2208, 4944, 3104, 3200, 6094848, 524288, 1376256, 2285568, 4521984, 5832704, 6029312]
def c : Fin 23 → ℕ := get #[1, 2, 4, 24, 32, 64, 384, 512, 1160, 2184, 4096, 8192, 16384, 32768, 458752, 3670016, 13172736, 234881024, 838926336, 2454257664, 4567662592, 9714597888, 17214013440]
def l : Fin 23 → ℕ := get #[128, 2048, 1171989200896, 1171989233664, 65536, 1100048498688, 1100049547264, 69256347648, 17179936896, 86438381696, 2684354560, 1610612736, 12351277184, 4194304, 67108864, 134217728, 121597189939003392, 268435456, 74309393851613184, 4503599627370496, 42784196460019712, 18014398983438336, 15762598695796736]
def piv (i : Fin 23) : Fin 35 := ⟨get #[0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 23, 27, 29, 31, 32, 33, 34] i % 35, Nat.mod_lt _ (by decide)⟩

theorem quarticRank : (jets 59).rank = 23 := by
  have up : ∀ i, packedProduct (b i) c = a i := by decide
  have low : ∀ i, packedProduct (l i) a = c i := by decide
  have unit : ∀ i j, (c i).testBit (piv j) = decide (i=j) := by decide
  have data : ∀ i j, (a i).testBit j.val = hasseEntry 59 i j := by decide
  have actual : jets 59 = unpack 35 a := by
    ext i j
    simp only [jets, unpack, bit, data]
  rw [actual]
  exact rankByRows a b c l piv up low unit
end two

end RoundSixQuartic

#print axioms RoundSixQuartic.sizes
#print axioms RoundSixQuartic.one.quarticRank
#print axioms RoundSixQuartic.two.quarticRank
