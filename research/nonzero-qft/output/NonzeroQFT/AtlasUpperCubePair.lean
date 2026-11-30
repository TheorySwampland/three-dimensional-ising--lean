module

public import NonzeroQFT.TorusBoxConditionalAtlas
public import NonzeroQFT.TorusBoxFreePair
public import NonzeroQFT.AtlasUpperCubeLimit
public import Code.FrontierA.IsingDyadicGreenGrid

/-! The physical free pair used in susceptibility is bounded by Atlas's periodic pair. -/

public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open StatMech.FrontierA

/-- Embedding the centered box into a larger torus preserves all internal nearest-neighbor
bonds. Ferromagnetic comparison then bounds its free two-point kernel, including the
origin term, by the same finite periodic correlation used in the Green estimate. -/
theorem freeBoxPairKernel_le_isingTorusTwoPoint {β : ℝ} (hβ : 0 ≤ β) (n k : ℕ)
    (hside : 2 * (n + 1) < isingDyadicSide k) {x : Site} (hx : x ∈ box n) :
    freeBoxPairKernel β n x ≤ isingTorusTwoPoint (d := 3) β 0 (torusBoxMap k x) := by
  have hzero : (0 : Site) ∈ box n := by
    simp [box, Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)]
  have hroom : 2 * n < 2 ^ (k + 2) := by
    change 2 * (n + 1) < 2 ^ (k + 2) at hside
    omega
  have he := boxExpectation_free_pair_le_torusBoxTwoPoint hβ hroom hzero hx
  rw [freeBoxPairKernel_eq_boxExpectation, isingTorusTwoPoint_eq_torusBoxTwoPoint]
  have hmap : torusBoxMap k 0 = 0 := by
    ext i
    change ((0 : ℤ) : ZMod (2 ^ (k + 2))) = 0
    exact Int.cast_zero
  rwa [hmap] at he

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
