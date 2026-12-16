module

public import UniqueCFT.Observation.TilingEstimate
public import UniqueCFT.Observation.TilingGrid

/-! Create an observation table from actual grid data. The only numerical
estimates required of the cells concern the replacements and their test
covariances. Layer counts and reindexing are exact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

/-- Assign one scalar record to each physical cell. The covariance is
unscaled and the boundary term has already been divided by twice h. -/
def gridTable (N M K : ℕ) (covariance boundary : ℝ) (f : Position → Cell) : Table where
  covariance := covariance
  boundary := boundary
  core := cellLayer N M 0 (fun z => f (0, z))
  k := K
  outer i := cellLayer N M (i.val + 1) (fun z => f (i.val + 1, z))

/-- The sum over the full grid is exactly the sum of table contributions. -/
theorem gridTable_total (N M K : ℕ) (covariance boundary : ℝ) (f : Position → Cell) :
    let T := gridTable N M K covariance boundary f
    T.core.total + ∑ i, (T.outer i).total = ∑ p ∈ grid N K, (f p).raw := by
  simp only [gridTable, cellLayer_total, grid_sum]
  rfl

/-- Assemble the global error hypotheses from estimates indexed by physical
cells. Charges on an already revealed boundary strip may be set to zero. -/
theorem controlled_gridTable {s : Scale} {B ε F covariance boundary : ℝ}
    {N M K : ℕ} {f : Position → Cell}
    (hN : s.N = N) (hM : s.M = M) (hB : 960 ≤ B) (hL : layerRadius K = s.L)
    (hd : |F - covariance / (2 * s.h)| ≤
      4 * B ^ 2 * s.N ^ 8 * s.L ^ 2 * s.h ^ (1 - 2 * s.δ) + ε)
    (hb : |boundary| ≤ B * s.N ^ 4 * s.L ^ (1 - s.q) * s.h ^ (-s.δ) + ε)
    (ht : |covariance / (2 * s.h) - (boundary + ∑ p ∈ grid N K, (f p).raw)| ≤ ε)
    (hr : ∀ p ∈ grid N K, s.ControlledReplacement B (layerRadius (p.1 - 1)) (f p))
    (hco : ∀ z ∈ ordinary N M 0, s.ControlledCore B 1 (f (0, z)))
    (hce : ∀ z ∈ exceptional N M 0, s.ControlledCore B 0 (f (0, z)))
    (hao : ∀ i : Fin K, ∀ z ∈ ordinary N M (i.val + 1),
      s.ControlledOuter B 1 (layerRadius i.val) (f (i.val + 1, z)))
    (hae : ∀ i : Fin K, ∀ z ∈ exceptional N M (i.val + 1),
      s.ControlledOuter B 0 (layerRadius i.val) (f (i.val + 1, z))) :
    s.ControlledTable B ε F (gridTable N M K covariance boundary f) := by
  refine ⟨hL, hd, hb, ?_, ?_, ?_⟩
  · rw [← gridTable_total N M K covariance boundary f] at ht
    exact ht
  · refine controlled_cellLayer hN hM hB ?_ hco hce
    intro z hz
    simpa only [layerRadius, Nat.zero_sub, pow_zero] using
      hr (0, z) (mem_grid.mpr ⟨Nat.zero_le _, hz⟩)
  · intro i
    refine controlled_cellLayer hN hM hB ?_ (hao i) (hae i)
    exact fun z hz => hr (i.val + 1, z) (mem_grid.mpr ⟨i.isLt, hz⟩)

end UniqueCFT.Observation.Tiling
end
