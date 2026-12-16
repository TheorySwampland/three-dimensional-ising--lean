module

public import UniqueCFT.Observation.TilingBlock
public import UniqueCFT.Observation.LayerData

/-! Applying cellwise bounds to an actual dyadic layer. The number of
cells in each class follows from the physical tiling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

/-- It suffices to control the actual replacement on the layer and the
corrected contributions in the two geometric classes. -/
theorem controlled_cellLayer {s : Scale} {B d : ℝ} {N M k : ℕ}
    {test : ℝ → Cell → Prop} {f : Index → Cell} (hN : s.N = N) (hM : s.M = M)
    (hB : 960 ≤ B)
    (hr : ∀ z ∈ layer N k, s.ControlledReplacement B d (f z))
    (ho : ∀ z ∈ ordinary N M k, test 1 (f z))
    (he : ∀ z ∈ exceptional N M k, test 0 (f z)) :
    s.ControlledLayer B d test (cellLayer N M k f) := by
  obtain ⟨ha, hb⟩ := cellLayer_counts N M k f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hN]
    exact ha.trans (by gcongr)
  · rw [hN, hM]
    exact hb.trans (by gcongr)
  · exact (block_forall (ordinary N M k) f
      (fun c => s.ControlledReplacement B d c ∧ test 1 c)).mpr
      (fun z hz => ⟨hr z (ordinary_subset N M k hz), ho z hz⟩)
  · exact (block_forall (exceptional N M k) f
      (fun c => s.ControlledReplacement B d c ∧ test 0 c)).mpr
      (fun z hz => ⟨hr z (exceptional_subset N M k hz), he z hz⟩)

end UniqueCFT.Observation.Tiling
end
