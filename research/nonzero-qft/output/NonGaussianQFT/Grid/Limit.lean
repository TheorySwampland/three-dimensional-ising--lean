module

public import NonGaussianQFT.Grid.Domain
public import NonGaussianQFT.Grid.LimitBox
public import NonGaussianQFT.Current.Ratio

/-! Monotone estimates for finite domains and the critical two-point limit
along any exhaustion of the lattice. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter
open scoped Topology

theorem Z_mono {A B : Finset Site} (hab : A ⊆ B) : Z A ≤ Z B := by
  rw [← Z_inside hab]
  exact (graph B).Z_mono (Finset.subset_univ _)

/-- Monotonicity of the deletion ratio can be checked in the single ambient
graph on the larger domain. The normalization is unchanged on restriction. -/
theorem Z_sdiff_ratio_antitone {S D D' : Finset Site} (hs : S ⊆ D) (hd : D ⊆ D') :
    Z (D' \ S) / Z D' ≤ Z (D \ S) / Z D := by
  have hs' : inside D' S ⊆ inside D' D := fun _ hx =>
    mem_inside.mpr (hs (mem_inside.mp hx))
  have hd' : inside D' D ⊆ inside D' D' := by rw [inside_self]; exact Finset.subset_univ _
  have h := (graph D').Z_sdiff_ratio_antitone hs' hd'
  have hdiff (T : Finset Site) : inside D' T \ inside D' S = inside D' (T \ S) := by
    ext x
    simp
  rw [hdiff, hdiff, Z_inside Finset.sdiff_subset, Z_inside (Finset.Subset.refl _),
    Z_inside (Finset.sdiff_subset.trans hd), Z_inside hd] at h
  exact h

/-- Every finite free domain is eventually contained in a free box. -/
theorem G_le_spinCorrelation (ν : CriticalState) (D : Finset Site) (x y : Site) :
    G D x y ≤ spinCorrelation ν (y - x) :=
  ge_of_tendsto (tendsto_G_box ν x y)
    ((eventually_subset_box D).mono fun _ h => G_mono h x y)

/-- Convergence over the directed set of all finite domains. A single
sufficiently large box gives the required lower bound on its entire tail. -/
theorem tendsto_G (ν : CriticalState) (x y : Site) :
    Tendsto (fun D => G D x y) atTop (𝓝 (spinCorrelation ν (y - x))) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨r, hr⟩ := ((tendsto_G_box ν x y).eventually_const_lt ha).exists
    exact (eventually_ge_atTop (box r)).mono fun _ h => hr.trans_le (G_mono h x y)
  · intro a ha
    exact Eventually.of_forall fun D => (G_le_spinCorrelation ν D x y).trans_lt ha

/-- The domains may vary nonmonotonically, provided each fixed finite subset
is eventually contained in them. -/
theorem tendsto_G_of_exhaustion (ν : CriticalState) {ι : Type*} {l : Filter ι}
    {D : ι → Finset Site} (hex : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ D i) (x y : Site) :
    Tendsto (fun i => G (D i) x y) l (𝓝 (spinCorrelation ν (y - x))) :=
  (tendsto_G ν x y).comp (tendsto_atTop.mpr hex)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
