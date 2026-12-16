module

public import UniqueCFT.Geometry.Wedge.Corner

/-! # Passing identities of modular motions to strong limits -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge.StrongLimit

open Filter

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U V W Z : ι → Motion H} {u v w z : Motion H} {l : Filter ι}

theorem inv (h : StrongLimit U l u) :
    StrongLimit (fun i => (U i)⁻¹) l u⁻¹ := by
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp (h (u⁻¹ x))).congr' ?_
  filter_upwards with i
  rw [← (U i).isometry.dist_eq ((U i)⁻¹ x), dist_comm]
  simp

theorem four [l.NeBot] (hu : StrongLimit U l u) (hv : StrongLimit V l v)
    (hw : StrongLimit W l w) (hz : StrongLimit Z l z)
    (he : ∀ᶠ i in l, U i * (V i)⁻¹ = W i * (Z i)⁻¹) :
    u * v⁻¹ = w * z⁻¹ := by
  apply (hu.mul hv.inv).unique
  intro x
  exact (hw.mul hz.inv x).congr' (he.mono fun i hi => congrArg (fun a : Motion H => a x) hi.symm)

end UniqueCFT.Geometry.Wedge.StrongLimit
end
