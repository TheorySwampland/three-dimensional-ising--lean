module

public import NonGaussianQFT.Grid.Limit
public import NonzeroQFT.BalancedSusceptibility

/-! Working with genuine vertices of the free box. The fallback at the
origin is immaterial once the box contains the fixed observation sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter
open scoped Topology

def atSite (N : ℕ) (z : Site) : ↥(box N) :=
  if h : z ∈ box N then ⟨z,h⟩ else
    ⟨0,mem_box_iff_latticeRadius_le.mpr
      ((latticeRadius_eq_zero.mpr rfl).trans_le (Nat.zero_le _))⟩

variable {N : ℕ} {x y z : Site}

theorem atSite_val (hz : z ∈ box N) : (atSite N z).val = z := by
  simp only [atSite,dite_eq_left hz]

theorem atSite_corr_eq (hx : x ∈ box N) (hy : y ∈ box N) :
    (Grid.graph (box N)).corr Finset.univ (atSite N x) (atSite N y) =
      Grid.G (box N) x y := by
  rw [Grid.G_of_mem hx hy]
  simp only [atSite,dite_eq_left hx,dite_eq_left hy]

theorem atSite_corr_le (ν : CriticalState) (hx : x ∈ box N) (hy : y ∈ box N) :
    (Grid.graph (box N)).corr Finset.univ (atSite N x) (atSite N y) ≤
      spinCorrelation ν (y-x) :=
  (atSite_corr_eq hx hy).trans_le (Grid.G_le_spinCorrelation ν _ _ _)

theorem eventually_atSite (z : Site) : ∀ᶠ N : ℕ in atTop, z ∈ box N :=
  (eventually_ge_atTop (latticeRadius z)).mono fun _ h =>
    mem_box_iff_latticeRadius_le.mpr h

theorem tendsto_atSite_corr (ν : CriticalState) (x y : Site) :
    Tendsto (fun N => (Grid.graph (box N)).corr Finset.univ (atSite N x) (atSite N y))
      atTop (𝓝 (spinCorrelation ν (y-x))) := by
  apply (Grid.tendsto_G_box ν x y).congr'
  filter_upwards [eventually_atSite x,eventually_atSite y] with N hx hy
  exact (atSite_corr_eq hx hy).symm

end UniqueCFT.Fusion
end
