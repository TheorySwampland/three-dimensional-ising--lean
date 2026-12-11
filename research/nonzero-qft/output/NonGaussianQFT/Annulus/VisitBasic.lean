module

public import NonGaussianQFT.Annulus.Mark
public import NonGaussianQFT.Grid.Source

/-! The avoidance-weighted source mass and its one- and two-site moments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark

open Grid

/-- Mass of source components avoiding the random marks. -/
def long (m : Mark) (x b : Site) : ℝ := sourceLimit x b m.keep

/-- Avoidance-weighted mass of components visiting one site. -/
def first (m : Mark) (x b y : Site) : ℝ :=
  sourceLimit x b (fun K => m.keep K * visits y K)

/-- Avoidance-weighted mass of components visiting both sites. -/
def second (m : Mark) (x b y z : Site) : ℝ :=
  sourceLimit x b (fun K => m.keep K * (visits y K * visits z K))

theorem localObs_keep (m : Mark) : LocalObs m.keep := by
  induction m with
  | fixed W => exact LocalObs.avoids W
  | mix p hp hp' a b ha hb => exact (ha.const_mul p).add (hb.const_mul (1 - p))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark
end
