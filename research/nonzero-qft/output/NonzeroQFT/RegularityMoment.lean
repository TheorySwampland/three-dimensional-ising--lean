module

public import NonzeroQFT.HankelBump
import NonzeroQFT.HankelMirrorVolume
import NonzeroQFT.HankelSeparatedBall

/-! Joint moments of a fixed unit-mass profile translated to finitely many centers. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- The same radius-`ε` probe, translated to the individual insertion points. -/
def mollifiedMoment (μ : FieldLaw) {n : ℕ} (x : Config 2 n) (ε : ℝ) (hε : 0 < ε) : ℝ :=
  mixedMoment μ (fun j => shiftProbe (x j) (unitBumpTest 0 ε hε))

/-- Translation takes a unit bump to a unit bump of the same radius. -/
theorem IsUnitBumpAt.shift {f : RealTest} {x : Point 2} {r : ℝ}
    (hf : IsUnitBumpAt f x r) (w : Point 2) : IsUnitBumpAt (shiftProbe w f) (x + w) r :=
  ⟨fun _ => hf.nonneg _, (integral_shiftProbe w f).trans hf.mass,
    support_shiftProbe_subset_closedBall w hf.support⟩

/-- An isometric native reflection takes a unit bump to the reflected center. -/
theorem IsUnitBumpAt.reflect_of_isometry {m : FieldMirror} (hm : Isometry m.reflect)
    {f : RealTest} {x : Point 2} {r : ℝ} (hf : IsUnitBumpAt f x r) :
    IsUnitBumpAt (m.reflectTest f) (m.reflect x) r := by
  refine ⟨fun z => hf.nonneg (m.reflect z), (m.integral_reflectTest f).trans hf.mass, ?_⟩
  intro z hz
  have hd : dist (m.reflect z) x ≤ r := Metric.mem_closedBall.mp (hf.support hz)
  have he : dist (m.reflect z) x = dist z (m.reflect x) := by
    simpa only [m.reflect_involutive x] using hm.dist_eq z (m.reflect x)
  exact Metric.mem_closedBall.mpr (he ▸ hd)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
