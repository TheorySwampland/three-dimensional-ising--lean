module

public import UniqueCFT.Model.RowScale
public import UniqueCFT.Model.Ray
public import UniqueCFT.Model.Line
public import UniqueCFT.Lattice.Planar.Tests

/-! A common family of shrinking steps for disk contact and the marked
ray cut. The final straight arm can have fixed unit length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Wedge Geometry.Pulse Entropy Entropy.Pulse Entropy.PulseWord.Algebra
open Entropy.Sweep Modular.Inclusion Modular.Table Filter MeasureTheory Set
open scoped Topology

namespace Entropy.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {v : Vacuum G.vacuum}
    {R z : ℝ}

structure SharedRows (G : Ground H) (v : Vacuum G.vacuum) (R z : ℝ) : Prop where
  radius : 0 < R
  rail : RailSchedule G.net G.vacuum R
  motion : Nonempty (RailMotion G.net G.vacuum R)
  scales : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ n : ℕ, 0 < n → Nonempty (RowScale rail v (SharedRows.shoulder n)
      (SharedRows.velocity R n) (-z + e n))

namespace SharedRows

theorem tiles (d : SharedRows G v R z) : Tile.Rows G v R z := by
  obtain ⟨e, he, hs⟩ := d.scales
  refine ⟨d.motion, d.rail, R/8, div_pos d.radius (by norm_num), le_rfl, fun n => ?_⟩
  refine Tile.Series.of_sequence (mean_limit R) he (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0] with i hi
  exact (hs i hi).map fun p => p.level _ _

theorem row (d : SharedRows G v R z)
    (hm : ∀ n : ℕ, 0 < n → ∀ i, Nonempty
      (CompactTests G.net (constantArm R 1 (mean (shoulder n) (velocity R n)) i))) :
    ∃ q : Row G.net G.vacuum (netContact G.vacuum (planeNet G.net) R) R 1 z, q.Tests := by
  obtain ⟨e, he, hs⟩ := d.scales
  apply row_of_families zero_lt_one he
  filter_upwards [eventually_gt_atTop 0] with i hi
  exact ⟨_, _, (hs i hi).map (fun p => p.family), hm i hi⟩

end SharedRows
end Entropy.Pulse

namespace GNS

open Entropy.Planar Spectrum Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem completed_mean_tests {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 0 < n) (i : Bool) :
    Nonempty (CompactTests (completedGround hμ hR).net
      (constantArm r 1 (mean (SharedRows.shoulder n) (SharedRows.velocity r n)) i)) := by
  let D := canonical (ν := ν) hμ
  apply D.mean_tests (ν := ν) (S := (completedKinematics hμ hR).system) hμ
    (Wick.orientedPlane hμ hR) _ (completed_covariant hμ hR) (completedGround hμ hR).locality
    hr zero_le_one (SharedRows.subluminal hr hn) (SharedRows.shoulder_pos n).le
    ((SharedRows.shoulder_lt hn).le.trans (by norm_num)) i
  intro z t _
  change (completedGround hμ hR).net.alg _ = _
  rw [completed_disk hμ hR (plane_locality hμ hR), physicalPlane_eq hμ hR D,
    Function.comp_apply, D.openNet_eq isOpen_ball]

theorem completed_rows
    (hs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      SharedRows (completedGround hμ hR) (vacuum_information R) r
        (bandRate (vacuum R) (completedGround hμ hR).net (2*r))) :
    HasRows (vacuum R) (completedGround hμ hR).net ∧
      ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
        Tile.Rows (completedGround hμ hR) (vacuum_information R) r
          (bandRate (vacuum R) (completedGround hμ hR).net (2*r)) := by
  exact ⟨hs.mono (fun _ d => ⟨1, d.row (completed_mean_tests hμ hR d.radius)⟩),
    hs.mono (fun _ d => d.tiles)⟩

end GNS
end UniqueCFT
end
