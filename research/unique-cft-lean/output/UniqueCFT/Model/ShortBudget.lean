module

public import UniqueCFT.Model.RailSection
public import UniqueCFT.Model.DyadicBudget
public import UniqueCFT.Conformal.Pressure.Budget.Rectangle
public import UniqueCFT.Conformal.Pressure.Budget.Remote

/-! A physical upper rectangle for compact profile changes and its
application to the complete signed schedule. All openings use the
same lattice reconstruction, irrespective of the speed of a step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short
open Entropy Entropy.Pulse Entropy.Planar Entropy.PulseWord.Algebra Entropy.Pressure.Budget
open GNS.Spectrum Entropy.Pressure
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x r : ℝ} {R : WightmanFamily 2}

namespace GNS

variable {mesh : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R)
    (D : CutData (completedKinematics hμ hR).system)
    (ht : ThinControl (vacuum R) (planeNet (completedGround hμ hR).net))

include D ht

theorem completed_upper_rectangle {w : ℝ} {g f : Profile} (hg : Remote w g) (hf : Small w f) :
    let N := (completedGround hμ hR).net
    Nonempty (UpperRectangle (vacuum R)
      (oppositeCut N g) (oppositeCut N (g+f)) (N.alg (region g ∩ Short.outside w))
      (oppositeCut N 0) (oppositeCut N f) (N.alg (rest w))) := by
  let D₀ := canonical (ν := ν) hμ
  exact upper_rectangle (completedKinematics hμ hR) D (vacuum_information R)
    (completed_local hμ hR) ht (completed_horizontal hμ hR) (completed_rigid hμ hR)
    (D₀.propagates (ν := ν) hμ (Wick.orientedPlane hμ hR) (represented_disk hμ hR D₀)
      (completed_covariant hμ hR))
    (fun ho σ hs => completed_slice_tests hμ hR ho σ hs) hg hf

theorem completed_comparison (a : ℝ) :
    Pressure.Budget.Comparison (completedGround hμ hR) a := by
  apply Comparison.of_remote D
  exact fun hg hf => completed_upper_rectangle hμ hR D ht hg hf

end GNS

namespace BalancedTangent

variable (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2)

include hα ha

theorem comparison (a : ℝ) :
    Pressure.Budget.Comparison (completedGround h.field hR) a :=
  GNS.completed_comparison h.field hR (h.cuts hR hα ha) (h.thin_control hR hα ha) a

theorem short_budget (hr : 0 < r)
    (d : RailSchedule (completedGround h.field hR).net (GNS.vacuum R) r) :
    ∃ φ, Pulse.Short.Budget d (GNS.vacuum_information R) φ :=
  h.short_budget_of_comparison hR hα ha hr d (h.comparison hR hα ha (2*r))

end BalancedTangent
end UniqueCFT
end
