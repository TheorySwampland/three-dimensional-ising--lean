module

public import UniqueCFT.Conformal.Radial.ScalarLevel
public import UniqueCFT.Conformal.Radial.Essential
public import UniqueCFT.Analysis.Rigidity.Profile.Separation
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separated products of actual scalar primary states. Each insertion
uses a surrounding sphere, normalized by the degree-three power of its
radius. We keep the radii explicit until independence has been proved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {ι : Type*} [Fintype ι]

def primaryState (x : Point 2) (u : scalarLevel hμ hcf) (r : ℝ) : Ambient μ :=
  (r^3)⁻¹ • place hμ hcf.1 x r u.val.val.val

def integralProduct (f : ι → Ambient μ) : ℝ :=
  ∫ ω, ∏ i, f i ω ∂μ.toMeasure

def primaryProduct (x : Rigidity.Profile.Config ι) (u : ι → scalarLevel hμ hcf) (r : ι → ℝ) :
    ℝ := integralProduct (μ := μ) fun i => primaryState hμ hcf (Rigidity.Profile.place x i) (u i) (r i)

def AdmissibleRadii (x : Rigidity.Profile.Config ι) (r : ι → ℝ) : Prop :=
  ∀ i, 0 < r i ∧ ∀ j, i ≠ j →
    2*r i ≤ radius (Rigidity.Profile.place x i - Rigidity.Profile.place x j)

variable [DecidableEq ι] [Nontrivial ι]

def primaryValue (x : Rigidity.Profile.Config ι) (u : ι → scalarLevel hμ hcf) : ℝ :=
  primaryProduct hμ hcf x u (fun _ => (Rigidity.Profile.separation ι).val x / 8)

theorem radius_separation (x : Rigidity.Profile.Config ι) (i j : ι) (hi : i ≠ j) :
    (Rigidity.Profile.separation ι).val x ≤
      radius (Rigidity.Profile.place x i - Rigidity.Profile.place x j) := by
  have h := (Rigidity.Profile.le_separation_iff (x := x)).mp le_rfl i j hi
  rw [dist_eq_norm] at h
  exact h.trans (norm_le_euclidean_radius _)

theorem admissible_default {x : Rigidity.Profile.Config ι}
    (hx : x ∈ (Rigidity.Profile.separation ι).region) :
    AdmissibleRadii x (fun _ => (Rigidity.Profile.separation ι).val x / 8) := by
  have h : 0 < (Rigidity.Profile.separation ι).val x := hx
  refine fun i => ⟨by positivity,fun j hij => ?_⟩
  exact le_trans (by linarith) (radius_separation x i j hij)

end UniqueCFT.Radial
end
