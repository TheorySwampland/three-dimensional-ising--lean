module

public import UniqueCFT.Conformal.Radial.Mirror
public import UniqueCFT.Conformal.Radial.Identify
public import UniqueCFT.Field.Coupling.RigidLaw
import Mathlib.Tactic.Ring

/-! Two exceptional points can be moved into the time-zero plane by
one rigid reflection. Plane deletion then identifies the field maps
from test functions supported away from both points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem mirror_equal_length {y z : Point 2} (he : sqLength y = sqLength z) :
    (mirror (y-z)).motion y = z := by
  by_cases h : y = z
  · subst z
    simp
  have hp := sqLength_pos (sub_ne_zero.mpr h)
  have hh : 2 * (y ⬝ᵥ (y-z)) = sqLength (y-z) := by
    simp only [sqLength,sub_dotProduct,dotProduct_sub,dotProduct_comm z y]
    change y ⬝ᵥ y = z ⬝ᵥ z at he
    rw [he]
    ring
  rw [mirror_apply,hh,div_self hp.ne',one_smul,sub_sub_cancel]

theorem move_to_plane (y : Point 2) : ∃ u, (mirror u).motion y 0 = 0 := by
  let z : Point 2 := ![0,radius y,0]
  have hz : sqLength z = sqLength y := by
    simp [sqLength,z,dotProduct,Fin.sum_univ_succ]
    simpa [sqLength,dotProduct,Fin.sum_univ_succ,sq] using radius_sq y
  exact ⟨y-z,by rw [mirror_equal_length hz.symm]; rfl⟩

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {φ ψ : TemperedField → TemperedField} {y : Point 2}

theorem eq_of_two (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (hq : MeasurePreserving ψ μ.toMeasure μ.toMeasure)
    (h : ∀ f : RealTest, Kelvin.Good f → y ∉ tsupport ⇑f →
      ∀ᵐ ω ∂μ.toMeasure, φ ω f = ψ ω f) : φ =ᵐ[μ.toMeasure] ψ := by
  obtain ⟨u,hu⟩ := move_to_plane y
  let M := mirror u
  have hm : M.sample ∘ φ =ᵐ[μ.toMeasure] M.sample ∘ ψ := by
    refine eq_of_plane_free hμ ((M.preserving hμ).comp hp) ((M.preserving hμ).comp hq) ?_
    intro f hf hx
    have he : tsupport ⇑(M.pull f) = M.motion ⁻¹' tsupport ⇑f := by
      rw [show ⇑(M.pull f) = ⇑f ∘ ⇑M.motion from funext (M.pull_apply f),
        tsupport_comp_eq_preimage]
    have hz : (0 : Point 2) ∉ tsupport ⇑(M.pull f) := by
      rw [he]
      exact fun hn => hx (M.motion 0) hn (by simp [M])
    have hy : y ∉ tsupport ⇑(M.pull f) := by
      rw [he]
      exact fun hn => hx (M.motion y) hn hu
    exact h (M.pull f) ⟨M.pull_compact hf,hz⟩ hy
  exact hm.mono fun _ he => M.sample.injective he

end UniqueCFT.Radial
end
