module

public import UniqueCFT.Conformal.Cap.Vector
public import UniqueCFT.Conformal.Cap.Unitary
public import UniqueCFT.Conformal.Cap.Antiunitary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Time translations and wedge reflection of a completed diamond. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Diamond Diamond.Future
open Geometry.Wedge (conjugate mem_conjugate)
open Set

theorem reflection_region (T t : ℝ) (x : Point 2) :
    reflection x ∈ region T t ↔ x ∈ region (-T-t) t := by
  simp [region,openFutureCone,square_eq,Fin.sum_univ_two,reflection,time,Matrix.vecHead,Matrix.vecTail]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> constructor <;> constructor <;> linarith

theorem reflection_image (T t : ℝ) :
    Geometry.Wedge.reflect ⁻¹' (nullFrame '' region T t) = nullFrame '' region (-T-t) t := by
  ext p
  obtain ⟨x,rfl⟩ := nullFrame.surjective p
  rw [mem_preimage,← nullFrame_reflection,nullFrame.injective.mem_set_image,
    nullFrame.injective.mem_set_image,reflection_region]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem mirror_region (S : Set Geometry.Wedge.Point) :
    (wedgeConjugation R).image ((completedGround hμ hR).net.alg S) =
      (completedGround hμ hR).net.alg (Geometry.Wedge.reflect ⁻¹' S) := by
  rw [← completed_mirror hμ hR,completed_mirror_image]

theorem mirror_completed (T t : ℝ) :
    (wedgeConjugation R).image (completed hμ hR T t) = completed hμ hR (-T-t) t := by
  unfold completed completedRegion
  rw [mirror_region,reflection_image]

theorem mirror_centered (ρ : ℝ) :
    (wedgeConjugation R).image (completed hμ hR (-ρ) (2*ρ)) = completed hμ hR (-ρ) (2*ρ) := by
  rw [mirror_completed,show - -ρ - 2*ρ = -ρ by ring]

variable {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1)
    {A : GNS.space R →L[ℂ] GNS.space R} (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA in
theorem shift_represents (T : ℝ) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ∃ A' ∈ completed hμ hR (-ρ') (2*ρ'),
      shiftVector R T ((timeHeat R).T τ (A (GNS.vacuum R))) =
        (timeHeat R).T τ (A' (GNS.vacuum R)) := by
  let U := GNS.translationUnitary R ((-T) • time)
  have hv : U.symm (GNS.vacuum R) = GNS.vacuum R :=
    U.injective ((U.apply_symm_apply _).trans (GNS.translationUnitary_vacuum R _).symm)
  have he : U.conjStarAlgEquiv A ∈ conjugate U (completed hμ hR (-ρ) (2*ρ)) := by
    rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact hA
  unfold U at he
  rw [completed_time hμ hR] at he
  refine ⟨ρ + |T|,add_pos_of_pos_of_nonneg hρ (abs_nonneg _),U.conjStarAlgEquiv A,
    completed_inclusion hμ hR (by linarith only [le_abs_self T])
      (by linarith only [neg_le_abs T]) he,?_⟩
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hv]
  unfold U shiftVector
  rw [neg_smul,GNS.translationUnitary_neg]
  exact (heat_translation R time time_future hτ.1.le _ _).symm

end UniqueCFT.Cap
end
