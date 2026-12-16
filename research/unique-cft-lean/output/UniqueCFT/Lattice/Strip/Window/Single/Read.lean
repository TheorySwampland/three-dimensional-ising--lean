module

public import UniqueCFT.Lattice.Strip.Window.Single.Prediction
public import UniqueCFT.Lattice.Strip.Window.Single.Insertion
public import UniqueCFT.Lattice.Strip.Window.GermReadBounded
public import UniqueCFT.Lattice.Strip.Window.GermReadMeasure
public import UniqueCFT.Lattice.Strip.Window.OddsGerm
public import UniqueCFT.Lattice.Strip.Window.CoreAction

/-! Each bounded real reading of the limiting local field admits
diagonal matrix approximants on the actual local lattice block. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open Coupling (law localGerm localGerm_le_globalGerm)
open Likelihood (sample sample_law)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)
    (u : Planar.Patch) {f : TemperedField → ℝ}
    (hf : Measurable[localGerm u.window] f) (hb : ∀ᵐ x ∂μ.toMeasure, |f x| ≤ 1)

def reading : Plane μ →L[ℝ] Plane μ :=
  multiply (hf.mono (localGerm_le_globalGerm _) le_rfl) ⟨1, hb⟩

theorem reading_ae (x : Plane μ) :
    (reading u hf hb x).val =ᵐ[μ.toMeasure] fun z => f z * x.val z :=
  multiply_ae (hf.mono (localGerm_le_globalGerm _) le_rfl) ⟨1, hb⟩ x

theorem reading_approximation
    (hu : ∀ᶠ n in atTop, u.windowSites r.limit.1 n ⊆ S n) :
    ∃ g : ∀ n, Pattern (S n) → ℝ, (∀ n i, |g n i| ≤ 1) ∧
      Approximates r hs hV (fun n => Matrix.diagonal (g n)) (reading u hf hb) := by
  obtain ⟨g, hg, ht⟩ := Germ.bounded_field_read r
    (Germ.limit_of_spin r (u.window_germ r)) hu hf hb
  let D := fun n => draw ν (sample_law r n) (V n)
  let F := fun n (x : Pattern (V n)) (_ : Unit) => g n (Mutual.subsetSplit (hs n) x).1
  have hu' : StrongAction (StrongApproximation (coupling r hs hV).compare)
      (fun n => Fiber.actExterior (Pattern (V n \ S n)) (Matrix.diagonal (g n)))
      (reading u hf hb) := by
    apply strong_of_action r hs hV (fun n => Update.diagonal_norm_le (hg n))
    intro w z hw
    have hb' := multiply_embed (hf.mono (localGerm_le_globalGerm _) le_rfl) ⟨1, hb⟩ z
    have hlim := lift_mul_of_measure D (fun n x _ => w n x) F
      (fun n _ _ => hg n _) hw ht hb'
    refine hlim.congr fun n => ?_
    apply congrArg (D n).lift
    funext x y
    exact (Update.scalar_diagonal (chart ν (hs n)) (g n) (fun z _ => w n z) x ()).symm
  refine ⟨g, hg, hu', adjoint_action (coupling r hs hV) hu' ?_⟩
  intro n
  rw [← MatrixRepresentation.transpose, Matrix.diagonal_transpose]

theorem identity_approximation :
    Approximates r hs hV (fun _ => 1) (ContinuousLinearMap.id ℝ (Plane μ)) := by
  have he n : Fiber.actExterior (Pattern (V n \ S n))
      (1 : Matrix (Pattern (S n)) (Pattern (S n)) ℝ) = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    simp [Fiber.actExterior_apply, Matrix.one_apply]
  have hh : StrongAction (StrongApproximation (coupling r hs hV).compare)
      (fun n => Fiber.actExterior (Pattern (V n \ S n))
        (1 : Matrix (Pattern (S n)) (Pattern (S n)) ℝ)) (ContinuousLinearMap.id ℝ (Plane μ)) := by
    refine ⟨⟨1, fun n => ?_⟩, ?_⟩
    · rw [he]
      exact ContinuousLinearMap.norm_id_le
    · intro w z hw
      simpa only [he, ContinuousLinearMap.id_apply] using hw
  refine ⟨hh, adjoint_action (coupling r hs hV) hh ?_⟩
  intro n
  rw [← MatrixRepresentation.transpose, Matrix.transpose_one]

end Single

end UniqueCFT.StripWindow
end
