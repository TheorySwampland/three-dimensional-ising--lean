module

public import StressTensor.IsingIII.Tilt.Branch.Seed
public import StressTensor.IsingIII.Tilt.Continue.Main
import OSReconstruction.SCV.IdentityTheorem

/-! An equal-time cluster admits one holomorphic candidate in a convex
complex neighborhood. A slightly tilted starting point provides a
complex open set of equality inside the ordered tube. Connectedness
then gives the whole intersection, without a common axis for all orders. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open OPE.Buffered.Tube (point branchValue chamber Compatible chamber_open chamber_convex
  chamber_wick branchValue_holomorphic reorder_differentiable)

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ} {n : ℕ} {l : Fin n → Λ}
    {v : Circle}
variable {π : Equiv.Perm (Fin n)} {X : Config 2 n}

theorem branch_of_inward (hr : J.Represents W) (hs : JointSpectralSupport W)
    (hc : Covariant J) (l : Fin n → Λ) {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ t : ℝ, 0 < t → t < δ → wickRotate (rotate v t ∘ X) ∈ chamber π) :
    ∃ (U : Set (ComplexConfig 2 n)) (F : ComplexConfig 2 n → ℂ),
      IsOpen U ∧ Convex ℝ U ∧ wickRotate X ∈ U ∧ DifferentiableOn ℂ F U ∧
        Set.EqOn F (branchValue W l π) (U ∩ chamber π) := by
  obtain ⟨A, hp, hf⟩ := hc v
  obtain ⟨s, ha⟩ := exists_action hf (l ∘ π)
  obtain ⟨r, hr₀, hg⟩ := shifted_analytic W s v
  obtain ⟨θ, hθ, hθ'⟩ := exists_between (lt_min hδ hr₀)
  obtain ⟨hd, hr'⟩ := lt_min_iff.mp hθ'
  let w := (θ : ℂ) * Complex.I
  let G := fun z (Z : ComplexConfig 2 n) => shifted W s v z (Z ∘ π)
  let B := move (n := n) v
  let D := B w ⁻¹' chamber π
  have ho : IsOpen D := (chamber_open π).preimage (move_spatial v w).continuous
  have hx : wickRotate X ∈ D := by
    change move v ((θ : ℂ) * Complex.I) (wickRotate X) ∈ chamber π
    rw [vertical]
    exact ht θ hθ hd
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho _ hx
  let U := Metric.ball (wickRotate X) ε
  have hv : Convex ℝ U := convex_ball _ _
  have hb : DifferentiableOn ℂ (G w) U :=
    (shifted_spatial W s v w).comp (reorder_differentiable π).differentiableOn
      (fun _ hz => hsub hz)
  refine ⟨U, G w, Metric.isOpen_ball, hv, Metric.mem_ball_self hε, hb, ?_⟩
  obtain ⟨Z, hZ, hpath⟩ := arc_seed hθ hd ht (Metric.ball_mem_nhds _ hε)
  have he : branchValue W l π =ᶠ[𝓝 Z] G w := by
    refine continue_segment (chamber_open π) (move_continuous v) hθ hr'
      (F := branchValue W l π) (G := G) ?_ ?_ hZ.2 hpath
    · exact fun z Y hz hy => hg z (Y ∘ π) hz hy
    exact fun Y hY => ha.real hr hs hp (Y ∘ π) hY
  exact identity_theorem_product (Metric.isOpen_ball.inter (chamber_open π))
    ⟨⟨Z, hZ⟩, (hv.inter (chamber_convex π)).isPreconnected⟩
    (hb.mono Set.inter_subset_left) ((branchValue_holomorphic W l π).mono Set.inter_subset_right)
    hZ he.symm

end StressTensor.IsingIII.Tilt
end
