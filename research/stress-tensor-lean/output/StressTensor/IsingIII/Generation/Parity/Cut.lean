module

public import StressTensor.IsingIII.Generation.Parity.Plane
public import StressTensor.IsingIII.PlanePair.Basic
import Mathlib.Tactic.Linarith

/-! The sharp magnetic trace and its symmetric truncations remain
odd under spin reversal. This gives exact anticommutation before
passing to any unbounded multiplication operator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Parity

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
open UniqueCFT.Diamond.Domain.Magnetic

attribute [local instance] Wick.plane_le
variable {p : NormalizationTest} {a : ℕ → ℝ}

section Trace

variable {η : FieldLaw} (hη : IsSubsequentialScalingLimit ν p a η)

theorem negate_vector (f : RealTest) :
    Radial.spinLp hη (Plane.vector hη f) = -Plane.vector hη f := by
  apply Lp.ext
  refine ((Radial.spinLp_ae hη _).trans
    ((Radial.neg_preserving hη).quasiMeasurePreserving.ae_eq_comp (Plane.vector_ae hη f))).trans ?_
  filter_upwards [Lp.coeFn_neg (Plane.vector hη f), Plane.vector_ae hη f] with ω h₁ h₂
  rw [h₁, Pi.neg_apply, h₂]
  rfl

theorem negate_limit {P : Plane.Profile} (D : P.Regular hη) (u : Plane.trials) :
    Radial.spinLp hη (P.limit hη u) = -P.limit hη u :=
  tendsto_nhds_unique_of_eventuallyEq
    (((Radial.spinLp hη).continuous.tendsto _).comp (D.converges u))
    (D.converges u).neg (Eventually.of_forall fun _ => negate_vector hη _)

theorem negate_limit_ae {P : Plane.Profile} (D : P.Regular hη) (u : Plane.trials) :
    ∀ᵐ ω ∂η.toMeasure, P.limit hη u (-ω) = -P.limit hη u ω := by
  have he := Radial.spinLp_ae hη (P.limit hη u)
  rw [negate_limit hη D u] at he
  exact he.symm.trans (Lp.coeFn_neg _)

end Trace

theorem truncate_neg (n : ℕ) (x : ℝ) : Plane.truncate n (-x) = -Plane.truncate n x := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold Plane.truncate
  rcases le_total x (-(n : ℝ)) with hx | hx
  · rw [min_eq_left (by linarith : (n : ℝ) ≤ -x),
      max_eq_right (by linarith : -(n : ℝ) ≤ n),
      max_eq_left ((min_le_right _ x).trans hx), neg_neg]
  rcases le_total x (n : ℝ) with hy | hy
  · rw [min_eq_right (by linarith : -x ≤ (n : ℝ)),
      max_eq_right (by linarith : -(n : ℝ) ≤ -x), min_eq_right hy, max_eq_right hx]
  rw [max_eq_left ((min_le_right _ (-x)).trans (by linarith : -x ≤ -(n : ℝ))),
    min_eq_left hy, max_eq_right (by linarith : -(n : ℝ) ≤ n)]

variable (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem cut_ae (u : Plane.trials) (n : ℕ) (x : GNS.space R) :
    (M.identification hμ (PlanePair.cut M hμ u n x)).val =ᵐ[(Probe.law μ p).toMeasure]
      fun ω => (Plane.truncate n (Plane.Profile.standard.limit hμ u ω) : ℂ) *
        (M.identification hμ x).val ω := by
  rw [PlanePair.cut_apply]
  exact (Plane.record (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials u)) n).op_ae _

/-- Each bounded sharp magnetic multiplier reverses parity. -/
theorem flip_cut (u : Plane.trials) (n : ℕ) (x : GNS.space R) :
    flip h (PlanePair.cut M hμ u n x) = -PlanePair.cut M hμ u n (flip h x) := by
  apply (M.identification hμ).injective
  rw [map_neg]
  apply Subtype.ext
  apply Lp.ext
  have he := (Radial.neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (cut_ae M hμ u n x)
  have hx := pull_ae hμ (M.identification hμ x).val
  have hy := pull_ae hμ (M.identification hμ (PlanePair.cut M hμ u n x)).val
  rw [← identification h M hμ x] at hx
  rw [← identification h M hμ] at hy
  refine hy.trans (he.trans ?_)
  filter_upwards [negate_limit_ae hμ (Wick.traceProfile hμ) u, hx,
    cut_ae M hμ u n (flip h x), Lp.coeFn_neg
      (M.identification hμ (PlanePair.cut M hμ u n (flip h x))).val] with ω h₁ h₂ h₃ h₄
  change (Plane.truncate n (Plane.Profile.standard.limit hμ u (-ω)) : ℂ) *
    (M.identification hμ x).val (-ω) =
      (-(M.identification hμ (PlanePair.cut M hμ u n (flip h x))).val :
        Lp ℂ 2 (Probe.law μ p).toMeasure) ω
  rw [h₁, truncate_neg, Complex.ofReal_neg, neg_mul, h₄, Pi.neg_apply, h₃, h₂]

theorem flip_timeCut (s : ℝ) (u : Plane.trials) (n : ℕ) (x : GNS.space R) :
    flip h (PlanePair.timeCut M hμ s u n x) = -PlanePair.timeCut M hμ s u n (flip h x) := by
  have hc (t : ℝ) (y : GNS.space R) :
      flip h ((Edge.clock R).U t y) = (Edge.clock R).U t (flip h y) :=
    flip_translation h (t • Diamond.time) y
  simp only [PlanePair.timeCut, mul_apply_eq_comp, hc, flip_cut, map_neg]

theorem flip_pair (u v : Plane.trials) (n m : ℕ) (x : GNS.space R) :
    flip h (PlanePair.cut M hμ u n (PlanePair.cut M hμ v m x)) =
      PlanePair.cut M hμ u n (PlanePair.cut M hμ v m (flip h x)) := by
  rw [flip_cut, flip_cut, map_neg, neg_neg]

end StressTensor.IsingIII.Generation.Parity
end
