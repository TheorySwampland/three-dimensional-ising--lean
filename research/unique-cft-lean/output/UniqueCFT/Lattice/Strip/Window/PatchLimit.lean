module

public import UniqueCFT.Lattice.Strip.Window.Retained
public import UniqueCFT.Lattice.Strip.Window.Radial
import Mathlib.Tactic.Positivity

/-! Combining the two likelihoods in the physical resampling estimate.
The only density limits are on single samples. Joint convergence of
their bounded square-root correction follows on the common coupling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood

namespace Realization

set_option synthInstance.maxSize 512

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Realization P ν μ E)
    (s : ∀ n, Patch ((L.buffer n).volume \ (P n).first))
    (t : ∀ n, Patch ((L.buffer n).volume \ (P n).second))
    {u v : α → ℝ} {C D : ℝ}

def leftRatio (n : ℕ) (ω : α) := (s n).ratio ν (observations L.copies n ω).1

def rightRatio (n : ℕ) (ω : α) := (t n).ratio ν (observations L.copies n ω).2

theorem patchFactor_bound
    (hs : Bounded (planeLaw ν) (fun n => (s n).sites) (fun n => (s n).outer) C)
    (ht : Bounded (planeLaw ν) (fun n => (t n).sites) (fun n => (t n).outer) D) :
    ∀ᶠ n in atTop, ∀ ω, |L.patchFactor s t n ω| ≤ Real.sqrt (C * D) := by
  filter_upwards [hs, ht] with n hn hm
  intro ω
  rw [L.patchFactor_eq, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  have h₁ (x) : ((s n).ratio ν x)⁻¹ ≤ C := by
    rw [inv_le_iff_one_le_mul₀ ((s n).ratio_pos ν x)]
    simpa only [Patch.ratio, mul_comm] using (hn (s n).ring x).1
  have h₂ (x) : ((t n).ratio ν x)⁻¹ ≤ D := by
    rw [inv_le_iff_one_le_mul₀ ((t n).ratio_pos ν x)]
    simpa only [Patch.ratio, mul_comm] using (hm (t n).ring x).1
  exact mul_le_mul (h₁ _) (h₂ _) (inv_nonneg.mpr ((t n).ratio_pos ν _).le)
    ((inv_nonneg.mpr ((s n).ratio_pos ν (fun _ => false)).le).trans (h₁ _))

theorem patchFactor_limit (hs : TendstoInMeasure μ (L.leftRatio s) atTop u)
    (ht : TendstoInMeasure μ (L.rightRatio t) atTop v)
    (hu : ∀ᵐ ω ∂μ, 0 < u ω) (hv : ∀ᵐ ω ∂μ, 0 < v ω) :
    TendstoInMeasure μ (L.patchFactor s t) atTop (fun ω => Real.sqrt ((u ω)⁻¹ * (v ω)⁻¹)) := by
  have h₁ (n) : Measurable (L.leftRatio s n) :=
    (measurable_ratio (planeLaw ν) (s n).sites (s n).ring (s n).outer).comp
      (observations_law L.copies n).measurable.fst
  have h₂ (n) : Measurable (L.rightRatio t n) :=
    (measurable_ratio (planeLaw ν) (t n).sites (t n).ring (t n).outer).comp
      (observations_law L.copies n).measurable.snd
  exact (correction_limit hs ht hu hv (fun n =>
    ((h₁ n).inv.mul (h₂ n).inv).sqrt.aestronglyMeasurable)).congr_left
      (fun n => .of_forall fun ω => (L.patchFactor_eq s t n ω).symm)

theorem approximates_of_ratio
    (hb : Bounded (planeLaw ν) (fun n => (s n).sites) (fun n => (s n).outer) C)
    (hc : Bounded (planeLaw ν) (fun n => (t n).sites) (fun n => (t n).outer) D)
    (hs : TendstoInMeasure μ (L.leftRatio s) atTop u)
    (ht : TendstoInMeasure μ (L.rightRatio t) atTop v)
    (hu : ∀ᵐ ω ∂μ, 0 < u ω) (hv : ∀ᵐ ω ∂μ, 0 < v ω)
    {Q : Submodule ℝ E} [Q.HasOrthogonalProjection] {M : E →L[ℝ] E}
    (hg : GermLimit L.embed Q (fun n => recordSpace μ (L.measurable_unchanged s t n)))
    (hM : ∀ a, L.embed (M a) =ᵐ[μ] fun ω => Real.sqrt ((u ω)⁻¹ * (v ω)⁻¹) * L.embed a ω) :
    L.Approximates (fun n => (L.buffer n).resample (s n) (t n) ν)
      (M.comp (Q.starProjection.comp M)) :=
  L.approximates_resample s t (Real.sqrt_nonneg _)
    ((L.patchFactor_bound s t hb hc).mono fun _ hn => .of_forall hn)
    (L.patchFactor_limit s t hs ht hu hv) (L.patchSpace_limit s t hg) hM

end Realization

end UniqueCFT.StripWindow
end
