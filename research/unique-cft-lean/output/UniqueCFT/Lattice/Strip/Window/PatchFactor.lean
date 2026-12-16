module

public import UniqueCFT.Lattice.Strip.Window.Likelihood
public import UniqueCFT.Lattice.Strip.Window.Mass
public import UniqueCFT.Lattice.Strip.Window.Resampling
import Mathlib.Tactic.Ring

/-! The two-copy correction on real samples is the geometric mean of
two inverse conditional likelihoods. All cylinder probabilities are
taken under the same full-support critical plane law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D

theorem positive_planeLaw (ν : CriticalState) : Likelihood.Positive (planeLaw ν) :=
  fun _ => planeLaw_weight_pos ν _

namespace Patch

variable {U V : Finset PlaneSite} (s : Patch (U \ V)) (ν : CriticalState)

def outer : Finset PlaneSite := (U \ s.sites) \ s.ring

theorem ring_subset : s.ring ⊆ U \ s.sites := by
  have hs := s.outside
  intro i hi
  grind

def ratio (x : PlaneSite → Bool) :=
  Likelihood.ratio (planeLaw ν) s.sites s.ring s.outer x

theorem ratio_pos (x : PlaneSite → Bool) : 0 < s.ratio ν x :=
  Likelihood.ratio_pos (positive_planeLaw ν) _ _ _ _

theorem inv_ratio (x : PlaneSite → Bool) :
    (s.ratio ν x)⁻¹ = s.prob ν (readPattern ((U \ V) \ s.sites) x) (readPattern s.sites x) *
      Entropy.weight (planeLaw ν) (readPattern (U \ s.sites) x) /
        Entropy.weight (planeLaw ν) (readPattern U x) := by
  rw [ratio, Likelihood.ratio, inv_div, outer, Finset.union_sdiff_of_subset s.ring_subset,
    Likelihood.given_eq_pinned (positive_planeLaw ν) s.sites s.ring, Likelihood.given,
    Finset.union_sdiff_of_subset s.subset_volume, div_div_eq_mul_div]
  rfl

end Patch

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p) (s : Patch (b.volume \ p.first))
    (t : Patch (b.volume \ p.second)) (ν : CriticalState)

theorem vacuum_pos (w : b.Boundary × b.Extra) (u : Pattern p.first × Pattern p.second) :
    0 < (b.model ν).vacuum w u := by
  simp only [model, TwoCopy.vacuum, Fiber.vector, PiLp.toLp_apply, Fiber.productAmplitude,
    PatternWeights.model, PatternWeights.amplitude_eq, patternAmplitude]
  exact mul_pos (Real.sqrt_pos.mpr (planeLaw_weight_pos ν _))
    (Real.sqrt_pos.mpr (planeLaw_weight_pos ν _))

theorem vacuum_mass (a z : Pattern b.volume) :
    let wu := (b.chart ν).e.symm (a, z)
    (b.model ν).vacuum wu.1 wu.2 ^ 2 =
      Entropy.weight (planeLaw ν) a * Entropy.weight (planeLaw ν) z := by
  have h := (b.chart ν).mass ((b.chart ν).e.symm (a, z)).1 ((b.chart ν).e.symm (a, z)).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply, Transfer.row_pair, Transfer.col_pair] at h
  exact h.symm

theorem correction_sq_read (x y : PlaneSite → Bool) :
    Update.correction (b.separatePatch s t) (b.patchProb s t ν) (b.chart ν)
      (readPattern b.volume x) (readPattern b.volume y) ^ 2 =
      (s.ratio ν x)⁻¹ * (t.ratio ν y)⁻¹ := by
  simp only [Update.correction, div_pow, mul_pow, Update.root, Update.scale_sq,
    Real.sq_sqrt (b.patchProb_pos s t ν _ _).le, retained_mass_read, vacuum_mass,
    separatePatch_read, Patch.inv_ratio, div_mul_div_comm]
  simp only [patchProb]
  ring

theorem correction_read (x y : PlaneSite → Bool) :
    Update.correction (b.separatePatch s t) (b.patchProb s t ν) (b.chart ν)
      (readPattern b.volume x) (readPattern b.volume y) =
      Real.sqrt ((s.ratio ν x)⁻¹ * (t.ratio ν y)⁻¹) := by
  rw [← b.correction_sq_read s t ν x y]
  exact (Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (b.vacuum_pos ν _ _).le)).symm

end Buffer

namespace Realization

set_option synthInstance.maxSize 512

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Realization P ν μ E)
    (s : ∀ n, Patch ((L.buffer n).volume \ (P n).first))
    (t : ∀ n, Patch ((L.buffer n).volume \ (P n).second))

theorem patchFactor_eq (n : ℕ) (ω : α) :
    L.patchFactor s t n ω =
      Real.sqrt (((s n).ratio ν (observations L.copies n ω).1)⁻¹ *
        ((t n).ratio ν (observations L.copies n ω).2)⁻¹) :=
  (L.buffer n).correction_read (s n) (t n) ν
    (observations L.copies n ω).1 (observations L.copies n ω).2

end Realization

end UniqueCFT.StripWindow
end
