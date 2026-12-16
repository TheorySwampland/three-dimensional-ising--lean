module

public import UniqueCFT.Conformal.WardTime
public import UniqueCFT.Conformal.WardSymmetry
import Mathlib.Data.Fin.Tuple.Sort

/-! A single ordering of the time coordinates suffices for a moment kernel.
Relabelling preserves both the kernel and the derivative along a relabelled
displacement, and has no effect on the scalar part of the Ward equation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology ContDiff

variable {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ} {n : ℕ}

/-- Ward's equation tested in the open chamber of increasing times.
All temporal origins are allowed. -/
def OrderedTimeWardIdentity (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ (n : ℕ) (x : Config 2 n), StrictMono (fun i => x i 0) →
    fderiv ℝ (K n) x (fun i => wardVector (Pi.single 0 1) (x i)) +
      (2 * Δ * ∑ i, x i 0) * K n x = 0

/-- Derivative form of the permutation symmetry of separated moments. -/
theorem fderiv_kernel_relabel (hK : RepresentsSeparatedMoments μ K)
    {x : Config 2 n} (hx : Function.Injective x) (v : Config 2 n) (σ : Equiv.Perm (Fin n)) :
    fderiv ℝ (K n) (x ∘ σ) (v ∘ σ) = fderiv ℝ (K n) x v := by
  have hs : ContDiffOn ℝ ∞ (K n) {y | Function.Injective y} := by
    obtain ⟨_, _, hk⟩ := hK
    exact (hk n).1
  have hline : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hl : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using hl.tendsto 0
  apply (hasDerivAt_separated_line (hx.comp σ.injective) (v ∘ σ) hs).unique
  apply (hasDerivAt_separated_line hx v hs).congr_of_eventuallyEq
  filter_upwards [hline ((isOpen_distinct_config n).mem_nhds hx)] with t ht
  exact kernel_relabel hK (x := x + t • v) ht σ

/-- At one fixed order the time identity on increasing configurations
determines it on every configuration with pairwise distinct times. -/
theorem time_ward_of_ordered (hK : RepresentsSeparatedMoments μ K)
    (ho : ∀ x : Config 2 n, StrictMono (fun i => x i 0) →
      fderiv ℝ (K n) x (fun i => wardVector (Pi.single 0 1) (x i)) +
        (2 * Δ * ∑ i, x i 0) * K n x = 0)
    (x : Config 2 n) (hx : Function.Injective (fun i => x i 0)) :
    fderiv ℝ (K n) x (fun i => wardVector (Pi.single 0 1) (x i)) +
      (2 * Δ * ∑ i, x i 0) * K n x = 0 := by
  let σ := Tuple.sort (fun i => x i 0)
  have hσ : StrictMono (fun i => (x ∘ σ) i 0) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hx.comp σ.injective)
  have hi : Function.Injective x := fun i j he => hx (congrFun he 0)
  rw [← kernel_relabel hK hi σ, ← fderiv_kernel_relabel hK hi _ σ,
    ← Equiv.sum_comp σ (fun i => x i 0)]
  exact ho (x ∘ σ) hσ

theorem OrderedTimeWardIdentity.time_ward_identity (h : OrderedTimeWardIdentity Δ K)
    (hK : RepresentsSeparatedMoments μ K) : TimeWardIdentity Δ K :=
  fun n => time_ward_of_ordered hK (h n)

/-- The order, time ties and direction can all be removed for a
similarity-covariant moment kernel of a random field. -/
theorem OrderedTimeWardIdentity.ward_identity (h : OrderedTimeWardIdentity Δ K)
    (hK : RepresentsSeparatedMoments μ K) (hsim : SimilarityCovariant Δ K) :
    WardIdentity Δ K := by
  apply (h.time_ward_identity hK).ward_identity _ hsim
  obtain ⟨_, _, hk⟩ := hK
  exact fun n => (hk n).1

end UniqueCFT
end
