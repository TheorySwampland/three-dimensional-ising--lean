module

public import UniqueCFT.Lattice.Collision.Bound

/-!
# Local form of the collision estimate

A conditional window estimate is sufficient even when distant portions
of the exterior arrays have large doses. The outside law is arbitrary.
The moment parameters may be changed independently of the geometric
and lattice constants.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision.Parameter

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Collision Overlap

universe u
variable {B : Type u} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] {ρ : Measure B} [IsProbabilityMeasure ρ]
    {D : Finset Site} {ν : CriticalState} {P C L l R ε H : ℝ} {N : ℕ}
    {a : ↥D → B} {μ : Measure (Point 2)} [IsFiniteMeasure μ]
    {v : Point 2 → ℝ} (p : Parameter.{u} ν P C L)
    (hl : 0 < l) (hδ : l ≤ p.δ)

/-- Allow the constants of the local experiment and the volume estimate
to be chosen after the integer geometry has been fixed. -/
theorem derivative_bound_of_windows (hcov : (p.geometry hl hδ).s.Covers ε N)
    (hR : p.J ≤ (p.geometry hl hδ).s.width N * R)
    (hf : Buffer a (evenSite R) v l R P) (hv : Velocity v H)
    {c K Q B₀ : ℝ} (hw : (p.geometry hl hδ).Windows ρ (exteriorPrior a)
      (field ν D R) μ c K N) (hvol : VolumeBound (p.geometry hl hδ).s μ Q)
    (hc : 0 < c) (hK : 1 ≤ K) (hB : 1 ≤ B₀)
    (hL : labelConstant K c ≤ B₀) (hQ : Q ^ 3 * p.localConstant ≤ B₀)
    (i : Fin 3) (n : ℕ) :
    lpNorm ((evenTerms ν R a v i n).derivative ε) 2 (ρ.prod (locations μ n)) ≤
      H * (p.geometry hl hδ).s.constant B₀ ^ n * Real.sqrt (n.factorial : ℝ) *
        l ^ (kappa p.γ * n - 1) := by
  have hm := p.mesh hl hδ hR hf
  rw [evenTerms_eq ν hm.pos]
  exact (hm.channels p.transfer p.calibration (displacement_le i)).bound hv
    (even_regular ν R i n hv) hcov (signals_skew _ _ _ _ _) (measurable_exteriorPrior a)
    (exteriorPrior_nonneg a) (exteriorPrior_sum a) hc hK hB hL hQ hw hvol

/-- The same bound as for a full experiment, using only its local windows. -/
theorem derivative_bound (hcov : (p.geometry hl hδ).s.Covers ε N)
    (hR : p.J ≤ (p.geometry hl hδ).s.width N * R)
    (hf : Buffer a (evenSite R) v l R P) (hv : Velocity v H)
    (hw : (p.geometry hl hδ).Windows ρ (exteriorPrior a) (field ν D R) μ p.c p.K N)
    (hvolume : μ ≤ volume) (hdiam : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * l)
    (i : Fin 3) (n : ℕ) :
    lpNorm ((evenTerms ν R a v i n).derivative ε) 2 (ρ.prod (locations μ n)) ≤
      H * p.derivativeConstant ^ n * Real.sqrt (n.factorial : ℝ) * l ^ (kappa p.γ * n - 1) :=
  p.derivative_bound_of_windows hl hδ hcov hR hf hv hw
    (volume_bound_of_diameter (s := (p.geometry hl hδ).s) hvolume hdiam)
    p.dose_pos p.moment p.one_le_base p.label_le p.volume_le i n

end UniqueCFT.Lattice.Collision.Parameter
end
