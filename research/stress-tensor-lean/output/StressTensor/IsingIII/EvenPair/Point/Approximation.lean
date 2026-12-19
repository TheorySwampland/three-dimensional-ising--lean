module

public import StressTensor.IsingIII.EvenPair.Point.Reading
public import StressTensor.IsingIII.EvenPair.Point.Closure

/-! # Sharp plane moments from independent spacetime tests

The approximating test for each reading has its own thickness. A closed
bound valid for every tuple of sufficiently thin profiles survives all
the sharp-time limits. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Point

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile)

theorem powers_vector (f : RealTest) :
    Powers (Probe.law μ p).toMeasure (Plane.vector hμ f) := by
  intro k
  refine (memLp_two_iff_integrable_sq
    ((Lp.memLp (Plane.vector hμ f)).aestronglyMeasurable.pow k)).mpr ?_
  refine (integrable_test_pow hμ f (k * 2)).congr ?_
  filter_upwards [Plane.vector_ae hμ f] with ω hω
  change ω f ^ (k * 2) = (Plane.vector hμ f ω ^ k) ^ 2
  rw [hω, pow_mul]

variable {K : CorrelationKernel} (hK : RepresentsSeparatedMoments (Probe.law μ p) K)

include hK

theorem powers_reading (t : ℝ) (u : Plane.trials) (hu : ∀ q, 0 ≤ u.val q) :
    Powers (Probe.law μ p).toMeasure (reading hμ F t u) := by
  intro k
  have hv : MemLp (fun ω => F.limit hμ u ω ^ k) 2 (Probe.law μ p).toMeasure := by
    refine (memLp_two_iff_integrable_sq
      ((Lp.memLp (F.limit hμ u)).aestronglyMeasurable.pow k)).mpr ?_
    change Integrable (fun ω => (F.limit hμ u ω ^ k) ^ 2) (Probe.law μ p).toMeasure
    simp only [← pow_mul, Nat.mul_comm k 2]
    exact (F.limit_even hμ hK u hu k).1
  refine (hv.comp_measurePreserving
    (Coupling.shift_preserving hμ (timeShiftVec 2 t))).ae_eq ?_
  filter_upwards [reading_ae hμ F t u] with ω he
  rw [he]
  rfl

theorem reading_limit (t : ℝ) (u : Plane.trials) :
    Tendsto (fun m => Plane.vector hμ (GNS.shift (timeShiftVec 2 t) (F.test u m)))
      atTop (𝓝 (reading hμ F t u)) := by
  refine (((Coupling.shiftLp hμ (timeShiftVec 2 t)).continuous.tendsto _).comp
    (F.converges_radial hμ hK u)).congr fun m => ?_
  exact Plane.shiftLp_vector hμ _ _

theorem reading_closed {n : ℕ} (t : Fin n → ℝ) (u : Fin n → Plane.trials)
    (hu : ∀ i q, 0 ≤ (u i).val q) (S : Fin n → Set RealTest)
    (hS : ∀ i, ∀ᶠ m in atTop, GNS.shift (timeShiftVec 2 (t i)) (F.test (u i) m) ∈ S i)
    {B : Set ℝ} (hB : IsClosed B)
    (hb : ∀ f : Fin n → RealTest, (∀ i, f i ∈ S i) → mixedMoment (Probe.law μ p) f ∈ B) :
    (∫ ω, ∏ i, reading hμ F (t i) (u i) ω ∂(Probe.law μ p).toMeasure) ∈ B := by
  let f (i : Fin n) (m : ℕ) := GNS.shift (timeShiftVec 2 (t i)) (F.test (u i) m)
  refine integral_prod_limit
    (u := fun i m => Plane.vector hμ (f i m))
    (A := fun i => {m | f i m ∈ S i})
    (fun i => powers_reading hμ F hK _ _ (hu i)) (fun i m => powers_vector hμ _)
    (fun i => reading_limit hμ F hK _ _) hS hB ?_
  intro m hm
  have he : (∫ ω, ∏ i, Plane.vector hμ (f i (m i)) ω ∂(Probe.law μ p).toMeasure) =
      mixedMoment (Probe.law μ p) (fun i => f i (m i)) := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun i => Plane.vector_ae hμ (f i (m i)))] with ω hω
    exact Finset.prod_congr rfl fun i _ => hω i
  rw [he]
  exact hb _ hm

end StressTensor.IsingIII.EvenPair.Point
end
