module

public import StressTensor.IsingIII.EvenPair.Point.Approximation
import StressTensor.IsingIII.EvenPair.Window.Uniform

/-! # Joint limits of spatially concentrating plane readings

The times are fixed and the centers move. Only the limiting spacetime
configuration needs to be injective. -/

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

variable {ι : Type*} {l : Filter ι}
    {K : CorrelationKernel} (hK : RepresentsSeparatedMoments (Probe.law μ p) K)

private theorem window_near (t : ℝ) {X : Plane.Place} {x : ι → Plane.Place}
    {k : ι → ℕ} (hx : Tendsto x l (𝓝 X)) (hk : Tendsto k l atTop)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, ∀ᶠ m in atTop,
      let f := GNS.shift (timeShiftVec 2 t) (F.test (window (x i) (k i)) m)
      (∀ y, 0 ≤ f y) ∧ (∫ y, f y) = 1 ∧ ∀ y, f y ≠ 0 → dist y (Plane.join t X) ≤ r := by
  have ht : Tendsto (fun i => Plane.join t (x i)) l (𝓝 (Plane.join t X)) :=
    (Plane.continuous_join.tendsto (t,X)).comp (tendsto_const_nhds.prodMk_nhds hx)
  filter_upwards [hk.eventually (Window.test_uniform F t (half_pos hr)),
    Metric.tendsto_nhds.mp ht _ (half_pos hr)] with i hi hi'
  filter_upwards [hi (x i)] with m hm
  refine ⟨hm.1, hm.2.1, fun y hy => ?_⟩
  exact (dist_triangle y (Plane.join t (x i)) _).trans
    ((add_le_add (hm.2.2 y hy) hi'.le).trans_eq (add_halves _))

include hK in
theorem tendsto_reading_prod {n : ℕ} (t : Fin n → ℝ) (X : Fin n → Plane.Place)
    (hX : Function.Injective (fun j => Plane.join (t j) (X j)))
    {x : Fin n → ι → Plane.Place} {k : Fin n → ι → ℕ}
    (hx : ∀ j, Tendsto (x j) l (𝓝 (X j))) (hk : ∀ j, Tendsto (k j) l atTop) :
    Tendsto (fun i => ∫ ω, ∏ j, reading hμ F (t j) (window (x j i) (k j i)) ω
      ∂(Probe.law μ p).toMeasure) l (𝓝 (K n (fun j => Plane.join (t j) (X j)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let z : Config 2 n := fun j => Plane.join (t j) (X j)
  obtain ⟨r, hr, hb⟩ := Window.moment_near hK hX (half_pos hε)
  let S (j : Fin n) : Set RealTest := {f | (∀ y, 0 ≤ f y) ∧ (∫ y, f y) = 1 ∧
    ∀ y, f y ≠ 0 → dist y (z j) ≤ r}
  have hs := eventually_all.mpr fun j => window_near F (t j) (hx j) (hk j) hr
  filter_upwards [hs] with i hi
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply Metric.mem_closedBall.mp
  refine reading_closed hμ F hK t (fun j => window (x j i) (k j i))
    (fun j q => (Plane.pointTrial_unit (k j i)).nonneg (q - x j i)) S hi
    Metric.isClosed_closedBall ?_
  intro f hf
  rw [Metric.mem_closedBall, Real.dist_eq]
  exact hb f (fun j => (hf j).1) (fun j => (hf j).2.1) (fun j => (hf j).2.2)

end StressTensor.IsingIII.EvenPair.Point
end
