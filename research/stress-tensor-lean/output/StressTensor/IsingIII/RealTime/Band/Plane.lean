module

public import StressTensor.IsingIII.RealTime.Band.Core
public import StressTensor.IsingIII.RealTime.Unit.Plane
public import UniqueCFT.Conformal.Modular.Locality.Direct

/-! Bounded records in any prescribed half-plane give an energy graph
core at each fixed positive heat time. The unitary for magnetic
normalization transports the same approximating records back to the
original reconstruction, simultaneously in every graph. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT UniqueCFT.Diamond.Domain UniqueCFT.GNS.Spectrum
open UniqueCFT.Coupling (localGerm)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Filter MeasureTheory Set
open scoped Topology

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {p : NormalizationTest} {a : ℕ → ℝ} {h : ℝ}

/-- Keep the entire requested heat time fixed. Half of it gives Hilbert density
and the second half regularizes into all energy graphs. -/
theorem half_heated_core (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (e : Circle) (β : ℝ) (hh : 0 < h) :
    GraphCore (GNS.timeGroup R Diamond.time) (Wick.halfHeated hμ hR e β h) := by
  have ht := half_pos hh
  refine core_of_dense (positiveSpectrum R Diamond.time time_future) ht
    (Wick.dense_halfHeated_set hμ hR e β ht) ?_
  rintro _ ⟨y, hy, hb, rfl⟩
  refine ⟨y, hy, hb, ?_⟩
  change (timeHeat R).T (h/2) ((timeHeat R).T (h/2) y) = _
  rw [← (timeHeat R).add _ _ ht.le ht.le, add_halves]

variable (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

/-- A bounded, unheated half-plane reading in the original magnetic Hilbert space. -/
def halfReading (e : Circle) (β : ℝ) (x : GNS.space R) : Prop :=
  (M.identification hμ x).val ∈
    lpMeas ℂ ℂ (localGerm {w : ℂ | β < ((e : ℂ) * w).im}) 2 (Probe.law μ p).toMeasure ∧
    ∃ C : ℝ, ∀ᵐ ω ∂(Probe.law μ p).toMeasure, ‖(M.identification hμ x).val ω‖ ≤ C

def originalHalf (e : Circle) (β h : ℝ) : Set (GNS.space R) :=
  {x | ∃ y, halfReading M hμ e β y ∧ x = (timeHeat R).T h y}

theorem originalHalf_eq (e : Circle) (β : ℝ) (hh : 0 ≤ h) :
    originalHalf M hμ e β h = M.J ⁻¹' Wick.halfHeated hμ M.reconstruction e β h := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨M.J y, hy.1, hy.2, M.heat hh y⟩
  · rintro ⟨v, hv, hb, he⟩
    obtain ⟨y, rfl⟩ := M.J.surjective v
    exact ⟨y, ⟨hv, hb⟩, M.J.injective (he.trans (M.heat hh y).symm)⟩

theorem original_half_core (e : Circle) (β : ℝ) (hh : 0 < h) :
    GraphCore (GNS.timeGroup R Diamond.time) (originalHalf M hμ e β h) := by
  rw [originalHalf_eq M hμ e β hh.le]
  exact GraphCore.pullback M.time (half_heated_core hμ M.reconstruction e β hh)

/-- Each term uses just one bounded record. Both the direction and the offset
of the half-plane are arbitrary and do not vary in the approximation. -/
theorem approximate_half (e : Circle) (β : ℝ) (hh : 0 < h) (x : GNS.space R)
    (hx : SmoothVector (GNS.timeGroup R Diamond.time) x) :
    ∃ u : ℕ → GNS.space R, (∀ i, halfReading M hμ e β (u i)) ∧
      (∀ i, SmoothVector (GNS.timeGroup R Diamond.time) ((timeHeat R).T h (u i))) ∧
      ∀ k : ℕ, Tendsto (fun i =>
        (shift (GNS.timeGroup R Diamond.time))^[k] ((timeHeat R).T h (u i))) atTop
        (𝓝 ((shift (GNS.timeGroup R Diamond.time))^[k] x)) := by
  obtain ⟨v, hv, ht⟩ := original_half_core M hμ e β hh x hx
  have hm : ∀ i, ∃ y, halfReading M hμ e β y ∧ v i = (timeHeat R).T h y := fun i => (hv i).1
  choose u hu he using hm
  refine ⟨u, hu, fun i => ?_, fun k => ?_⟩
  · rw [← he]
    exact (hv i).2
  exact (ht k).congr fun i => congrArg _ (he i)

/-- The graph core in the given witness, with no additional reconstruction
or regularity assumption. -/
theorem magnetic_half_core (H : IsMagneticCFTLimit ν z μ R Δ)
    (p : NormalizationTest) (ha : IsVanishingMesh a) (e : Circle) (β : ℝ) (hh : 0 < h) :
    GraphCore (GNS.timeGroup R Diamond.time)
      (originalHalf (Unit.model H p) ((Probe.full H p).isSubsequentialScalingLimit ha) e β h) :=
  original_half_core (Unit.model H p) ((Probe.full H p).isSubsequentialScalingLimit ha) e β hh

end StressTensor.IsingIII.RealTime.Band
end
