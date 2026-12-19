module

public import StressTensor.IsingIII.Generation.Product.Cut
import StressTensor.IsingIII.Generation.Product.Reduction
import StressTensor.IsingIII.EvenPair.Point.Basic

/-! The vacuum pair supplies a dense set on the range side and positive
heat times supply a dense set on the kernel side. Both are evaluated on
the same unbounded multiplication graph. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Product

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {u v : Plane.trials} {P : GNS.space R →L[ℂ] GNS.space R}

theorem heat_domain (u v : Plane.trials) {t : ℝ} (ht : 0 < t) (x : GNS.space R) :
    ∃ y, Rel M hμ u v ((timeHeat R).T t x) y := by
  obtain ⟨_, y, h₁, h₂⟩ := PlanePair.heat_pair M hμ Plane.Profile.standard u v ht x
  exact ⟨y, rel_of_pair M hμ h₁ h₂⟩

theorem range_dense (hs : EvenPair.Separated u v)
    (hf : EvenPair.FixesSeparated M hμ Plane.Profile.standard P)
    (hd : CommutantDense M hμ P u v) (x : GNS.space R) (hx : P x = x) :
    x ∈ closure {a | ∃ b, Rel M hμ u v a b ∧ P b = b} := by
  obtain ⟨w, y, hw, hy⟩ := EvenPair.Point.exists_pair M hμ Plane.Profile.standard u v
  have he := hf u v hs w y hw hy
  refine closure_mono ?_ (hd x hx)
  rintro _ ⟨C, hp, hu, hv, rfl⟩
  refine ⟨C y, rel_of_pair M hμ (map_product M hμ hv hw) (map_product M hμ hu hy), ?_⟩
  exact (DFunLike.congr_fun hp.eq y).trans (congrArg C he)

theorem kernel_dense (u v : Plane.trials)
    (ht : ∀ t : ℝ, 0 < t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x))
    (x : GNS.space R) (hx : P x = 0) :
    x ∈ closure {a | P a = 0 ∧ ∃ b, Rel M hμ u v a b} := by
  refine mem_closure_of_tendsto (timeHeat_tendsto R x) ?_
  filter_upwards [self_mem_nhdsWithin] with t (h : 0 < t)
  refine ⟨?_, heat_domain M hμ u v h x⟩
  have he : P ((timeHeat R).T t x) = (timeHeat R).T t (P x) :=
    ht t h x
  rw [he, hx, map_zero]

/-- Preservation of the graph on every heat image. -/
theorem on_heat (hp : IsSelfAdjoint P) (hi : ∀ x, P (P x) = P x)
    (ht : ∀ t : ℝ, 0 < t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x))
    (hs : EvenPair.Separated u v)
    (hf : EvenPair.FixesSeparated M hμ Plane.Profile.standard P)
    (hd : CommutantDense M hμ P u v)
    {t : ℝ} (ht' : 0 < t) (x : GNS.space R) :
    ∃ y, Rel M hμ u v ((timeHeat R).T t x) y ∧
      Rel M hμ u v (P ((timeHeat R).T t x)) (P y) := by
  obtain ⟨y, hy⟩ := heat_domain M hμ u v ht' x
  obtain ⟨w, hw⟩ := heat_domain M hμ u v ht' (P x)
  have he : P ((timeHeat R).T t x) = (timeHeat R).T t (P x) :=
    ht t ht' x
  rw [← he] at hw
  have hEq := reduction (B := Rel M hμ u v) hp hi
    (fun _ _ _ _ h h' => symmetric M hμ h h')
    (range_dense M hμ hs hf hd) (kernel_dense M hμ u v ht) hy hw
  exact ⟨y, hy, hEq.symm ▸ hw⟩

end StressTensor.IsingIII.Generation.Product
end
