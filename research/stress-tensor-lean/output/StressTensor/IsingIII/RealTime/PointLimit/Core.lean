module

public import StressTensor.IsingIII.RealTime.PointLimit.Heat
public import StressTensor.IsingIII.RealTime.Band.Plane

/-! A commutation identity tested with two half-plane readings passes to
all smooth magnetic vectors. The positive heat time, the two half-planes,
and the time average stay fixed along both approximations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place)
open scoped InnerProductSpace ComplexConjugate Topology ContDiff

variable {R : WightmanFamily 2}

namespace Source

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ} {h : IsMagneticCFTLimit ν z μ R Δ}
    {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (w : Place) (j k : Fin 3)
    (B : GNS.space R →L[ℂ] GNS.space R) {f : ℝ → ℝ} {H : ℝ}
    {x y : GNS.space R}

theorem point_commute_of_half (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hH : 0 < H) (e : Circle) (L : ℝ) (e' : Circle) (P : ℝ)
    (he : ∀ ξ η : GNS.space R,
      Band.halfReading M (tangent h p ha) e L ξ →
      Band.halfReading M (tangent h p ha) e' P η →
      D.point M w j k (Average.op (evolution R) B hf.continuous hc ((timeHeat R).T H ξ))
        ((timeHeat R).T H η) =
      D.point M w j k ((timeHeat R).T H ξ)
        (Average.op (evolution R) B hf.continuous hc ((timeHeat R).T H η)))
    (hx : Smooth R x) (hy : Smooth R y) :
    D.point M w j k (Average.op (evolution R) B hf.continuous hc x) y =
      D.point M w j k x (Average.op (evolution R) B hf.continuous hc y) := by
  obtain ⟨u,hu,hux,htu⟩ := Band.approximate_half M (tangent h p ha) e L hH x hx
  obtain ⟨v,hv,hvy,htv⟩ := Band.approximate_half M (tangent h p ha) e' P hH y hy
  have hs : ∀ᶠ i in atTop, Smooth R ((timeHeat R).T H (u i)) := Eventually.of_forall hux
  have ht : ∀ᶠ i in atTop, Smooth R ((timeHeat R).T H (v i)) := Eventually.of_forall hvy
  have h₁ := PointLimit.graph_of_power hx hs (htu 5)
  have h₂ := PointLimit.graph_of_power hy ht (htv 5)
  have hL := D.point_tendsto M w j k (Average.smooth (evolution R) B hf hc hx) hy
    (hs.mono fun _ hi => Average.smooth (evolution R) B hf hc hi) ht
    (PointLimit.average B hf hc hx hs h₁) h₂
  have hR := D.point_tendsto M w j k hx (Average.smooth (evolution R) B hf hc hy)
    hs (ht.mono fun _ hi => Average.smooth (evolution R) B hf hc hi)
    h₁ (PointLimit.average B hf hc hy ht h₂)
  exact tendsto_nhds_unique (hL.congr fun i => he _ _ (hu i) (hv i)) hR

end Source

end StressTensor.IsingIII.RealTime
end
