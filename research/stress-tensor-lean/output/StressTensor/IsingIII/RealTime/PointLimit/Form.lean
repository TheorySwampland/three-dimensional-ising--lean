module

public import StressTensor.IsingIII.RealTime.Point
public import StressTensor.IsingIII.RealTime.Band.Core
public import StressTensor.IsingIII.RealTime.Schur.Reconstruction

/-! Point evaluations on the smooth magnetic domain are sesquilinear.
Order five in each shifted-energy graph suffices for the joint limit of
the two arguments, also for nets that are smooth only eventually. -/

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

variable {R : WightmanFamily 2} {ι : Type*} {l : Filter ι}
    {x₀ y₀ : GNS.space R} {x y : ι → GNS.space R}

namespace PointLimit

variable {k : ℕ}

theorem graph_iff_power (hx₀ : Smooth R x₀) (hx : ∀ᶠ i in l, Smooth R (x i)) :
    Tendsto (fun i => graphNorm k (x i - x₀)) l (𝓝 0) ↔
      Tendsto (fun i => (Band.shift (evolution R))^[k] (x i)) l
        (𝓝 ((Band.shift (evolution R))^[k] x₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero (f := fun i => (Band.shift (evolution R))^[k] (x i))]
  apply tendsto_congr'
  filter_upwards [hx] with i hi
  exact congrArg norm (Band.power_sub hi hx₀ k)

theorem graph_of_power (hx₀ : Smooth R x₀) (hx : ∀ᶠ i in l, Smooth R (x i))
    (ht : Tendsto (fun i => (Band.shift (evolution R))^[k] (x i)) l
      (𝓝 ((Band.shift (evolution R))^[k] x₀))) :
    Tendsto (fun i => graphNorm k (x i - x₀)) l (𝓝 0) :=
  (graph_iff_power hx₀ hx).mpr ht

theorem norm_tendsto (hx₀ : Smooth R x₀) (hx : ∀ᶠ i in l, Smooth R (x i))
    (ht : Tendsto (fun i => graphNorm k (x i - x₀)) l (𝓝 0)) :
    Tendsto (fun i => graphNorm k (x i)) l (𝓝 (graphNorm k x₀)) :=
  ((graph_iff_power hx₀ hx).mp ht).norm

end PointLimit

namespace Source

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ} {h : IsMagneticCFTLimit ν z μ R Δ}
    {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (w : Place) (j k : Fin 3)
    {ξ ξ' η η' : GNS.space R}

theorem point_sub_left (hx : Smooth R ξ) (hx' : Smooth R ξ') (hy : Smooth R η) :
    D.point M w j k (ξ - ξ') η = D.point M w j k ξ η - D.point M w j k ξ' η := by
  unfold point
  rw [← (D.entry_summable M w j k hx hy).of_norm.tsum_sub
    (D.entry_summable M w j k hx' hy).of_norm]
  simp only [entry, inner_sub_left]

theorem point_sub_right (hx : Smooth R ξ) (hy : Smooth R η) (hy' : Smooth R η') :
    D.point M w j k ξ (η - η') = D.point M w j k ξ η - D.point M w j k ξ η' := by
  unfold point
  rw [← (D.entry_summable M w j k hx hy).of_norm.tsum_sub
    (D.entry_summable M w j k hx hy').of_norm]
  simp only [entry, map_sub, inner_sub_right]

theorem point_add_left (hx : Smooth R ξ) (hx' : Smooth R ξ') (hy : Smooth R η) :
    D.point M w j k (ξ + ξ') η = D.point M w j k ξ η + D.point M w j k ξ' η := by
  unfold point
  rw [← (D.entry_summable M w j k hx hy).of_norm.tsum_add
    (D.entry_summable M w j k hx' hy).of_norm]
  simp only [entry, inner_add_left]

theorem point_add_right (hx : Smooth R ξ) (hy : Smooth R η) (hy' : Smooth R η') :
    D.point M w j k ξ (η + η') = D.point M w j k ξ η + D.point M w j k ξ η' := by
  unfold point
  rw [← (D.entry_summable M w j k hx hy).of_norm.tsum_add
    (D.entry_summable M w j k hx hy').of_norm]
  simp only [entry, map_add, inner_add_right]

theorem point_smul_left (c : ℂ) (ξ η : GNS.space R) :
    D.point M w j k (c • ξ) η = conj c * D.point M w j k ξ η := by
  simp only [point, entry, inner_smul_left, tsum_mul_left]

theorem point_smul_right (c : ℂ) (ξ η : GNS.space R) :
    D.point M w j k ξ (c • η) = c * D.point M w j k ξ η := by
  simp only [point, entry, map_smul, inner_smul_right, tsum_mul_left]

theorem point_difference (hx : Smooth R ξ) (hx' : Smooth R ξ')
    (hy : Smooth R η) (hy' : Smooth R η') :
    ‖D.point M w j k ξ η - D.point M w j k ξ' η'‖ ≤
      D.pointCost * graphNorm 5 (ξ - ξ') * graphNorm 5 η +
      D.pointCost * graphNorm 5 ξ' * graphNorm 5 (η - η') := by
  have h₁ : Smooth R (ξ - ξ') := (Schur.smoothDomain (evolution R)).sub_mem hx hx'
  have h₂ : Smooth R (η - η') := (Schur.smoothDomain (evolution R)).sub_mem hy hy'
  rw [← sub_add_sub_cancel (D.point M w j k ξ η) (D.point M w j k ξ' η),
    ← D.point_sub_left M w j k hx hx' hy, ← D.point_sub_right M w j k hx' hy hy']
  exact (norm_add_le _ _).trans
    (add_le_add (D.point_bound M w j k h₁ hy) (D.point_bound M w j k hx' h₂))

theorem point_tendsto (hx₀ : Smooth R x₀) (hy₀ : Smooth R y₀)
    (hx : ∀ᶠ i in l, Smooth R (x i)) (hy : ∀ᶠ i in l, Smooth R (y i))
    (htx : Tendsto (fun i => graphNorm 5 (x i - x₀)) l (𝓝 0))
    (hty : Tendsto (fun i => graphNorm 5 (y i - y₀)) l (𝓝 0)) :
    Tendsto (fun i => D.point M w j k (x i) (y i)) l (𝓝 (D.point M w j k x₀ y₀)) := by
  have h₁ := (htx.const_mul D.pointCost).mul (PointLimit.norm_tendsto hy₀ hy hty)
  have h₂ := hty.const_mul (D.pointCost * graphNorm 5 x₀)
  have ht := h₁.add h₂
  simp only [mul_zero, zero_mul, add_zero] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [hx, hy] with i hi hi'
  exact D.point_difference M w j k hi hx₀ hi' hy₀

end Source

end StressTensor.IsingIII.RealTime
end
