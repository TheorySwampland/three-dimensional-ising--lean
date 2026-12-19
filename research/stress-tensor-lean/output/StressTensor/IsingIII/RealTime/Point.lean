module

public import StressTensor.IsingIII.RealTime.Continuity
public import StressTensor.IsingIII.RealTime.Band.Absolute

/-! The unregularized point evaluation is a continuous form on smooth
energy vectors. Its restrictions to the positive heat ranges reproduce
the original exterior experiment, for every choice of damping times. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot join_shift)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Diamond.Domain (SmoothVector)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

abbrev Smooth (R : WightmanFamily 2) := SmoothVector (evolution R)

def graphNorm (k : ℕ) (ξ : GNS.space R) : ℝ :=
  ‖(Band.shift (evolution R))^[k] ξ‖

def tailWeight (ξ : GNS.space R) (m : ℕ) : ℝ := ((m : ℝ)+1)^3 * ‖project R m ξ‖

theorem tailWeight_nonneg (ξ : GNS.space R) : 0 ≤ tailWeight ξ :=
  fun _ => by unfold tailWeight; positivity

theorem tailWeight_summable {ξ : GNS.space R} (hx : Smooth R ξ) : Summable (tailWeight ξ) :=
  Band.absolute_summable (spectrum R) hx 3

theorem tailWeight_le {ξ : GNS.space R} (hx : Smooth R ξ) :
    (∑' m, tailWeight ξ m) ≤ Band.cost * graphNorm 5 ξ :=
  Band.absolute_le (spectrum R) hx 3

theorem growth_le (m n : ℕ) :
    Schur.growth m n ≤ ((m : ℝ) + 1)^3 * ((n : ℝ) + 1)^3 := by
  rw [Schur.growth, ← mul_pow]
  have hp : 0 ≤ (m : ℝ) * n := by positivity
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hp]) _

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) (y : Place)
    (i j : Fin 3) {s t : ℝ} {ξ η : GNS.space R}

def entry (ξ η : GNS.space R) (p : ℕ × ℕ) : ℂ :=
  ⟪ξ, D.block M y i j p.1 p.2 η⟫_ℂ

def major (ξ η : GNS.space R) (p : ℕ × ℕ) : ℝ :=
  D.blockCost * (tailWeight ξ p.1 * tailWeight η p.2)

theorem entry_bound (ξ η : GNS.space R) (p : ℕ × ℕ) :
    ‖D.entry M y i j ξ η p‖ ≤ D.major ξ η p := by
  have hc := D.blockCost_pos
  refine (D.block_estimate M y i j p.1 p.2 ξ η).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (growth_le p.1 p.2) hc.le) (norm_nonneg _))
    (norm_nonneg _)).trans_eq ?_
  unfold major tailWeight
  ring

theorem major_summable (hx : Smooth R ξ) (hy : Smooth R η) : Summable (D.major ξ η) :=
  ((tailWeight_summable hx).mul_of_nonneg (tailWeight_summable hy)
    (tailWeight_nonneg ξ) (tailWeight_nonneg η)).mul_left _

theorem entry_summable (hx : Smooth R ξ) (hy : Smooth R η) :
    Summable (fun p => ‖D.entry M y i j ξ η p‖) :=
  (D.major_summable hx hy).of_nonneg_of_le (fun _ => norm_nonneg _) (D.entry_bound M y i j ξ η)

def pointCost := D.blockCost * Band.cost ^ 2

theorem pointCost_pos : 0 < D.pointCost := mul_pos D.blockCost_pos (pow_pos Band.cost_pos _)

theorem major_sum (hx : Smooth R ξ) (hy : Smooth R η) :
    (∑' p, D.major ξ η p) ≤ D.pointCost * graphNorm 5 ξ * graphNorm 5 η := by
  rw [(D.major_summable hx hy).tsum_prod]
  simp only [major, tsum_mul_left, tsum_mul_right]
  have hb := Band.cost_pos
  have hc := D.blockCost_pos
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (tailWeight_le hx) (tailWeight_le hy)
    (tsum_nonneg (tailWeight_nonneg η)) (by unfold graphNorm; positivity)) hc.le).trans_eq ?_
  unfold pointCost
  ring

/-- Point values are forms. Only after smearing will the output be
a vector on the common smooth domain. -/
def point (ξ η : GNS.space R) : ℂ := ∑' p, D.entry M y i j ξ η p

theorem point_bound (hx : Smooth R ξ) (hy : Smooth R η) :
    ‖D.point M y i j ξ η‖ ≤ D.pointCost * graphNorm 5 ξ * graphNorm 5 η := by
  have ha := D.entry_summable M y i j hx hy
  exact (norm_tsum_le_tsum_norm ha).trans
    ((ha.tsum_le_tsum (D.entry_bound M y i j ξ η) (D.major_summable hx hy)).trans
      (D.major_sum hx hy))

theorem point_continuous (hx : Smooth R ξ) (hy : Smooth R η) :
    Continuous fun y => D.point M y i j ξ η :=
  continuous_tsum (f := fun p y => D.entry M y i j ξ η p)
    (fun p => continuous_const.inner (D.block_continuous M i j p.1 p.2 η))
    (D.major_summable hx hy) (fun p y => D.entry_bound M y i j ξ η p)

theorem point_double (hx : Smooth R ξ) (hy : Smooth R η) :
    D.point M y i j ξ η = ∑' m, ∑' n, ⟪ξ, D.block M y i j m n η⟫_ℂ :=
  (D.entry_summable M y i j hx hy).of_norm.tsum_prod

theorem point_heat (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    D.point M y i j ((timeHeat R).T s ξ) ((timeHeat R).T t η) =
      ⟪ξ, D.gap M y i j hs ht η⟫_ℂ := by
  have hx : Smooth R ((timeHeat R).T s ξ) := smooth_heat (spectrum R) hs ξ
  have hy : Smooth R ((timeHeat R).T t η) := smooth_heat (spectrum R) ht η
  rw [D.point_double M y i j hx hy]
  simp_rw [D.block_heat M y i j _ _ hs ht]
  have h₁ := ((innerSL ℂ).flip (D.gap M y i j hs ht η)).hasSum
    (Band.hasSum_proj (spectrum R) ξ)
  refine Eq.trans ?_ h₁.tsum_eq
  apply tsum_congr
  intro m
  exact ((innerSL ℂ (project R m ξ)).hasSum ((D.gap M y i j hs ht).hasSum
    (Band.hasSum_proj (spectrum R) η))).tsum_eq

theorem point_band (m n : ℕ) (ξ η : GNS.space R) :
    D.point M y i j (project R m ξ) (project R n η) = ⟪ξ, D.block M y i j m n η⟫_ℂ := by
  rw [← heat_undo m zero_le_one, ← heat_undo n zero_le_one, D.point_heat M y i j one_pos one_pos,
    D.block_at M y i j m n one_pos one_pos]

end Source
end StressTensor.IsingIII.RealTime
end
