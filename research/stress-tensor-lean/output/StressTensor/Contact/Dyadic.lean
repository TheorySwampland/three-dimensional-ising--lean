module

public import StressTensor.Contact.Sum
public import StressTensor.Agreement.Packet
import StressTensor.Magnetic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove every magnetic label in the nearest half-shell. The other
labels can have coincident sites or identical test functions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Report.Response
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Agreement (FiniteSpin replace_product CenteredBound)
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n t : ℕ} {R M a Z : ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ} {G : Fin m → Observable}

namespace Control

variable (c : Control ν ℓ m R M)

def labelCost := ((m:ℝ) * (c.crowdedCost + 2 * R * c.distantCost)) + c.variationCost

theorem label_pos : 0 < c.labelCost := by
  have := c.crowded_nonneg
  have := c.distant_nonneg
  have := c.variation_pos
  have := zero_lt_one.trans_le c.radius
  unfold labelCost
  positivity

end Control

namespace Sample

variable (h : Sample c a Z n w A)
include h

theorem one_label (i : Fin m) (ht : 0 < t) (hu : a*t ≤ 1)
    (hg : Between w n (t/2) t G) (I : Finset (Fin m)) :
    |∫ σ, source ℓ A σ * (leg (w i) (t/2) n σ - leg (w i) t n σ) *
      (∏ j ∈ I, G j σ) ∂ν.val.toMeasure| ≤ c.labelCost * c.step a t := by
  have htn : t ≤ n := Nat.cast_le.mp ((mul_le_mul_iff_right₀ h.packet.mesh).mp (hu.trans h.lower))
  have h₁ := (h.frozen_bound_pair i ht hu hg I)
  have h₂ := h.variation_pair i ht hu hg I
  have hp : FiniteSpin (fun σ => ∏ j ∈ I, G j σ) := ⟨_,hg.product_local I⟩
  have he : FiniteSpin (fun σ => source ℓ A σ * error (w i) (t/2) t σ) :=
    ⟨_,(source_local ℓ A).product (leg_local (fun x => w i x - w i 0) (t/2) t)⟩
  have hi := ((source_frozen ℓ A (w i) t).mul hp).integrable ν
  have hj := (he.mul hp).integrable ν
  simp only [leg_diff (w i) (by omega : t/2 ≤ t), min_eq_left htn]
  simp only [freeze, mul_add, add_mul]
  rw [integral_add hi hj,Control.labelCost,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem increment (ht : 0 < t) (hu : a*t ≤ 1) :
    |centeredCut ν ℓ A w n (t/2) - centeredCut ν ℓ A w n t| ≤
      (1 + m*c.labelCost) * a^3 * (a*t)^c.exponent := by
  have hp : FiniteSpin (source ℓ A) := ⟨_,source_local ℓ A⟩
  have hc := c.label_pos
  have hd := c.step_pos h.packet.mesh ht
  refine (replace_product ν Finset.univ (X := fun i => leg (w i) (t/2) n)
    (Y := fun i => leg (w i) t n) hp (fun i _ => leg_finite _ _ _)
    (fun i _ => leg_finite _ _ _) (fun i _ J hJ =>
      h.one_label i ht hu (between_two (by omega : t/2 ≤ t) hJ)
        (Finset.univ.erase i))).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd.le).trans_eq
    (by unfold Control.step; ring)

end Sample

theorem centered_bound {z : ℝ → NormalizationFactor} {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ}
    (h : IsMagneticCFTLimit ν z μ W Δ) (hb : PredictionBound ν ℓ) : CenteredBound ν z ℓ := by
  intro m L M hL hM
  obtain ⟨c⟩ := control hb m hL hM
  have hc := c.label_pos
  refine ⟨1 + m*c.labelCost,c.exponent,by positivity,c.exponent_pos,?_⟩
  have hz := axial_unit h.1.1 h.2.1.nonzero (Δ := Δ) h.2.2.1
  filter_upwards [hz.eventually_le_const one_lt_two] with a ha n hn hn' w hw A hA t ht hu
  have hs : Sample c a (z a : ℝ) n w A :=
    ⟨hn,hn',hw,hA,c.growth a _ hw.mesh hw.unit ha⟩
  exact hs.increment ht hu

end StressTensor.Contact
end
