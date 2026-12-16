module

public import UniqueCFT.Model.Loop.Thin
public import UniqueCFT.Selection.Loop.LinearLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform smallness of the physical linear-sweep error at the
original lattice scales. The shift of log scale and both physical
radius labels are integrated in the same law as the charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Selection Selection.Loop GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {C c ε : ℝ} (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (ht : GuardTransfer hμ hR t)

include h hα ht

theorem linear_error (hc : 0 < c) (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, ∀ v ∈ Icc (-1:ℝ) 1, ∀ κ ∈ Icc (0:ℝ) 1,
      ∀ ℓ : ℝ, 0 ≤ ℓ → ∀ w : ℝ × ℝ → ℝ,
        (∀ z ∈ contacts, w z ∈ Icc 0 C ∧ ℓ*w z ≤ 1/8) →
        (∫ z in contacts, ∫ s in (0:ℝ)..(ℓ*w z), (exp (t j+v))^2*((z.1-z.2)/2-κ*s)*
          Roll.Guard.remoteLoss (planeEntropy ν) y c (exp (t j+v)*((z.1-z.2)/2-κ*s))) ≤ ε*ℓ := by
  filter_upwards [h.thin_remote hα ht (show (0:ℝ) < 1/8 by norm_num)
    (show (1:ℝ)/8 ≤ 5 by norm_num) hc (div_pos hε hC)] with y hy
  filter_upwards [hy] with j hj v hv κ hk ℓ hl w hw
  exact Remote.variable_time (planeStripEntropy ν) hc hv hk hC hl hε
    (T := t j) (y := y) hj hw

theorem roll_error (hQ : Q.Centered) (hC : 0 < C) (hB : ∀ z, Q.weight z ≤ C)
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, ∀ κ ∈ Icc (0:ℝ) 1, ∀ ℓ : ℝ,
      0 ≤ ℓ → ℓ*C ≤ 1/8 →
      Integrable (fun a : RollPoint => π*(∫ s in (0:ℝ)..(ℓ*Q.weight a.2),
        (exp (t j+a.1.1))^2*((a.2.1-a.2.2)/2-κ*s)*Roll.Guard.remoteLoss (planeEntropy ν)
          y c (exp (t j+a.1.1)*((a.2.1-a.2.2)/2-κ*s)))) Q.rollLaw ∧
      (∫ a, π*(∫ s in (0:ℝ)..(ℓ*Q.weight a.2),
        (exp (t j+a.1.1))^2*((a.2.1-a.2.2)/2-κ*s)*Roll.Guard.remoteLoss (planeEntropy ν)
          y c (exp (t j+a.1.1)*((a.2.1-a.2.2)/2-κ*s))) ∂Q.rollLaw) ≤ ε*ℓ := by
  let D := π*(Q.rollBase.real univ+1)
  have hd : 0 < D := mul_pos pi_pos (add_pos_of_nonneg_of_pos measureReal_nonneg one_pos)
  have he := div_pos hε hd
  filter_upwards [h.thin_remote hα ht (show (0:ℝ) < 1/8 by norm_num)
    (show (1:ℝ)/8 ≤ 5 by norm_num) hc (div_pos he hC)] with y hy
  filter_upwards [hy] with j hj κ hk ℓ hl hw
  refine ⟨Remote.bill_integrable (planeStripEntropy ν) hQ hB hk hl hw (t j) y c,?_⟩
  have hh := Remote.bill_le (planeStripEntropy ν) hQ hC hB hc hk hl hw he
    (T := t j) (y := y) hj
  exact hh.trans_eq (show D*(ε/D*ℓ) = ε*ℓ by rw [← mul_assoc,mul_div_cancel₀ _ hd.ne'])

end UniqueCFT.FixedArmLimit
end
