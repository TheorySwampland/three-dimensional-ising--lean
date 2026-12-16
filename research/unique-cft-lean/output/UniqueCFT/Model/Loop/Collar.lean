module

public import UniqueCFT.Model.Loop.Bound
public import UniqueCFT.Entropy.Collar.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The collar modulus on one reconstructed endpoint. The disk radius
and the thickness of the active portion may vary after choosing the
small physical aperture. Only the charge of the straight disk at one
enters the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse Metric
open Geometry.Collar.Chart Selection GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {K ε : ℝ} (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (hf : PlanarFractional (GNS.vacuum R) (planeNet (completedGround hμ hR).net))

include h hα hf

theorem short_wings (hK : 0 ≤ K) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ (r δ : ℝ) (_ : 0 < r) (_ : δ ∈ Ioc 0 1) (U V : Set ℂ),
      IsOpen U → IsOpen V → Bornology.IsBounded U → Bornology.IsBounded V →
      U ⊆ rear r b K → V ⊆ front r b K δ →
      Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (ball 0 r) U V ≤
        ENNReal.ofReal (ε*δ*b) := by
  have hc : 0 < 4*K+1 := by positivity
  have hm := h.small hc
  filter_upwards [eventually_scale one_pos hK,hm.eventually_lt_const (div_pos he hc)]
    with b hs hm r δ hr hδ U V hu hv hU hV hl ht
  have hg : Scale r (b*(K+1)) b K := ⟨hr,hs.size,hK,hs.lower,hs.upper⟩
  have hp := hg.span_pos
  have hq := mul_pos hδ.1 hp
  refine (hg.charge_le (GNS.vacuum_information R).unit (GNS.completed_local hμ hR)
    hf hu hv hU hV hδ.1 hl ht).trans ?_
  rw [← (h.contact_bound hα).ofReal_netContact hp hq]
  apply ENNReal.ofReal_le_ofReal
  have hc' := h.thin ⟨hq.le, mul_le_of_le_one_left hp.le hδ.2⟩ ⟨hp.le,le_rfl⟩
  rw [h.law.symm hq.le hp.le] at hc'
  refine hc'.trans ?_
  have hs' := (lt_div_iff₀ hc).mp hm
  change δ * ((4*K+1)*b) * _ ≤ _
  calc
    _ = (ConcaveArm.modulus (armLimit (GNS.unitContact hμ hR)) (physicalStrip μ 1 / 2)
      ((4*K+1)*b) * (4*K+1)) * δ * b := by unfold Geometry.Collar.Chart.span; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs'.le hδ.1.le) hs.size.le

/-- The late lattice threshold may depend on the individual windows
and the positive thickness. The aperture threshold does not. -/
theorem short_reading (hK : 0 ≤ K) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ (r δ : ℝ) (_ : 0 < r) (_ : δ ∈ Ioc 0 1) (U V : Set ℂ),
      IsOpen U → IsOpen V → Bornology.IsBounded U → Bornology.IsBounded V →
      U ⊆ rear r b K → V ⊆ front r b K δ →
      Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) (ball 0 r) U V →
      ∀ᶠ j in atTop, Curve.reading (planeEntropy ν) (exp (t j)) (ball 0 r) U V < ε*δ*b := by
  filter_upwards [h.short_wings hα hf hK (half_pos he), self_mem_nhdsWithin]
    with b hs (hb : 0 < b) r δ hr hδ U V hu hv hU hV hl ht hx
  have hm := (ENNReal.le_ofReal_iff_toReal_le hx.1
    (mul_nonneg (mul_nonneg (half_pos he).le hδ.1.le) hb.le)).mp
      (hs r δ hr hδ U V hu hv hU hV hl ht)
  exact hx.2.eventually_lt_const (hm.trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (half_lt_self he) hδ.1) hb))

end UniqueCFT.FixedArmLimit
end
