module

public import StressTensor.Contact.Affine
public import StressTensor.Mirror.Character
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Project a cell to a shell strictly inside the removed region.
The shell representative inherits the cubic character pointwise, and the
pairing identity applies to every product of exterior magnetic windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory UniqueCFT.Mixing QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open StressTensor.Mirror (Inside Frame Character rim forecast Q_ae Q_pair reading_norm_sq)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n t s : ℕ} {R M a Z B u θ : ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ}
    {F : Observable} {o : Origin ν} {S : Finset Site} {k : Frame}

theorem level_of_norm (hf : SpinLocal S F) (hB : 0 ≤ B)
    (hb : ‖Mirror.reading ν hf‖ ≤ B) : Level ν F 1 B := by
  refine ⟨⟨S,hf⟩,hB,?_⟩
  simp only [pow_one,← reading_norm_sq ν hf]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

theorem neutral_of_character (o : Origin ν) (hf : SpinLocal S F) (hc : Character k F)
    (s t : ℕ) : NeutralBand o s t F := by
  intro w
  apply o.cancellation (hf.product (frozen_local w s t)) _ k.first
  · intro σ
    rw [hc.first,frozen_cubic w s t k.first,neg_mul]
  intro σ
  rw [hc.even,frozen_odd,mul_neg]

theorem reading_project (ν : CriticalState) (hf : SpinLocal S F) (hu : Inside u S)
    (hs : ⌊u⌋₊ < s) (w : Fin m → Site → ℝ) (n : ℕ) :
    readingCut ν F w n s =
      readingCut ν (recordPrediction ν.val S (rim u) F) w n s := by
  have hG : SpinLocal (band s n) (fun σ => ∏ i, leg (w i) s n σ) :=
    local_product fun i _ => leg_local _ _ _
  refine (Q_pair ν hf hG hu (fun i hi => hs.trans_le (band_far _ _ i hi))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [Q_ae ν u hf] with σ hσ
  simp only [hσ]

theorem projected_norm (ν : CriticalState) (hf : SpinLocal S F) (u : ℝ)
    {T : Finset Site} (hp : SpinLocal T (recordPrediction ν.val S (rim u) F)) :
    ‖Mirror.reading ν hp‖ = ‖forecast ν hf u‖ := by
  apply congrArg norm
  exact Lp.ext ((Mirror.reading_ae ν hp).trans (Q_ae ν u hf).symm)

/-- The weight interpolates a loss in the inverse-cube estimate with
a portion of the gain in the signed near-leg estimate. -/
def compensation (θ a r : ℝ) := r^3 * (a*r)^θ

namespace Origin

variable (h : Sample (o.attach c) a Z n w A) (hs : s ≤ t)
    (ht : 0 < t) (hu : a*t ≤ 1)
    (hF : SpinLocal S F) (hk : Character k F) (hB : 0 < B)
include h hs ht hu hk hB

theorem step_norm (hP : SpinLocal (box t) F)
    (hn : compensation θ a t * ‖Mirror.reading ν hP‖ ≤ B) :
    |readingCut ν F w n s - readingCut ν F w n t| ≤
      B / c.P * (1 + m*(o.attach c).labelCost) * a^3 * (a*t)^(o.exponent-θ) := by
  have ha := h.packet.mesh
  have hc := c.Ppos
  have hb : 0 < B / c.P / (a*t)^θ := by positivity
  have hx : Level ν F 1 (B / c.P / (a*t)^θ * ((o.attach c).P / (t:ℝ)^3)) := by
    change Level ν F 1 (B / c.P / (a*t)^θ * (c.P / (t:ℝ)^3))
    refine level_of_norm hP (by positivity) ?_
    refine ((le_div_iff₀' (by unfold compensation; positivity :
      0 < compensation θ a t)).mpr hn).trans_eq ?_
    unfold compensation
    field_simp
  refine (increment_bound h hs hP (neutral_of_character o hP hk _ _) ht hu hb hx).trans_eq ?_
  rw [Real.rpow_sub (by positivity : 0 < a * (t:ℝ))]
  ring

include hF in
theorem step_projection (hi : Inside u S) (hr : ⌊u⌋₊ < s)
    (hn : compensation θ a t * ‖forecast ν hF u‖ ≤ B) :
    |readingCut ν F w n s - readingCut ν F w n t| ≤
      B / c.P * (1 + m*(o.attach c).labelCost) * a^3 * (a*t)^(o.exponent-θ) := by
  have hp : SpinLocal (box t) (recordPrediction ν.val S (rim u) F) := by
    apply (recordPrediction_local _ _ _ _).mono
    intro i hi'
    refine mem_box_iff_latticeRadius_le.mpr ?_
    rw [Mirror.mem_rim.mp hi']
    omega
  rw [reading_project ν hF hi hr,reading_project ν hF hi (hr.trans_le hs)]
  exact step_norm h hs ht hu (hk.predict ν u hF) hB hp (by
    rw [projected_norm ν hF u hp]; exact hn)

end Origin
end StressTensor.Contact
end
