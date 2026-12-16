module

public import UniqueCFT.Conformal.Modular.Locality.Order
public import UniqueCFT.Conformal.Modular.Locality.Turns
public import UniqueCFT.Conformal.Modular.Locality.Transfer
import Mathlib.Tactic.Ring

/-! In the exchanged frame the two displaced observations move together.
Their normal separation remains fixed. The resulting holomorphic strip
has exactly the width of the spatial gap between the two groups. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Locality

open MeasureTheory Entropy Entropy.Planar Entropy.Kosaki Coupling
open StripWindow.Interior StripWindow.Interior.Bilateral
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

open UniqueCFT.Transfer (proxyBall)

theorem rightTurn_embedding (e : Circle) (α : ℝ) : MeasurableEmbedding (rightTurn e α) := by
  have h₀ (ω : TemperedField) : tick 0 ω = ω := by
    rw [tick,show timeShiftVec 2 0 = 0 by ext i; simp [timeShiftVec],Coupling.shift_zero]
  let E : TemperedField ≃ᵐ TemperedField := {
    toFun := tick (-α)
    invFun := tick α
    left_inv := fun ω => by rw [tick_add,add_neg_cancel,h₀]
    right_inv := fun ω => by rw [tick_add,neg_add_cancel,h₀]
    measurable_toFun := (tick (-α)).continuous.measurable
    measurable_invFun := (tick α).continuous.measurable }
  exact (E.trans (tilt e).sample).measurableEmbedding

theorem turned_shift (e : Circle) (α β s : ℝ) (ω : TemperedField) :
    rightTurn e β (Coupling.shift (s • Diamond.space 0) (tick (β-α) ω)) =
      tick s (rightTurn e α ω) := by
  have hc (v : Point 2) (u : TemperedField) :
      tick (-β) (Coupling.shift v u) = Coupling.shift v (tick (-β) u) := by
    rw [tick,compose_shift,compose_shift,add_comm (timeShiftVec 2 (-β)) v]
  rw [rightTurn,rightTurn,hc,tick_add,tilt_tick,show -β+(β-α) = -α by ring]

variable (e : Circle) {ξ η : space R} {w x y : Lp ℂ 2 μ.toMeasure}
    {m : TemperedField → ℝ} {α β h : ℝ}

theorem turn_correlator
    (hx : x =ᵐ[μ.toMeasure] leftWord e α h (identification hμ hR ξ).val w)
    (hy : y =ᵐ[μ.toMeasure] rightWord e β h (identification hμ hR η).val m) (s : ℝ) :
    (∫ ω, conj (x (timeMirror.sample ω)) *
      y (Coupling.shift ((-s) • Diamond.space 0) (tick (β-α) ω)) ∂μ.toMeasure) =
      correlator hμ hR ξ η w m h s := by
  have hp := (shift_preserving hμ ((-s) • Diamond.space 0)).comp (tick_preserving hμ (β-α))
  unfold correlator
  conv_rhs => rw [← (rightTurn_preserving hμ e α).integral_comp (rightTurn_embedding e α)]
  apply integral_congr_ae
  filter_upwards [(timeMirror.preserving hμ).quasiMeasurePreserving.ae_eq_comp hx,
    hp.quasiMeasurePreserving.ae_eq_comp hy] with ω a b
  simp only [Function.comp_apply,leftWord,rightWord] at a b
  have hl : leftTurn e α (timeMirror.sample ω) = rightTurn e α ω := by
    rw [leftTurn,timeMirror_involutive,rightTurn]
  rw [a,b,hl,turned_shift,tick_add,map_mul,starRingEnd_self_apply,
    show -h + -s = -(h+s) by ring]

variable (o b : ℂ) {r : ℝ} (hr : 0 < r)

theorem horizontal_correlator (hr : 0 < r) (hd : 0 < rightEdge e b r - leftEdge e o r)
    (hξ : (identification hμ hR ξ).val ∈ lpMeas ℂ ℂ
      (localGerm {z | -(leftEdge e o r - r) < height (-e) z}) 2 μ.toMeasure)
    (hb : bounded (identification hμ hR ξ).val)
    (hη : (identification hμ hR η).val ∈ lpMeas ℂ ℂ
      (localGerm {z | rightEdge e b r + r < height e z}) 2 μ.toMeasure)
    (hw : w ∈ lpMeas ℂ ℂ (localField (proxyBall o r)) 2 μ.toMeasure)
    (hm : RecordBound μ.toMeasure globalGerm m)
    (hl : AEStronglyMeasurable[localGerm (Metric.ball b r)] m μ.toMeasure) (h : ℝ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | |z.im| < rightEdge e b r - leftEdge e o r} ∧
      ∀ s : ℝ, F s = correlator hμ hR ξ η w m h s := by
  obtain ⟨x,hx,he⟩ := left_word hμ e o hr h hξ hb hw
  obtain ⟨y,hy,hf⟩ := right_word hμ e b hr h hη hm hl
  obtain ⟨F,hF,hg⟩ := horizontal_extension hμ hR hd hx hy
  exact ⟨F,hF,fun s => (hg s).trans (turn_correlator hμ hR e he hf s)⟩

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
