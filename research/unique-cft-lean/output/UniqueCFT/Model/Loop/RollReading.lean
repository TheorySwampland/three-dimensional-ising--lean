module

public import UniqueCFT.Model.Loop.RollShifted
public import UniqueCFT.Model.Loop.BentContact
import Mathlib.Tactic.Linarith

/-! Each individual sample has physical scale exp(t+v) times the
active radius. The logarithmic displacement is handled before invoking
the common transverse-disk comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Metric Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open Geometry.Roll Selection Selection.Loop Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {x k κ ℓ C : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (ha : ∀ τ, FixedArmLimit hμ hR α τ → GNS.UnitAcross hμ hR τ)
    (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t (GNS.unitContact hμ hR) r)

include h hα ha hg

theorem front_point (hQ : Q.Centered) (hB : ∀ z, Q.weight z ≤ C)
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (hh : 0 ≤ ℓ) (hb : k+2*(ℓ*C) ≤ x/2)
    (u : RollPoint) (hu : OnArc u) :
    Tendsto (fun n => Q.frontRead (planeEntropy ν) (t n) x k ℓ u)
      atTop (𝓝 (frontCharge hμ hR Q x k ℓ u)) := by
  have hl := hu.length hQ hB hh
  exact h.moving_scale hα hg u.1.1 hu.pos fun τ ht _ =>
    ht.rolling_disk hα (ha τ ht) hu.ratio hu.phase hx hk hl.1 ((add_le_add le_rfl hl.2).trans hb)

theorem linear_point (hQ : Q.Centered) (hB : ∀ z, Q.weight z ≤ C)
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048)) (hh : 0 ≤ ℓ) (hb : 2*(ℓ*C) ≤ x/2)
    (u : RollPoint) (hu : OnArc u) :
    Tendsto (fun n => Q.linearRead (planeEntropy ν) (t n) x κ ℓ u)
      atTop (𝓝 (linearCharge hμ hR Q x κ ℓ u)) := by
  have hl := hu.length hQ hB hh
  exact h.moving_scale hα hg u.1.1 hu.pos fun τ ht _ =>
    ht.straight_disk hα (ha τ ht) hu.ratio hu.phase hκ hx ⟨hl.1,hl.2.trans hb⟩

theorem front_passage (hQ : Q.Centered) (hC : 0 < C) (hB : ∀ z, Q.weight z ≤ C)
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (hh : 0 ≤ ℓ) (hb : k+2*(ℓ*C) ≤ x/2) :
    Integrable (frontCharge hμ hR Q x k ℓ) Q.rollLaw ∧
      Tendsto (fun n => ∫ u, Q.frontRead (planeEntropy ν) (t n) x k ℓ u ∂Q.rollLaw)
        atTop (𝓝 (∫ u, frontCharge hμ hR Q x k ℓ u ∂Q.rollLaw)) := by
  obtain ⟨_,_,he⟩ := average_front hg hQ hC hB hx hk
  obtain ⟨hi,_,ht⟩ := he ℓ hh hb (h.front_point hα ha hg hQ hB hx hk hh hb)
  exact ⟨hi,ht⟩

theorem linear_passage (hQ : Q.Centered) (hC : 0 < C) (hB : ∀ z, Q.weight z ≤ C)
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048))
    (hh : 0 ≤ ℓ) (hb : 2*(ℓ*C) ≤ x/2) :
    Tendsto (fun n => ∫ u, Q.linearRead (planeEntropy ν) (t n) x κ ℓ u ∂Q.rollLaw)
      atTop (𝓝 (∫ u, linearCharge hμ hR Q x κ ℓ u ∂Q.rollLaw)) ∧
    (∫ u, linearCharge hμ hR Q x κ ℓ u ∂Q.rollLaw) ≤
      ∫ u, frontCharge hμ hR Q x 0 ℓ u ∂Q.rollLaw := by
  obtain ⟨hi,ht⟩ := average_linear hg hQ hB hκ hx hh hb
    (h.linear_point hα ha hg hQ hB hκ hx hh hb)
  have hx' : x ∈ Ioc 0 (1/32) := ⟨hx.1,by linarith only [hx.2,hκ.2]⟩
  have hj := (h.front_passage hα ha hg hQ hC hB hx' le_rfl hh (by rwa [zero_add])).1
  exact ⟨ht,integral_mono_ae hi hj ((ae_onArc Q).mono fun _ hu =>
    h.sample_order hα hQ hB hκ hx hh hb hu)⟩

end UniqueCFT.FixedArmLimit
end
