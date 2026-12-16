module

public import UniqueCFT.Model.Loop.Split
public import UniqueCFT.Model.Loop.Bound
public import UniqueCFT.Lattice.Curve.Arm
import Mathlib.Tactic.Ring

/-! Recovered contacts transfer to any two subwindows with rectifiable
frontiers. Duality is needed on the disk with each of the selected
windows adjoined, and never on a remainder of a cut arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Sweep.Inner.Saturation GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real Set Filter Metric MeasureTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α r u v : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {U V : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem subsequence {φ : ℕ → ℕ} (hφ : StrictMono φ) : FixedArmLimit hμ hR α (t ∘ φ) := by
  have ht := h.late.comp hφ.tendsto_atTop
  have hl := ((isSubsequentialScalingLimit_iff_magneticOrbit h.late).mp h.field).comp
    hφ.tendsto_atTop
  exact ⟨ht,(isSubsequentialScalingLimit_iff_magneticOrbit ht).mpr hl,h.scale,h.law,h.slope,
    ⟨fun a ha => (h.arms.excess a ha).comp hφ.tendsto_atTop,
    fun a b ha hb => (h.arms.contact a b ha hb).comp hφ.tendsto_atTop⟩,h.masked_subsequence hφ⟩

theorem arm_transfer (hα : 0 < α) (hr : 0 < r)
    (he : AtRadius ν t (GNS.unitContact hμ hR) r) (hu : 0 < u) (hv : 0 < v) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 r) (leftArm r (r*u)) (rightArm r (r*v)) := by
  obtain ⟨_,hs⟩ := h.scale
  have hΩ := (GNS.vacuum_information R).unit
  have hc := (GNS.reconstructed_scale hμ hR hs r hr).cut_scale hΩ hr 1 u v
  rw [mul_one] at hc
  rw [Curve.Transfers,Curve.charge_arm,hc]
  refine ⟨(h.contact_bound hα).finite hu hv,?_⟩
  have ht := he.contact v u hv hu
  rw [h.law.symm hv.le hu.le,GNS.unitContact,netContact_eq _ _ _ hu hv] at ht
  apply ht.congr
  intro j
  rw [Function.comp_apply,Curve.reading_arm _ (exp_pos _)]
  congr 1 <;> ring

theorem arm_pieces (hα : 0 < α) (hr : 0 < r)
    (he : AtRadius ν t (GNS.unitContact hμ hR) r) (hu : 0 < u) (hv : 0 < v)
    (ho : IsOpen U) (hp : IsOpen V) (hi : U ⊆ leftArm r (r*u)) (hj : V ⊆ rightArm r (r*v))
    (hc : Narrow.CurveCover (frontier U)) (hd : Narrow.CurveCover (frontier V))
    (hx : Curve.Exact (planeNet (completedGround hμ hR).net) (ball 0 r ∪ U))
    (hy : Curve.Exact (planeNet (completedGround hμ hR).net) (ball 0 r ∪ V)) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 r) U V :=
  h.subcontact (.arm r (mul_pos hr hu).le (mul_pos hr hv).le) (h.arm_transfer hα hr he hu hv)
    ho hp hi hj hc hd (h.exact_inset isOpen_ball isBounded_ball (nonempty_ball.mpr hr)
      (Curve.Inset.disk hr)) hx hy

end UniqueCFT.FixedArmLimit
end
