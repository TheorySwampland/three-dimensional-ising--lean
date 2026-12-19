module

public import StressTensor.IsingIII.RadialSpin.Odd.Collision.Kernel
import StressTensor.IsingIII.RadialSpin.Odd.Flux.Test
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! The inner insertion and the outer reading stay outside a ball
around every point of the annulus. Reflecting a compact test then
transfers weak conservation from the first slot to the second. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Collision

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace
open scoped ContDiff
open Joint.Probe (packet packet_local)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {J T : Field μ} {Y : Space μ}

def annulus : Set (Point 2) := {x | 1/8 < radius x ∧ radius x < 1/4}

variable {d e : ℝ}

theorem left_div_degree (hJ : Conserved hμ hcf.1 d J) (hT : Conserved hμ hcf.1 e T)
    (hs : 0 < s) (hs' : s ≤ 1/1024) (Y : Space μ) :
    Flux.LeftDiv (kernelDegree hμ hcf.1 d e J T s Y) annulus := by
  intro b i j f hf hu
  let F := insertAt hμ hcf.1 e (T i j) 0 s
  have hb : Bounded F := insert_bounded hμ hcf.1 (hT.mode i j) 0 s
  have ho (x : Point 2) (hx : x ∈ tsupport ⇑f) :
      packet (μ := μ) F Y.val ∈ localSpace μ (outsideAt x (2*s)) := by
    obtain ⟨hl,hr⟩ := hu hx
    have hy := below_outside μ Y.property
    rw [← outsideAt_zero] at hy
    exact packet_local hb
      (localSpace_mono μ (separated_ball (by rw [sub_zero]; linarith only [hs', hl]))
        (insert_inside hμ hcf.1 e (T i j) 0 hs))
      (localSpace_mono μ (outsideAt_subset (by rw [sub_zero]; linarith only [hs', hr])) hy)
  refine Eq.trans ?_ (weak_divergence hμ hcf (fun k => J k b) (fun k => hJ.mode k b)
    (hJ.div b) hs f hf ho)
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae (.of_forall fun x => ?_)
  exact congrArg (· * partialTest k f x)
    (bind_inner (insert_bounded hμ hcf.1 (hJ.mode k b) x s) hb Y.val)

private theorem reflect_test {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hu : tsupport ⇑f ⊆ annulus) :
    ∃ g : RealTest, HasCompactSupport (g : Point 2 → ℝ) ∧ tsupport ⇑g ⊆ annulus ∧
      ∀ i x, partialTest i g x = -partialTest i f (-x) := by
  let e := Homeomorph.neg (Point 2)
  have hc := hf.comp_homeomorph e
  have hd : ContDiff ℝ ∞ (f ∘ e) := f.smooth'.comp (show ContDiff ℝ ∞ (fun x : Point 2 => -x)
    from by fun_prop)
  let g : RealTest := hc.toSchwartzMap hd
  refine ⟨g, hc, ?_, ?_⟩
  · change closure (Function.support (f ∘ e)) ⊆ annulus
    rw [Function.support_comp_eq_preimage, ← e.preimage_closure]
    intro x hx
    have he := hu (show -x ∈ tsupport ⇑f from hx)
    simpa [annulus, radius] using he
  · intro i x
    have he := (f.hasFDerivAt (-x)).comp x (hasFDerivAt_id (𝕜 := ℝ) x).neg
    rw [Ward.partial_apply, Ward.partial_apply, show ⇑g = f ∘ Neg.neg from rfl, he.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]

theorem right_div_degree (hJ : Conserved hμ hcf.1 d J) (hT : Conserved hμ hcf.1 e T)
    (hs : 0 < s) (hs' : s ≤ 1/1024) (hY : UniqueCFT.Radial.Primary hμ hcf.1 d Y) :
    Flux.RightDiv (kernelDegree hμ hcf.1 d e J T s Y) annulus := by
  intro a b j f hf hu
  obtain ⟨g,hg,hv,hd⟩ := reflect_test hf hu
  have hz := left_div_degree hμ hcf hT hJ hs hs' Y j a b g hg hv
  refine Eq.trans ?_ ((congrArg Neg.neg hz).trans neg_zero)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_neg]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [hd, neg_neg, mul_neg, neg_neg]
  by_cases hx : x ∈ tsupport ⇑(partialTest i f)
  · rw [kernel_swap_degree hμ hcf hJ hT hs hs' hY (hu (Flux.partial_support i f hx)).2]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

theorem left_div (hJ : Conserved hμ hcf.1 3 J) (hT : Conserved hμ hcf.1 3 T)
    (hs : 0 < s) (hs' : s ≤ 1/1024) (Y : Space μ) :
    Flux.LeftDiv (kernel hμ hcf.1 J T s Y) annulus :=
  left_div_degree hμ hcf hJ hT hs hs' Y

theorem right_div (hJ : Conserved hμ hcf.1 3 J) (hT : Conserved hμ hcf.1 3 T)
    (hs : 0 < s) (hs' : s ≤ 1/1024) (hY : UniqueCFT.Radial.Primary hμ hcf.1 3 Y) :
    Flux.RightDiv (kernel hμ hcf.1 J T s Y) annulus :=
  right_div_degree hμ hcf hJ hT hs hs' hY

end StressTensor.IsingIII.RadialSpin.Odd.Collision
end
