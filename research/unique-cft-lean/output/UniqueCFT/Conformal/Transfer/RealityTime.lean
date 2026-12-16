module

public import UniqueCFT.Conformal.Transfer.RealityHeat
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Conjugation reverses real time. The scalar interchange on the
positive imaginary axis determines its boundary values by holomorphic
uniqueness, so no statement about a common generator core is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Filter Set Complex Diamond.Domain
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum GNS.Spectrum.Wick
open scoped InnerProductSpace Topology

private theorem axis_eq {F G : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hg : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hfc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hgc : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (he : ∀ s : ℝ, 0 ≤ s → F (vertical s) = G (vertical s)) (t : ℝ) :
    F t = G t := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hp : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  have ha : EqOn F G {z : ℂ | 0 < z.im} := by
    apply (hf.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd ho)
      hp (show vertical 1 ∈ {z : ℂ | 0 < z.im} by simp)
    have hv : Continuous vertical := continuous_ofReal.mul continuous_const
    apply mem_closure_of_tendsto ((hv.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Ioi (1 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    refine ⟨he s (zero_le_one.trans hs.le),?_⟩
    intro h
    exact hs.ne' (by simpa using congrArg Complex.im (show vertical s = vertical 1 from h))
  have hs : Tendsto (fun s : ℝ => (t : ℂ) + s * I) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (t : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun s : ℝ => (t : ℂ) + s * I) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simpa using hs.le
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hfc _ (by simp : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im})).tendsto.comp hs)
    ((hgc _ (by simp : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im})).tendsto.comp hs) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact ha (show (t : ℂ) + s * I ∈ {z : ℂ | 0 < z.im} from by simpa using hs)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem reverse_pair (t : ℝ) (x y : GNS.space R) :
    ⟪reverseVector hμ hR y,(GNS.timeGroup R Diamond.time).U t (reverseVector hμ hR x)⟫_ℂ =
      ⟪x,(GNS.timeGroup R Diamond.time).U t y⟫_ℂ := by
  let h := positiveSpectrum R Diamond.time time_future
  let F := fun (v w : GNS.space R) (z : ℂ) => ⟪v,continuation h z w⟫_ℂ
  have hd (v w) : DifferentiableOn ℂ (F v w) {z : ℂ | 0 < z.im} :=
    (innerSL ℂ v).differentiable.comp_differentiableOn (GNS.Spectrum.upper h w).hol
  have hc (v w) : ContinuousOn (F v w) {z : ℂ | 0 ≤ z.im} :=
    (innerSL ℂ v).continuous.comp_continuousOn (GNS.Spectrum.upper h w).cont
  rw [← continuation_real h,← continuation_real h]
  exact axis_eq (hd _ _) (hd _ _) (hc _ _) (hc _ _)
    (fun _ hs => reverse_heat_pair hμ hR hs x y) t

theorem reverse_time (t : ℝ) (x : GNS.space R) :
    reverseVector hμ hR ((GNS.timeGroup R Diamond.time).U t x) =
      (GNS.timeGroup R Diamond.time).U (-t) (reverseVector hμ hR x) := by
  let U := GNS.timeGroup R Diamond.time
  apply ext_inner_right ℂ
  intro y
  obtain ⟨y,rfl⟩ := (Function.Involutive.surjective (reverse_twice hμ hR)) y
  rw [reverse_inner]
  conv_rhs => rw [← inner_group U t]
  rw [← ContinuousLinearMap.comp_apply, ← U.add, add_neg_cancel, U.zero, one_apply_eq_self]
  exact (reverse_pair hμ hR t y x).symm

theorem planeConjugation_time (t : ℝ) (x : GNS.space R) :
    (planeConjugation μ).act (identification hμ hR ((GNS.timeGroup R Diamond.time).U t x)) =
      identification hμ hR ((GNS.timeGroup R Diamond.time).U (-t) (reverseVector hμ hR x)) := by
  rw [← identify_reverse, reverse_time hμ hR]

end UniqueCFT.StripWindow.Interior
end
