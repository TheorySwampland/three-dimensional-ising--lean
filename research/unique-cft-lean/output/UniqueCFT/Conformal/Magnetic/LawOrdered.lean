module

public import UniqueCFT.Conformal.Magnetic.Law
public import UniqueCFT.Conformal.Tube.Ordered
import UniqueCFT.Field.AnalyticGeometry
import UniqueCFT.Field.Analytic
import UniqueCFT.Field.Parity
import Mathlib.Analysis.Analytic.Uniqueness

/-! The dilation identity can be tested on a single open chamber per
positive even degree and multiplier. The ordered Wick slice supplies
such a chamber without any symmetry argument at tied times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}

theorem scale_of_germ (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (h : ∀ n : ℕ, 0 < n → Even n → ∀ r : ℝ, 0 < r →
      ∃ x : Config 2 n, Function.Injective x ∧
        ∀ᶠ y in 𝓝 x, K n (r • y) = r ^ (-(n:ℝ)*Δ) * K n y) :
    IsScaleCovariant μ Δ := by
  apply scale_of_kernel hμ hK
  intro n r hr x hx
  have hi {y : Config 2 n} (hy : Function.Injective y) : Function.Injective (r • y) :=
    (smul_right_injective (Point 2) hr.ne').comp hy
  by_cases hn : n = 0
  · subst n
    rw [show r • x = x from Subsingleton.elim ..]
    simp
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨y,hy,hg⟩ := h n (Nat.pos_of_ne_zero hn) he r hr
    have ha := separated_kernel_analytic hμ hK n
    let L := r • ContinuousLinearMap.id ℝ (Config 2 n)
    have hb : AnalyticOnNhd ℝ (fun z => K n (r • z)) {z | Function.Injective z} := by
      intro z hz
      exact (ha _ (hi hz)).comp (L.analyticAt z)
    have hc : AnalyticOnNhd ℝ (fun z => r ^ (-(n:ℝ)*Δ) * K n z) {z | Function.Injective z} :=
      fun z hz => analyticAt_const.mul (ha z hz)
    exact hb.eqOn_of_preconnected_of_eventuallyEq hc
      (isPreconnected_distinct_config n) hy hg hx
  · have hs := spin_flip_of_scaling_limit hμ
    rw [hs.odd_kernel hK ho (hi hx),hs.odd_kernel hK ho hx,mul_zero]

theorem scale_of_even_ordered (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (h : ∀ n : ℕ, 0 < n → Even n → ∀ r : ℝ, 0 < r →
      ∀ x ∈ orderedPositiveTimeRegion 2 n,
        K n (r • x) = r ^ (-(n:ℝ)*Δ) * K n x) :
    IsScaleCovariant μ Δ := by
  apply scale_of_germ hμ hK
  intro n hn he r hr
  obtain ⟨x,hx⟩ := Tube.ordered_nonempty n
  exact ⟨x,Tube.ordered_injective hx,
    ((Tube.ordered_open n).eventually_mem hx).mono (h n hn he r hr)⟩

/-- Input from a Wightman identity stated at arbitrary arity. -/
theorem scale_of_time_ordered (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (h : ∀ n (r : ℝ), 0 < r → ∀ x ∈ orderedPositiveTimeRegion 2 n,
      K n (r • x) = r ^ (-(n:ℝ)*Δ) * K n x) :
    IsScaleCovariant μ Δ :=
  scale_of_even_ordered hμ hK (fun n _ _ => h n)

end UniqueCFT.Magnetic
end
