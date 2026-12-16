module

public import UniqueCFT.Conformal.WardDirection
public import UniqueCFT.Field.AnalyticGeometry
public import UniqueCFT.Field.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! The scalar conformal Ward operator preserves real analyticity. For each
order and direction, its vanishing on one open patch of configurations
determines its value everywhere off the diagonals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {n : ℕ} {Δ : ℝ} {K : CorrelationKernel} {b : Point 2}

/-- The first variation for a magnetic kernel in a fixed direction. -/
def wardOperator (Δ : ℝ) (b : Point 2) (S : Config 2 n → ℝ) (x : Config 2 n) : ℝ :=
  fderiv ℝ S x (fun i => wardVector b (x i)) + (2 * Δ * ∑ i, b ⬝ᵥ x i) * S x

private theorem analyticAt_coord (x : Config 2 n) (i : Fin n) (j : Fin 3) :
    AnalyticAt ℝ (fun y : Config 2 n => y i j) x :=
  ((ContinuousLinearMap.proj j : Point 2 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2)).analyticAt x

private theorem analyticAt_fixed_dot (x : Config 2 n) (i : Fin n) (b : Point 2) :
    AnalyticAt ℝ (fun y : Config 2 n => b ⬝ᵥ y i) x := by
  unfold dotProduct
  exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_coord x i j)

private theorem analyticAt_ward_velocity (x : Config 2 n) (b : Point 2) :
    AnalyticAt ℝ (fun y : Config 2 n => fun i => wardVector b (y i)) x := by
  apply AnalyticAt.pi
  intro i
  have hy : AnalyticAt ℝ (fun y : Config 2 n => y i) x :=
    (ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2).analyticAt x
  have hq : AnalyticAt ℝ (fun y : Config 2 n => sqLength (y i)) x := by
    unfold sqLength dotProduct
    exact Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_coord x i j).mul (analyticAt_coord x i j)
  exact ((analyticAt_const.mul (analyticAt_fixed_dot x i b)).smul hy).sub
    (hq.smul analyticAt_const)

/-- Analyticity of the Ward expression needs only analyticity of the kernel
at the chosen configuration. -/
theorem analyticAt_wardOperator {S : Config 2 n → ℝ} {x : Config 2 n}
    (hs : AnalyticAt ℝ S x) (Δ : ℝ) (b : Point 2) :
    AnalyticAt ℝ (wardOperator Δ b S) x := by
  have ha : AnalyticAt ℝ (fun y : Config 2 n => ∑ i, b ⬝ᵥ y i) x :=
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_fixed_dot x i b
  let ev := ContinuousLinearMap.id ℝ (Config 2 n →L[ℝ] ℝ)
  have hd := (ev.analyticAt_bilinear _).comp₂ hs.fderiv (analyticAt_ward_velocity x b)
  exact hd.add ((analyticAt_const.mul ha).mul hs)

/-- A nonempty open germ is enough at each fixed order and direction. -/
theorem wardOperator_eq_zero_of_germ {S : Config 2 n → ℝ}
    (hs : AnalyticOnNhd ℝ S {x | Function.Injective x})
    {x : Config 2 n} (hx : Function.Injective x)
    (hg : ∀ᶠ y in 𝓝 x, wardOperator Δ b S y = 0) :
    ∀ y, Function.Injective y → wardOperator Δ b S y = 0 := by
  have ha : AnalyticOnNhd ℝ (wardOperator Δ b S) {y | Function.Injective y} :=
    fun y hy => analyticAt_wardOperator (hs y hy) Δ b
  have he := ha.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℝ))) (isPreconnected_distinct_config n) hx hg
  exact fun _ hy => he hy

/-- The open patch can depend on both the order and the direction. -/
def LocalWardIdentity (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ n (b : Point 2), ∃ x : Config 2 n, Function.Injective x ∧
    ∀ᶠ y in 𝓝 x, wardOperator Δ b (K n) y = 0

/-- Local Ward identities extend to every separated configuration of
every weak limit of the variance-normalized critical magnetization. -/
theorem ward_of_local {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (h : LocalWardIdentity Δ K) : WardIdentity Δ K := by
  intro n x hx b
  obtain ⟨y, hy, hg⟩ := h n b
  exact wardOperator_eq_zero_of_germ (separated_kernel_analytic (ν := ν) hμ hK n) hy hg x hx

end UniqueCFT
end
