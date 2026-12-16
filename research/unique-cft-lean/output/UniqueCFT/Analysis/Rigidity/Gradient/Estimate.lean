module

public import UniqueCFT.Analysis.Rigidity.Gradient.Ideal
public import UniqueCFT.Analysis.Rigidity.Arc.FormalColumn
public import UniqueCFT.Analysis.Rigidity.Arc.Analytic
import Mathlib.Tactic.Positivity

/-! The gradient power estimate on a real normed space. Each formal
coordinate derivative is the lift of the directional derivative on
the corresponding basis vector. Constants absorb the basis norms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Filter Module MvPowerSeries Approx
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) {f : E → ℝ} {n : ℕ}

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
private theorem basis_analytic (h : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (f ∘ b.equivFunL.symm) 0 :=
  (show AnalyticAt ℝ f (b.equivFunL.symm 0) by simpa using h).comp
    (b.equivFunL.symm.toContinuousLinearMap.analyticAt _)

private theorem basis_derivative (h : AnalyticAt ℝ f 0) (i : ι) :
    scalar ((fun x => fderiv ℝ f x (b i)) ∘ b.equivFunL.symm) =
      pderiv i (scalar (f ∘ b.equivFunL.symm)) := by
  let := FiniteDimensional.completeSpace ℝ E
  have hg : AnalyticAt ℝ (fun x => fderiv ℝ f x (b i)) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).analyticAt _).comp h.fderiv
  apply scalar_derivative (basis_analytic b h) (basis_analytic b hg)
  have ht : Tendsto b.equivFunL.symm (𝓝 0) (𝓝 0) := by
    simpa using b.equivFunL.symm.continuous.tendsto 0
  have he : b.equivFunL.symm (Pi.single i 1) = b i := by
    apply b.equivFunL.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext j
    simp [Basis.equivFunL_apply,Finsupp.single_apply,Pi.single_apply,eq_comm]
  filter_upwards [ht.eventually h.eventually_analyticAt] with y hy
  have hd := hy.differentiableAt.hasFDerivAt.comp y b.equivFunL.symm.toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ f (b.equivFunL.symm y) (b i) =
    fderiv ℝ (f ∘ b.equivFunL.symm) y (Pi.single i 1)
  rw [hd.fderiv]
  change _ = fderiv ℝ f (b.equivFunL.symm y) (b.equivFunL.symm (Pi.single i 1))
  rw [he]

theorem gradient_estimate
    (hu : PreservesConstants (convergent ι).val.toRingHom)
    (h : AnalyticAt ℝ f 0)
    (hp : let P := scalar (f ∘ b.equivFunL.symm)
      P ^ n ∈ (Ideal.span (Set.range (fun i => pderiv i P)))^(n+1)) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), |f x|^n ≤ C*‖fderiv ℝ f x‖^(n+1) := by
  let := FiniteDimensional.completeSpace ℝ E
  let A := convergentScalar (basis_analytic b h)
  have hg (i : ι) : AnalyticAt ℝ (fun x => fderiv ℝ f x (b i)) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).analyticAt _).comp h.fderiv
  let D (i : ι) := convergentScalar (basis_analytic b (hg i))
  have hm : A^n ∈ (Ideal.span (Set.range D))^(n+1) := by
    apply hu.mem_power
    change scalar (f ∘ b.equivFunL.symm) ^ n ∈
      (Ideal.span (Set.range (fun i => scalar
        ((fun x => fderiv ℝ f x (b i)) ∘ b.equivFunL.symm))))^(n+1)
    simp only [basis_derivative b h]
    exact hp
  have g : BoundedImage (inBasis b (realize ι)) :=
    inBasis_bounded b fun a => ⟨Approx.eval a.val,realize_eq _,Conv.smooth a.property 1⟩
  have ha : inBasis b (realize ι) A = ↑(fun x => (f x : ℂ)) :=
    inBasis_rep b (u := fun x => (f x : ℂ)) (realize_scalar (basis_analytic b h))
  have hd (i : ι) : D i ∈ g.control (fun x => ‖fderiv ℝ f x‖) := by
    refine ⟨fun x => (fderiv ℝ f x (b i) : ℂ),
      inBasis_rep b (u := fun x => (fderiv ℝ f x (b i) : ℂ))
        (realize_scalar (basis_analytic b (hg i))),‖b i‖+1,by positivity,?_⟩
    apply Eventually.of_forall
    intro x
    rw [Complex.norm_real,abs_of_nonneg (norm_nonneg _),mul_comm]
    exact ((fderiv ℝ f x).le_opNorm (b i)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  simpa only [Complex.norm_real,Real.norm_eq_abs] using
    g.gradient_power ha hd (fun _ => norm_nonneg _) hm

end UniqueCFT.Rigidity.Arc
end
