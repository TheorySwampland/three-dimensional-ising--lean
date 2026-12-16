module

public import UniqueCFT.Conformal.Radial.MarkWard
public import UniqueCFT.Analysis.Rigidity.Ward.Constant

/-! Reading a primary kernel through a real section gives the
zero-generator Ward equation. The primary kernel only needs to be
identified on separated configurations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Rigidity.Ward

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem ward_pull {K : Rigidity.Ward.Kernel ι E A}
    (r : A →L[ℝ] ℝ) (s : ℝ →L[ℝ] A) (hr : ∀ a, s (r a) = a)
    (P : E →ₗ[ℝ] ↥(scalarLevel hμ hcf)) (J : ↥(scalarLevel hμ hcf) → E)
    (hp : ∀ u, P (J u) = u)
    (hk : ∀ x ∈ (Rigidity.Profile.separation ι).region, ∀ u, r (K x u) = primaryValue hμ hcf x (P ∘ u))
    (hd : ∀ x ∈ (Rigidity.Profile.separation ι).region, Joint K x) : WardLaw 0 K := by
  let G : Rigidity.Ward.Kernel ι (scalarLevel hμ hcf) ℝ :=
    fun x v => r (K x (J ∘ v))
  have he (x : Rigidity.Profile.Config ι) (hx : x ∈ (Rigidity.Profile.separation ι).region) (v : ι → scalarLevel hμ hcf) :
      G x v = primaryValue hμ hcf x v := by
    unfold G
    rw [hk x hx,show P ∘ J ∘ v = v from funext (fun i => hp _)]
  have hf (x : Rigidity.Profile.Config ι) (hx : x ∈ (Rigidity.Profile.separation ι).region) (v : ι → scalarLevel hμ hcf) :
      DifferentiableAt ℝ (fun y => G y v) x :=
    r.differentiableAt.comp x (((hd x hx).diff (J ∘ v)).comp
      (f := fun y => (y,J ∘ v)) x (differentiableAt_id.prodMk (differentiableAt_const _)))
  apply (product_ward hμ hcf he hf).pull_zero P (map_zero P) s
  intro x hx u
  rw [he x hx,← hk x hx,hr]

end UniqueCFT.Radial.Mark
end
