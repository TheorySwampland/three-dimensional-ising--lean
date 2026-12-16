module

public import UniqueCFT.Field.Spectrum.Reflection
public import UniqueCFT.Field.Ordered.Total

/-! Reflection positivity for all square-integrable observables on
the open future, obtained from the actual Wightman Gram matrix.
No conditional independence across the plane is used here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace ComplexConjugate

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private theorem positive_gram (J : X →ₗᵢ[ℂ] X) (v : ι → X) (w : ι → Y)
    (h : ∀ i j, ⟪J (v i),v j⟫_ℂ = ⟪w i,w j⟫_ℂ) {x : X}
    (hx : x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    0 ≤ (⟪J x,x⟫_ℂ).re := by
  have he (p q : ι →₀ ℂ) :
      ⟪J (Finsupp.linearCombination ℂ v p),Finsupp.linearCombination ℂ v q⟫_ℂ =
        ⟪Finsupp.linearCombination ℂ w p,Finsupp.linearCombination ℂ w q⟫_ℂ := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p r hp hr => simp only [map_add, inner_add_left, hp, hr]
    | single i c =>
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q r hq hr => simp only [map_add, inner_add_right, hq, hr]
      | single j t =>
        simp only [Finsupp.linearCombination_single, map_smul, inner_smul_left, inner_smul_right,
          h i j]
  have hc : IsClosed {z : X | 0 ≤ (⟪J z,z⟫_ℂ).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp (J.continuous.inner continuous_id))
  rw [← Finsupp.range_linearCombination] at hx
  refine hc.closure_subset_iff.mpr ?_ hx
  rintro _ ⟨p,rfl⟩
  change 0 ≤ (⟪J (Finsupp.linearCombination ℂ v p),Finsupp.linearCombination ℂ v p⟫_ℂ).re
  rw [he]
  change 0 ≤ RCLike.re (K := ℂ)
    ⟪Finsupp.linearCombination ℂ w p,Finsupp.linearCombination ℂ w p⟫_ℂ
  rw [inner_self_eq_norm_sq]
  exact sq_nonneg _

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {E : Euclidean 2} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)
    {θ : TemperedField → TemperedField}
    (hp : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    (hθ : ∀ ω f, θ ω f = ω (reflectTest f))

include hμ h hE hθ in
theorem reflected_nonneg {x : Lp ℂ 2 μ.toMeasure}
    (hx : x ∈ lpMeas ℂ ℂ (Coupling.localField positiveTime) 2 μ.toMeasure) :
    0 ≤ (⟪Lp.compMeasurePreservingₗᵢ ℂ θ hp x,x⟫_ℂ).re := by
  let v := fun u : Pair.wordIndex => u.2.vector hμ
  have hr : Set.range v = OrderedTest.vectors hμ := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.1,u.2,rfl⟩
    · rintro ⟨n,u,rfl⟩
      exact ⟨⟨n,u⟩,rfl⟩
  refine positive_gram _ v h.words ?_ (by rw [hr]; exact OrderedTest.total hμ hx)
  intro u w
  rw [L2.inner_def, Pair.words, Pair.words, h.inner_word_integral hE hθ u.2 w.2]
  apply integral_congr_ae
  have h₁ : Lp.compMeasurePreservingₗᵢ ℂ θ hp (v u) =ᵐ[μ.toMeasure] u.2.eval ∘ θ :=
    (Lp.coeFn_compMeasurePreserving _ hp).trans
      (hp.quasiMeasurePreserving.ae_eq_comp (u.2.vector_ae hμ))
  have h₂ : v w =ᵐ[μ.toMeasure] w.2.eval := w.2.vector_ae hμ
  filter_upwards [h₁,h₂] with ω hu hw
  rw [hu, hw, RCLike.inner_apply, Function.comp_apply, mul_comm]

end UniqueCFT.GNS.Spectrum.Wick
end
