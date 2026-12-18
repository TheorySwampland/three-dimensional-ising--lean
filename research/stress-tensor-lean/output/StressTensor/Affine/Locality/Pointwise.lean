module

public import StressTensor.Affine.Locality.Change
public import StressTensor.Affine.Locality.Shell
public import StressTensor.Affine.Norm.Pad

/-! The posterior comparison on the separating shell controls the
conditional score on the inner patch, at every fixed Gaussian input. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Mixing UniqueCFT.Observation
open UniqueCFT.Entropy (readPattern)
open UniqueCFT.Transfer (shell)
open UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {ν : CriticalState} {D T : Finset Site} {b c : Site → ℝ} {y z : Space D}
    {d : ℝ} {o : Site} {r : ℕ} {B : Finset ↥D}

def support (B : Finset ↥D) := stencil (B.image Subtype.val)

def innerTangent (D : Finset Site) (b : Site → ℝ) (B : Finset ↥D)
    (u : Site → Point 2) (γ : Site → ℝ) (ω : State D) : Space D :=
  select B (direction D b u γ ω) 0

theorem inner_local (u : Site → Point 2) (γ : Site → ℝ) (f : Space D → Space D → ℝ) :
    SpinLocal (support B) (fun σ =>
      f (Norm.innerSignal D b B (readPattern (stencil D) σ))
        (innerTangent D b B u γ (readPattern (stencil D) σ))) := by
  intro σ τ h
  have hs (i : ↥D) (hi : i ∈ B) : i.val ∈ B.image Subtype.val := Finset.mem_image_of_mem _ hi
  have h₀ (i : ↥D) (hi : i ∈ B) : spinValue σ i.val = spinValue τ i.val := by
    simp only [spinValue, h _ (mem_stencil _ (hs i hi))]
  have h₁ (i : ↥D) (hi : i ∈ B) (j : Fin 3) :
      Ward.spinDifference 1 j σ i.val = Ward.spinDifference 1 j τ i.val := by
    simp only [Ward.spinDifference, spinValue, h _ (plus_mem _ (hs i hi) j),
      h _ (minus_mem _ (hs i hi) j)]
  simp only [Norm.innerSignal, innerTangent, signal_read, direction_read]
  congr 1
  · ext i
    by_cases hi : i ∈ B
    · simp only [select_apply, hi, ite_true, rawSignal, h₀ i hi]
    simp [hi]
  · ext i
    by_cases hi : i ∈ B
    · simp only [select_apply, hi, ite_true, rawDirection, change, h₀ i hi,
        h₁ i hi]
    simp [hi]

def adjusted (ν : CriticalState) (D : Finset Site) (B : Finset ↥D) (b c : Site → ℝ)
    (hw : shell o r ⊆ stencil D) (y z : Space D) (d : ℝ) (ω : State D) : ℝ :=
  Norm.outerPrior ν D b B y ω * tilt ν (outside B b) (outside B c) hw y z d ω

theorem Comparison.pointwise
    (h : Comparison ν (support B) T o r (outside B b) (outside B c) y z d)
    (hw : shell o r ⊆ stencil D) (hd : 0 ≤ d) (u : Site → Point 2) (γ : Site → ℝ) (t : Space D) :
    let p := Norm.outerPrior ν D b B y
    let q := Norm.outerPrior ν D c B z
    let p' := adjusted ν D B b c hw y z d
    let S := Norm.innerSignal D b B
    let V := innerTangent D b B u γ
    |Local.score q S V t - Local.score p S V t| ≤
      3 * (Mixture.density q S t)⁻¹ * d * max |Norm.tangentDensity p S V t| |Norm.tangentDensity p' S V t| := by
  let S := Norm.innerSignal D b B
  let V := innerTangent D b B u γ
  have hp (a : Site → ℝ) (x : Space D) : 0 < Mixture.density (Norm.outerPrior ν D a B x) S t :=
    density_pos _ S (posterior_nonneg _ _ (prior_nonneg ν D) (prior_total ν D) x)
      (sum_posterior _ _ (prior_nonneg ν D) (prior_total ν D) x) t
  refine log_derivative_le (hp b y) (hp c z) hd ?_
    (Local.weighted_score _ S V t (hp b y).ne') ?_
  · rw [outerPrior_eq, outerPrior_eq]
    exact h.density hw (F := fun ω => Gaussian.kernel (S ω) t)
      (inner_local (b := b) u γ (fun s _ => Gaussian.kernel s t)) (fun _ => (Gaussian.kernel_pos _ _).le)
  · rw [Local.weighted_score _ _ _ _ (hp c z).ne']
    simp only [adjusted, outerPrior_eq, Norm.tangentDensity]
    exact h.tangent hw (F := fun ω => Gaussian.kernel (S ω) t * ⟪V ω, t - S ω⟫)
      (inner_local (b := b) u γ (fun s v => Gaussian.kernel s t * ⟪v, t - s⟫))

end StressTensor.Affine.Locality
end
