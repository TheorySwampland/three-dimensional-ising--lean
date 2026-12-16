module

public import UniqueCFT.Field.GNS.Wightman
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Isometric transport from a total family with a specified Gram
matrix. The source may be overcomplete. The linear extension therefore
goes through the seminorm on all formal finite combinations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open scoped InnerProductSpace

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

def Total (v : ι → X) : Prop := Dense (Submodule.span ℂ (Set.range v) : Set X)

theorem total_iff {v : ι → X} :
    Total v ↔ DenseRange (Finsupp.linearCombination ℂ v) := by
  rw [Total, ← Finsupp.range_linearCombination]
  rfl

theorem total_words {d : ℕ} [NeZero d] (R : QFTInfra.WightmanAxiom.WightmanFamily d) :
    Total (vector R) := by
  apply total_iff.mpr
  have he : Finsupp.linearCombination ℂ (vector R) = (family R).lift := by
    ext u
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul]
    rfl
  rw [he]
  exact (family R).dense_lift

theorem Total.induction {v : ι → X} (hv : Total v) {P : X → Prop}
    (hclosed : IsClosed {x | P x}) (h : ∀ i, P (v i)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ c : ℂ, ∀ x, P x → P (c • x)) (x : X) :
    P x := by
  apply hclosed.closure_subset_iff.mpr _ (hv x)
  intro y hy
  change P y
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

theorem Total.surjective [CompleteSpace X] {v : ι → Y} (hv : Total v)
    (U : X →ₗᵢ[ℂ] Y) (h : ∀ i, v i ∈ Set.range U) : Function.Surjective U := by
  have hs : Submodule.span ℂ (Set.range v) ≤ U.toLinearMap.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact h i
  intro y
  exact U.isometry.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
    (show (Submodule.span ℂ (Set.range v) : Set Y) ⊆ Set.range U from hs) (hv y)

variable {v : ι → X} {w : ι → Y}

def SameGram (v : ι → X) (w : ι → Y) : Prop := ∀ i j, ⟪w i,w j⟫_ℂ = ⟪v i,v j⟫_ℂ

theorem SameGram.inner (h : SameGram v w) (p q : ι →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ w p,Finsupp.linearCombination ℂ w q⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ v p,Finsupp.linearCombination ℂ v q⟫_ℂ := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => simp only [map_add, inner_add_left, hp, hr]
  | single i c =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q r hq hr => simp only [map_add, inner_add_right, hq, hr]
    | single j t =>
      simp only [Finsupp.linearCombination_single, inner_smul_left, inner_smul_right, h i j]

theorem SameGram.norm (h : SameGram v w) (p : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ w p‖ = ‖Finsupp.linearCombination ℂ v p‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h.inner]

variable [CompleteSpace Y]

def SameGram.isometry (h : SameGram v w) (hv : Total v) : X →ₗᵢ[ℂ] Y :=
  (Finsupp.linearCombination ℂ w).extendOfIsometry (total_iff.mp hv) h.norm

theorem SameGram.isometry_apply (h : SameGram v w) (hv : Total v) (i : ι) :
    h.isometry hv (v i) = w i := by
  simpa only [SameGram.isometry, Finsupp.linearCombination_single, one_smul] using
    (Finsupp.linearCombination ℂ w).extendOfIsometry_eq (total_iff.mp hv) h.norm
      (Finsupp.single i 1)

variable [CompleteSpace X]

def SameGram.unitary (h : SameGram v w) (hv : Total v) (hw : Total w) : X ≃ₗᵢ[ℂ] Y :=
  LinearIsometryEquiv.ofSurjective (h.isometry hv)
    (hw.surjective _ fun i => ⟨v i,h.isometry_apply hv i⟩)

theorem SameGram.unitary_apply (h : SameGram v w) (hv : Total v) (hw : Total w) (i : ι) :
    h.unitary hv hw (v i) = w i := h.isometry_apply hv i

end UniqueCFT.GNS.Spectrum.Wick
end
