module

public import UniqueCFT.Observation.MaskReadout

/-! Separate signals into their restrictions to an active set and its
exterior. Both finite ranges use their true L² inner products. They need
not contain every L² function on the corresponding region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (W : Submodule ℝ (Lp ℝ 2 μ))

/-- Restriction of a spatial report vector, with a smaller reference measure. -/
def restrictSignal (D : Set X) : W →ₗ[ℝ] Lp ℝ 2 (μ.restrict D) where
  toFun v := ((Lp.memLp v.val).restrict D).toLp _
  map_add' v w :=
    (MemLp.toLp_congr _ (((Lp.memLp v.val).restrict D).add ((Lp.memLp w.val).restrict D))
      (ae_restrict_of_ae (Lp.coeFn_add v.val w.val))).trans (MemLp.toLp_add _ _)
  map_smul' a v :=
    (MemLp.toLp_congr _ (((Lp.memLp v.val).restrict D).const_smul a)
      (ae_restrict_of_ae (Lp.coeFn_smul a v.val))).trans (MemLp.toLp_const_smul _ _)

def restrictedSpace (D : Set X) : Submodule ℝ (Lp ℝ 2 (μ.restrict D)) :=
  LinearMap.range (restrictSignal W D)

instance (D : Set X) : MeasurableSpace (restrictedSpace W D) := borel _

instance (D : Set X) : BorelSpace (restrictedSpace W D) := ⟨rfl⟩

instance (D : Set X) [FiniteDimensional ℝ W] : FiniteDimensional ℝ (restrictedSpace W D) :=
  LinearMap.finiteDimensional_range _

/-- The restriction viewed as a surjection onto the actual finite range. -/
def restrictVector (D : Set X) : W →ₗ[ℝ] restrictedSpace W D :=
  (restrictSignal W D).rangeRestrict

theorem restrictVector_surjective (D : Set X) : Function.Surjective (restrictVector W D) :=
  fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩

theorem restrictVector_ae (D : Set X) (v : W) :
    ⇑(restrictVector W D v).val =ᵐ[μ.restrict D] ⇑v.val :=
  ((Lp.memLp v.val).restrict D).coeFn_toLp

theorem restrictVector_inner (D : Set X) (v w : W) :
    ⟪restrictVector W D v, restrictVector W D w⟫ = ∫ x in D, v.val x * w.val x ∂μ := by
  rw [Submodule.coe_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [restrictVector_ae W D v, restrictVector_ae W D w] with x hx hy
  rw [Real.inner_apply, hx, hy]

variable (hS : MeasurableSet S)

/-- The exterior is the first coordinate, as in the conditional likelihood. -/
def splitWindow (hS : MeasurableSet S) : W →ₗᵢ[ℝ] WithLp 2 (restrictedSpace W Sᶜ × restrictedSpace W S) where
  toFun v := WithLp.toLp 2 (restrictVector W Sᶜ v, restrictVector W S v)
  map_add' v w := congrArg (WithLp.toLp 2) (Prod.ext (map_add (restrictVector W Sᶜ) v w)
    (map_add (restrictVector W S) v w))
  map_smul' a v := congrArg (WithLp.toLp 2) (Prod.ext (map_smul (restrictVector W Sᶜ) a v)
    (map_smul (restrictVector W S) a v))
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    change ⟪restrictVector W Sᶜ v, restrictVector W Sᶜ v⟫ +
      ⟪restrictVector W S v, restrictVector W S v⟫ = ⟪v, v⟫
    rw [restrictVector_inner, restrictVector_inner, add_comm, Submodule.coe_inner, L2.inner_def]
    simp only [Real.inner_apply]
    exact integral_add_compl hS ((Lp.memLp v.val).integrable_mul (Lp.memLp v.val))

theorem splitWindow_fst_ae (v : W) :
    ⇑(splitWindow W hS v).ofLp.1.val =ᵐ[μ.restrict Sᶜ] ⇑v.val :=
  restrictVector_ae W Sᶜ v

theorem splitWindow_snd_ae (v : W) :
    ⇑(splitWindow W hS v).ofLp.2.val =ᵐ[μ.restrict S] ⇑v.val :=
  restrictVector_ae W S v

theorem splitWindow_fst_inner (v w : W) :
    ⟪(splitWindow W hS v).ofLp.1, (splitWindow W hS w).ofLp.1⟫ =
      ∫ x in Sᶜ, v.val x * w.val x ∂μ :=
  restrictVector_inner W Sᶜ v w

theorem splitWindow_snd_inner (v w : W) :
    ⟪(splitWindow W hS v).ofLp.2, (splitWindow W hS w).ofLp.2⟫ =
      ∫ x in S, v.val x * w.val x ∂μ :=
  restrictVector_inner W S v w

end UniqueCFT.Observation
end
