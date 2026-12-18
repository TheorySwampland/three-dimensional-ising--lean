module

public import StressTensor.Affine.Signal
public import StressTensor.Affine.Noise

/-! Local and global reports may use the same independent noise at
each site. Restricting both noise copies preserves their product law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory WithLp QFTModel.Ising3D
open UniqueCFT.Observation
open StressTensor.Affine (Space)

variable {D E : Finset Site} (h : E ⊆ D)

def restriction (x : Space D) : Space E :=
  toLp 2 (fun i : ↥E => x ⟨i.val, h i.property⟩)

@[simp] theorem restriction_apply (x : Space D) (i : ↥E) :
    restriction h x i = x ⟨i.val, h i.property⟩ := rfl

theorem restriction_signal (b : Site → ℝ) (σ : SpinConfiguration) :
    restriction h (Affine.rawSignal D b σ) = Affine.rawSignal E b σ := rfl

theorem restriction_add (x y : Space D) :
    restriction h (x + y) = restriction h x + restriction h y := rfl

def glue (D E : Finset Site) (x : Space E) (y : Space (D \ E)) : Space D :=
  toLp 2 fun i : ↥D => if hi : i.val ∈ E then x ⟨i.val, hi⟩
    else y ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩

def splitNoise (h : E ⊆ D) : Space D ≃ₗᵢ[ℝ] WithLp 2 (Space E × Space (D \ E)) where
  toFun x := toLp 2 (restriction h x, restriction (Finset.sdiff_subset : D \ E ⊆ D) x)
  invFun z := glue D E z.fst z.snd
  left_inv x := by
    ext i
    change (if hi : i.val ∈ E then restriction h x ⟨i.val, hi⟩
      else restriction (Finset.sdiff_subset : D \ E ⊆ D) x
        ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩) = x i
    split <;> rfl
  right_inv z := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · ext i
      simp [glue, i.property]
    · ext i
      simp [glue, (Finset.mem_sdiff.mp i.property).2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖toLp 2 (restriction h x, restriction (Finset.sdiff_subset : D \ E ⊆ D) x)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2]
    change ‖restriction h x‖ ^ 2 + ‖restriction (Finset.sdiff_subset : D \ E ⊆ D) x‖ ^ 2 = ‖x‖ ^ 2
    simp only [EuclideanSpace.real_norm_sq_eq]
    let w (i : Site) := if hi : i ∈ D then (x ⟨i, hi⟩)^2 else 0
    have hw {S : Finset Site} (hs : S ⊆ D) :
        (∑ i : ↥S, (restriction hs x i) ^ 2) = ∑ i ∈ S, w i := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, dite_eq_left (hs i.property), restriction_apply]
    rw [hw h, hw Finset.sdiff_subset, add_comm, Finset.sum_sdiff h]
    exact (hw (Finset.Subset.refl D)).symm

theorem restriction_preserving :
    MeasurePreserving (restriction h) (stdGaussian (Space D)) (stdGaussian (Space E)) :=
  Gaussian.measurePreserving_split_fst (splitNoise h)

abbrev Noise (D : Finset Site) := Space D × Space D

def noise (D : Finset Site) := (stdGaussian (Space D)).prod (stdGaussian (Space D))

instance noise_probability (D : Finset Site) : IsProbabilityMeasure (noise D) := by
  unfold noise
  infer_instance

def restrictNoise (w : Noise D) : Noise E := (restriction h w.1, restriction h w.2)

theorem restrictNoise_preserving :
    MeasurePreserving (restrictNoise h) (noise D) (noise E) :=
  (restriction_preserving h).prod (restriction_preserving h)

end StressTensor.Ward
end
