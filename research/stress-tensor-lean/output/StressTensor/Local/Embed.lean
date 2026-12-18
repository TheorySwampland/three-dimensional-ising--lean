module

public import StressTensor.Local.Grid.Lift
public import StressTensor.Local.Join
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Extend the local velocity and model by zero to the box containing
the magnetic tests. The sensor amplitudes on the two boxes are identical. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open QFTModel.Ising3D MeasureTheory UniqueCFT.Observation
open StressTensor.Affine (Space)
open Grid (Box siteLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped RealInnerProductSpace

variable {D T : Finset Site}

def extension (x : Space D) (i : Site) : ℝ := if h : i ∈ D then x ⟨i,h⟩ else 0

@[simp] theorem extension_apply (x : Space D) (i : ↥D) : extension x i.val = x i :=
  dite_eq_left i.property

theorem extension_sum (h : D ⊆ T) (x : Space D) :
    ∑ i : ↥T, extension x i.val ^ 2 = ‖x‖ ^ 2 := by
  have he : ∑ i ∈ D, extension x i ^ 2 = ∑ i ∈ T, extension x i ^ 2 :=
    Finset.sum_subset h fun i _ hi => by simp [extension,hi]
  rw [← Finset.sum_attach, ← Finset.sum_attach T] at he
  refine he.symm.trans ?_; rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp

def embed (h : D ⊆ T) : Space D →ₗᵢ[ℝ] Space T where
  toFun x := WithLp.toLp 2 (fun i : ↥T => extension x i.val)
  map_add' x y := by
    ext i
    by_cases hi : i.val ∈ D <;> simp [extension, hi]
  map_smul' c x := by
    ext i
    by_cases hi : i.val ∈ D <;> simp [extension, hi]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    exact extension_sum h x

theorem embed_apply (h : D ⊆ T) (x : Space D) (i : ↥T) :
    embed h x i = extension x i.val := rfl

theorem embed_inner (h : D ⊆ T) (x : Space D) (y : Space T) :
    ⟪embed h x, y⟫ = ∑ i : ↥D, x i * y ⟨i.val,h i.property⟩ := by
  let g (i : Site) := extension x i * extension y i
  have he : ∑ i ∈ D, g i = ∑ i ∈ T, g i :=
    Finset.sum_subset h fun i _ hi => by simp [g,extension,hi]
  rw [← Finset.sum_attach, ← Finset.sum_attach T] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp [g, embed_apply, mul_comm]
  exact Finset.sum_congr rfl fun i _ => by
    unfold g; rw [extension_apply, extension, dite_eq_left (h i.property)]

theorem embed_read (h : D ⊆ T) (y : Space T) :
    readProjection (embed h) y = WithLp.toLp 2 (fun i : ↥D => y ⟨i.val,h i.property⟩) := by
  apply ext_inner_left ℝ
  intro x
  rw [readProjection_inner_right, embed_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]

theorem read_read {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (U : E →ₗᵢ[ℝ] F) (V : F →ₗᵢ[ℝ] H) (z : H) :
    readProjection U (readProjection V z) = readProjection (V.comp U) z := by
  apply ext_inner_right ℝ
  intro y
  rw [readProjection_inner_left,readProjection_inner_left,readProjection_inner_left]
  rfl

theorem box_subset (s : ℕ) {M L : ℕ} (h : M ≤ L) : Box s M ⊆ Box s L := by
  exact fun _ hx => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _))))

theorem lift_embed (s : ℕ) {M L : ℕ} (h : M ≤ L) (x : Space (Box s M)) :
    siteLift s L (embed (box_subset s h) x) = siteLift s M x := by
  apply Lp.ext
  filter_upwards [Grid.siteLift_spatial s L (embed (box_subset s h) x),
    Grid.siteLift_spatial s M x] with z h₁ h₂
  rw [h₁,h₂]
  by_cases ht : (Grid.grid s).site z ∈ Box s L
  · by_cases hd : (Grid.grid s).site z ∈ Box s M <;>
      simp [Grid.spatial,Grid.entry,ht,hd,embed_apply,extension]
  have hd := mt (@box_subset s M L h _) ht
  simp [Grid.spatial,Grid.entry,ht,hd]

end StressTensor.Local
end
