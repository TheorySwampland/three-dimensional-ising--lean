module

public import StressTensor.Local.Grid.Mask
public import StressTensor.Local.Grid.Upper
public import UniqueCFT.Conformal.Probe.Tensor

/-!
Cross-grid Gram identities in the common physical L² space.  The ball
of radius L+1 contains every occupied floor cell, so restricting the
spatial integrals to this ball loses nothing.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Sampling UniqueCFT.Observation.Mixture
open UniqueCFT.Overlap (weightedMoment)
open UniqueCFT.Probe (Pairing integral_distance_sq)
open scoped RealInnerProductSpace

def profile (ν : CriticalState) (s L : ℕ) (m : Finset Site) :
    Affine.State (Box s L) → Point 2 → ℝ :=
  spatial s L ∘ Affine.signal (Box s L) (weight ν s m)

def tensor (ν : CriticalState) (s L : ℕ) (m : Finset Site) {k : ℕ} (x : Config 2 k) : ℝ :=
  weightedMoment (Affine.prior ν (Box s L)) 1 (profile ν s L m) x

theorem tensor_measurable (ν : CriticalState) (s L : ℕ) (m : Finset Site) (k : ℕ) :
    Measurable (tensor ν s L m (k := k)) := by
  have hp (i : Affine.State (Box s L)) : Measurable (profile ν s L m i) :=
    spatial_measurable _ _ _
  unfold tensor weightedMoment
  fun_prop

variable {s t L : ℕ}

theorem spatial_support (hs : 0 < s) (v : Affine.Space (Box s L)) {x : Point 2}
    (hx : x ∉ Metric.closedBall 0 ((L:ℝ)+1)) : spatial s L v x = 0 := by
  have hn : (grid s).site x ∉ Box s L :=
    fun h => hx (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact grid_support hs h))
  rw [spatial,entry,dite_eq_right hn]

theorem spatial_inner (hs : 0 < s) (v : Affine.Space (Box s L)) (w : Affine.Space (Box t L)) :
    (∫ x, spatial s L v x * spatial t L w x ∂localVolume (L+1)) =
      ⟪siteLift s L v,siteLift t L w⟫ := by
  rw [L2.inner_def,localVolume]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).trans ?_
  · rw [spatial_support hs v hx,zero_mul]
  apply integral_congr_ae
  filter_upwards [siteLift_spatial s L v,siteLift_spatial t L w] with x hx hy
  rw [Real.inner_apply,hx,hy,mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two embeddings agree on the Gram entries of every cross pair. -/
def Compatible (U : Affine.Space (Box s L) →ₗᵢ[ℝ] E)
    (V : Affine.Space (Box t L) →ₗᵢ[ℝ] E) : Prop :=
  ∀ x y, ⟪U x,V y⟫ = ⟪siteLift s L x,siteLift t L y⟫

theorem compatible_self (U : Affine.Space (Box s L) →ₗᵢ[ℝ] E) : Compatible U U :=
  fun x y => (U.inner_map_map x y).trans ((siteLift s L).inner_map_map x y).symm

variable {U : Affine.Space (Box s L) →ₗᵢ[ℝ] E} {V : Affine.Space (Box t L) →ₗᵢ[ℝ] E}

theorem pairing (ν : CriticalState) (hs : 0 < s) (h : Compatible U V) (m n : Finset Site) :
    Pairing (localVolume (L+1))
      (U ∘ Affine.signal (Box s L) (weight ν s m))
      (V ∘ Affine.signal (Box t L) (weight ν t n))
      (profile ν s L m) (profile ν t L n) where
  integrable i j := ((spatial_memLp s L (Affine.signal (Box s L) (weight ν s m) i)).integrable_mul
    (spatial_memLp t L (Affine.signal (Box t L) (weight ν t n) j))).restrict
  inner _ _ := (spatial_inner hs _ _).trans (h _ _).symm

theorem spatial_distance (ν : CriticalState) (hs : 0 < s) (ht : 0 < t)
    (h : Compatible U V) (m n : Finset Site)
    {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ E) (k : ℕ) :
    momentDistanceSq (Affine.prior ν (Box s L)) (Affine.prior ν (Box t L))
      (U ∘ Affine.signal (Box s L) (weight ν s m))
      (V ∘ Affine.signal (Box t L) (weight ν t n)) b k =
    ∫ x : Config 2 k, (tensor ν s L m x - tensor ν t L n x)^2
      ∂configurationVolume (L+1) k :=
  (integral_distance_sq (pairing ν hs (compatible_self U) m m) (pairing ν hs h m n)
    (pairing ν ht (compatible_self V) n n) _ _ b k).symm

end StressTensor.Local.Grid
