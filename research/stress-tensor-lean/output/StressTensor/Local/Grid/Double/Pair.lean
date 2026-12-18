module

public import StressTensor.Local.Grid.Double.Mark
public import StressTensor.Local.Grid.Double.Splice

/-! Spatial pairing against the common binary-marked volume computes
the exact inner product between observations on different grids. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Double

open MeasureTheory QFTModel.Ising3D
open StressTensor.Affine (Space signal prior strength State)
open UniqueCFT.Sampling UniqueCFT.Observation.Mixture
open UniqueCFT.Overlap (weightedMoment)
open UniqueCFT.Probe (Pairing integral_distance_sq)
open scoped RealInnerProductSpace

variable {s t M : ℕ} {D D' : Finset Site} (hD : D ⊆ Box s M) (hD' : D' ⊆ Box t M)

def mapPoint (y : E D) : Marked → ℝ :=
  combine (spatial s M (embed hD y.fst)) (spatial s M (embed hD y.snd))

theorem mapPoint_measurable (y : E D) : Measurable (mapPoint hD y) :=
  combine_measurable (spatial_measurable _ _ _) (spatial_measurable _ _ _)

theorem mapPoint_mem (y : E D) : MemLp (mapPoint hD y) 2 (window (M+1)) :=
  combine_mem (spatial_measurable _ _ _) (spatial_measurable _ _ _)
    ((spatial_memLp _ _ _).restrict _) ((spatial_memLp _ _ _).restrict _)

theorem mapPoint_inner (hs : 0 < s) (y : E D) (z : E D') :
    (∫ x, mapPoint hD y x * mapPoint hD' z x ∂window (M+1)) = ⟪lift hD y,lift hD' z⟫ := by
  have hi := (mapPoint_mem hD y).integrable_mul (mapPoint_mem hD' z)
  refine (combine_integral hi).trans ?_
  rw [spatial_inner hs,spatial_inner hs,WithLp.prod_inner_apply]
  rfl

def readings (ν : CriticalState) (T : Finset ↥D) : State D → Marked → ℝ :=
  mapPoint hD ∘ splice T ∘ signal D (strength ν s)

def moment (ν : CriticalState) (T : Finset ↥D) {k : ℕ} (x : Fin k → Marked) : ℝ :=
  weightedMoment (prior ν D) 1 (readings hD ν T) x

theorem moment_measurable (ν : CriticalState) (T : Finset ↥D) (k : ℕ) :
    Measurable (moment hD ν T (k := k)) := by
  have hm (i : State D) : Measurable (readings hD ν T i) := mapPoint_measurable _ _
  unfold moment weightedMoment
  fun_prop

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {J : E D →ₗᵢ[ℝ] Z} {J' : E D' →ₗᵢ[ℝ] Z}

theorem pairing (hs : 0 < s) (h : ∀ x y, ⟪J x,J' y⟫ = ⟪lift hD x,lift hD' y⟫)
    (ν : CriticalState) (T : Finset ↥D) (T' : Finset ↥D') :
    Pairing (window (M+1))
      (J ∘ splice T ∘ signal D (strength ν s))
      (J' ∘ splice T' ∘ signal D' (strength ν t)) (readings hD ν T) (readings hD' ν T') where
  integrable _ _ := (mapPoint_mem hD _).integrable_mul (mapPoint_mem hD' _)
  inner _ _ := (mapPoint_inner hD hD' hs _ _).trans (h _ _).symm

theorem distance (hs : 0 < s) (ht : 0 < t)
    (h : ∀ x y, ⟪J x,J' y⟫ = ⟪lift hD x,lift hD' y⟫)
    (ν : CriticalState) (T : Finset ↥D) (T' : Finset ↥D')
    {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ Z) (k : ℕ) :
    momentDistanceSq (prior ν D) (prior ν D')
      (J ∘ splice T ∘ signal D (strength ν s))
      (J' ∘ splice T' ∘ signal D' (strength ν t)) b k =
      ∫ x, (moment hD ν T x - moment hD' ν T' x)^2 ∂tuple (M+1) k :=
  (integral_distance_sq
    (pairing hD hD hs (J := J) (J' := J)
      (fun x y => (J.inner_map_map x y).trans ((lift hD).inner_map_map x y).symm) ν T T)
    (pairing hD hD' hs h ν T T')
    (pairing hD' hD' ht (J := J') (J' := J')
      (fun x y => (J'.inner_map_map x y).trans ((lift hD').inner_map_map x y).symm) ν T' T')
    _ _ b k).symm

end StressTensor.Local.Grid.Double
