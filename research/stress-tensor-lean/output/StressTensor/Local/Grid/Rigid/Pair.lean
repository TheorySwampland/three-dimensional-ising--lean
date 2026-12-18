module

public import StressTensor.Local.Grid.Along
public import StressTensor.Affine.Rotated.Stable

/-! Two grids in different rigid frames can be compared in the same
physical Hilbert space.  The observation window is all of ℝ³, with
the finite-domain masking already present in the signal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Rigid

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation.Mixture UniqueCFT.Probe
open StressTensor.Affine (signal prior Space)
open StressTensor.Affine.Rotated (coord coord_preserving)
open scoped RealInnerProductSpace

variable {U V : Tensor} (hU : U.transpose * U = 1) (hV : V.transpose * V = 1)
    (o p : Point 2) {s t L M : ℕ}

def turn : Physical →ₗᵢ[ℝ] Physical :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (coord_preserving hU o)

theorem turn_ae (y : Physical) :
    turn hU o y =ᵐ[volume] y ∘ coord U o :=
  Lp.coeFn_compMeasurePreserving _ (coord_preserving hU o)

theorem turn_lift (s L : ℕ) (v : Space (Box s L)) :
    turn hU o (siteLift s L v) =ᵐ[volume] spatial s L v ∘ coord U o :=
  (turn_ae hU o _).trans
    ((coord_preserving hU o).quasiMeasurePreserving.ae_eq_comp (siteLift_spatial s L v))

theorem inner (x : Space (Box s L)) (y : Space (Box t M)) :
    (∫ z, spatial s L x (coord U o z) * spatial t M y (coord V p z)) =
      ⟪turn hU o (siteLift s L x),turn hV p (siteLift t M y)⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [turn_lift hU o s L x,turn_lift hV p t M y] with z hx hy
  rw [Real.inner_apply,hx,hy]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : Space (Box s L) →ₗᵢ[ℝ] E} {J' : Space (Box t M) →ₗᵢ[ℝ] E}

theorem pairing (ν : CriticalState)
    (h : ∀ x y, ⟪J x,J' y⟫ = ⟪turn hU o (siteLift s L x),turn hV p (siteLift t M y)⟫)
    (m n : Finset Site) :
    Pairing volume (J ∘ signal (Box s L) (weight ν s m)) (J' ∘ signal (Box t M) (weight ν t n))
      (fun i => profile ν s L m i ∘ coord U o)
      (fun j => profile ν t M n j ∘ coord V p) where
  integrable i j := ((spatial_memLp s L (signal (Box s L) (weight ν s m) i)).comp_measurePreserving
    (coord_preserving hU o)).integrable_mul
      ((spatial_memLp t M (signal (Box t M) (weight ν t n) j)).comp_measurePreserving
        (coord_preserving hV p))
  inner _ _ := (inner hU hV o p _ _).trans (h _ _).symm

theorem self_inner (J : Space (Box s L) →ₗᵢ[ℝ] E) (x y : Space (Box s L)) :
    ⟪J x,J y⟫ = ⟪turn hU o (siteLift s L x),turn hU o (siteLift s L y)⟫ := by
  rw [J.inner_map_map,(turn hU o).inner_map_map,(siteLift s L).inner_map_map]

theorem distance (ν : CriticalState)
    (h : ∀ x y, ⟪J x,J' y⟫ = ⟪turn hU o (siteLift s L x),turn hV p (siteLift t M y)⟫)
    (m n : Finset Site) {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ E) (k : ℕ) :
    momentDistanceSq (prior ν (Box s L)) (prior ν (Box t M))
      (J ∘ signal (Box s L) (weight ν s m)) (J' ∘ signal (Box t M) (weight ν t n)) b k =
      ∫ x : Config 2 k, (tensor ν s L m (coord U o ∘ x) -
        tensor ν t M n (coord V p ∘ x))^2 :=
  (integral_distance_sq (pairing hU hU o o ν (self_inner hU o J) m m)
    (pairing hU hV o p ν h m n) (pairing hV hV p p ν (self_inner hV p J') n n) _ _ b k).symm

end StressTensor.Local.Grid.Rigid
