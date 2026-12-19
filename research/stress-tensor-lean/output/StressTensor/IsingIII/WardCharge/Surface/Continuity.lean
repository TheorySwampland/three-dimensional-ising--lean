module

public import StressTensor.IsingIII.WardCharge.Surface.Basic
public import StressTensor.IsingIII.WardCharge.Surface.Geometry
import StressTensor.IsingIII.WardCharge.Conformal.PairValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A compact sphere disjoint from a mixed configuration remains
disjoint on an open interval of radii. The traction is continuous in
the sphere direction throughout that interval. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology

variable {k m : ℕ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m}

/-- The traction is continuous in both its point and its normal. -/
theorem traction_continuous (g : Generator) :
    Continuous (fun z : Point 2 × Point 2 => traction g z.1 z.2) := by
  have hv (i : Fin 3) : Continuous (fun z : Point 2 × Point 2 =>
      ConformalCharge.velocity g z.1 i) :=
    (continuous_apply i).comp ((Conformal.velocity_smooth g).continuous.comp continuous_fst)
  have hn (i : Fin 3) : Continuous (fun z : Point 2 × Point 2 => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact continuous_pi fun i => continuous_pi fun j =>
    (((hv i).mul (hn j)).add ((hv j).mul (hn i))).div_const 2

/-- Fix the spectator polarizations and vary the point and normal of
the stress reading simultaneously. -/
theorem flux_continuousAt (hK : IsSmoothOffDiagonal K)
    (A : Fin k → Tensor) (g : Generator) {u n : Point 2}
    (hs : IsSeparated (Fin.cons u x) y) :
    ContinuousAt (fun z : Point 2 × Point 2 => flux K x y A g z.1 z.2) (u,n) := by
  have hp : Continuous (fun z : Point 2 × Point 2 =>
      ((Fin.cons z.1 x : Config 2 (k+1)), y)) :=
    (continuous_fst.finCons (A := fun _ : Fin (k+1) => Point 2) continuous_const).prodMk
      continuous_const
  refine Conformal.moving_tensor_continuousAt
    (F := fun z : Point 2 × Point 2 => K (k+1) m (Fin.cons z.1 x) y)
    (A := fun z => Fin.cons (traction g z.1 z.2) A) ?_ ?_
  · intro B
    exact ((hK _ _ B).continuousOn.continuousAt
      ((Conformal.separated_open _ _).mem_nhds hs)).tendsto.comp (hp.tendsto (u,n))
  · exact (traction_continuous g).finCons (A := fun _ : Fin (k+1) => Tensor) continuous_const

/-- A sphere avoiding the radii of the insertions is separated in every
direction, regardless of the time coordinates. -/
theorem sphere_separated (hs : IsSeparated x y) (o : Point 2) {r : ℝ} (hr : 0 < r)
    (hx : ∀ i, radius (x i - o) ≠ r) (hy : ∀ j, radius (y j - o) ≠ r) (w : Direction) :
    IsSeparated (Fin.cons (point o r w) x) y := by
  refine Conservation.head_separated_iff.mpr ⟨hs, ?_, ?_⟩
  · intro i h
    exact hx i (by rw [h, point_radius o hr w])
  · intro j h
    exact hy j (by rw [h, point_radius o hr w])

/-- The pointwise readings are jointly continuous in radius and angle. -/
theorem sphereFlux_continuousAt (hK : IsSmoothOffDiagonal K)
    (A : Fin k → Tensor) (g : Generator) (o : Point 2) {r : ℝ} {w : Direction}
    (hs : IsSeparated (Fin.cons (point o r w) x) y) :
    ContinuousAt (fun z : ℝ × Direction => sphereFlux K x y A g o z.1 z.2) (r,w) := by
  exact (flux_continuousAt hK A g (n := normal w) hs).comp
    (x := (r,w)) (f := fun z : ℝ × Direction => (point o z.1 z.2, normal z.2))
    ((point_continuous o).prodMk (normal_continuous.comp continuous_snd)).continuousAt

/-- The surface density is integrable at the specified radius. Its
integral with the geometric area factor is continuous at all nearby radii. -/
theorem sphere_regular (hK : IsSmoothOffDiagonal K) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (g : Generator) (o : Point 2) {r : ℝ} (hr : 0 < r)
    (hx : ∀ i, radius (x i - o) ≠ r) (hy : ∀ j, radius (y j - o) ≠ r) :
    Integrable (sphereFlux K x y A g o r) area ∧
      ∀ᶠ t in 𝓝 r, ContinuousAt (fun s : ℝ =>
        s ^ 2 * ∫ w, sphereFlux K x y A g o s w ∂area) t := by
  have h := sphere_separated hs o hr hx hy
  have hcont : Continuous (sphereFlux K x y A g o r) :=
    continuous_iff_continuousAt.mpr fun w => (sphereFlux_continuousAt hK A g o (h w)).comp
      (f := fun w => (r,w)) (continuous_const.prodMk continuous_id).continuousAt
  refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  let S := {t : ℝ | ∀ w ∈ (Set.univ : Set Direction), IsSeparated (Fin.cons (point o t w) x) y}
  have hS : S ∈ 𝓝 r := by
    have hc : Continuous (fun z : ℝ × Direction =>
        ((Fin.cons (point o z.1 z.2) x : Config 2 (k+1)), y)) :=
      ((point_continuous o).finCons (A := fun _ : Fin (k+1) => Point 2) continuous_const).prodMk
        continuous_const
    refine isCompact_univ.eventually_forall_of_forall_eventually fun w _ => ?_
    exact (hc.tendsto (r,w)) ((Conformal.separated_open _ _).mem_nhds (h w))
  have hI : ContinuousOn (fun s => ∫ w, sphereFlux K x y A g o s w ∂area) S := by
    refine continuousOn_integral_of_compact_support (f := sphereFlux K x y A g o)
      isCompact_univ ?_ (fun _ _ _ hn => (hn (Set.mem_univ _)).elim)
    intro z hz
    exact (sphereFlux_continuousAt hK A g o (hz.1 z.2 hz.2)).continuousWithinAt
  exact (show ∀ᶠ t in 𝓝 r, t ∈ S from hS).eventually_nhds.mono fun _ ht =>
    (continuousAt_id.pow 2).mul (hI.continuousAt ht)

end StressTensor.IsingIII.WardCharge.Surface
end
