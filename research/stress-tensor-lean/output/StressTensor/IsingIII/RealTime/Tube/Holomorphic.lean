module

public import StressTensor.IsingIII.RealTime.Tube.Translation
public import StressTensor.IsingIII.RealTime.Tube.Axis
public import UniqueCFT.Conformal.Domain.Axes

/-! Holomorphy of the entire open forward tube in operator norm.
A small positive time displacement can be removed from any interior
point. The remainder stays fixed while three complex future-axis
coordinates vary in the open upper half-plane. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Tube

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable (R : WightmanFamily 2) {z w : PointC} {a b : Point 2} {t : ℝ} {u : ℂ}

theorem differentiableAt_ray (ha : a ∈ closedFutureCone 2) (hu : 0 < u.im) :
    DifferentiableAt ℂ (fun v => Z R (ray a v)) u := by
  refine (axis_differentiableAt (axis R a ha) hu).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hu] with v
    (hv : 0 < v.im)
  exact ContinuousLinearMap.ext (Z_axis R ha hv.le)

theorem differentiable_ray (ha : a ∈ closedFutureCone 2) :
    DifferentiableOn ℂ (fun v => Z R (ray a v)) {v : ℂ | 0 < v.im} :=
  fun _ hv => (differentiableAt_ray R ha hv).differentiableWithinAt

theorem holomorphic_ray {f : PointC → ℂ} (ha : a ∈ closedFutureCone 2)
    (hf : DifferentiableAt ℂ f z) (hp : 0 < (f z).im) :
    DifferentiableAt ℂ (fun w => Z R (ray a (f w))) z :=
  (differentiableAt_ray R ha hp).comp z hf

def coordA (z : PointC) : ℂ := z 0 + 3*z 1 - z 2
def coordB (z : PointC) : ℂ := z 0 - z 1 + 3*z 2
def coordC (z : PointC) : ℂ := z 0 - z 1 - z 2

theorem decompose (z : PointC) :
    ray Axes.first (coordA z) + (ray Axes.second (coordB z) +
      ray Axes.third (coordC z)) = z := by
  funext j
  fin_cases j <;> norm_num [Axes.first, Axes.second, Axes.third, ray, realPoint,
    coordA, coordB, coordC] <;> ring

theorem Z_decompose {q : PointC} (hq : q ∈ closed)
    (ha : 0 < (coordA (z-q)).im) (hb : 0 < (coordB (z-q)).im)
    (hc : 0 < (coordC (z-q)).im) :
    Z R z = (Z R q).comp ((Z R (ray Axes.first (coordA (z-q)))).comp
      ((Z R (ray Axes.second (coordB (z-q)))).comp
        (Z R (ray Axes.third (coordC (z-q)))))) := by
  have h₁ := ray_closed Axes.first_future ha.le
  have h₂ := ray_closed Axes.second_future hb.le
  have h₃ := ray_closed Axes.third_future hc.le
  rw [← Z_comp R h₂ h₃, ← Z_comp R h₁ (closed_add h₂ h₃),
    ← Z_comp R hq (closed_add h₁ (closed_add h₂ h₃)), decompose, add_sub_cancel]

theorem differentiableAt_Z (hz : z ∈ region) : DifferentiableAt ℂ (Z R) z := by
  obtain ⟨s, hs, hq⟩ := margin hz
  let q := z - timeAxis (vertical s)
  let A := fun w => coordA (w-q)
  let B := fun w => coordB (w-q)
  let C := fun w => coordC (w-q)
  have hA : DifferentiableAt ℂ A z := by unfold A coordA; fun_prop
  have hB : DifferentiableAt ℂ B z := by unfold B coordB; fun_prop
  have hC : DifferentiableAt ℂ C z := by unfold C coordC; fun_prop
  have hp : 0 < (A z).im ∧ 0 < (B z).im ∧ 0 < (C z).im := by
    simpa [A, B, C, q, coordA, coordB, coordC, timeAxis, Diamond.time, ray, realPoint] using hs
  have hd := (differentiableAt_const (𝕜 := ℂ) (x := z) (Z R q)).clm_comp
    ((holomorphic_ray R Axes.first_future hA hp.1).clm_comp
      ((holomorphic_ray R Axes.second_future hB hp.2.1).clm_comp
        (holomorphic_ray R Axes.third_future hC hp.2.2)))
  refine hd.congr_of_eventuallyEq ?_
  have ho : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hA.continuousAt.preimage_mem_nhds (ho.mem_nhds hp.1),
    hB.continuousAt.preimage_mem_nhds (ho.mem_nhds hp.2.1),
    hC.continuousAt.preimage_mem_nhds (ho.mem_nhds hp.2.2)] with w ha hb hc
  exact Z_decompose R (q := q) (z := w) (region_closed hq) ha hb hc

/-- Operator norm differentiability on the full time-space tube. -/
theorem differentiable_Z : DifferentiableOn ℂ (Z R) region :=
  fun _ hz => (differentiableAt_Z R hz).differentiableWithinAt

theorem differentiable_apply (x : GNS.space R) :
    DifferentiableOn ℂ (fun z => Z R z x) region :=
  (differentiable_Z R).clm_apply (differentiableOn_const x)

theorem differentiable_moving {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {s : Set D} {f : D → PointC} {v : D → GNS.space R}
    (hf : DifferentiableOn ℂ f s) (hm : MapsTo f s region) (hv : DifferentiableOn ℂ v s) :
    DifferentiableOn ℂ (fun z => Z R (f z) (v z)) s :=
  ((differentiable_Z R).comp hf hm).clm_apply hv

end StressTensor.IsingIII.RealTime.Tube
end
