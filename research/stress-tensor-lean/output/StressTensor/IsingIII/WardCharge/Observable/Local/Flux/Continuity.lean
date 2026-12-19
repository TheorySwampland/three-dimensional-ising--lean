module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Joint
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Translate
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The same sphere isolates a chosen insertion throughout a neighborhood
of a separated configuration. Continuity on that compact sphere passes
to the response even when some Euclidean times agree. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open ConformalCharge (Generator)

variable {Λ : Type*} {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ} {n : ℕ}
    {x : Config 2 n} {u : Point 2}
variable {r : ℝ}

private theorem near_injective (hx : Function.Injective x) :
    ∀ᶠ y in 𝓝 x, Function.Injective y := by
  change ∀ᶠ y in 𝓝 x, ∀ i j, y i = y j → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact .of_forall fun _ _ => h
  have ht : ∀ᶠ y in 𝓝 x, y i ≠ y j :=
    (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds (fun e => h (hx e))
  exact ht.mono fun _ he he' => (he he').elim

private theorem radial_continuous (o : Point 2) (i : Fin n) :
    Continuous (fun y : Config 2 n => radius (y i - o)) :=
  Surface.radius_continuous.comp ((continuous_apply i).sub continuous_const)

/-- Continuity in the background and the angular variable together. -/
theorem physical_sphere_joint (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (g : Generator)
    (o : Point 2) (hr : 0 < r) (hs : ∀ i, radius (x i - o) ≠ r) (w : Surface.Direction) :
    ContinuousAt (fun q : Config 2 n × Surface.Direction =>
      sphereFlux (physical K τ l q.1 g) o r q.2) (x, w) := by
  have hu : Surface.point o r w ∉ Set.range x := by
    rintro ⟨i, hi⟩
    exact hs i (by rw [hi, Surface.point_radius o hr])
  have hp : Continuous (Surface.point o r) :=
    (Surface.point_continuous o).comp (continuous_const.prodMk continuous_id)
  have hj : ContinuousAt (fun q : Config 2 n × Surface.Direction =>
      physical K τ l q.1 g (Surface.point o r q.2)) (x, w) :=
    (physical_joint_analytic hK τ l hx hu g).continuousAt.comp (x := (x, w))
      (g := fun q : Point 2 × Config 2 n => physical K τ l q.2 g q.1)
      (f := fun q : Config 2 n × Surface.Direction => (Surface.point o r q.2, q.1))
      ((hp.comp continuous_snd).prodMk continuous_fst).continuousAt
  unfold ContinuousAt sphereFlux flux
  refine tendsto_finsetSum _ fun i _ => ?_
  have hn : Continuous (fun q : Config 2 n × Surface.Direction =>
      (Surface.normal q.2 i : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp
      (Surface.normal_continuous.comp continuous_snd))
  exact (hn.tendsto _).mul (continuousAt_pi.mp hj i)

/-- A fixed sphere gives a continuous flux as long as it meets no point. -/
theorem physical_sphere_continuous (hK : IsContinuation W K) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (hx : Function.Injective x) (g : Generator)
    (o : Point 2) (hr : 0 < r) (hs : ∀ i, radius (x i - o) ≠ r) :
    ContinuousAt (fun y => sphereCharge (physical K τ l y g) o r) x := by
  let U := {y : Config 2 n | Function.Injective y ∧ ∀ i, radius (y i - o) ≠ r}
  have hu : U ∈ 𝓝 x := (near_injective hx).and (eventually_all.mpr fun i =>
    (radial_continuous o i).continuousAt.eventually_ne (hs i))
  have hc : ContinuousOn (fun y => ∫ w, sphereFlux (physical K τ l y g) o r w ∂Surface.area)
      U := by
    refine continuousOn_integral_of_compact_support
      (f := fun y => sphereFlux (physical K τ l y g) o r) isCompact_univ ?_
      (fun _ _ _ hn => (hn (Set.mem_univ _)).elim)
    intro q hq
    exact (physical_sphere_joint hK τ l hq.1.1 g o hr hq.1.2 q.2).continuousWithinAt
  exact (continuousAt_const (y := -(r ^ 2))).smul (hc.continuousAt hu)

theorem response_continuous (hK : IsContinuation W K) {τ : JointField.TensorLabel 2 Λ}
    (hreg : ∀ n (l : Fin n → Λ) (x : Config 2 n) (g : Generator),
      Function.Injective x → regular (Set.range x) (physical K τ l x g))
    (l : Fin n → Λ) (i : Fin n) (g : Generator) :
    ContinuousOn (fun y => response K τ n l y i g) {y | Function.Injective y} := by
  intro x hx
  obtain ⟨r, hr, ho⟩ := isolating_radius hx i
  have hi : radius (x i - x i) < r := by simpa [radius] using hr
  have hs (j : Fin n) : radius (x j - x i) ≠ r := by
    by_cases hj : j = i
    · exact hj.symm ▸ hi.ne
    exact (ho j hj).ne'
  have hh : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → r < radius (y j - x i) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact .of_forall fun _ h => (h hj).elim
    exact ((radial_continuous (x i) j).tendsto x).eventually_const_lt (ho j hj)
      |>.mono fun _ h _ => h
  apply ContinuousAt.continuousWithinAt
  apply (physical_sphere_continuous hK τ l hx g (x i) hr hs).congr_of_eventuallyEq
  filter_upwards [near_injective hx,
    ((radial_continuous (x i) i).tendsto x).eventually_lt_const hi, hh] with y hy hi' ho'
  exact (sphere_single (hreg n l y g hy) hy i (x i) hr hi' ho').2.symm

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
