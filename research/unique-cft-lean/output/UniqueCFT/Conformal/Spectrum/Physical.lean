module

public import UniqueCFT.Conformal.Spectrum.Spacetime
public import UniqueCFT.Conformal.Diamond.Geometry

/-! The physical time and space generators in dimension 2+1. A vector
in the energy domain belongs to every directional generator domain.
The graph norm estimate is uniform over bounded sets of directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Diamond.Domain Complex Filter
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped Topology

theorem time_future : Diamond.time ∈ closedFutureCone 2 := by
  norm_num [closedFutureCone, square_eq, Diamond.time, Fin.sum_univ_two]

theorem time_add_space_future (i : Fin 2) :
    Diamond.time + Diamond.space i ∈ closedFutureCone 2 := by
  fin_cases i <;>
    simp only [closedFutureCone, Set.mem_ofPred_eq, square_eq, Fin.sum_univ_two,
      Pi.add_apply] <;>
    norm_num [Diamond.time, Diamond.space, Pi.single_apply]

theorem time_sub_space_future (i : Fin 2) :
    Diamond.time - Diamond.space i ∈ closedFutureCone 2 := by
  fin_cases i <;>
    simp only [closedFutureCone, Set.mem_ofPred_eq, square_eq, Fin.sum_univ_two,
      Pi.sub_apply] <;>
    norm_num [Diamond.time, Diamond.space, Pi.single_apply]

def speed (v : Point 2) := |v 0| + Real.sqrt (v 1 ^ 2 + v 2 ^ 2)

theorem speed_nonneg (v : Point 2) : 0 ≤ speed v :=
  add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem time_scale_future {h : ℝ} (hh : 0 ≤ h) :
    h • Diamond.time ∈ closedFutureCone 2 := by
  simp [closedFutureCone, square_eq, Diamond.time, Fin.sum_univ_two, hh]

theorem speed_add_future (v : Point 2) :
    speed v • Diamond.time + v ∈ closedFutureCone 2 := by
  let L := v 1 ^ 2 + v 2 ^ 2
  have h₁ : Real.sqrt L ≤ speed v + v 0 := by
    unfold speed L
    linarith [neg_le_abs (v 0)]
  have h₂ := (Real.sqrt_nonneg _).trans h₁
  have h₃ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
  rw [Real.sq_sqrt (show 0 ≤ L by unfold L; positivity)] at h₃
  simp only [closedFutureCone, Set.mem_ofPred_eq, square_eq, Fin.sum_univ_two, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  simpa [Diamond.time, L] using And.intro h₂ h₃

theorem speed_sub_future (v : Point 2) :
    speed v • Diamond.time - v ∈ closedFutureCone 2 := by
  have h : speed (-v) = speed v := by simp [speed]
  simpa only [h, sub_eq_add_neg] using speed_add_future (-v)

variable (R : WightmanFamily 2)

/-- The heat semigroup on the physical axis. -/
abbrev timeHeat := heat R Diamond.time time_future

theorem momentum_control (i : Fin 2) {x : space R}
    (hx : x ∈ (timeGroup R Diamond.time).generatorDomain) :
    x ∈ (timeGroup R (Diamond.space i)).generatorDomain ∧
    ‖energy (timeGroup R (Diamond.space i)) x‖ ≤ ‖energy (timeGroup R Diamond.time) x‖ :=
  direction_control R time_future (time_add_space_future i) (time_sub_space_future i) hx

theorem spacetime_control (v : Point 2) {x : space R}
    (hx : x ∈ (timeGroup R Diamond.time).generatorDomain) :
    x ∈ (timeGroup R v).generatorDomain ∧
    ‖energy (timeGroup R v) x‖ ≤ speed v * ‖energy (timeGroup R Diamond.time) x‖ := by
  have hs := smul_direction R hx (speed v)
  have h := direction_control R (time_scale_future (speed_nonneg v))
    (speed_add_future v) (speed_sub_future v) hs.1
  rwa [hs.2, norm_smul, Real.norm_of_nonneg (speed_nonneg v)] at h

theorem timeHeat_mem (v : Point 2) {t : ℝ} (ht : 0 < t) (x : space R) :
    (timeHeat R).T t x ∈ (timeGroup R v).generatorDomain :=
  (spacetime_control R v (smooth_heat (positiveSpectrum R Diamond.time time_future) ht x).mem).1

theorem timeHeat_bound (v : Point 2) {t : ℝ} (ht : 0 < t) (x : space R) :
    ‖energy (timeGroup R v) ((timeHeat R).T t x)‖ ≤ speed v * (‖x‖ / t) :=
  (spacetime_control R v (timeHeat_mem R Diamond.time ht x)).2.trans
    (mul_le_mul_of_nonneg_left
      (heat_energy_bound (positiveSpectrum R Diamond.time time_future) ht x) (speed_nonneg v))

theorem timeHeat_continuous (v : Point 2) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x => energy (timeGroup R v) ((timeHeat R).T t x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun y => speed v * (‖y-x‖ / t))
    (fun y => ?_) ?_
  · simp only [← energy_sub _ (timeHeat_mem R v ht y) (timeHeat_mem R v ht x), ← map_sub]
    exact timeHeat_bound R v ht (y-x)
  · have h := ((tendsto_id.sub_const x).norm.div_const t :
      Tendsto (fun y => ‖y-x‖ / t) (𝓝 x) (𝓝 (‖x-x‖ / t)))
    simpa using h.const_mul (speed v)

theorem timeHeat_tendsto (x : space R) :
    Tendsto (fun t => (timeHeat R).T t x) (𝓝[>] 0) (𝓝 x) :=
  heat_tendsto R Diamond.time time_future x

theorem timeHeat_graph_tendsto (v : Point 2) {x : space R}
    (hx : x ∈ (timeGroup R v).generatorDomain) :
    Tendsto (fun t => energy (timeGroup R v) ((timeHeat R).T t x)) (𝓝[>] 0)
      (𝓝 (energy (timeGroup R v) x)) := by
  refine (timeHeat_tendsto R _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact ((axis_preserves R Diamond.time time_future v (z := vertical t)
    (by simpa using ht.le)).preserves_energy hx).2.symm

end UniqueCFT.GNS.Spectrum
end
