module

public import StressTensor.IsingIII.RealTime.Band.Damping

/-! A single positive heat time takes any dense set onto a simultaneous
core for all energy graphs. Finite band sums have exact preimages at that
same time, even when the inverses are large. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

variable {h : ℝ} {D F : Set E}

/-- One sequence approximates a smooth vector in all energy graph norms. -/
def GraphCore (U : OneParameterUnitaryGroup E) (D : Set E) : Prop :=
  ∀ x : E, SmoothVector U x → ∃ v : ℕ → E,
    (∀ i, v i ∈ D ∧ SmoothVector U (v i)) ∧
    ∀ k : ℕ, Tendsto (fun i => (shift U)^[k] (v i)) atTop (𝓝 ((shift U)^[k] x))

theorem GraphCore.mono (hD : GraphCore U D) (hle : D ⊆ F) : GraphCore U F := by
  intro y hy
  obtain ⟨v, hv, ht⟩ := hD y hy
  exact ⟨v, fun i => ⟨hle (hv i).1, (hv i).2⟩, ht⟩

theorem power_sub (hx : SmoothVector U x) {y : E} (hy : SmoothVector U y) (k : ℕ) :
    (shift U)^[k] (x - y) = (shift U)^[k] x - (shift U)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, shift,
      energy_sub U (power_smooth hx k).mem (power_smooth hy k).mem]
    abel

theorem shift_heat_bound (hU : PositiveSpectrum U) (hh : 0 < h) (x : E) :
    ‖shift U ((groupHeat hU).T h x)‖ ≤ (1 + h⁻¹) * ‖x‖ := by
  refine (norm_add_le _ _).trans
    ((add_le_add ((groupHeat hU).contract h hh.le x) (heat_energy_bound hU hh x)).trans_eq ?_)
  rw [add_mul, one_mul, div_eq_inv_mul]

theorem heat_step_bound (hU : PositiveSpectrum U) (hh : 0 < h) (k : ℕ) (x : E) :
    ‖(shift U)^[k] ((groupHeat hU).T (((k : ℝ) + 1) * h) x)‖ ≤ (1+h⁻¹)^k * ‖x‖ := by
  induction k generalizing x with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, one_mul, Function.iterate_zero_apply, pow_zero]
      using (groupHeat hU).contract h hh.le x
  | succ k ih =>
    have hk : 0 ≤ ((k : ℝ) + 1) * h := by positivity
    rw [Nat.cast_succ, add_mul ((k : ℝ)+1), one_mul, (groupHeat hU).add _ _ hk hh.le,
      Function.iterate_succ_apply, shift, (heat_preserves_energy hU hk (smooth_heat hU hh x).mem).2,
      ← map_add, pow_succ, mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (shift_heat_bound hU hh x) (by positivity))

/-- Heat is bounded from Hilbert norm to every shifted-generator graph. -/
theorem heat_power_bound (hU : PositiveSpectrum U) (hh : 0 < h) (k : ℕ) (x : E) :
    ‖(shift U)^[k] ((groupHeat hU).T h x)‖ ≤ (1 + ((k : ℝ)+1) / h)^k * ‖x‖ := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hb := heat_step_bound hU (div_pos hh hk) k x
  rwa [mul_div_cancel₀ _ hk.ne', inv_div] at hb

theorem heat_power_continuous (hU : PositiveSpectrum U) (hh : 0 < h) (k : ℕ) :
    Continuous (fun y => (shift U)^[k] ((groupHeat hU).T h y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let C := (1 + ((k : ℝ)+1) / h)^k
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun z => C * ‖z-y‖) (fun z => ?_) ?_
  · rw [← power_sub (smooth_heat hU hh z) (smooth_heat hU hh y) k, ← map_sub]
    exact heat_power_bound hU hh k _
  · simpa only [id_eq, sub_self, norm_zero, mul_zero] using
      ((tendsto_id (x := 𝓝 y)).sub_const y).norm.const_mul C

theorem heat_core (hU : PositiveSpectrum U) (hh : 0 < h) (hD : Dense D) :
    GraphCore U ((groupHeat hU).T h '' D) := by
  intro y hy
  let A : E → ℕ → E := fun z k => (shift U)^[k] ((groupHeat hU).T h z)
  have hc : Continuous A := continuous_pi (heat_power_continuous hU hh)
  have hd : ∀ z : E, A z ∈ closure (A '' D) :=
    hD.induction (P := fun z => A z ∈ closure (A '' D))
      (fun _ hz => subset_closure (mem_image_of_mem A hz)) (isClosed_closure.preimage hc)
  have hm : (fun k : ℕ => (shift U)^[k] y) ∈ closure (A '' D) := by
    refine isClosed_closure.mem_of_tendsto
      (f := fun i k => (shift U)^[k] (∑ n ∈ Finset.range i, proj U n y))
      (tendsto_pi_nhds.mpr (range_power_tendsto hU hy)) (Eventually.of_forall fun i => ?_)
    have hi := hd (∑ n ∈ Finset.range i, lift U n h y)
    unfold A at hi
    rw [finite_heat hU hh.le] at hi
    exact hi
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp hm
  have hw' : ∀ i, ∃ z ∈ D, A z = w i := hw
  choose u hu he using hw'
  refine ⟨fun i => (groupHeat hU).T h (u i),
    fun i => ⟨mem_image_of_mem _ (hu i), smooth_heat hU hh _⟩, fun k => ?_⟩
  exact (tendsto_pi_nhds.mp ht k).congr fun i => (congrFun (he i) k).symm

theorem core_of_dense (hU : PositiveSpectrum U) (hh : 0 < h) (hD : Dense D)
    (hm : ∀ x ∈ D, (groupHeat hU).T h x ∈ F) : GraphCore U F := by
  apply (heat_core hU hh hD).mono
  rintro _ ⟨x, hx, rfl⟩
  exact hm x hx

section Transport

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {W : OneParameterUnitaryGroup G} {J : E ≃ₗᵢ[ℂ] G}
    (hJ : ∀ t y, J (U.U t y) = W.U t (J y))

include hJ

theorem transport_smooth (hx : SmoothVector U x) : SmoothVector W (J x) := by
  unfold SmoothVector
  simp_rw [← hJ]
  exact (J.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hx

theorem transport_energy (hx : x ∈ U.generatorDomain) :
    energy W (J x) = J (energy U x) := by
  have hd := (J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ
    ).comp_hasDerivAt 0 (hasDerivAt_energy U hx)
  change HasDerivAt (fun t => J (U.U t x)) (J (Complex.I • energy U x)) 0 at hd
  simp only [hJ, map_smul] at hd
  exact (energy_derivative_eq W hd).2

theorem transport_power (hx : SmoothVector U x) (k : ℕ) :
    (shift W)^[k] (J x) = J ((shift U)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, shift,
      transport_energy hJ (power_smooth hx k).mem, shift, map_add]

theorem GraphCore.pullback {S : Set G} (hS : GraphCore W S) :
    GraphCore U (J ⁻¹' S) := by
  intro y hy
  have hs (t : ℝ) (z : G) : J.symm (W.U t z) = U.U t (J.symm z) := by
    apply J.injective
    rw [hJ, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨v, hv, ht⟩ := hS (J y) (transport_smooth hJ hy)
  refine ⟨fun i => J.symm (v i), fun i =>
    ⟨?_, transport_smooth hs (hv i).2⟩, fun k => ?_⟩
  · change J (J.symm (v i)) ∈ S
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (hv i).1
  · have hc := (J.symm.continuous.tendsto _).comp (ht k)
    rw [transport_power hJ hy, LinearIsometryEquiv.symm_apply_apply] at hc
    exact hc.congr fun i => (transport_power hs (hv i).2 k).symm

end Transport

end StressTensor.IsingIII.RealTime.Band
end
