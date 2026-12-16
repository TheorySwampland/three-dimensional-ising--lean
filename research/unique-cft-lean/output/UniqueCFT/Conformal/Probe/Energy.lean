module

public import UniqueCFT.Conformal.Probe.Component
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the scalar derivative estimates on a separated region. The
number of spatial directions is paid before squaring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Set Filter Observation.Collision

variable {X I B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  {n : ℕ} {ε h D : ℝ}

/-- Separated configurations in the physical window. -/
def region (U : Set X) (n : ℕ) (ε : ℝ) : Set (Fin n → X) :=
  {x | Separated ε x} ∩ Set.univ.pi (fun _ => U)

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [MeasurableSpace B] {ρ : Measure B} [IsFiniteMeasure ρ]
  {μ : Measure X} [SigmaFinite μ] {U : Set X}

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem restrict_region [SecondCountableTopology X] :
    (locations μ n).restrict (region U n ε) =
      (locations (μ.restrict U) n).restrict {x | Separated ε x} := by
  unfold region locations
  rw [← Measure.restrict_pi_pi, Measure.restrict_restrict (measurable_separated ε)]

theorem Components.energy {T : I → Terms B X n} {u : X → I → ℝ}
    {f : B → (Fin n → X) → ℝ} {e : I → X}
    (hc : Components e h f u T)
    (hi : ∀ k, MemLp ((T k).derivative ε) 2 (ρ.prod (locations (μ.restrict U) n)))
    (hb : ∀ k, lpNorm ((T k).derivative ε) 2 (ρ.prod (locations (μ.restrict U) n)) ≤ D) :
    let ν := ρ.prod ((locations μ n).restrict (region U n ε))
    let F := fun z : B × (Fin n → X) =>
      directional h (axes e) (fun x k => u (x k.2) k.1) (f z.1) z.2
    MemLp F 2 ν ∧ (∫ z, F z ^ 2 ∂ν) ≤ (Fintype.card I * D) ^ 2 := by
  let σ := ρ.prod (locations (μ.restrict U) n)
  let S : Set (B × (Fin n → X)) := Set.univ ×ˢ {x | Separated ε x}
  let A := ∑ k, (T k).derivative ε
  let F := fun z : B × (Fin n → X) =>
    directional h (axes e) (fun x k => u (x k.2) k.1) (f z.1) z.2
  have hs : MeasurableSet S := MeasurableSet.univ.prod (measurable_separated ε)
  have he : ρ.prod ((locations μ n).restrict (region U n ε)) = σ.restrict S := by
    rw [restrict_region]
    unfold σ S
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hA : MemLp A 2 σ := memLp_finsetSum' _ (fun k _ => hi k)
  have hnorm : lpNorm A 2 σ ≤ Fintype.card I * D := by
    refine (lpNorm_sum_le (fun k _ => hi k) (by norm_num)).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun k _ => hb k)
  rw [lpNorm_two_eq_sqrt hA.aestronglyMeasurable] at hnorm
  have hcost : (∫ z, A z ^ 2 ∂σ) ≤ (Fintype.card I * D) ^ 2 := by
    rw [← Real.sq_sqrt (integral_nonneg (μ := σ) fun z => sq_nonneg (A z))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
  have heq : A =ᵐ[σ.restrict S] F := by
    filter_upwards [ae_restrict_mem hs] with z hz
    rw [show A z = ∑ k, (T k).derivative ε z by rw [← Finset.sum_apply]]
    exact hc.sum_eq z hz.2
  change MemLp F 2 _ ∧ (∫ z, F z ^ 2 ∂_) ≤ _
  rw [he]
  refine ⟨(hA.restrict S).ae_eq heq, ?_⟩
  have heq₂ : (fun z => F z ^ 2) =ᵐ[σ.restrict S] (fun z => A z ^ 2) :=
    heq.symm.fun_comp (fun t => t ^ 2)
  rw [integral_congr_ae heq₂]
  exact (setIntegral_le_integral hA.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans hcost

/-- The L² budget for the simultaneous derivative, in the exact form
used in the path change of variables. -/
theorem budget_of_components {T : ℝ → I → Terms B X n}
    {v : ℝ → X → I → ℝ} {f : B → (Fin n → X) → ℝ} {e : I → X}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, Components e h f (v t) (T t))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, MemLp ((T t k).derivative ε) 2
      (ρ.prod (locations (μ.restrict U) n)))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, lpNorm ((T t k).derivative ε) 2
      (ρ.prod (locations (μ.restrict U) n)) ≤ D) :
    Budget ρ ((locations μ n).restrict (region U n ε)) h (axes e) (rates v) f
      ((Fintype.card I * D) ^ 2) :=
  fun t ht => (hc t ht).energy (hi t ht) (hb t ht)

/-- The squared derivative and Jacobian powers give exactly the
geometric majorant before division by n!. -/
theorem factorial_cost (s : Regime) (n : ℕ) (d H C J : ℝ) :
    J ^ n * (d * (H * C ^ n * Real.sqrt (n.factorial : ℝ) * s.target n)) ^ 2 =
      (d / s.l) ^ 2 * H ^ 2 * (J * (C * s.l ^ kappa s.γ) ^ 2) ^ n * n.factorial := by
  have ht : s.target n = (s.l ^ kappa s.γ) ^ n / s.l := by
    rw [Regime.target, Real.rpow_sub s.pos, Real.rpow_one, Real.rpow_mul_natCast s.pos.le]
  rw [ht, mul_pow J, pow_right_comm _ 2 n, mul_pow C]
  simp only [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg (n.factorial : ℕ))]
  ring

end UniqueCFT.Probe
end
