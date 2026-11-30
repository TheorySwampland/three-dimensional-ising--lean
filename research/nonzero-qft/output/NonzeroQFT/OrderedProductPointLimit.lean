module

public import NonzeroQFT.OrderedProductNormal
public import NonzeroQFT.OrderedProductGlueCoordinates

/-! Holomorphic point vectors constructed by taking limits of bounded cutoff products. -/

@[expose] public section
noncomputable section

open Set Filter Hilbert6.Spectral.Unbounded
open scoped Topology

namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit

local notation "Z" => (Fin 3 → ℂ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- The real suffix data for an ordered sequence of bounded displacement links.
The threshold is local to the real configurations sharing the tail estimate. -/
structure OrderedCutoffReference {k : ℕ} (hA : IsSelfAdjoint A)
    (S : Fin k → H →L[ℂ] H) (Ω v : H) (B R₀ : ℝ) where
  suffix : Fin (k + 1) → H
  inserted : Fin k → H
  last_eq : suffix (Fin.last k) = Ω
  first_eq : suffix 0 = v
  step : ∀ j : Fin k, suffix j.castSucc = S j (inserted j)
  tail : ∀ R : ℝ, R₀ ≤ R → ∀ j : Fin k,
    ‖inserted j - insertionSpectralCutoff hA R (suffix j.succ)‖ ≤
      Real.sqrt B * orderedCutoffTailRate B R

namespace OrderedCutoffReference

variable {k : ℕ} {hA : IsSelfAdjoint A} {S : Fin k → H →L[ℂ] H} {Ω v : H}
  {B R₀ : ℝ}

theorem norm_sub_le (D : OrderedCutoffReference hA S Ω v B R₀)
    (hS : ∀ j, ‖S j‖ ≤ 1) {R : ℝ} (hR : 1 ≤ R) (hBR : Real.sqrt B ≤ R) (hR₀ : R₀ ≤ R) :
    ‖orderedApply (fun j => (S j).comp (insertionSpectralCutoff hA R)) Ω - v‖ ≤
      (k : ℝ) * R ^ k * orderedCutoffTailRate B R := by
  rw [← D.first_eq]
  exact norm_orderedSpectralCutoff_sub_reference_le hA S hS Ω D.suffix D.inserted
    D.last_eq D.step hR hBR (D.tail R hR₀)

theorem norm_double_sub_le (D : OrderedCutoffReference hA S Ω v B R₀)
    (hS : ∀ j, ‖S j‖ ≤ 1) {R : ℝ} (hB : 0 < B) (hR : 1 ≤ R)
    (hBR : Real.sqrt B ≤ R) (hR₀ : R₀ ≤ R) :
    ‖orderedApply (fun j => (S j).comp (insertionSpectralCutoff hA (2 * R))) Ω -
      orderedApply (fun j => (S j).comp (insertionSpectralCutoff hA R)) Ω‖ ≤
        (2 * (k : ℝ)) * (2 * R) ^ k * orderedCutoffTailRate B R :=
  norm_orderedSpectralCutoff_double_sub_le hA S hS Ω D.suffix D.inserted D.last_eq D.step
    hB hR hBR (fun r hr => D.tail r (hR₀.trans hr))

end OrderedCutoffReference

/-- The fixed-delay point vector is obtained as a normal limit of its bounded
products. Local uniform control near one real center suffices for convergence
throughout the tube; at each real configuration a pointwise tail suffices to
identify the trace. -/
theorem exists_holomorphic_orderedPointCutoff {n : ℕ} {t B R₀ : ℝ}
    (hB : 0 < B) (hR₀ : 1 ≤ R₀) (hBR : Real.sqrt B ≤ R₀)
    (hA : IsSelfAdjoint A) (Q : Z → H →L[ℂ] H)
    (hQ : ∀ z, 0 < coordinateTubeMargin 0 z → ‖Q z‖ ≤ 1)
    (hQd : DifferentiableOn ℂ Q {z | 0 < coordinateTubeMargin 0 z}) (Ω : H)
    (v : (Fin (n + 1) → Fin 3 → ℝ) → H)
    {c : Fin (n + 1) → Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : Metric.ball (fun i j => (c i j : ℂ)) r ⊆ orderedPointTube n t)
    (hlocal : ∀ x : Fin (n + 1) → Fin 3 → ℝ,
      (fun i j => (x i j : ℂ)) ∈ Metric.ball (fun i j => (c i j : ℂ)) r →
      Nonempty (OrderedCutoffReference hA
        (orderedPointFactors Q (ContinuousLinearMap.id ℂ H) t (fun i j => (x i j : ℂ)))
        Ω (v x) B R₀))
    (htrace : ∀ x : Fin (n + 1) → Fin 3 → ℝ, (fun i j => (x i j : ℂ)) ∈ orderedPointTube n t →
      ∃ R₁ : ℝ, Nonempty (OrderedCutoffReference hA
        (orderedPointFactors Q (ContinuousLinearMap.id ℂ H) t (fun i j => (x i j : ℂ)))
        Ω (v x) B R₁)) :
    ∃ V : (Fin (n + 1) → Z) → H, DifferentiableOn ℂ V (orderedPointTube n t) ∧
      TendstoLocallyUniformlyOn (fun j =>
        orderedPointCutoff Q (insertionSpectralCutoff hA (orderedDyadicRadius R₀ j)) Ω t)
        V atTop (orderedPointTube n t) ∧
      ∀ x : Fin (n + 1) → Fin 3 → ℝ, (fun i j => (x i j : ℂ)) ∈ orderedPointTube n t →
        V (fun i j => (x i j : ℂ)) = v x := by
  let W (R : ℝ) := orderedPointCutoff (n := n) Q (insertionSpectralCutoff hA R) Ω t
  have hW (R : ℝ) (_ : R₀ ≤ R) : DifferentiableOn ℂ (W R) (orderedPointTube n t) :=
    differentiableOn_orderedPointCutoff hQd _ Ω t
  have hN (R : ℝ) (hR : R₀ ≤ R) (z : Fin (n + 1) → Z) (hz : z ∈ orderedPointTube n t) :
      ‖W R z‖ ≤ ‖Ω‖ * R ^ (n + 1) := by
    rw [mul_comm]
    exact norm_orderedPointCutoff_le Q hQ _ Ω
      (norm_insertionSpectralCutoff_le hA (zero_le_one.trans (hR₀.trans hR))) hz
  have hfac (R : ℝ) (z : Fin (n + 1) → Z) :
      W R z = orderedApply
        (fun j => (orderedPointFactors Q (ContinuousLinearMap.id ℂ H) t z j).comp
          (insertionSpectralCutoff hA R)) Ω := by
    unfold W orderedPointCutoff
    congr 1
    exact funext (orderedPointFactors_comp Q t z (insertionSpectralCutoff hA R))
  have hlinks (z : Fin (n + 1) → Z) (hz : z ∈ orderedPointTube n t) :
      ∀ j, ‖orderedPointFactors Q (ContinuousLinearMap.id ℂ H) t z j‖ ≤ 1 :=
    norm_orderedPointFactors_le Q hQ _
      ContinuousLinearMap.norm_id_le hz
  have hreal (R : ℝ) (hR : R₀ ≤ R) (x : Fin (n + 1) → Fin 3 → ℝ)
      (hx : (fun i j => (x i j : ℂ)) ∈ Metric.ball (fun i j => (c i j : ℂ)) r) :
      ‖W (2 * R) (fun i j => (x i j : ℂ)) - W R (fun i j => (x i j : ℂ))‖ ≤
        (2 * ((n + 1 : ℕ) : ℝ)) * (2 * R) ^ (n + 1) * orderedCutoffTailRate B R := by
    rw [hfac, hfac]
    exact (Classical.choice (hlocal x hx)).norm_double_sub_le
      (hlinks _ (hc hx)) hB (hR₀.trans hR) (hBR.trans hR) hR
  obtain ⟨V,Hv,Hlim⟩ := exists_orderedProduct_cutoffLimit (isOpen_orderedPointTube n t)
    (convex_orderedPointTube n t) hr hc W (n + 1) hB (zero_lt_one.trans_le hR₀) (norm_nonneg Ω)
    (by positivity) hW hN hreal
  refine ⟨V, Hv, Hlim, fun x hx => ?_⟩
  obtain ⟨R₁, ⟨D⟩⟩ := htrace x hx
  let y : Fin (n + 1) → Z := fun i j => x i j
  have hRlim : Tendsto (orderedDyadicRadius R₀) atTop atTop := by
    unfold orderedDyadicRadius
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
      (zero_lt_one.trans_le hR₀)
  have hrealLim : Tendsto (fun j => W (orderedDyadicRadius R₀ j) y) atTop (𝓝 (v x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_orderedDyadicRadius_pow_mul_rate hB (zero_lt_one.trans_le hR₀) (n + 1) (n + 1))
    filter_upwards [hRlim.eventually (eventually_ge_atTop R₁)] with j hj
    rw [hfac]
    have hRj := le_orderedDyadicRadius (zero_le_one.trans hR₀) j
    simpa only [Nat.cast_succ, y] using
      D.norm_sub_le (hlinks y hx) (hR₀.trans hRj) (hBR.trans hRj) hj
  exact tendsto_nhds_unique (Hlim.tendsto_at hx) hrealLim

/-- Positive-delay realizations with the same real point trace glue to the
entire zero-delay ordered tube. -/
theorem exists_holomorphic_orderedPoint {n : ℕ}
    (v : (Fin (n + 1) → Fin 3 → ℝ) → H)
    (h : ∀ t : ℝ, 0 < t → ∃ V : (Fin (n + 1) → Z) → H,
      DifferentiableOn ℂ V (orderedPointTube n t) ∧
      ∀ x : Fin (n + 1) → Fin 3 → ℝ, (fun i j => (x i j : ℂ)) ∈ orderedPointTube n t →
        V (fun i j => (x i j : ℂ)) = v x) :
    ∃ V : (Fin (n + 1) → Z) → H, DifferentiableOn ℂ V (orderedPointTube n 0) ∧
      ∀ x : Fin (n + 1) → Fin 3 → ℝ, (fun i j => (x i j : ℂ)) ∈ orderedPointTube n 0 →
        V (fun i j => (x i j : ℂ)) = v x := by
  classical
  choose F hF htrace using h
  let F' (t : ℝ) := if ht : 0 < t then F t ht else fun _ => 0
  obtain ⟨V, hV, _, hreal⟩ := exists_holomorphic_glue_of_real_trace_curry
    (orderedPointTube n) F' v (antitone_orderedPointTube n)
    (fun t _ => isOpen_orderedPointTube n t) (fun t _ => convex_orderedPointTube n t)
    (fun t _ => exists_orderedPointTube_real_ball n t)
    (orderedPointTube_zero_eq_iUnion n)
    (fun t ht => by simpa [F', ht] using hF t ht)
    (fun t ht x hx => by simpa [F', ht] using htrace t ht x hx)
  exact ⟨V, hV, hreal⟩

end NonzeroQFT
