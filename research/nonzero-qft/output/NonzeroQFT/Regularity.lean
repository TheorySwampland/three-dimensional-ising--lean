module

public import NonzeroQFT.RegularityChart
public import NonzeroQFT.RegularityDensity
public import NonzeroQFT.RegularityHolomorphicLimit

/-! Local Lipschitz regularity and strict-cut holomorphy of the actual unsmeared density. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set Metric Filter MeasureTheory
open scoped Topology NNReal Classical

/-- Around every configuration with distinct coordinate projections, all positive-radius
mollifications converge pointwise to one locally Lipschitz representative. -/
theorem IsProbeTangent.exists_mollifiedDensity_lipschitzOnWith {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : DistinctAxisProjections x) :
    ∃ R > (0 : ℝ), ∃ K : ℝ≥0, LipschitzOnWith K (mollifiedDensity μ n) (ball x R) ∧
      ∀ y ∈ ball x R, Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ y r r.2) atBot
        (𝓝 (mollifiedDensity μ n y)) := by
  obtain ⟨M, hM, hρs⟩ := ht.exists_separatedJointRepresentation
  obtain ⟨ρ, hρ, hac⟩ := hρs n
  obtain ⟨R, hR, K, H⟩ := ht.exists_mollifiedMoment_lipschitzOnWith hx
  exact ⟨R, hR, K, hρ.mollifiedDensity_lipschitzOnWith hM hac isOpen_ball hR (fun _ => H)⟩

/-- The canonical density is continuous throughout the open conull ordered locus. -/
theorem IsProbeTangent.continuousOn_mollifiedDensity {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (n : ℕ) : ContinuousOn (mollifiedDensity μ n) {x | DistinctAxisProjections x} := by
  intro x hx
  obtain ⟨R, hR, K, H, _⟩ := ht.exists_mollifiedDensity_lipschitzOnWith hx
  exact (H.continuousOn.continuousAt (ball_mem_nhds x hR)).continuousWithinAt

/-- The full family of positive radii differentiates the moment measure at every
configuration whose coordinate projections distinguish the labels. -/
theorem IsProbeTangent.tendsto_mollifiedMoment {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : DistinctAxisProjections x) :
    Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ x r r.2) atBot (𝓝 (mollifiedDensity μ n x)) := by
  obtain ⟨R, hR, _, _, H⟩ := ht.exists_mollifiedDensity_lipschitzOnWith hx
  exact H x (mem_ball_self hR)

/-- Removing the mollifier preserves the common holomorphic half-plane and its bound.
The real trace agrees with the actual density wherever the displaced labels have distinct
coordinate projections. The cut at the center only requires distinct physical points. -/
theorem IsProbeTangent.exists_local_mollifiedDensity_cut_extension {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} (x : Config 2 n) (hx : Function.Injective x) (i : Fin 3) (S : Set (Fin n))
    (a : ℝ) (hL : ∀ j ∉ S, x j i < a) (hU : ∀ j ∈ S, a < x j i) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | -δ < z.re} ∧ (∀ z, -δ < z.re → ‖G z‖ ≤ B) ∧
        ∀ t : ℝ, -δ < t → DistinctAxisProjections
            (fun j => y j + if j ∈ S then t • Pi.single i 1 else 0) →
          G t = (mollifiedDensity μ n (fun j => y j + if j ∈ S then t • Pi.single i 1 else 0) : ℂ) := by
  obtain ⟨δ,hδ,η,hη,B,hB,H⟩ := ht.exists_local_mollifiedMoment_cut_extension x hx i S a hL hU
  refine ⟨δ,hδ,η,hη,B,hB,fun y hy => ?_⟩
  let Y (t : ℝ) : Config 2 n := fun j => y j + if j ∈ S then t • Pi.single i 1 else 0
  let r (ε : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := min ε ⟨η, hη⟩
  have hr : Tendsto r atBot atBot :=
    tendsto_atBot.mpr fun c => (eventually_le_atBot c).mono fun _ he => (min_le_left _ _).trans he
  have hf (ε : Ioi (0 : ℝ)) := H y hy (r ε).2 (show (r ε : ℝ) ≤ η from min_le_right ε ⟨η,hη⟩)
  choose F hF hreal hnorm using hf
  obtain ⟨G,hG,hbound,htrace⟩ := exists_holomorphic_limit_of_norm_le
    (isOpen_lt continuous_const Complex.continuous_re) (l := (atBot : Filter (Ioi (0 : ℝ))))
    hB hF hnorm
  refine ⟨G,hG,hbound,fun t hside hY => ?_⟩
  change G t = (mollifiedDensity μ n (Y t) : ℂ)
  apply htrace (t : ℂ) hside
  have hc : Tendsto (fun ε : Ioi (0 : ℝ) =>
      (mollifiedMoment μ (Y t) (r ε) (r ε).2 : ℂ)) atBot (𝓝 (mollifiedDensity μ n (Y t) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((ht.tendsto_mollifiedMoment hY).comp hr)
  exact hc.congr fun ε => (hreal ε t hside).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
