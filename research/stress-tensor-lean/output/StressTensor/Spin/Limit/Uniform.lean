module

public import StressTensor.Spin.Limit.Probe

/-! Uniformity of the moving-site limit on separated compacta.
The estimates are simultaneous over all choices of microscopic sites. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

/-- Compactness gives one joint tolerance on the mesh and the sampling error.
The samples themselves need not belong to the compact set. -/
theorem uniform_of_moving {X Y : Type*} [PseudoMetricSpace X] {S : Set X} {f : X → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (P : ℝ → Y → X) (G : ℝ → Y → ℝ)
    (ht : ∀ x ∈ S, ∀ a : ℕ → ℝ, IsVanishingMesh a → ∀ q : ℕ → Y,
      Tendsto (fun j => P (a j) (q j)) atTop (𝓝 x) →
      Tendsto (fun j => G (a j) (q j)) atTop (𝓝 (f x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ a : ℝ, 0 < a → a < δ → ∀ x ∈ S, ∀ q : Y,
      dist (P a q) x < δ → |G a q - f x| < ε := by
  by_contra! hbad
  obtain ⟨d, _, hd, hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a ha had x hx q hq hgap using fun n => hbad (d n) (hd n)
  obtain ⟨u, hu, s, hs, hxlim⟩ := hS.tendsto_subseq hx
  have ha0 : Tendsto a atTop (𝓝 0) :=
    squeeze_zero (fun n => (ha n).le) (fun n => (had n).le) hd0
  have hm : IsVanishingMesh (a ∘ s) := ⟨fun n => ha _, ha0.comp hs.tendsto_atTop⟩
  have ht' := ht u hu (a ∘ s) hm (q ∘ s)
    (hxlim.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun j => (dist_comm _ _).trans_le (hq (s j)).le) (hd0.comp hs.tendsto_atTop)))
  have hflim := (hf u hu).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall fun j => hx (s j)⟩)
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp
    (show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa only [sub_self] using ht'.sub hflim) ε hε).exists
  rw [Real.dist_eq, sub_zero] at hj
  exact (hgap (s j)).not_gt hj

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {K : CorrelationKernel} {m : ℕ} {S : Set (Config 2 m)}

theorem uniform_of_stable (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hK : RepresentsSeparatedMoments μ K) (hS : IsCompact S) (hs : ∀ x ∈ S, Function.Injective x)
    (h : ∀ x ∈ S, StableAt ν z x) (ℓ : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ a : ℝ, 0 < a → a < δ → ∀ x ∈ S, ∀ q : Fin m → Site,
      dist (sampleTuple a q) x < δ →
        |latticeMoment ν z ℓ a Fin.elim0 q Fin.elim0 - K m x| < ε := by
  obtain ⟨_, _, hreg⟩ := id hK
  refine uniform_of_moving hS ((hreg m).1.continuousOn.mono (fun x hx => hs x hx))
    (fun a => sampleTuple a) (fun a q => latticeMoment ν z ℓ a Fin.elim0 q Fin.elim0) ?_ hε
  intro x hx a ha q hq
  exact StableAt.limit (h x hx) hl hn hK (hs x hx) ha (tendsto_pi_nhds.mp hq) ℓ

/-- Every tie convention has sampling error at most half a mesh in
the product sup metric, including the empty tuple. -/
theorem nearest_error {x : Config 2 m} {a : ℝ} (ha : 0 < a) {q : Fin m → Site}
    (hq : IsNearest a x q) : dist (sampleTuple a q) x ≤ a / 2 := by
  refine (dist_pi_le_iff (half_pos ha).le).mpr fun i =>
    (dist_pi_le_iff (half_pos ha).le).mpr fun d => ?_
  rw [Real.dist_eq]
  exact hq i d

end StressTensor.Spin
end
