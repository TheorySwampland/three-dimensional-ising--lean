module

public import UniqueCFT.Lattice.Transfer.Endpoint

/-!
# Two endpoint germs give the density comparison along a common extraction
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Entropy.Kosaki QFTModel.Ising3D
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {m l : MeasurableSpace Ξ} [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : CriticalState} {Z : Ω → Ξ} {σ : ℕ → Ω → SpinConfiguration}
    {A B H : ℕ → Finset Site}

def CubicSeparation.comp (g : CubicSeparation A B) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    CubicSeparation (A ∘ k) (B ∘ k) where
  center := g.center ∘ k
  radius := g.radius ∘ k
  gap := g.gap ∘ k
  ratio := g.ratio
  ratio_pos := g.ratio_pos
  diverges := g.diverges.comp hk
  geometry := hk.eventually g.geometry

def Sensor.comp {ε : ℝ} (s : Sensor ν σ μ Z A H ε) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) : Sensor ν (σ ∘ k) μ Z (A ∘ k) (H ∘ k) ε where
  κ := s.κ
  K := s.K ∘ k
  S := s.S ∘ k
  X := s.X
  localSignal n := s.localSignal (k n)
  measurable := s.measurable
  converges := s.converges.mono fun _ ht => ht.comp hk
  reports := hk.eventually s.reports

variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 ρ)]
    [(lpMeas ℝ ℝ m 2 ρ).HasOrthogonalProjection] [(lpMeas ℝ ℝ l 2 ρ).HasOrthogonalProjection]

theorem tests_of_germs (hm : m ≤ mΞ) (hl : l ≤ mΞ)
    (hZ : MeasurePreserving Z μ ρ)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (g : CubicSeparation A B)
    (hA : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ m 2 ρ)
      (fun n => spinSpace (hσ n) (A n)))
    (hB : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ l 2 ρ)
      (fun n => spinSpace (hσ n) (B n)))
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ μ Z A g.wall ε))
    (hb : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ μ Z B g.wall ε)) :
    ∃ (k : ℕ → ℕ) (hk : StrictMono k), TestsVanish (g.comp hk.tendsto_atTop)
      (Copies.product fun n => hσ (k n)) := by
  obtain ⟨i, r, hi, _⟩ := exists_endpoint hm hZ hσ hA
  obtain ⟨j, s, hj, _⟩ := exists_endpoint (A := B ∘ i) hl hZ (fun n => hσ (i n))
    (GermLimit.comp hB hi.tendsto_atTop)
  have hk := hi.comp hj
  refine ⟨i ∘ j, hk, Endpoint.testsVanish (r.comp hj.tendsto_atTop) s
    (fun n => hσ (i (j n))) (g := g.comp hk.tendsto_atTop) ?_ ?_⟩
  · exact fun ε hε => (ha ε hε).map (fun u => u.comp hk.tendsto_atTop)
  exact fun ε hε => (hb ε hε).map (fun u => u.comp hk.tendsto_atTop)

/-- The same extraction supplies both product sampling and joint sampling.
The latter is used in the correction factors of finite conditional laws. -/
theorem kernels_of_germs (hm : m ≤ mΞ) (hl : l ≤ mΞ)
    (hZ : MeasurePreserving Z μ ρ)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (g : CubicSeparation A B)
    (hA : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ m 2 ρ)
      (fun n => spinSpace (hσ n) (A n)))
    (hB : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ l 2 ρ)
      (fun n => spinSpace (hσ n) (B n)))
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ μ Z A g.wall ε))
    (hb : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ μ Z B g.wall ε)) :
    ∃ (k : ℕ → ℕ) (C : ℝ) (K : Lp ℝ 2 (μ.prod μ)) (v : Lp ℝ 2 μ),
      StrictMono k ∧ 1 ≤ C ∧
      DensityLimit (fun n => (Copies.product hσ).draw ν A B (k n)) C K ∧
      Tendsto (fun n => (sameSample hσ A B (k n)).lift
        (density (pair ν.val (A (k n)) (B (k n))))) atTop (𝓝 v) ∧
      TendstoInMeasure μ (fun n ω => density (pair ν.val (A (k n)) (B (k n)))
        (readPattern (A (k n)) (σ (k n) ω)) (readPattern (B (k n)) (σ (k n) ω))) atTop v := by
  obtain ⟨k, hk, ht⟩ := tests_of_germs hm hl hZ hσ g hA hB ha hb
  obtain ⟨C, K, hc, hK⟩ := ht.density_limit
  obtain ⟨v, hv, hv'⟩ := ht.same_limit (fun n => hσ (k n))
  exact ⟨k, C, K, v, hk, hc, hK, hv, hv'⟩

end UniqueCFT.Transfer
end
