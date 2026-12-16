module

public import UniqueCFT.Conformal.Deformation.Step
public import UniqueCFT.Conformal.Deformation.PathCost

/-! A common upper bound for one global or recentered change of patch.
The free-box hypotheses use a single kernel estimate, a realization of
the two Gram matrices and their cross-pairing, and one input moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open Filter MeasureTheory Probe Collision Deformation Spin QFTModel.Ising3D QFTInfra.Foundation

variable {ι : Type*} {l : Filter ι} {B F : ι → Type}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
  {D : Set (Point 2)} [IsFiniteMeasure (volume.restrict D)]
  {τ : Measure (Point 2)} [SigmaFinite τ]
  {step : ι → ℝ} {axis : Fin 3 → Point 2} {path : Point 2 → ℝ → Point 2}
  {v : ℝ → Point 2 → Fin 3 → ℝ} {w₀ w₁ : ι → Point 2 → ℝ}
  {s : Regime} {H C c K δ d W : ℝ} {k : ℕ}
  (hu : ∀ᶠ i in l, ∀ᵐ x ∂volume.restrict D, |w₀ i x| ≤ W)
  (hv : ∀ᶠ i in l, ∀ᵐ x ∂volume.restrict D, |w₁ i x| ≤ W)
  (hd : ∀ᶠ i in l, ∀ᵐ x ∂volume.restrict D, |w₀ i x - w₁ i x| ≤ H)
  (hr : amplification (4 / δ) ^ 2 * (W ^ 2 * kernelRatio s 8 C) ≤ 1 / 2)
  (hW : 1 ≤ W) (hδ : 0 < δ) (hδ' : δ < 1)
  (hH : 0 ≤ H) (hle : H ≤ W * refinementCost k * d) (hd' : 0 ≤ d)

section Experiment

variable {E Ω Ω' : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (Ω' i)]
  [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {ξ : ∀ i, Ω i → Point 2 → ℝ}

/-- The physical factor is extracted uniformly in all microscopic
parameters before passing from free boxes to the critical marginal. -/
theorem LocalExperiment.log_change_of_window_step
    (e : ∀ i, LocalExperiment (E i) (B i) (F i) (Ω i) (Ω' i))
    (hest : KernelEstimates l (fun i => (e i).outsideLaw) (fun i => (e i).prior)
      ξ volume τ D step axis path v s H 8 C c K)
    (hsp : ∀ᶠ i in l, (e i).Spatial (volume.restrict D)
      (profile (ξ i) path (w₀ i) 0) (profile (ξ i) path (w₁ i) 1))
    (hi : ∀ᶠ i in l, RpowBound (e i).reference (e i).input (4 / δ) 2)
    (hu : ∀ᶠ i in l, ∀ᵐ x ∂volume.restrict D, |w₀ i x| ≤ W)
    (hv : ∀ᶠ i in l, ∀ᵐ x ∂volume.restrict D, |w₁ i x| ≤ W)
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂volume.restrict D, |w₀ i x - w₁ i x| ≤ H)
    (hr : amplification (4 / δ) ^ 2 * (W ^ 2 * kernelRatio s 8 C) ≤ 1 / 2)
    (hW : 1 ≤ W) (hδ : 0 < δ) (hδ' : δ < 1)
    (hH : 0 ≤ H) (hle : H ≤ W * refinementCost k * d) (hd' : 0 ≤ d) :
    LimL2Bound l (fun i => (e i).inputLaw)
      (fun i y => Real.log (density (e i).p (e i).T y) -
        Real.log (density (e i).p (e i).S y))
      (patchLogCostWith δ W k s C * d ^ (1 - δ)) := by
  have hb := LocalExperiment.log_change_of_windows e hest hu hv hsp hr hW
    hH hd hδ hδ' le_rfl (fun i => stdOrthonormalBasis ℝ (F i)) hi
  rw [Fintype.card_fin] at hb
  exact hb.mono (patchLogCostWith_bound hδ' (zero_le_one.trans hW) k s C hH hle hd')

end Experiment

variable {S : ι → Finset Site} {E : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {ν : CriticalState} {m : ℕ}
  {U : ∀ i, Pattern (S i) → E i} {a u : ∀ i, ↥(S i) → B i}
  {b₀ b₁ g : ∀ i, ↥(S i) → F i}
  {ξ : ι → ∀ r : ℕ, Pattern (box r) → Point 2 → ℝ}
  (X : SignalPath (fun i => Pattern (S i)) E)

include hu hv hd hr hW hδ hδ' hH hle hd'

/-- The same step theorem applies to full paths and to the local paths
on chart windows. The index of the active patch is arbitrary. -/
theorem SignalPath.step_of_window (V : ∀ i, X.space i →ₗᵢ[ℝ] WithLp 2 (B i × F i))
    (h₀ : ∀ i, V i ∘ X.model m i = splitSignal (a i) (b₀ i))
    (h₁ : ∀ i, V i ∘ X.model (m + 1) i = splitSignal (a i) (b₁ i))
    (hi : ∀ i, V i ∘ X.embed i ∘ U i = splitSignal (u i) (g i))
    (hb : ∀ Q : ι → ℕ → Prop, (∀ i, ∀ᶠ r in atTop, Q i r) →
      ∃ R : ι → ℕ, (∀ i, Q i (R i)) ∧ (∀ i, S i ⊆ box (R i)) ∧
      let e := fun i => boxExperiment (box (R i)) (a i) (u i) (b₀ i) (b₁ i) (g i)
      KernelEstimates l (fun i => (e i).outsideLaw) (fun i => (e i).prior)
        (fun i => ξ i (R i)) volume τ D step axis path v s H 8 C c K ∧
      (∀ᶠ i in l, (e i).Spatial (volume.restrict D)
        (profile (ξ i (R i)) path (w₀ i) 0) (profile (ξ i (R i)) path (w₁ i) 1)) ∧
      (∀ᶠ i in l, RpowBound (e i).reference (e i).input (4 / δ) 2)) :
    X.Step l (fun i => mass ν (S i)) U m (patchLogCostWith δ W k s C * d ^ (1 - δ)) := by
  refine X.step_of_cofinal_box V h₀ h₁ hi fun Q hQ => ?_
  obtain ⟨R, hR, hs, he, hsp, hm⟩ := hb Q hQ
  exact ⟨R, hR, hs, LocalExperiment.log_change_of_window_step _ he hsp hm
    hu hv hd hr hW hδ hδ' hH hle hd'⟩

end UniqueCFT.Observation.Mixture
end
