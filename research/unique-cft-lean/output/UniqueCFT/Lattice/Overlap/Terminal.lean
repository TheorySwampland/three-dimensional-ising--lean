module

public import UniqueCFT.Lattice.Overlap.Truncation
public import UniqueCFT.Lattice.ExternalField.PinnedAverage
public import UniqueCFT.Lattice.Erasure.Pin
public import UniqueCFT.Lattice.Observation.Grid

/-! Local magnetization errors after exterior pinning and after an
orthogonal Gaussian update. Only the fields seen from the strict
interior of the chosen lattice window must agree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open Filter Observation Erasure Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack (coupling)
open scoped Classical

variable {ν : CriticalState} {D s : ℝ} {V : Type*} [Fintype V]
    {J : V → V → ℝ} {T : Finset Site} {e : ↥T ↪ V} {x : ↥T}

/-- The same estimate holds after imposing an arbitrary pattern on any
block not meeting the strict interior. -/
theorem WindowEmbedding.pinned_error (hw : WindowEmbedding J e x ⌊s⌋₊)
    (hd : ArmError ν D) (hs : 1 ≤ s) {g : V → ℝ} {h : ↥T → ℝ}
    (he : ∀ y : ↥T, latticeRadius (y.val - x.val) < ⌊s⌋₊ → g (e y) = h y)
    (U : Finset V) (w : ↥U → Bool)
    (hU : ∀ y : ↥T, latticeRadius (y.val - x.val) < ⌊s⌋₊ → e y ∉ U) :
    (pinnedAverage J g U w (fun σ => DSS.sgn (σ (e x))) -
      DSS.mean (coupling (Grid.graph T)) h x) ^ 2 ≤ D * axialCorrelation ν ⌊s⌋₊ := by
  have ht := tendsto_pinnedAverage J g U w (fun σ => DSS.sgn (σ (e x)))
  apply le_of_tendsto ((ht.sub_const _).pow 2)
  refine Eventually.of_forall fun t => hw.error hd hs (g := g + patternField U w t) ?_
  intro i hi
  simp only [Pi.add_apply, patternField, dite_eq_right (hU i hi), add_zero, he i hi]

variable [DecidableEq V]

/-- The terminal law and the one-site pinned conditional average use
the same weights on the full spin space. -/
theorem pinnedLaw_average (J : V → V → ℝ) (g : V → ℝ) (o : V) (b : Bool)
    (F : (V → Bool) → ℝ) :
    (∑ σ, pinnedLaw J g o b σ * F σ) = pinnedAverage J g {o} (fun _ => b) F := by
  have he (σ : V → Bool) :
      pinMass J g o b σ = pinnedMass J g {o} (fun _ => b) σ := by
    have hi : σ ∈ patternEvent {o} (fun _ => b) ↔ σ o = b := by
      constructor
      · exact fun h => congrFun h ⟨o, by simp⟩
      · intro h
        funext i
        rwa [Finset.mem_singleton.mp i.property]
    simp only [pinMass, pinnedMass, hi]
  simp only [pinnedLaw, pinPart, he, div_mul_eq_mul_div, ← Finset.sum_div,
    pinnedAverage, pinnedPart]
  congr! 3

theorem WindowEmbedding.terminal_error (hw : WindowEmbedding J e x ⌊s⌋₊)
    (hd : ArmError ν D) (hs : 1 ≤ s) {g : V → ℝ} {h : ↥T → ℝ}
    (he : ∀ y : ↥T, latticeRadius (y.val - x.val) < ⌊s⌋₊ → g (e y) = h y)
    (o : V) (b : Bool) (ho : ∀ y : ↥T, latticeRadius (y.val - x.val) < ⌊s⌋₊ → e y ≠ o) :
    ((∑ σ, pinnedLaw J g o b σ * DSS.sgn (σ (e x))) -
      DSS.mean (coupling (Grid.graph T)) h x) ^ 2 ≤ D * axialCorrelation ν ⌊s⌋₊ := by
  rw [pinnedLaw_average]
  exact hw.pinned_error hd hs he _ _ (fun y hy => by simpa using ho y hy)

variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {v : ι → E} {w : κ → F} {r : ι → V} {u : κ → ↥T}

/-- Posterior magnetization in a signed initial field compared to its
free local model. The report spaces are allowed to differ. -/
theorem WindowEmbedding.posterior_error (hw : WindowEmbedding J e x ⌊s⌋₊)
    (hd : ArmError ν D) (hs : 1 ≤ s) {g : V → ℝ}
    (hv : Signal.Orthogonal v) (hu : Signal.Orthogonal w) {y : E} {z : F}
    (he : ∀ j : ↥T, latticeRadius (j.val - x.val) < ⌊s⌋₊ →
      (g + Gibbs.field r v y) (e j) = Gibbs.field u w z j) :
    (Mixture.mean (Gibbs.prior J g) (Signal.linear v (Gibbs.spin r))
        (fun σ => DSS.sgn (σ (e x))) y -
      Mixture.mean (Gibbs.gridPrior T) (Signal.linear w (Gibbs.spin u))
        (fun σ => DSS.sgn (σ x)) z) ^ 2 ≤ D * axialCorrelation ν ⌊s⌋₊ := by
  rw [Gibbs.mean_spin_eq J g r hv, Gibbs.gridPrior, Gibbs.mean_spin_eq _ _ u hu, zero_add]
  exact hw.error hd hs he

/-- A terminal pin may be present in the first model, with the same
error constant for either sign. -/
theorem WindowEmbedding.pinned_posterior_error (hw : WindowEmbedding J e x ⌊s⌋₊)
    (hd : ArmError ν D) (hs : 1 ≤ s) {g : V → ℝ}
    (hv : Signal.Orthogonal v) (hu : Signal.Orthogonal w) {y : E} {z : F}
    (he : ∀ j : ↥T, latticeRadius (j.val - x.val) < ⌊s⌋₊ →
      (g + Gibbs.field r v y) (e j) = Gibbs.field u w z j)
    (o : V) (b : Bool) (ho : ∀ j : ↥T, latticeRadius (j.val - x.val) < ⌊s⌋₊ → e j ≠ o) :
    (Mixture.mean (pinnedLaw J g o b) (Signal.linear v (Gibbs.spin r))
        (fun σ => DSS.sgn (σ (e x))) y -
      Mixture.mean (Gibbs.gridPrior T) (Signal.linear w (Gibbs.spin u))
        (fun σ => DSS.sgn (σ x)) z) ^ 2 ≤ D * axialCorrelation ν ⌊s⌋₊ := by
  rw [Gibbs.gridPrior, Gibbs.mean_spin_eq _ _ u hu, zero_add,
    Mixture.mean, pinnedLaw_posterior J g o b r hv]
  exact hw.terminal_error hd hs he o b ho

end UniqueCFT.Overlap
end
