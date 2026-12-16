module

public import UniqueCFT.Conformal.ObservationBoundBoxLog
public import UniqueCFT.Observation.Entropy.Path

/-! Diagonal exhaustion of a family of finite reports. The free box may
be required to satisfy any additional eventual condition at each fixed
mesh. No rate of convergence of the critical cylinder masses is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Filter Spin QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)

variable {ι : Type*} {l : Filter ι} {S : ι → Finset Site} {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {ν : CriticalState} {Q : ι → ℕ → Prop} {D : ℝ}

section Exhaustion

variable [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  {U V W : ∀ i, Pattern (S i) → E i}

/-- It suffices to select a single sequence of boxes for each family
of eventual conditions. Such a sequence can simultaneously enforce all
geometric support requirements and the requested error tolerance. -/
theorem SignalChange.of_cofinal_grid
    (hb : ∀ Q : ι → ℕ → Prop, (∀ i, ∀ᶠ r in atTop, Q i r) →
      ∃ R : ι → ℕ, (∀ i, Q i (R i)) ∧ ∃ hS : ∀ i, S i ⊆ box (R i),
      SignalChange l (fun i => Gibbs.gridPrior (box (R i)))
        (fun i => U i ∘ boxPattern (hS i)) (fun i => V i ∘ boxPattern (hS i))
        (fun i => W i ∘ boxPattern (hS i)) D) :
    SignalChange l (fun i => mass ν (S i)) U V W D := by
  intro d hd
  let H (i : ι) := L2Bound (densityMeasure (stdGaussian (E i))
    (density (mass ν (S i)) (U i))) (fun y =>
      Real.log (density (mass ν (S i)) (W i) y) - Real.log (density (mass ν (S i)) (V i) y)) d
  let G (i : ι) (r : ℕ) (hs : S i ⊆ box r) :=
    L2Bound (densityMeasure (stdGaussian (E i))
      (density (Gibbs.gridPrior (box r)) (U i ∘ boxPattern hs)))
      (fun y => Real.log (density (Gibbs.gridPrior (box r)) (W i ∘ boxPattern hs) y) -
        Real.log (density (Gibbs.gridPrior (box r)) (V i ∘ boxPattern hs) y)) d
  have hQ (i : ι) : ∀ᶠ r in atTop, ∀ hs : S i ⊆ box r, G i r hs → H i := by
    by_cases hm : H i
    · exact Eventually.of_forall fun _ _ _ => hm
    have hf := mt (log_density_bound_of_frequent_grid ν (S i) (U i) (V i) (W i)) hm
    rw [not_frequently] at hf
    filter_upwards [hf] with r hr hs hg
    exact (hr fun _ => hg).elim
  obtain ⟨R, hR, hS, ht⟩ := hb _ hQ
  exact (ht d hd).mono fun i hi => hR i (hS i) hi

/-- Any free-box estimate valid along every sufficiently large choice
of box radii descends to the infinite-volume marginal. -/
theorem SignalChange.of_grid (hQ : ∀ i, ∀ᶠ r in atTop, Q i r)
    (hb : ∀ R : ι → ℕ, (∀ i, Q i (R i)) → ∀ hS : ∀ i, S i ⊆ box (R i),
      SignalChange l (fun i => Gibbs.gridPrior (box (R i)))
        (fun i => U i ∘ boxPattern (hS i)) (fun i => V i ∘ boxPattern (hS i))
        (fun i => W i ∘ boxPattern (hS i)) D) :
    SignalChange l (fun i => mass ν (S i)) U V W D := by
  apply SignalChange.of_cofinal_grid
  intro P hP
  choose R hR using fun i => ((hP i).and ((hQ i).and (eventually_subset_box (S i)))).exists
  exact ⟨R, fun i => (hR i).1, fun i => (hR i).2.2,
    hb R (fun i => (hR i).2.1) (fun i => (hR i).2.2)⟩

end Exhaustion

variable {Y : ι → Type} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    [∀ i, FiniteDimensional ℝ (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {U : ∀ i, Pattern (S i) → E i}
    (X : SignalPath (fun i => Pattern (S i)) E) {m : ℕ}

/-- Each patch may use its own isometric enlargement of the path
space before computing the free-box experiment. -/
theorem SignalPath.step_of_grid (V : ∀ i, X.space i →ₗᵢ[ℝ] Y i)
    (hQ : ∀ i, ∀ᶠ r in atTop, Q i r)
    (hb : ∀ R : ι → ℕ, (∀ i, Q i (R i)) → ∀ hS : ∀ i, S i ⊆ box (R i),
      SignalChange l (fun i => Gibbs.gridPrior (box (R i)))
        (fun i => (V i ∘ X.embed i ∘ U i) ∘ boxPattern (hS i))
        (fun i => (V i ∘ X.model m i) ∘ boxPattern (hS i))
        (fun i => (V i ∘ X.model (m + 1) i) ∘ boxPattern (hS i)) D) :
    X.Step l (fun i => mass ν (S i)) U m D :=
  SignalChange.of_embedding V (SignalChange.of_grid hQ hb)

/-- Cofinal selection with a different isometric enlargement for
each patch. -/
theorem SignalPath.step_of_cofinal_grid (V : ∀ i, X.space i →ₗᵢ[ℝ] Y i)
    (hb : ∀ Q : ι → ℕ → Prop, (∀ i, ∀ᶠ r in atTop, Q i r) →
      ∃ R : ι → ℕ, (∀ i, Q i (R i)) ∧ ∃ hS : ∀ i, S i ⊆ box (R i),
      SignalChange l (fun i => Gibbs.gridPrior (box (R i)))
        (fun i => (V i ∘ X.embed i ∘ U i) ∘ boxPattern (hS i))
        (fun i => (V i ∘ X.model m i) ∘ boxPattern (hS i))
        (fun i => (V i ∘ X.model (m + 1) i) ∘ boxPattern (hS i)) D) :
    X.Step l (fun i => mass ν (S i)) U m D :=
  SignalChange.of_embedding V (SignalChange.of_cofinal_grid hb)

end UniqueCFT.Observation.Mixture
end
