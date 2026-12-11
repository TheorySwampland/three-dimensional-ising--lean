module

public import NonGaussianQFT.Current.Cumulant
public import NonGaussianQFT.Lattice
import NonGaussianQFT.Current.Expansion
import NonzeroQFT.SelectionGibbs

/-! Passage of the finite current inequality to the critical free state.
The support of the weighted sum is fixed as the free boxes grow. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory RandomCurrent
open scoped Topology

private def weightedBoxMoment (S : Finset Site) (f : Site → ℝ) (k r : ℕ) : ℝ :=
  boxExpectation r criticalBeta .free fun σ =>
    (∑ x ∈ S, f x * localSpin .free σ x) ^ k

private def boxPairMoment (r : ℕ) (x y : Site) : ℝ :=
  boxExpectation r criticalBeta .free fun σ => localSpin .free σ x * localSpin .free σ y

private theorem tendsto_weightedBoxMoment (ν : CriticalState) (S : Finset Site)
    (f : Site → ℝ) (k : ℕ) :
    Tendsto (weightedBoxMoment S f k) atTop
      (𝓝 (∫ σ, latticeObservable S f σ ^ k ∂ν.val.toMeasure)) := by
  let F (p : ↥S → Bool) := (∑ i : ↥S, f i.val * FiniteSpin.sign (p i)) ^ k
  have h := ν.property.tendsto_boxObservable S F
  simp only [latticeObservable, ← Finset.sum_coe_sort S]
  refine h.congr' ?_
  filter_upwards [eventually_subset_box S] with r hr
  simp only [weightedBoxMoment, dite_eq_left hr, F, ← Finset.sum_coe_sort S]
  congr 1
  funext σ
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    simp only [localSpin, dite_eq_left (hr i.property), FiniteSpin.sign]

private theorem boxExpectation_sum {r : ℕ} (S : Finset Site) (F : Site → BoxConfig r → ℝ) :
    boxExpectation r criticalBeta .free (fun σ => ∑ i ∈ S, F i σ) =
      ∑ i ∈ S, boxExpectation r criticalBeta .free (F i) := by
  simp only [boxExpectation, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem boxExpectation_const_mul {r : ℕ} (c : ℝ) (F : BoxConfig r → ℝ) :
    boxExpectation r criticalBeta .free (fun σ => c * F σ) =
      c * boxExpectation r criticalBeta .free F := by
  simp only [boxExpectation, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

private theorem weightedBoxMoment_two (S : Finset Site) (f : Site → ℝ) (r : ℕ) :
    weightedBoxMoment S f 2 r = ∑ i ∈ S, ∑ j ∈ S, f i * f j * boxPairMoment r i j := by
  simp only [weightedBoxMoment, boxPairMoment, ← boxExpectation_const_mul, ← boxExpectation_sum]
  congr 1
  funext σ
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem weightedBoxMoment_four (S : Finset Site) (f : Site → ℝ) (r : ℕ) :
    weightedBoxMoment S f 4 r =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, f i * f j * f k * f l *
        boxExpectation r criticalBeta .free (fun σ =>
          localSpin .free σ i * localSpin .free σ j *
            (localSpin .free σ k * localSpin .free σ l)) := by
  simp only [weightedBoxMoment, ← boxExpectation_const_mul, ← boxExpectation_sum]
  congr 1
  funext σ
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The finite graph of the free box, with one edge per positive-direction bond. -/
private def criticalBoxGraph (r : ℕ) : Graph ↥(box r) ↥(boxBonds r) where
  left e := ⟨e.val.1, (mem_boxBonds.mp e.property).1⟩
  right e := ⟨boxBondTarget e.val, (mem_boxBonds.mp e.property).2⟩
  coupling _ := criticalBeta
  nonneg _ := criticalBeta_nonneg

private theorem criticalBoxGraph_expectation (r : ℕ) (p : ↥(box r) → ℕ)
    (F : BoxConfig r → ℝ) (hF : ∀ σ, FiniteSpin.monomial p σ = F σ) :
    let g := criticalBoxGraph r
    FiniteSpin.expectation (g.edges Finset.univ)
      (FiniteSpin.edgeExponents g.left g.right) g.coupling p = boxExpectation r criticalBeta .free F := by
  let g := criticalBoxGraph r
  have hedge : g.edges Finset.univ = Finset.univ := by ext; simp
  have hterm (e : boxBonds r) :
      FiniteSpin.edgeExponents g.left g.right e = bondExponents r e.val :=
    (bondExponents_eq_pair e.property).symm
  have hnum (q : ↥(box r) → ℕ) :
      FiniteSpin.numerator (g.edges Finset.univ) (FiniteSpin.edgeExponents g.left g.right)
        g.coupling q = FiniteSpin.numerator (boxBonds r) (bondExponents r) (fun _ => criticalBeta) q := by
    simp only [hedge, FiniteSpin.numerator, FiniteSpin.boltzmann, hterm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.sum_coe_sort (boxBonds r)
      (fun e => criticalBeta * FiniteSpin.monomial (bondExponents r e) σ)]
    rfl
  dsimp only
  rw [← expectation_boxBonds_eq criticalBeta p F hF, FiniteSpin.expectation, hnum, hnum]
  rfl

private theorem criticalBoxGraph_corr (r : ℕ) (x y : ↥(box r)) :
    (criticalBoxGraph r).corr Finset.univ x y = boxPairMoment r x.val y.val := by
  rw [Graph.corr_eq_expectation]
  apply criticalBoxGraph_expectation
  intro σ
  simp [FiniteSpin.monomial_add, monomial_single, localSpin, FiniteSpin.sign]

private theorem criticalBoxGraph_four (r : ℕ) (i j k l : ↥(box r)) :
    (criticalBoxGraph r).Z Finset.univ (pair i j + pair k l) /
      (criticalBoxGraph r).Z Finset.univ 0 =
      boxExpectation r criticalBeta .free (fun σ =>
        localSpin .free σ i.val * localSpin .free σ j.val *
          (localSpin .free σ k.val * localSpin .free σ l.val)) := by
  rw [Graph.Z_pair_pair_div_eq_expectation]
  apply criticalBoxGraph_expectation
  intro σ
  simp [FiniteSpin.monomial_add, monomial_single, localSpin, FiniteSpin.sign]

private theorem weightedBoxMoment_bound (r : ℕ) (h : (criticalBoxGraph r).HasCumulantBound)
    (S : Finset Site) (f : Site → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (hS : S ⊆ box r) :
    weightedBoxMoment S f 2 r ^ 4 ≤ 9 * (∑ x ∈ S, f x ^ 2) ^ 2 *
      (∑ x ∈ S, ∑ y ∈ S, boxPairMoment r x y ^ 2) *
      (3 * weightedBoxMoment S f 2 r ^ 2 - weightedBoxMoment S f 4 r) := by
  let ι : ↥S ↪ ↥(box r) := ⟨fun x => ⟨x.val, hS x.property⟩, fun _ _ he =>
    Subtype.ext (congrArg (fun e : ↥(box r) => e.val) he)⟩
  have hi (x : ↥S) : (ι x).val = x.val := rfl
  have hf' (x : ↥(box r)) (hx : x ∈ Finset.univ.map ι) : 0 ≤ f x.val := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact hf y.val y.property
  have hb := h (Finset.univ.map ι) (fun x => f x.val) hf'
  simpa only [Finset.sum_map, hi, criticalBoxGraph_corr, criticalBoxGraph_four,
    weightedBoxMoment_two, weightedBoxMoment_four, ← Finset.sum_coe_sort S] using hb

/-- Apply the current bound in every free box containing the given support,
then pass to the limiting state using convergence of finite spin observables. -/
theorem CriticalState.hasFourthCumulantBound_of_finite (ν : CriticalState)
    (h : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (g : Graph V E), g.HasCumulantBound) : HasFourthCumulantBound ν := by
  intro S f hf
  have hpair (x y : Site) : Tendsto (fun r => boxPairMoment r x y) atTop
      (𝓝 (spinCorrelation ν (y - x))) := by
    rw [← ν.correlate x y]
    exact ν.property.tendsto_pair x y
  have hbubble := tendsto_finsetSum S fun x _ =>
    tendsto_finsetSum S fun y _ => (hpair x y).pow 2
  have h₂ := tendsto_weightedBoxMoment ν S f 2
  have h₄ := tendsto_weightedBoxMoment ν S f 4
  refine le_of_tendsto_of_tendsto (h₂.pow 4)
    ((hbubble.const_mul (9 * (∑ x ∈ S, f x ^ 2) ^ 2)).mul
      (((h₂.pow 2).const_mul 3).sub h₄)) ?_
  filter_upwards [eventually_subset_box S] with r hr
  exact weightedBoxMoment_bound r (h _) S f hf hr

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
