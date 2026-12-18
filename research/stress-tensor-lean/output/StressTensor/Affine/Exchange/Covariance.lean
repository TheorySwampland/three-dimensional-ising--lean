module

public import StressTensor.Affine.Exchange.Finite
public import StressTensor.Affine.Exchange.Parity
public import StressTensor.Affine.Move

/-! Exact parity and relabelling of the two-grid observables.
A global inversion is applied to both masks and both revelation orders.
It sends the first grid offset to its negative and keeps the center of
the second grid fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTInfra.Foundation UniqueCFT.Observation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open StressTensor.Local (doubleIncrement double_apply)

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
  {ν : CriticalState} {D : Finset Site}

theorem average_relabel (L : Finset ι → Reading) (M : Finset ι' → Reading)
    (e : ι ≃ ι') {σ τ : SpinConfiguration} (h : ∀ P, L P σ = M (P.map e.toEmbedding) τ)
    (i : ι) : averageIncrement L i σ = averageIncrement M (e i) τ := by
  rw [averageIncrement_apply, averageIncrement_apply]
  refine Fintype.expect_equiv (Priority.relabel e) _ _ fun π => ?_
  rw [Priority.predecessors_relabel]
  simp only [cellIncrement, Pi.sub_apply, h, Finset.map_insert, Equiv.coe_toEmbedding]

theorem double_relabel (L : Finset ι → Finset κ → Operator)
    (M : Finset ι' → Finset κ' → Operator) (e : ι ≃ ι') (f : κ ≃ κ')
    {u v : Speed} {σ τ : SpinConfiguration}
    (h : ∀ P Q, L P Q u σ = M (P.map e.toEmbedding) (Q.map f.toEmbedding) v τ)
    (i : ι) (j : κ) : doubleIncrement L i j u σ = doubleIncrement M (e i) (f j) v τ := by
  rw [double_apply, double_apply]
  exact average_relabel _ _ e (fun P => average_relabel _ _ f (h P) j) i

theorem double_even (L : Finset ι → Finset κ → Operator)
    (h : ∀ P Q u, EvenSpin (L P Q u)) (i : ι) (j : κ) (u : Speed) :
    EvenSpin (doubleIncrement L i j u) := by
  intro σ
  refine double_relabel L L (Equiv.refl _) (Equiv.refl _) ?_ i j
  intro P Q
  simpa using h P Q u σ

theorem centered_flip (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D) (u : Speed) :
    EvenSpin (centered ν D b S u) := by
  intro σ
  simp only [centered_apply, meanScore_flip]

theorem grid_even (ν : CriticalState) (b : Site → ℝ) (p : ↥D → ι) (q : ↥D → κ)
    (i : ι) (j : κ) (u : Speed) :
    EvenSpin (doubleIncrement (grid ν D b p q) i j u) :=
  double_even _ (fun _ _ v => centered_flip ν b _ v) i j u

theorem precision_even (ν : CriticalState) (p : ↥D → ι) (c : Finset κ → Site → ℝ)
    (i : ι) (j : κ) (u : Speed) :
    EvenSpin (doubleIncrement (precision ν D p c) i j u) :=
  double_even _ (fun _ Q v => centered_flip ν (c Q) _ v) i j u

theorem centered_inversion (ν : CriticalState) (b : Site → ℝ) (hD : ∀ x, x ∈ D ↔ -x ∈ D)
    (A : Tensor) (S : Finset ↥D) (σ : SpinConfiguration) :
    centered ν D b S (velocity A 0) (σ ∘ Neg.neg) =
      centered ν D (fun x => b (-x)) (S.map (negIndex D hD).toEmbedding) (velocity A 0) σ := by
  rw [centered_apply, centered_apply,
    ← (inversion_covariance ν b (velocity A 0) 0 D hD).spin
      (meanScore_local ν D b (velocity A 0) 0 S)]
  have he (τ) := meanScore_inversion ν b hD A S τ
  exact congrArg₂ (· - ·) (he σ) (integral_congr_ae (Filter.Eventually.of_forall he))

omit [Fintype ι] [Fintype ι'] in
theorem visible_map {D' : Finset Site} (p : ↥D → ι) (p' : ↥D' → ι')
    (a : ↥D ≃ ↥D') (e : ι ≃ ι') (he : ∀ x, p' (a x) = e (p x)) (P : Finset ι) :
    (visible D p P).map a.toEmbedding = visible D' p' (P.map e.toEmbedding) := by
  ext y
  obtain ⟨x, rfl⟩ := a.surjective y
  simp [visible, he]

theorem grid_inversion (ν : CriticalState) (b : Site → ℝ) (hD : ∀ x, x ∈ D ↔ -x ∈ D)
    (A : Tensor) (p : ↥D → ι) (q : ↥D → κ) (p' : ↥D → ι') (q' : ↥D → κ')
    (e : ι ≃ ι') (f : κ ≃ κ')
    (he : ∀ x, p' (negIndex D hD x) = e (p x))
    (hf : ∀ x, q' (negIndex D hD x) = f (q x))
    (i : ι) (j : κ) (σ : SpinConfiguration) :
    doubleIncrement (grid ν D b p q) i j (velocity A 0) (σ ∘ Neg.neg) =
      doubleIncrement (grid ν D (fun x => b (-x)) p' q') (e i) (f j) (velocity A 0) σ := by
  refine double_relabel _ _ e f ?_ i j
  intro P Q
  simp only [grid, centered_inversion ν b hD A, Finset.map_inter,
    visible_map p p' _ e he, visible_map q q' _ f hf]

theorem precision_inversion (ν : CriticalState) (hD : ∀ x, x ∈ D ↔ -x ∈ D)
    (A : Tensor) (p : ↥D → ι) (p' : ↥D → ι') (c : Finset κ → Site → ℝ)
    (c' : Finset κ' → Site → ℝ) (e : ι ≃ ι') (f : κ ≃ κ')
    (he : ∀ x, p' (negIndex D hD x) = e (p x))
    (hc : ∀ Q, c' (Q.map f.toEmbedding) = fun x => c Q (-x))
    (i : ι) (j : κ) (σ : SpinConfiguration) :
    doubleIncrement (precision ν D p c) i j (velocity A 0) (σ ∘ Neg.neg) =
      doubleIncrement (precision ν D p' c') (e i) (f j) (velocity A 0) σ := by
  refine double_relabel _ _ e f ?_ i j
  intro P Q
  rw [precision, precision, centered_inversion ν _ hD A, hc, visible_map p p' _ e he]

end StressTensor.Affine.Exchange
end
