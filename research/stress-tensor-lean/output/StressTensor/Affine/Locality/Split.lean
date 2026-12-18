module

public import StressTensor.Affine.Locality.Pointwise

/-! Split a padded report at an arbitrary patch. The auxiliary Gaussian
coordinates do not contribute to the conditional score. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Observation
open StressTensor.Local (Joint liftPair fullSplit)
open WithLp (toLp)

variable {D : Finset Site} {B : Finset ↥D} {b c : Site → ℝ} {u : Site → Point 2} {γ : Site → ℝ}

theorem direction_support (b : Site → ℝ)
    (hu : ∀ i : ↥D, i ∉ B → u i.val = 0 ∧ γ i.val = 0) (ω : State D) :
    select B 0 (direction D b u γ ω) = 0 := by
  ext i
  by_cases hi : i ∈ B
  · simp [hi]
  simp [hi, direction, UniqueCFT.Transfer.record, rawDirection, change, (hu i hi).1, (hu i hi).2]

theorem inner_eq (h : ∀ i ∈ B, b i.val = c i.val) (u : Site → Point 2) (γ : Site → ℝ) :
    Norm.innerSignal D b B = Norm.innerSignal D c B ∧
    innerTangent D b B u γ = innerTangent D c B u γ := by
  constructor
  · funext ω
    ext i
    by_cases hi : i ∈ B
    · simp [Norm.innerSignal, signal, UniqueCFT.Transfer.record, rawSignal, hi, h i hi]
    simp [Norm.innerSignal, hi]
  funext ω
  ext i
  by_cases hi : i ∈ B
  · simp [innerTangent, direction, UniqueCFT.Transfer.record, rawDirection, hi, h i hi]
  simp [innerTangent, hi]

theorem score_select (ν : CriticalState) (b : Site → ℝ)
    (hu : ∀ i : ↥D, i ∉ B → u i.val = 0 ∧ γ i.val = 0) (y t : Space D) :
    score ν D b u γ (select B t y) =
    Local.score (Norm.outerPrior ν D b B y)
      (Norm.innerSignal D b B) (innerTangent D b B u γ) t := by
  let L := switchIsometry Bᶜ
  let Y : Joint D := L.symm (toLp 2 (y, t))
  have he : Gaussian.split L Y = (y, t) := by
    simp only [Gaussian.split, Y, L.apply_symm_apply, WithLp.ofLp_toLp]
  have hy : Local.retained (fullSplit D) Y = select B t y := by
    change select Bᶜ y t = _
    ext i
    by_cases hi : i ∈ B <;> simp [hi]
  have hv : ∀ i, UniqueCFT.Observation.Mixture.exterior L
      (liftPair (direction D b u γ)) i = 0 := by
    dsimp only [L]
    rw [Norm.lifted_exterior]
    exact direction_support b hu
  have hs := Norm.score_split L (prior ν D) (liftPair (signal D b))
    (liftPair (direction D b u γ)) (prior_nonneg ν D) (prior_total ν D) hv Y
  rw [Local.score_project (fullSplit D) _ _ _ (fun _ => rfl) (fun _ => rfl), hy, he] at hs
  dsimp only [L] at hs
  rw [Norm.lifted_exterior, Norm.lifted_interior, Norm.lifted_interior] at hs
  exact hs

end StressTensor.Affine.Locality
end
