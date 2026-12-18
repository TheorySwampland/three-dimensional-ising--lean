module

public import StressTensor.Affine.Locality.Coupling.Basic
public import StressTensor.Affine.Law

/-! The common stronger exterior report and an independent Gaussian
have the correct marginals after sitewise attenuation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality.Coupling

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation (finiteLaw finiteLaw_probability)
open UniqueCFT.Observation.Mixture (measurePreserving_report)
open StressTensor.Local (Upgrade)
open StressTensor.Affine.Amplified (mask)

variable {D : Finset Site} {a b : Site → ℝ} {T : Finset ↥D}
    (ν : CriticalState) (B : Finset ↥D)

def outerSignal (a : Site → ℝ) (σ : State D) := select B 0 (signal D a σ)

theorem outer_univ (a : Site → ℝ) :
    Norm.outerLaw ν D a B Finset.univ = Local.reportLaw (prior ν D) (outerSignal B a) := by
  have he (σ : State D) : select Finset.univ (signal D a σ) 0 = signal D a σ := by
    ext i
    simp
  simp only [Norm.outerLaw,he]
  rfl

theorem outer_lower (hb : ∀ i ∈ D, 0 ≤ b i) (ha : ∀ i : ↥D, mask T b i ≤ a i)
    (σ : State D) (x : Space D × Space D) :
    lower a b T (outerSignal B a σ + x.1,x.2) =
      select B 0 (select T (signal D b σ) 0) + lower a b T x := by
  rw [Amplified.select_signal]
  ext i
  simp only [lower_apply,PiLp.add_apply,outerSignal,select_apply,mul_add,add_assoc]
  by_cases hi : i ∈ B
  · simp [hi]
  rw [ite_eq_right hi,ite_eq_right hi]
  have hm : Upgrade.ratio (mask T b) a i * (signal D a σ) i =
      (signal D (mask T b) σ) i := by
    change Upgrade.ratio _ _ _ * (a i * _) = mask T b i * _
    rw [← mul_assoc,(upgrade hb ha).ratio_mul]
  rw [hm]

theorem observed_outer (a : Site → ℝ) :
    MeasurePreserving (fun z : Sample D => (outerSignal B a z.1 + z.2.1,z.2.2))
      (law ν D) (outer ν a B) := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  rw [outer,outer_univ]
  exact ((measurePreserving_report _ (outerSignal B a) (prior_nonneg ν D)).prod
    (MeasurePreserving.id (stdGaussian (Space D)))).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc _ _ _))

theorem lower_preserving (hb : ∀ i ∈ D, 0 ≤ b i) (ha : ∀ i : ↥D, mask T b i ≤ a i) :
    MeasurePreserving (lower a b T) (outer ν a B) (Norm.outerLaw ν D b B T) := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  have hh := lower_gaussian hb ha
  have hx := observed_outer ν B a
  refine ⟨hh.measurable,?_⟩
  rw [← hx.map_eq,Measure.map_map hh.measurable hx.measurable]
  have ht := (measurePreserving_report (prior ν D) (fun σ => select B 0 (select T (signal D b σ) 0))
      (prior_nonneg ν D)).comp ((MeasurePreserving.id (finiteLaw (prior ν D))).prod hh)
  have he : lower a b T ∘ (fun z : Sample D => (outerSignal B a z.1 + z.2.1,z.2.2)) =
      fun z => select B 0 (select T (signal D b z.1) 0) + lower a b T z.2 :=
    funext fun z => outer_lower B hb ha z.1 z.2
  rw [he]
  exact ht.map_eq

end StressTensor.Affine.Locality.Coupling
