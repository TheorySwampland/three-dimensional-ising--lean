module

public import StressTensor.Local.Embed
public import StressTensor.Ward.Separation
public import StressTensor.Local.Remote.Test

/-! Independence of an interior detector readout and an arbitrary
exterior function, by splicing two independent standard noises. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation
open StressTensor.Affine (Space select rawSignal)
open scoped RealInnerProductSpace

variable {D T : Finset Site}

def visible (D I : Finset Site) (b : Site → ℝ) (i : Site) : ℝ :=
  if i ∈ I ∨ i ∉ D then b i else 0

theorem select_read (hDT : D ⊆ T) (x y : Space T) :
    readProjection (embed hDT) (select (Ward.mask T D) x y) =
      readProjection (embed hDT) x := by
  rw [embed_read,embed_read]
  ext i
  simp [Ward.mask,i.property]

theorem read_visible (hDT : D ⊆ T) (I : Finset Site) (b : Site → ℝ) (σ : SpinConfiguration) :
    readProjection (embed hDT) (rawSignal T (visible D I b) σ) =
      select (Ward.mask D I) (rawSignal D b σ) 0 := by
  rw [embed_read]
  ext i
  by_cases hi : i.val ∈ I <;> simp [rawSignal,Ward.mask,visible,hi,i.property]

theorem splice (D : Finset Site) (x y z : Space T) :
    select (Ward.mask T D) x y + z = select (Ward.mask T D) (x+z) (y+z) := by
  ext i
  by_cases hi : i ∈ Ward.mask T D <;> simp [hi]

theorem splice_visible (D I : Finset Site) (b : Site → ℝ) (σ : SpinConfiguration)
    (y : Space T) :
    select (Ward.mask T D) (y + rawSignal T (visible D I b) σ) (y + rawSignal T b σ) =
      y + rawSignal T (visible D I b) σ := by
  ext i
  by_cases hi : i.val ∈ D <;> simp [Ward.mask, hi, rawSignal, visible]

def Exterior (D : Finset Site) (F : Space T → ℝ) : Prop :=
  ∀ x y, F (select (Ward.mask T D) x y) = F y

theorem Exterior.shift {F : Space T → ℝ} (h : Exterior D F) (s : Space T) :
    Exterior D (fun y => F (y+s)) := by
  intro x y
  change F (select (Ward.mask T D) x y + s) = F (y+s)
  rw [splice]
  exact h _ _

theorem Exterior.visible_eq {F : Space T → ℝ} (h : Exterior D F)
    (I : Finset Site) (b : Site → ℝ) (σ : SpinConfiguration) (y : Space T) :
    F (y + rawSignal T (visible D I b) σ) = F (y + rawSignal T b σ) := by
  simpa only [splice_visible] using
    h (y + rawSignal T (visible D I b) σ) (y + rawSignal T b σ)

theorem wick_exterior {v w : Space T} (hv : ∀ i : ↥T, i.val ∈ D → v i = 0)
    (hw : ∀ i : ↥T, i.val ∈ D → w i = 0) :
    Exterior D (wick v w) := by
  intro x y
  rw [wick, wick, Ward.select_outside hv, Ward.select_outside hw]

theorem cosine_exterior {v : Space T} (hv : ∀ i : ↥T, i.val ∈ D → v i = 0) :
    Exterior D (cosine v) := by
  intro x y
  rw [cosine, cosine, Ward.select_outside hv]

theorem split_noise (hDT : D ⊆ T) {U : Space D → ℝ} {F : Space T → ℝ}
    (hu : Measurable U) (hf : Measurable F) (he : Exterior D F) :
    (∫ y, U (readProjection (embed hDT) y) * F y ∂stdGaussian (Space T)) =
      (∫ t, U t ∂stdGaussian (Space D)) * ∫ y, F y ∂stdGaussian (Space T) := by
  have hr := measurePreserving_readProjection (embed hDT)
  have hp := Affine.select_preserving (Ward.mask T D)
  have hm : Measurable (fun y : Space T => U (readProjection (embed hDT) y) * F y) :=
    (hu.comp hr.measurable).mul hf
  have hc : (∫ y, U (readProjection (embed hDT) y) ∂stdGaussian (Space T)) =
      ∫ t, U t ∂stdGaussian (Space D) := by
    rw [← hr.map_eq, integral_map hr.measurable.aemeasurable hu.aestronglyMeasurable]
  conv_lhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [select_read hDT,show ∀ x y, F (select (Ward.mask T D) x y) = F y from he]
  exact (integral_prod_mul (U ∘ readProjection (embed hDT)) F).trans (congrArg (· * _) hc)

theorem split_shift (hDT : D ⊆ T) {U : Space D → ℝ} {F : Space T → ℝ}
    (hu : Measurable U) (hf : Measurable F) (he : Exterior D F) (s : Space T) :
    (∫ y, U (readProjection (embed hDT) (y+s)) * F (y+s) ∂stdGaussian (Space T)) =
      (∫ t, U (t + readProjection (embed hDT) s) ∂stdGaussian (Space D)) *
        ∫ y, F (y+s) ∂stdGaussian (Space T) := by
  simp only [map_add]
  exact split_noise hDT (U := fun t => U (t + readProjection (embed hDT) s))
    (hu.comp (measurable_id.add measurable_const)) (hf.comp (measurable_id.add measurable_const))
    (he.shift s)

end StressTensor.Local.Remote
end
