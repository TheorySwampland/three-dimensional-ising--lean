module

public import StressTensor.Local.Rotate
public import StressTensor.Affine.Amplified.Mask
public import StressTensor.Affine.Norm.Basic
public import UniqueCFT.Observation.GaussianSplit

/-! Two visible reports are obtained from the larger of their two
site strengths and one independent Gaussian.  At a zero-strength site
the first noise is used.  Identical masked strengths give identical
outputs before taking any expectation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality.Coupling

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation
open StressTensor.Local (Upgrade)
open StressTensor.Affine.Amplified (mask mask_apply mask_sq_le)

variable {D : Finset Site}

def common (b c : Site → ℝ) (T T' : Finset ↥D) (i : Site) : ℝ :=
  max (mask T b i) (mask T' c i)

def lower (a b : Site → ℝ) (T : Finset ↥D) (x : Space D × Space D) : Space D :=
  (Upgrade.rotate (D := D) (mask T b) a (WithLp.toLp 2 x)).fst

def outer (ν : CriticalState) (a : Site → ℝ) (B : Finset ↥D) : Measure (Space D × Space D) :=
  (Norm.outerLaw ν D a B Finset.univ).prod (stdGaussian (Space D))

instance outer_probability (ν : CriticalState) (a : Site → ℝ) (B : Finset ↥D) :
    IsProbabilityMeasure (outer ν a B) := by
  let : IsProbabilityMeasure (Norm.outerLaw ν D a B Finset.univ) :=
    Local.probability_report _ _ (prior_nonneg ν D) (prior_total ν D)
  unfold outer
  infer_instance

variable {a b c : Site → ℝ} {T T' : Finset ↥D}

theorem common_dose {k : ℝ} (hb : ∀ i, b i ^ 2 ≤ k) (hc : ∀ i, c i ^ 2 ≤ k) :
    ∀ i, common b c T T' i ^ 2 ≤ k := by
  intro i
  unfold common
  rcases max_choice (mask T b i) (mask T' c i) with h|h
  · rw [h]
    exact (mask_sq_le T b i).trans (hb i)
  rw [h]
  exact (mask_sq_le T' c i).trans (hc i)

theorem common_swap (b c : Site → ℝ) (T T' : Finset ↥D) :
    common b c T T' = common c b T' T := by funext i; exact max_comm _ _

theorem lower_apply (a b : Site → ℝ) (T : Finset ↥D) (x : Space D × Space D) (i : ↥D) :
    lower a b T x i =
      Upgrade.ratio (mask T b) a i * x.1 i + Upgrade.gain (mask T b) a i * x.2 i := rfl

theorem lower_eq (a : Site → ℝ) (x : Space D × Space D) (i : ↥D)
    (h : b i = c i) (ht : i ∈ T ↔ i ∈ T') :
    lower a b T x i = lower a c T' x i := by
  simp only [lower_apply,Upgrade.gain,Upgrade.ratio,mask_apply,h,ht]

theorem upgrade (hb : ∀ i ∈ D, 0 ≤ b i) (ha : ∀ i : ↥D, mask T b i ≤ a i) :
    Upgrade D D (mask T b) a where
  nonneg i hi := by
    unfold mask
    split
    · exact hb i hi
    exact le_rfl
  mono i hi := ha ⟨i,hi⟩
  unchanged _ hi hn := (hn hi).elim

theorem lower_gaussian (hb : ∀ i ∈ D, 0 ≤ b i) (ha : ∀ i : ↥D, mask T b i ≤ a i) :
    MeasurePreserving (lower a b T)
      ((stdGaussian (Space D)).prod (stdGaussian (Space D))) (stdGaussian (Space D)) := by
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 (Space D × Space D)).symm
      (stdGaussian (Local.Joint D)) ((stdGaussian (Space D)).prod (stdGaussian (Space D))) :=
    Gaussian.measurePreserving_split (B := Space D) (F := Space D) (Local.fullSplit D)
  exact (Gaussian.measurePreserving_split_fst (upgrade hb ha).split).comp
    (MeasurePreserving.symm _ h)

end StressTensor.Affine.Locality.Coupling
