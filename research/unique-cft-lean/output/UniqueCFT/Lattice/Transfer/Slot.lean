module

public import UniqueCFT.Lattice.Transfer.Resample
public import UniqueCFT.Lattice.Transfer.Replacement
public import UniqueCFT.Entropy.Transfer.Slots

/-! The actual finite-record posterior, used as one slot in a replacement. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Entropy Entropy.Transfer Mixing QFTModel.Ising3D

variable {X P E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def posteriorAverage {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (S : X → E) (a : X → P) : Averaging P E shiftDistance where
  value z f := resample p S z (f ∘ a)
  bound z _ hf := resample_bound hp h1 S z (fun x => hf (a x))
  contract z _ _ _ hf hg hfg := resample_contract hp h1 S z (fun x => hf (a x))
    (fun x => hg (a x)) (fun x => hfg (a x))
  shift z y _ hf := resample_shift hp h1 S z y (fun x => hf (a x))

/-- The table used here is the cylinder law on the infinite critical state. -/
def atom (ν : CriticalState) (R : Finset Site) (x : Pattern R) : ℝ :=
  ν.val.toMeasure.real (cylinder x)

def record {R : Finset Site} (F : SpinConfiguration → P) (x : Pattern R) : P :=
  F (extendSpin R x)

def spinAverage (ν : CriticalState) (R : Finset Site) (S : SpinConfiguration → E)
    (a : SpinConfiguration → P) : Averaging P E shiftDistance :=
  posteriorAverage (p := atom ν R) (fun _ => measureReal_nonneg) (sum_pattern ν.val R)
    (record S) (record a)

variable {R : Finset Site}

/-- Locality of an arbitrary observable, with no chosen measurable space
on its set of labels. -/
def Reads (R : Finset Site) (F : SpinConfiguration → P) : Prop :=
  ∀ σ τ, (∀ i ∈ R, σ i = τ i) → F σ = F τ

theorem reads_pattern (A : Finset Site) : Reads A (readPattern A) :=
  fun _ _ h => funext fun i => h _ i.property

theorem Reads.record_eq {F : SpinConfiguration → P} (h : Reads R F)
    (σ : SpinConfiguration) : record F (readPattern R σ) = F σ := by
  exact h _ _ fun i hi => by simp [readPattern, extendSpin, hi]

theorem Reads.mono {A : Finset Site} {F : SpinConfiguration → P}
    (h : Reads A F) (ha : A ⊆ R) : Reads R F :=
  fun σ τ e => h σ τ fun i hi => e i (ha hi)

theorem integral_record (ν : CriticalState) (R : Finset Site) (f : Pattern R → ℝ) :
    (∫ σ, f (readPattern R σ) ∂ν.val.toMeasure) = ∑ x, atom ν R x * f x := by
  rw [integral_test ν.val R R (fun x _ => f x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]
  exact congrArg (· * f x) (row_pair ν.val R x)

theorem signed_spin_gap (ν : CriticalState) {S : SpinConfiguration → E}
    {a : SpinConfiguration → P} {G : SpinConfiguration → ℝ}
    (hs : Reads R S) (ha : Reads R a) (hg : SpinLocal R G)
    {f : P → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (∫ σ, (f (a σ) - (spinAverage ν R S a).value (S σ) f) * G σ ∂ν.val.toMeasure) =
      (∑ x, atom ν R x * f (record a x) * record G x) -
        ∫ y, Sharp.posteriorProduct (atom ν R) (record S) (f ∘ record a) (record G) y
          ∂stdGaussian E := by
  have hu : Reads R G := hg
  let F := fun x : Pattern R =>
    (f (record a x) - (spinAverage ν R S a).value (record S x) f) * record G x
  have he (σ : SpinConfiguration) :
      (f (a σ) - (spinAverage ν R S a).value (S σ) f) * G σ = F (readPattern R σ) := by
    simp only [F, ha.record_eq, hs.record_eq, hu.record_eq]
  simp_rw [he]
  rw [integral_record, ← resample_pair (p := atom ν R) (f := f ∘ record a) (fun _ => measureReal_nonneg)
    (sum_pattern ν.val R) (record S) (fun x => hf (record a x)) (record G), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change atom ν R x * ((f (record a x) - resample (atom ν R) (record S)
    (record S x) (f ∘ record a)) * record G x) = _
  ring

end UniqueCFT.Transfer
end
