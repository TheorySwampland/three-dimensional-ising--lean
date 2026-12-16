module

public import UniqueCFT.Field.Coupling.Magnetic
public import UniqueCFT.Lattice.Transfer.Limit

/-!
# Two independent copies of the magnetic coupling

The two lattice configurations and the two limiting fields have their
prescribed product laws. The same strictly increasing index map works
for both copies and for the entire countable test family.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

abbrev PairSpace := Space × Space

def pairLaw (μ : FieldLaw) := (law μ).prod (law μ)

instance (μ : FieldLaw) : IsProbabilityMeasure (pairLaw μ) := by
  unfold pairLaw
  infer_instance

theorem limit_pair_law (μ : FieldLaw) :
    MeasurePreserving (fun z : PairSpace => (z.1.1, z.2.1)) (pairLaw μ)
      (μ.toMeasure.prod μ.toMeasure) :=
  (limit_law μ).prod (limit_law μ)

def independentCopies {spin : ℕ → Space → SpinConfiguration}
    (hspin : ∀ n, MeasurePreserving (spin n) (law μ) ν.val.toMeasure) :
    Transfer.Copies (pairLaw μ) ν where
  sample n z := (spin n z.1, spin n z.2)
  law n := (hspin n).prod (hspin n)

theorem exists_spin_copies (hμ : IsSubsequentialScalingLimit ν p a μ) {ι : Type*}
    [Countable ι] (f : ι → RealTest) :
    ∃ (s : ℕ → ℕ) (Z : Transfer.Copies (pairLaw μ) ν), StrictMono s ∧
      ∀ᵐ z ∂pairLaw μ, ∀ i,
        Tendsto (fun n => normalizedMagnetization ν p (a (s n)) (Z.sample n z).1 (f i))
          atTop (𝓝 (z.1.1 (f i))) ∧
        Tendsto (fun n => normalizedMagnetization ν p (a (s n)) (Z.sample n z).2 (f i))
          atTop (𝓝 (z.2.1 (f i))) := by
  obtain ⟨s, spin, hs, hspin, ht⟩ := exists_spin_family hμ f
  have hx : MeasurePreserving Prod.fst (pairLaw μ) (law μ) := measurePreserving_fst
  have hy : MeasurePreserving Prod.snd (pairLaw μ) (law μ) := measurePreserving_snd
  refine ⟨s, independentCopies hspin, hs, ?_⟩
  filter_upwards [hx.quasiMeasurePreserving.ae ht, hy.quasiMeasurePreserving.ae ht] with z hz hz'
  exact fun i => ⟨hz i, hz' i⟩

end UniqueCFT.Coupling

end
