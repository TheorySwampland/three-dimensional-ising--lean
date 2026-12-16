module

public import UniqueCFT.Lattice.Report.Collar.Physical
public import UniqueCFT.Lattice.Sharp.Realization
public import UniqueCFT.Lattice.Sharp.Copies

/-! Each signal is a finite vector of the same countable magnetic windows.
The two coupled copies work simultaneously for every later choice of
annulus and accuracy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

open MeasureTheory Sharp UniqueCFT.Transfer

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Copies P ν}

def WindowLimit (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ) (P : Measure Ω)
    (σ : ℕ → Ω → SpinConfiguration) : Prop :=
  ∀ h : ℝ, 0 < h → (∃ m : ℕ, h = 1 / ((m : ℝ)+1)) → ∀ j : Site, ∃ f : Ω → ℝ,
    ∀ᵐ ω ∂P, Tendsto (fun n => windowSpin ν p (a n) (tile (a n) h j) (σ n ω))
      atTop (𝓝 (f ω))

structure Windows (p : NormalizationTest) (a : ℕ → ℝ) (Z : Copies P ν) : Prop where
  first : WindowLimit ν p a P (fun n ω => (Z.sample n ω).1)
  second : WindowLimit ν p a P (fun n ω => (Z.sample n ω).2)

theorem WindowLimit.signal {σ : ℕ → Ω → SpinConfiguration} (hw : WindowLimit ν p a P σ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    {R : ℕ → ℕ} {y : ℝ} (hy : 0 < y) (hR : Physical a R y)
    {M : ℕ} (hM : 1 ≤ M) {h : ℝ} (hh : 0 < h) (hm : ∃ m : ℕ, h = 1 / ((m : ℝ)+1))
    (U : Finset Site) :
    ∀ᵐ ω ∂P, ∃ v, Tendsto (fun n =>
      tileSignal ν U (hμ.1.1 n) hh ((R n : ℝ)/M) (σ n ω)) atTop (𝓝 v) := by
  choose f hf using fun j : ↥U => hw h hh hm j.val
  have ht : Tendsto (fun n => a n * ((R n : ℝ) / M)) atTop (𝓝 (y / M)) := by
    simp only [← mul_div_assoc]
    exact (show Tendsto _ atTop _ from hR).div_const _
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  exact (tile_signal_tendsto hμ hK hh (div_pos hy hM') ht hf).mono fun _ hω => ⟨_, hω⟩

theorem windows_of_sample {spin : ℕ → Coupling.Space → SpinConfiguration}
    (hs : ∀ n, MeasurePreserving (spin n) (Coupling.law μ) ν.val.toMeasure)
    (hw : Narrow.Germ.TileWindows ν p a spin (Coupling.law μ)
      ((Coupling.localField Set.univ).comap Prod.fst) Set.univ) :
    Windows p a (Coupling.independentCopies hs) := by
  have hx : MeasurePreserving Prod.fst (Coupling.pairLaw μ) (Coupling.law μ) :=
    measurePreserving_fst
  have hy : MeasurePreserving Prod.snd (Coupling.pairLaw μ) (Coupling.law μ) :=
    measurePreserving_snd
  constructor
  · intro h hh hm j
    obtain ⟨f, _, hf⟩ := hw h hh hm j (Set.subset_univ _)
    exact ⟨f ∘ Prod.fst, hx.quasiMeasurePreserving.ae hf⟩
  intro h hh hm j
  obtain ⟨f, _, hf⟩ := hw h hh hm j (Set.subset_univ _)
  exact ⟨f ∘ Prod.snd, hy.quasiMeasurePreserving.ae hf⟩

end UniqueCFT.Report.Collar
end
