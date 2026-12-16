module

public import UniqueCFT.Lattice.Transfer.GridWitness
public import UniqueCFT.Lattice.Sharp.TileTrace

/-!
# Local measurements from countably many physical magnetic windows
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Sharp Bornology Entropy Entropy.Transfer Mixing Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {l η h : ℝ} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℕ → Ω → SpinConfiguration} {m : MeasurableSpace Ω} {V : Set Position}

/-- A countable collection of fixed windows. The limiting random variable
for each window is measurable in the specified local bulk σ-algebra. -/
def TileWindows (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (σ : ℕ → Ω → SpinConfiguration) (P : Measure Ω) (m : MeasurableSpace Ω)
    (V : Set Position) : Prop :=
  ∀ (h : ℝ), 0 < h → (∃ b : ℕ, h = 1 / ((b : ℝ) + 1)) → ∀ k : Site,
    closure {x : Position | translationSite h x = k} ⊆ V →
    ∃ f : Ω → ℝ, Measurable[m] f ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => windowSpin ν p (a n) (tile (a n) h k) (σ n ω))
        atTop (𝓝 (f ω))

theorem tile_inside_shell {i : PlaneSite} (hh : 0 < h) (hd : h ≤ η / 2048)
    (k : ↥(bandLabels l η i hh)) :
    closure {x : Position | translationSite h x = k.val} ⊆ shell l η i := by
  apply closure_minimal
  · intro x hx
    exact (band_support hh hd (x := x) (i := i) (l := l)
      ((show translationSite h x = k.val from hx).symm ▸ k.property)).1
  exact isClosed_Icc.preimage (continuous_id.dist continuous_const)

theorem TileWindows.signal (hw : TileWindows ν p a σ P m V)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hη : 0 < η) (hs : η < l / 10) (i : PlaneSite) (hv : shell l η i ⊆ V)
    (hh : 0 < h) (hd : h ≤ η / 2048) (hq : ∃ b : ℕ, h = 1 / ((b : ℝ) + 1))
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ y : Ω → EuclideanSpace ℝ ↥(bandLabels l η i hh), Measurable[m] y ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => tileSignal ν (bandLabels l η i hh) (hμ.1.1 n)
        hh ((radius (a n) l η : ℝ) / M) (σ n ω)) atTop (𝓝 (y ω)) := by
  choose f hf ht using fun k : ↥(bandLabels l η i hh) =>
    hw h hh hq k.val ((tile_inside_shell hh hd k).trans hv)
  refine ⟨limitSignal K ((l / 2 - η / 2) / M) (fun _ => h ^ 3) f, ?_, ?_⟩
  · let _ := m
    exact measurable_limitSignal _ _ _ hf
  let _ := mΩ
  exact band_signal_tendsto hμ hK hh hη hs hM ht

end UniqueCFT.Narrow.Germ
end
