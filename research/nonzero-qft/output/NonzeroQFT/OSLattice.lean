module

public import NonzeroQFT.OS
public import NonzeroQFT.OSWeightedLimit

/-! Reconstruction from microscopic reflection positivity and estimates on actual lattice sums. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

/-- Fixed joint tests decorrelate at large spatial separation in the vanishing-mesh limit.
The fine-mesh threshold may depend on the translation. This is the iterated-limit
form of the clustering estimate in `clustering.md`, §5. -/
def AsymptoticCutoffClustering (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) : Prop :=
  ∀ n m (f : Test 2 n) (g : Test 2 m) (ε : ℝ), 0 < ε →
    ∃ R > (0 : ℝ), ∀ v : Point 2, v 0 = 0 → R ^ 2 < ∑ i : Fin 2, v (Fin.succ i) ^ 2 →
      ∀ h : Test 2 (n + m),
        (∀ x, h x = f (fun i => x (Fin.castAdd m i)) * g (fun j => x (Fin.natAdd n j) - v)) →
          ∀ᶠ j in atTop, ‖cutoffJointMoment ν p (a j) (n + m) h -
            cutoffJointMoment ν p (a j) n f * cutoffJointMoment ν p (a j) m g‖ ≤ ε

/-- Geometric and mixing inputs on the selected sequence of actual lattice laws.
Reflection positivity is a property of the spin state itself. -/
structure LatticeOSInput (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) : Prop where
  reflection : LatticeSpinReflectionPositive ν
  symmetry : VanishingEuclideanDefect ν p a
  cluster : AsymptoticCutoffClustering ν p a

/-- The geometric inputs persist on further subsequences. -/
theorem LatticeOSInput.subsequence {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {k : ℕ → ℕ}
    (h : LatticeOSInput ν p a) (hk : StrictMono k) : LatticeOSInput ν p (a ∘ k) := by
  refine ⟨h.reflection, ?_, ?_⟩
  · intro n Q v hQ f g hfg
    exact (h.symmetry n Q v hQ f g hfg).comp hk.tendsto_atTop
  · intro n m f g ε hε
    obtain ⟨R, hR, H⟩ := h.cluster n m f g ε hε
    exact ⟨R, hR, fun v hv hr t ht => hk.tendsto_atTop.eventually (H v hv hr t ht)⟩

/-- The weighted bound also persists on subsequences, with the same constants. -/
theorem WeightedCorrelationGrowth.subsequence {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {k : ℕ → ℕ}
    (h : WeightedCorrelationGrowth ν p a) (hk : StrictMono k) :
    WeightedCorrelationGrowth ν p (a ∘ k) := by
  obtain ⟨s, D, hs, hD, H⟩ := h
  exact ⟨s, D, hs, hD, fun n hn => hk.tendsto_atTop.eventually (H n hn)⟩

/-- Joint-test limits along any refining filter obey distributional clustering. -/
theorem AsymptoticCutoffClustering.fullTestClustering {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (h : AsymptoticCutoffClustering ν p a) (hc : CutoffJointConvergenceAlong ν p a M l)
    (hle : l ≤ atTop) : FullTestClustering M := by
  intro n m f g ε hε
  obtain ⟨R, hR, H⟩ := h n m f g (ε / 2) (half_pos hε)
  refine ⟨R, hR, fun v hv hlarge t ht => ?_⟩
  exact (le_of_tendsto ((hc _ t).sub ((hc _ f).mul (hc _ g))).norm
    ((H v hv hlarge t ht).filter_mono hle)).trans_lt (half_lt_self hε)

/-- The weighted correlation bound supplies a moment distribution at every arity.
The auxiliary ultrafilter refines the original mesh tail filter. The real mixed
moments are identified by their actual sequential limits along that same mesh. -/
theorem hasOSMoments_of_lattice_input {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (hw : WeightedCorrelationGrowth ν p a) (h : LatticeOSInput ν p a)
    (hm : ProbeMomentsConverge ν p a μ) : HasOSMoments μ := by
  obtain ⟨l, hne, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ha.1 hw
  let : l.NeBot := hne
  apply hasOSMoments_of_joint_filter (l := l) (M := M) hc hle hmag hm h.symmetry
    (Eventually.of_forall fun j => cutoffOsReflectionPositive h.reflection p (ha.1 j))
    (h.cluster.fullTestClustering hc hle)
  obtain ⟨s, D, hs, hD, hb⟩ := hw
  refine ⟨s, D, hs, hD, fun n hn f => le_of_tendsto (hc n f).norm ?_⟩
  filter_upwards [(hb n hn).filter_mono hle] with j hj
  exact norm_cutoffJointMoment_le_weighted ν p (a j) s f
    (summable_norm_joint_latticePoint (ha.1 j) n f) _ hj

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
