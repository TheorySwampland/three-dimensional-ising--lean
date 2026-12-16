module

public import UniqueCFT.Lattice.Strip.Window.Comparison.Pair
public import UniqueCFT.Lattice.Strip.Window.Dual.Multiplier

/-! The two comparison maps use the same independent samples.
Their finite observation embeddings take a paired vector to the
product of the corresponding one-sided observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Comparison

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open scoped RealInnerProductSpace Topology Matrix Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {P : ℕ → Pair} (b : ∀ n, Buffer (P n))
    (hV : Germ.Exhausts a (fun n => (b n).volume))

abbrev first := Single.coupling r (fun n => Finset.subset_union_left.trans (b n).contain) hV

abbrev second := Single.coupling r (fun n => Finset.subset_union_right.trans (b n).contain) hV

theorem observation_pair (n : ℕ) (u : Single.Finite (P n).first (b n).volume)
    (v : Single.Finite (P n).second (b n).volume) :
    (Germ.actual r b hV).coupled.coupling.observation n (pair (b n) u v) =
      productVector ((first r b hV).observation n u) ((second r b hV).observation n v) := by
  let d := draw (UniqueCFT.Transfer.Copies.product r.measure) n (b n).volume
  let e := Single.draw ν (Likelihood.sample_law r n) (b n).volume
  let hs := Finset.subset_union_left.trans (b n).contain
  let ht := Finset.subset_union_right.trans (b n).contain
  apply Lp.ext
  refine (((b n).chart ν).observation_ae d (pair (b n) u v)).trans ?_
  apply Filter.EventuallyEq.trans _ (productVector_ae_of
    ((Single.chart ν hs).observation_ae e u) ((Single.chart ν ht).observation_ae e v)).symm
  exact .of_forall fun z => read_pair (b n) ν (Likelihood.sample r n z.1)
    (Likelihood.sample r n z.2) u v

theorem strong_pair {u : ∀ n, Single.Finite (P n).first (b n).volume}
    {v : ∀ n, Single.Finite (P n).second (b n).volume} {f g : Single.Plane μ}
    (hu : StrongApproximation (first r b hV).compare u f)
    (hv : StrongApproximation (second r b hV).compare v g) :
    StrongApproximation (Germ.actual r b hV).compare
      (fun n => pair (b n) (u n) (v n)) ((Germ.tensor μ).pair f g) := by
  apply (Germ.actual r b hV).coupled.coupling.strong_of_tendsto
  simp_rw [observation_pair]
  have he := productVector_tendsto ((first r b hV).strong_iff.mp hu)
    ((second r b hV).strong_iff.mp hv)
  change Tendsto _ _ (𝓝 (Germ.embed (Coupling.limit_law μ)
    (UniqueCFT.Transfer.germSpace μ Set.univ) ((Germ.tensor μ).pair f g)))
  rw [Germ.embed_tensor]
  exact he

end UniqueCFT.StripWindow.Comparison
end

