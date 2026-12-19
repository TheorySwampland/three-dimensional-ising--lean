module

public import StressTensor.IsingIII.Tilt.Boost.Euclidean
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Extension
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Analytic
import UniqueCFT.Conformal.Tube.Ordered
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness

/-! A single germ at a configuration of distinct points determines a
finite component identity at every configuration of distinct points.
Both the angle and the coefficients stay fixed in the continuation. -/

@[expose] public section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointDistribution)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel)
open scoped Topology

#check @UniqueCFT.Tube.ordered_nonempty
#check @OPE.Buffered.Magnetic.isOpen_ordered
#check @rotate_linear
#check @rotate_linear_apply
#check @rotate_injective
#check @IsContinuation.analytic
#check @AnalyticAt.pi
#check @AnalyticAt.comp_of_eq
#check @Finset.analyticAt_fun_sum
#check @AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check @UniqueCFT.isPreconnected_distinct_config

theorem exists_strict (n : ℕ) :
    ∃ X : Config 2 n, (∀ i, 0 < X i 0) ∧ StrictMono (fun i => X i 0) := by
  obtain ⟨X, hX⟩ := UniqueCFT.Tube.ordered_nonempty n
  exact ⟨X, fun i => (hX i).1, fun i j => (hX i).2 j⟩

theorem open_strict (n : ℕ) :
    IsOpen {X : Config 2 n | (∀ i, 0 < X i 0) ∧ StrictMono (fun i => X i 0)} :=
  OPE.Buffered.Magnetic.isOpen_ordered (n := n)

variable {Λ : Type*} {ι : Type*} {n : ℕ} {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ}

private theorem analytic_rotation (v : Circle) (t : ℝ) (X : Config 2 n) :
    AnalyticAt ℝ (fun Y : Config 2 n => rotate v t ∘ Y) X := by
  have he : rotate v t = ⇑(rotate_linear v t) :=
    funext fun x => (rotate_linear_apply v t x).symm
  rw [he]
  change AnalyticAt ℝ (fun Y : Config 2 n => fun i => rotate_linear v t (Y i)) X
  apply AnalyticAt.pi
  intro i
  exact ((rotate_linear v t).comp
    (ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2)).analyticAt X

/-- At each fixed angle, the two real analytic functions agree throughout
the connected space of distinct configurations as soon as their germs agree. -/
theorem germ_rotation [Fintype ι] (hK : IsContinuation W K) (l : Fin n → Λ)
    (k : ι → Fin n → Λ) (c : ι → ℂ) (v : Circle) (t : ℝ)
    {X : Config 2 n} (hx : Function.Injective X)
    (he : ∀ᶠ Y in 𝓝 X, K n l Y = ∑ a, c a * K n (k a) (rotate v t ∘ Y))
    (Y : Config 2 n) (hy : Function.Injective Y) :
    K n l Y = ∑ a, c a * K n (k a) (rotate v t ∘ Y) := by
  have ha : AnalyticOnNhd ℝ (K n l) {Z | Function.Injective Z} := hK.analytic n l
  have hb : AnalyticOnNhd ℝ (fun Z => ∑ a, c a * K n (k a) (rotate v t ∘ Z))
      {Z | Function.Injective Z} := by
    intro Z hZ
    have hi : Function.Injective (rotate v t ∘ Z) := (rotate_injective v t).comp hZ
    refine Finset.analyticAt_fun_sum Finset.univ
      (f := fun a (U : Config 2 n) => c a * K n (k a) (rotate v t ∘ U)) fun a _ => ?_
    exact (analyticAt_const (v := c a)).mul
      ((hK.analytic n (k a) _ hi).comp_of_eq (analytic_rotation v t Z) rfl)
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb
    (UniqueCFT.isPreconnected_distinct_config n) hx he hy

#check @exists_strict
#print axioms exists_strict
#check @open_strict
#print axioms open_strict
#check @germ_rotation
#print axioms germ_rotation

end StressTensor.IsingIII.Tilt
