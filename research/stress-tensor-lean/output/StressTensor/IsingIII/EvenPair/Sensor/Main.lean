module

public import UniqueCFT.Lattice.Strip.Window.Interior.Proxy
import StressTensor.IsingIII.EvenPair.Sensor.Direction
import StressTensor.IsingIII.EvenPair.Proxy.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local bulk representatives of true time-zero operators on two disks.
The norm constant is chosen before the magnetic law, both disks and the
operator. Joint operators on their union need no tensor decomposition. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Sensor

open MeasureTheory Filter Metric UniqueCFT UniqueCFT.Entropy
open UniqueCFT.StripWindow UniqueCFT.StripWindow.Interior
open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Planar
open UniqueCFT.Coupling (localField globalGerm)
open UniqueCFT.Transfer (farAbove proxyBall)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

private theorem real_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        (r : UniqueCFT.Transfer.Realization ν p a μ) (z w : ℂ) {t : ℝ},
      0 < t → 100*t < dist z w →
      ∀ x : Single.Plane μ →L[ℝ] Single.Plane μ,
      Single.FiniteClosure r (ball z t ∪ ball w t) x →
      ∃ b ∈ lpMeas ℝ ℝ (localField (proxyBall z t ∪ proxyBall w t)) 2 μ.toMeasure,
        ‖b‖ ≤ C * (‖x‖ + 1) ∧
        ∀ y ∈ lpMeas ℝ ℝ (localField (farAbove z t ∩ farAbove w t)) 2 μ.toMeasure,
          ⟪b,y⟫ = ⟪(x (Single.one μ)).val,y⟫ := by
  obtain ⟨C, hC, h⟩ := Proxy.exists_approx_proxy ν
  refine ⟨C, hC, ?_⟩
  intro p a μ r z w t ht hz x hx
  have hb := (isBounded_closedBall (x := z) (r := t)).union
    (isBounded_closedBall (x := w) (r := t))
  let S := Likelihood.regionSites r.limit.1 hb
  have hw (n : ℕ) (i : PlaneSite) :
      i ∈ S n ↔ Likelihood.planarPoint (a n) i ∈ closedBall z t ∪ closedBall w t :=
    Likelihood.mem_regionSites r.limit.1 _ _ _
  have hwin : Single.Contains r S (ball z t ∪ ball w t) := by
    intro u hu
    refine .of_forall fun n i hi => (hw n i).mpr ?_
    exact Set.union_subset_union ball_subset_closedBall ball_subset_closedBall
      (hu (subset_closure ((u.mem_windowSites r.limit.1 n i).mp hi)))
  obtain ⟨V, hs, hV⟩ := Germ.exists_exhaustion r.limit.1 S
  obtain ⟨X, hX, ha⟩ := Single.strong_closure r hs hV hwin hx
  have hp := h r.limit.1 z w ht hs hV (fun n i hi => (hw n i).mp hi) (by positivity) X hX
  have hC' := zero_lt_one.trans_le hC
  exact representative ht hz hp (UniqueCFT.Transfer.samples_vacuum r hs hV ha) (by positivity)

private theorem coordinate_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw},
      IsSubsequentialScalingLimit ν p a μ → ∀ (D : Records μ) (z w : ℂ) {t : ℝ},
      0 < t → 100*t < dist z w →
      ∀ T ∈ D.net (ball z t ∪ ball w t), ∀ i : Bool,
      ∃ b ∈ lpMeas ℝ ℝ (localField (proxyBall z t ∪ proxyBall w t)) 2 μ.toMeasure,
        ‖b‖ ≤ C * (‖T‖ + 1) ∧
        ∀ y ∈ lpMeas ℝ ℝ (localField (farAbove z t ∩ farAbove w t)) 2 μ.toMeasure,
          ⟪b,y⟫ = ⟪((magnetic μ).coord T i (Single.one μ)).val,y⟫ := by
  obtain ⟨C, hC, h⟩ := real_proxy ν
  refine ⟨C, hC, ?_⟩
  intro p a μ hμ D z w t ht hz T hT i
  obtain ⟨_, _, ⟨r⟩⟩ := UniqueCFT.Transfer.exists_realization (ν := ν) hμ
  obtain ⟨b, hb, hn, he⟩ := h r z w ht hz _ (nearby_coord r D hT i)
  exact ⟨b, hb, hn.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((magnetic μ).coord_norm T i) le_rfl) (zero_le_one.trans hC)), he⟩

/-- One bulk reading localized in the union of the enlarged disks pairs
like the actual plane vector against every common upper exterior test. -/
theorem exists_complex_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw},
      IsSubsequentialScalingLimit ν p a μ → ∀ (D : Records μ) (z w : ℂ) {t : ℝ},
      0 < t → 100*t < dist z w →
      ∀ T ∈ D.net (ball z t ∪ ball w t),
      ∃ W ∈ lpMeas ℂ ℂ (localField (proxyBall z t ∪ proxyBall w t)) 2 μ.toMeasure,
        ‖W‖ ≤ C * (‖T‖ + 1) ∧
        ∀ b ∈ lpMeas ℂ ℂ (localField (farAbove z t ∩ farAbove w t)) 2 μ.toMeasure,
          inner ℂ W b = inner ℂ (T (vacuum globalGerm μ.toMeasure)).val b := by
  obtain ⟨C, hC, h⟩ := coordinate_proxy ν
  refine ⟨C + C, by linarith only [hC], ?_⟩
  intro p a μ hμ D z w t ht hz T hT
  obtain ⟨x, hx, hx', ex⟩ := h hμ D z w ht hz T hT true
  obtain ⟨y, hy, hy', ey⟩ := h hμ D z w ht hz T hT false
  refine ⟨_, Submodule.add_mem _ (complexVector_mem hx)
    (Submodule.smul_mem _ Complex.I (complexVector_mem hy)), ?_, ?_⟩
  · apply (norm_add_le _ _).trans
    rw [norm_smul, Complex.norm_I, one_mul, complex_norm, complex_norm, add_mul]
    exact add_le_add hx' hy'
  · intro b hb
    rw [magnetic_action, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      complex_pair ex hb, complex_pair ey hb]
    rfl

end StressTensor.IsingIII.EvenPair.Sensor
end
