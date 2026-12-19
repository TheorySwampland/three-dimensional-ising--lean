module

public import StressTensor.IsingIII.EvenPair.Proxy.Cut
import UniqueCFT.Lattice.Mirror.Cover.Predict
import UniqueCFT.Lattice.ExternalField.Separated

/-! The cross-ratio bound costs one uniform constant per patch. The
separation between the centers does not enter the comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Proxy

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT UniqueCFT.Record UniqueCFT.Entropy UniqueCFT.Mixing
open Filter MeasureTheory UniqueCFT.Transfer
open scoped Classical Topology Matrix.Norms.L2Operator

namespace Cut

variable {n : ℕ} {U : Finset PlaneSite} (P : Cut n U)

theorem disjoint : Disjoint P.layout.ends P.exterior := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hin := P.ends_small hi
  have hout := (Finset.mem_filter.mp hj).2
  have hp := P.pos
  omega

theorem exists_bound (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ {n U} (Q : Cut n U), b ≤ Q.radius → BackgroundBound Q.exterior Q.layout.ends C := by
  obtain ⟨b, C, hb, hc, h⟩ := exists_separated_crossRatio ν 1 (by decide)
  refine ⟨b, C ^ 2, hb, one_le_pow₀ hc, fun {_ _} Q hr => ⟨one_le_pow₀ hc, ?_⟩⟩
  intro g
  let center (u : Bool) := if u then Q.first else Q.second
  let patch (u : Bool) := Q.layout.ends.filter fun i =>
    latticeRadius (i.val - planeEmbed (center u)) ≤ Q.radius
  have hprod : (∏ _ : Bool, C) = C ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_bool]
  apply crossRatio_reverse
  rw [← hprod]
  refine crossRatioBound_of_cover _ _ _ _ Q.disjoint Finset.univ patch (fun _ => C)
    (fun _ _ => Finset.filter_subset _ _) ?_ (fun _ _ => zero_le_one.trans hc) ?_
  · intro i hi
    have hs := Q.ends_small hi
    rw [Q.height_val, min_le_iff] at hs
    rcases hs with hs | hs
    · exact ⟨true, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi, hs⟩⟩
    · exact ⟨false, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi, hs⟩⟩
  · intro u _ f
    refine h _ (planeEmbed (center u)) _ hr _ _ ?_ ?_ f
    · intro i hi
      rw [one_mul]
      exact (Finset.mem_filter.mp hi).2
    · exact fun i hi => Q.separated i (Finset.mem_filter.mp hi).1

end Cut

theorem finite_pair {n : ℕ} {U : Finset PlaneSite} {C : ℝ} (P : Cut n U)
    (h : BackgroundBound P.exterior P.layout.ends C)
    (B : Matrix (Pattern U) (Pattern U) ℝ) :
    ∃ W : SpinConfiguration → ℝ,
      SpinLocal (nearCube P.first P.radius ∪ nearCube P.second P.radius) W ∧
      (∀ σ, |W σ| ≤ C ^ 2 * ‖B‖) ∧
      ∀ T : Finset Site, (∀ i ∈ T, upperOutside P.first P.radius i ∧
        upperOutside P.second P.radius i) →
      ∀ G : SpinConfiguration → ℝ, SpinLocal T G →
        freeAverage n (fun σ => spinAction (planeBoxLaw n) (planeBox n \ U) B σ * G σ) =
          freeAverage n (fun σ => W σ * G σ) := by
  let p : Pattern (∅ : Finset PlaneSite) := fun _ => false
  obtain ⟨W, hw, hb, hp⟩ := P.layout.exists_proxy p B P.exterior_sub P.cut h
  refine ⟨fun σ => W (fun i => σ i.val), ?_, fun σ => hb _, ?_⟩
  · exact fun σ τ he => hw _ _ fun i hi => he i.val (P.local_support hi)
  intro T hT G lg
  let g (σ : BoxConfig n) := G (extendSpin (box n) σ)
  have hg : SpinLocal P.exterior g := by
    intro σ τ he
    apply lg
    intro i hi
    by_cases hbox : i ∈ box n
    · simp only [extendSpin, dite_eq_left hbox]
      exact he ⟨i, hbox⟩ (P.exterior_iff.mpr (hT i hi))
    simp only [extendSpin, dite_eq_right hbox]
  have h' := hp g hg
  simp only [empty_average, empty_vacuum] at h'
  simp only [freeAverage, action_extend]
  refine h'.trans ?_
  apply congrArg (DSS.average (boxJ n) 0)
  funext σ
  have e : (fun i : ↥(box n) => extendSpin (box n) σ i.val) = σ :=
    funext fun i => dite_eq_left i.prop
  change W σ * g σ = W (fun i : ↥(box n) => extendSpin (box n) σ i.val) * g σ
  rw [e]

end StressTensor.IsingIII.EvenPair.Proxy
end
