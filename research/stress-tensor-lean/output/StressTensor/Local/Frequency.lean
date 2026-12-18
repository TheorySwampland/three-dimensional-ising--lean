module

public import StressTensor.Local.Padded

/-! Physical realization of the one-mode hypotheses. A frozen coarse
test is projected onto the moving active box. The complement of that
projection contributes only its Gaussian characteristic function. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Schedule

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine (signal prior strength velocity direction)
open Grid (Box siteLift StableAlong)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {M L : ℕ} {s : ℕ → ℕ}
    {A : Tensor} {γ : ℝ}

def modelMask (s : ℕ → ℕ) (M : ℕ) (n : ℕ) := Box (s n) M

theorem project_cross (s : ℕ → ℕ) (h : M ≤ L) (m n : ℕ) (v : Space s L m) :
    readProjection ((right s L m n).comp (embed (box_subset (s n) h))) (left s L m n v) =
      project (siteLift (s n) M) (siteLift (s m) L v) := by
  apply ext_inner_right ℝ
  intro x
  rw [readProjection_inner_left, project_inner]
  change ⟪siteLift (s m) L v, siteLift (s n) L (embed (box_subset (s n) h) x)⟫ = _
  rw [lift_embed _ h]

theorem mode_common (ν : CriticalState) (s : ℕ → ℕ) (h : M ≤ L)
    (A : Tensor) (γ : ℝ) (m n : ℕ) (v : Space s L m) (a : ℝ) :
    (∫ y, (localScore s L ν h A γ n (last s L m n y) *
        masked s L ν (modelMask s M) n (last s L m n y)) *
        Real.cos (⟪first s L m n y,v⟫ + a) ∂reference s L m n) =
      Real.exp ((‖project (siteLift (s n) M) (siteLift (s m) L v)‖^2 - ‖v‖^2) / 2) *
        mode (model ν M (s n)) (tangent ν M A γ (s n)) a
          (project (siteLift (s n) M) (siteLift (s m) L v)) := by
  let D := Box (s n) M
  have he := mode_projected ((right s L m n).comp (embed (box_subset (s n) h)))
    (prior ν D) (signal D (strength ν (s n)))
    (direction D (strength ν (s n)) (velocity A 0) (fun _ => γ))
    (Affine.prior_nonneg ν D) (Affine.prior_total ν D) (left s L m n v) a
  rw [project_cross s h m n v,LinearIsometry.norm_map] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have ht : masked s L ν (modelMask s M) n (last s L m n y) =
      full ν M (s n) (readProjection (embed (box_subset (s n) h)) (last s L m n y)) :=
    (full_masked ν h s n (last s L m n y)).symm
  dsimp only
  rw [ht]
  simp only [localScore, Function.comp_apply, first, last, readProjection_inner_left, read_read]
  rfl

theorem frequency_limit (h : IsMagneticCFTLimit ν z μ R Δ) (hM : 0 < M)
    (hML : M ≤ L) (hs : Tendsto s atTop atTop) (hc : TrueControl ν M A γ)
    (m : ℕ) (v : Space s L m) (a : ℝ) :
    ∃ l : ℝ, Tendsto (fun n => ∫ y, (localScore s L ν hML A γ n (last s L m n y) *
        masked s L ν (modelMask s M) n (last s L m n y)) *
        Real.cos (⟪first s L m n y,v⟫ + a) ∂reference s L m n) atTop (𝓝 l) := by
  obtain ⟨⟨_,hh⟩,⟨_,ht⟩⟩ := physical_limit h hM hc (siteLift (s m) L v) a
  have he := (Real.continuous_exp.tendsto _).comp (((hh.pow 2).sub_const (‖v‖^2)).div_const 2)
  refine ⟨_, ((he.mul ht).comp hs).congr fun n => ?_⟩
  exact (mode_common ν s hML A γ m n v a).symm

theorem pure_bound (hML : M ≤ L) (hs : Tendsto s atTop atTop)
    (hc : PureControl ν M A γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, L2Bound (pure s L n) (localScore s L ν hML A γ n) K := by
  obtain ⟨K,hK,hb⟩ := hc
  exact ⟨K,hK,(hs.eventually hb).mono fun n hn =>
    hn.comp (measurePreserving_readProjection (embed (box_subset (s n) hML)))⟩

/-- Fixed physical width, with the full CFT quantifiers. This applies
to every stable input mask and any remote test obeying the two Gaussian
moment comparisons. -/
theorem fixed_limit (h : IsMagneticCFTLimit ν z μ R Δ) (hM : 0 < M)
    (hML : M ≤ L) (hs : Tendsto s atTop atTop) (hc : TrueControl ν M A γ)
    (hg : PureControl ν M A γ) {d w : Observable s L} (hd : Law s L d) (hw : Test s L w) :
    ∃ l : ℝ, Tendsto (fun n => ∫ y, localScore s L ν hML A γ n y * (d n y * w n y)
      ∂pure s L n) atTop (𝓝 l) := by
  obtain ⟨_,hm⟩ := along (Grid.stable_box M) hs
  have hp : Law s L (masked s L ν (modelMask s M)) := masked_law h L hs hm
  obtain ⟨K,hK,hb⟩ := pure_bound hML hs hg
  obtain ⟨_,he,ht⟩ := hp.control hd hw hK hb
  exact weak_limit (first_law s L) (last_law s L) he ht hp.cauchy
    (hd.multiplied hw) (frequency_limit h hM hML hs hc)

end StressTensor.Local.Schedule
end
