module

public import UniqueCFT.Conformal.Domain.TraceReading
public import UniqueCFT.Conformal.Domain.PlanePartition
public import UniqueCFT.Conformal.Domain.SquareFuture

/-! The time-zero reading and the true shifted receiving vector satisfy
the spatial heat estimate. The exponent from a single cell survives
unchanged since the inverse area of the decomposition cancels the area
in the cell estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter MeasureTheory Set Metric Coupling QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum
open scoped Topology

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν q a μ}
    {P : Profile} {u : trials} {p : Place} {B L t : ℝ}

theorem compact_within {f : RealTest} (h : Within L f) :
    HasCompactSupport (f : Point 2 → ℝ) := by
  apply (isCompact_closedBall (0 : Point 2) L).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h' => hx (h x h')

theorem section_bounds {f : RealTest} (h : Within L f) (s : ℝ) :
    (∀ x, |sectionAt s f x| ≤ size f) ∧
    (∀ x, sectionAt s f x ≠ 0 → ‖x‖ ≤ L) := by
  refine ⟨fun x => SchwartzMap.norm_le_seminorm ℝ f (join s x),fun x hx => ?_⟩
  have hb : ‖join s x‖ ≤ L := le_of_not_gt fun h' => hx (h _ h')
  have he := (foot_le (join s x)).trans hb
  rwa [foot_join] at he

private theorem sum_bound {A C M β : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ht : 0 < t) {I : Type} [Fintype I] (hn : (Fintype.card I : ℝ) * t^2 ≤ (2*L+1)^2)
    {x : GNS.space R} :
    (∑ _ : I, A * (C * M * t^(2-β)) * ‖x‖) ≤
      (A * C * (2*L+1)^2) * M * t^(-β) * ‖x‖ := by
  have he : t ^ (2-β) = t^2 * t^(-β) := by
    rw [sub_eq_add_neg,Real.rpow_add ht,Real.rpow_two]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,he]
  have hp := Real.rpow_pos_of_pos ht (-β)
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ A * C * M * t^(-β) * ‖x‖)).trans_eq
      (by ring))

namespace Profile.Regular

variable (D : Regular P hμ) (hR : IsWightmanReconstruction μ R)

include D in
theorem limit_cell (hu : Placed u p t B) :
    P.limit hμ u ∈ lpMeas ℝ ℝ (localField (cell p t)) 2 μ.toMeasure := by
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine (isClosed_aestronglyMeasurable (localField_le _)).mem_of_tendsto
    (D.converges u) ?_
  filter_upwards [support_cell hu P] with n hn
  exact (Coupling.measurable_eval (P.test_compact u n) hn).aestronglyMeasurable.congr
    (vector_ae hμ _).symm

include D in
theorem limit_sum {I : Type} [Fintype I] (v : I → trials) :
    P.limit hμ (∑ i, v i) = ∑ i, P.limit hμ (v i) := by
  have h := congrArg Subtype.val (map_sum D.onTrials v Finset.univ)
  rw [Submodule.coe_sum] at h
  exact h

/-- The estimate belongs to the canonical receiving vector of this
reconstruction. -/
def estimate : Estimate D.reading (Wick.receiving hμ hR) where
  exponent := D.exponent
  subcritical := D.subcritical
  bound L hL := by
    obtain ⟨A,hA,ha⟩ := exists_cell_bound hμ hR
    obtain ⟨C,hC,hc⟩ := D.local_bound
    refine ⟨A*C*(2*L+1)^2,by positivity,?_⟩
    intro f hf s t ht x
    have hk := compact_within hf
    let u : trials := ⟨sectionAt s f, section_mem hk s⟩
    obtain ⟨h₁,h₂⟩ := section_bounds hf s
    obtain ⟨I,hI,p,v,hn,hv,he⟩ := partition hL ht.1 ht.2 u h₁ h₂
    have hlim : D.reading.value f s = ∑ i, P.limit hμ (v i) := by
      rw [D.reading_value hk]
      exact (congrArg (P.limit hμ) he).trans (D.limit_sum v)
    rw [hlim]
    refine JointBound.mono (JointBound.sum Finset.univ _ (fun _ =>
      A * (C * size f * t^(2-D.exponent)) * ‖x‖) ?_)
      (sum_bound hA hC (size_nonneg f) ht.1 hn)
    intro i _
    exact (ha ht.1 _ _ (D.limit_cell (hv i)) x).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc (hv i) ht.2) hA)
        (norm_nonneg _))

end Profile.Regular
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
