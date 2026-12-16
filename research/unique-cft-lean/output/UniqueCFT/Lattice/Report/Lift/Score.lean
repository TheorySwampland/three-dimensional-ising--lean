module

public import UniqueCFT.Lattice.Report.Lift.SiteValue
public import UniqueCFT.Lattice.Report.Lift.Paired
public import UniqueCFT.Lattice.Report.Projection.Instrument
public import UniqueCFT.Lattice.Report.Projection.Shift
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! A finite logarithmic derivative is a posterior expectation of
the single-cell score. Its bound is uniform throughout the admissible
neighborhood; no bound on the probability of a full table is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Coupling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {K : Kernel P.menu.A} {L : Direction P i} {C : ℝ}
    {S : Finset Site} {j : Site} {mesh : ℕ → ℝ}

def ScoreBound (L : Direction P i) (C : ℝ) : Prop :=
  ∀ b X, |L.val b X| ≤ C * (3/4 * P.menu.floor)

theorem Direction.score_bound (L : Direction P i) : ∃ C : ℝ, 0 < C ∧ ScoreBound L C := by
  obtain ⟨c,hc⟩ := L.bounded
  have hm := P.menu.pos
  have hp : 0 < 3/4*P.menu.floor := by positivity
  refine ⟨max 1 c / (3/4*P.menu.floor),by positivity,fun b X => ?_⟩
  rw [div_mul_cancel₀ _ hp.ne']
  exact (hc b X).trans (le_max_right _ _)

theorem ScoreBound.vector (h : ScoreBound L C) (hc : 0 < C)
    (hk : Eligible P i μ K) (b : P.menu.A) :
    ∃ u : Lp ℝ 2 μ.toMeasure,
      u ∈ lpMeas ℝ ℝ (localField (Projection.region P i)) 2 μ.toMeasure ∧
      u =ᵐ[μ.toMeasure] (Projection.signed L).scoreFn K b ∧
      ∀ᵐ X ∂μ.toMeasure, |u X| ≤ C := by
  let F := (Projection.signed L).scoreFn K b
  have ht : Measurable[localField (Projection.region P i)] F :=
    (L.localAt b).div (hk.support b)
  have hh (X) : |F X| ≤ C := by
    rw [show F X = L.val b X / (K X).mass b from rfl,abs_div,abs_of_pos ((K X).positive b),
      div_le_iff₀ ((K X).positive b)]
    exact (h b X).trans (mul_le_mul_of_nonneg_left (hk.lower X b) hc.le)
  have hm : MemLp F 2 μ.toMeasure := MemLp.of_bound
    (ht.mono (localField_le _) le_rfl).aestronglyMeasurable C
    (.of_forall fun X => (Real.norm_eq_abs _).trans_le (hh X))
  exact ⟨hm.toLp F,mem_lpMeas_iff_aestronglyMeasurable.mpr
    (ht.aestronglyMeasurable.congr hm.coeFn_toLp.symm),hm.coeFn_toLp,
    hm.coeFn_toLp.mono fun X he => (congrArg abs he).trans_le (hh X)⟩

theorem siteValue_mean (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (x : Site → P.menu.A) (hj : j ∈ S) {u : Lp ℝ 2 μ.toMeasure}
    (hu : u =ᵐ[μ.toMeasure] (Projection.signed L).scoreFn K (x j)) :
    siteValue μ K L S x j = Projection.mean μ K S x (shiftLp hμ (latticePoint 1 j) u) := by
  have hd := shift_preserving hμ (latticePoint 1 j)
  rw [siteValue,Projection.mean]
  apply congrArg (· / _)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving u hd,hd.quasiMeasurePreserving.ae_eq_comp hu]
    with X hx hv
  have he : record K S x X = (K (Coupling.shift (latticePoint 1 j) X)).mass (x j) *
      record K (S.erase j) x X := (Finset.mul_prod_erase _ _ hj).symm
  rw [he,show shiftLp hμ (latticePoint 1 j) u X = _ from hx,hv,
    Function.comp_apply,Projection.Signed.scoreFn,← mul_assoc,
    div_mul_cancel₀ _ ((K _).positive _).ne']
  rfl

theorem siteValue_center (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hk : Eligible P i μ K) (x : Site → P.menu.A) (hj : j ∈ S)
    {u : Lp ℝ 2 μ.toMeasure} (hu : u =ᵐ[μ.toMeasure] (Projection.signed L).scoreFn K (x j)) :
    siteValue μ K L S x j =
      Projection.mean μ K (Projection.move (-j) S) (Projection.shift j x) u := by
  have he : Projection.move j (Projection.move (-j) S) = S := by
    simp only [Projection.move,Finset.image_image,Function.comp_def,add_neg_cancel_left,Finset.image_id']
  rw [siteValue_mean hμ x hj hu,← Projection.mean_move hμ hk.support _ _ j,he]

def localResponse (μ : FieldLaw) (K : Kernel P.menu.A) (L : Direction P i)
    (x : Site → P.menu.A) : ℝ :=
  limUnder atTop (fun n => siteValue μ K L (box n) x 0)

theorem localResponse_eq (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hk : Eligible P i μ K) (hr : Realized P μ K)
    (x : Site → P.menu.A) {u : Lp ℝ 2 μ.toMeasure}
    (hu : u ∈ lpMeas ℝ ℝ (localField (Projection.region P i)) 2 μ.toMeasure)
    (hv : u =ᵐ[μ.toMeasure] (Projection.signed L).scoreFn K (x 0)) :
    localResponse μ K L x = Projection.posterior μ K u x := by
  have hm := P.menu.pos
  obtain ⟨_,hU⟩ := Projection.uniform hk.support hr hk.lower (by positivity)
    (Metric.isBounded_ball (x := 0) (r := P.menu.radius i))
  apply Tendsto.limUnder_eq
  refine (hU.limit hu x).congr fun n => ?_
  rw [siteValue_center hμ hk x (zero_box n) hv]
  rw [show Projection.shift 0 x = x by funext k; simp [Projection.shift]]
  simp only [Projection.move,neg_zero,zero_add,Finset.image_id']

theorem localResponse_fixed {n : ℕ} {hn : 0 < n} {Δ : ℝ}
    (hK : Fixed P i μ n hn Δ K) (L : Direction P i) :
    localResponse μ K L = Projection.response hK (Projection.signed L) := by
  funext x
  apply Tendsto.limUnder_eq
  refine (Projection.response_limit hK (Projection.signed L) x).congr fun n => ?_
  simp [Projection.insert,siteValue,Projection.signed,
    show latticePoint 1 0 = 0 by ext; simp [latticePoint],Coupling.shift_zero]

end UniqueCFT.Report.Lift
end
