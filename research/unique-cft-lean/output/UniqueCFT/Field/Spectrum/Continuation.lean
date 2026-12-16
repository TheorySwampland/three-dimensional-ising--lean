module

public import UniqueCFT.Field.Spectrum.Twist
public import UniqueCFT.Field.Spectrum.Cutoff
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Strong continuation of a positive-energy group to the closed upper
half-plane. The packet error is bounded by its real boundary error
uniformly over all heights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : OneParameterUnitaryGroup E}

def regularized (U : OneParameterUnitaryGroup E) (n : ℕ) (z : ℂ) : E →L[ℂ] E :=
  packet U (twist (cutoff n) (compact_cutoff n) z)

theorem regularized_dist (hU : PositiveSpectrum U) (x : E) {z : ℂ}
    (hz : 0 ≤ z.im) (n m : ℕ) :
    dist (regularized U n z x) (regularized U m z x) ≤
      dist (packet U (cutoff n) x) (packet U (cutoff m) x) := by
  rw [dist_eq_norm, dist_eq_norm]
  exact packet_twist_sub hU (compact_cutoff n) (compact_cutoff m) hz x

theorem regularized_cauchy (hU : PositiveSpectrum U) (x : E) {z : ℂ} (hz : 0 ≤ z.im) :
    CauchySeq (fun n => regularized U n z x) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (packet_tendsto U x).cauchySeq ε hε
  exact ⟨N, fun n hn m hm => (regularized_dist hU x hz n m).trans_lt (hN n hn m hm)⟩

def value (hU : PositiveSpectrum U) (z : ℂ) (x : E) : E :=
  if hz : 0 ≤ z.im then
    (cauchySeq_tendsto_of_complete (regularized_cauchy hU x hz)).choose
  else 0

theorem regularized_tendsto (hU : PositiveSpectrum U) (x : E) {z : ℂ} (hz : 0 ≤ z.im) :
    Tendsto (fun n => regularized U n z x) atTop (𝓝 (value hU z x)) := by
  rw [value, dite_eq_left hz]
  exact (cauchySeq_tendsto_of_complete (regularized_cauchy hU x hz)).choose_spec

theorem value_contract (hU : PositiveSpectrum U) (z : ℂ) (x : E) :
    ‖value hU z x‖ ≤ ‖x‖ := by
  by_cases hz : 0 ≤ z.im
  · exact le_of_tendsto_of_tendsto' (regularized_tendsto hU x hz).norm (packet_tendsto U x).norm
      (fun n => packet_twist_bound hU (compact_cutoff n) hz x)
  simp [value, hz]

theorem value_add (hU : PositiveSpectrum U) (z : ℂ) (x y : E) :
    value hU z (x+y) = value hU z x + value hU z y := by
  by_cases hz : 0 ≤ z.im
  · refine tendsto_nhds_unique (regularized_tendsto hU (x+y) hz) ?_
    simp only [map_add]
    exact (regularized_tendsto hU x hz).add (regularized_tendsto hU y hz)
  simp [value, hz]

theorem value_smul (hU : PositiveSpectrum U) (z : ℂ) (c : ℂ) (x : E) :
    value hU z (c • x) = c • value hU z x := by
  by_cases hz : 0 ≤ z.im
  · refine tendsto_nhds_unique (regularized_tendsto hU (c • x) hz) ?_
    simp only [map_smul]
    exact (regularized_tendsto hU x hz).const_smul c
  simp [value, hz]

/-- Holomorphic evolution on the upper half-plane, set to zero below it. -/
def continuation (hU : PositiveSpectrum U) (z : ℂ) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := value hU z
      map_add' := value_add hU z
      map_smul' := value_smul hU z }
    1 (fun x => (value_contract hU z x).trans_eq (one_mul _).symm)

theorem continuation_contract (hU : PositiveSpectrum U) (z : ℂ) (x : E) :
    ‖continuation hU z x‖ ≤ ‖x‖ := value_contract hU z x

theorem continuation_real (hU : PositiveSpectrum U) (r : ℝ) (x : E) :
    continuation hU r x = U.U r x := by
  refine tendsto_nhds_unique (regularized_tendsto hU x (z := r) (by simp)) ?_
  simp only [regularized, packet_twist_real]
  exact ((U.U r).continuous.tendsto x).comp (packet_tendsto U x)

theorem regularized_error (hU : PositiveSpectrum U) (x : E) {z : ℂ} (hz : 0 ≤ z.im)
    (n : ℕ) :
    dist (continuation hU z x) (regularized U n z x) ≤ dist x (packet U (cutoff n) x) :=
  le_of_tendsto_of_tendsto' ((regularized_tendsto hU x hz).dist tendsto_const_nhds)
    ((packet_tendsto U x).dist tendsto_const_nhds) fun m => regularized_dist hU x hz m n

theorem regularized_uniform (hU : PositiveSpectrum U) (x : E) :
    TendstoUniformlyOn (fun n z => regularized U n z x)
      (fun z => continuation hU z x) atTop {z : ℂ | 0 ≤ z.im} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp (packet_tendsto U x) ε hε] with n hn
  exact fun z hz => (regularized_error hU x hz n).trans_lt ((dist_comm ..).trans_lt hn)

theorem continuation_continuous (hU : PositiveSpectrum U) (x : E) :
    ContinuousOn (fun z => continuation hU z x) {z : ℂ | 0 ≤ z.im} :=
  (regularized_uniform hU x).continuousOn
    (Eventually.of_forall fun n z hz =>
      (differentiableAt_packet_twist hU (compact_cutoff n) x (z := z) hz).continuousAt.continuousWithinAt
      ).frequently

theorem continuation_holomorphic (hU : PositiveSpectrum U) (x : E) :
    DifferentiableOn ℂ (fun z => continuation hU z x) {z : ℂ | 0 < z.im} := by
  have ht := (regularized_uniform hU x).mono
    (show {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.im} from fun z hz => (show 0 < z.im from hz).le)
  refine ht.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n z hz => ?_)
    (isOpen_lt continuous_const Complex.continuous_im)
  exact (differentiableAt_packet_twist hU (compact_cutoff n) x (show 0 < z.im from hz).le).differentiableWithinAt

end UniqueCFT.GNS.Spectrum
end
