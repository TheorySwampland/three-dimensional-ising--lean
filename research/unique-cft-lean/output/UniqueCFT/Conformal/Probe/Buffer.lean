module

public import UniqueCFT.Conformal.Probe.Energy
public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences

/-! A common buffer for collisions and the edge of an observation
patch. Shrinking the buffer exhausts the open patch in every finite
Borel measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Set Metric Filter Topology Observation.Collision

section Space

variable {X : Type*} [PseudoMetricSpace X] {U : Set X} {r d : ℝ} {x : X}

/-- Points at distance at least r from the complement of U. -/
def buffer (U : Set X) (r : ℝ) : Set X := {x | ∀ y ∉ U, r ≤ dist x y}

theorem closed_buffer (U : Set X) (r : ℝ) : IsClosed (buffer U r) := by
  have he : buffer U r = ⋂ y, ⋂ (_ : y ∉ U), {x | r ≤ dist x y} := by
    ext x
    simp [buffer]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)

theorem buffer_anti (U : Set X) (hd : d ≤ r) : buffer U r ⊆ buffer U d :=
  fun _ hx y hy => hd.trans (hx y hy)

theorem buffer_subset (hr : 0 < r) : buffer U r ⊆ U := by
  intro x hx
  by_contra hn
  have h := hx x hn
  rw [dist_self] at h
  exact hr.not_ge h

theorem ball_buffer (hx : x ∈ buffer U r) : ball x r ⊆ U := by
  intro y hy
  by_contra hn
  exact (hx y hn).not_gt ((dist_comm x y).trans_lt (mem_ball.mp hy))

theorem buffer_of_ball (hx : ball x r ⊆ U) : x ∈ buffer U r := by
  intro y hy
  exact le_of_not_gt fun h => hy (hx (mem_ball.mpr ((dist_comm y x).trans_lt h)))

theorem shift_buffer (hx : x ∈ buffer U r) {y : X} (hy : dist y x ≤ d) :
    y ∈ buffer U (r - d) := by
  intro z hz
  linarith [hx z hz, dist_triangle_left x z y, dist_comm x y, dist_comm y z]

theorem buffer_measure [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hU : IsOpen U) {η : ENNReal} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, r ≤ d → μ (U \ buffer U r) ≤ η := by
  obtain ⟨t, ht, hp, h0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let S (n : ℕ) := U \ buffer U (t n)
  have hm : Antitone S := fun _ _ hu => sdiff_subset_sdiff (Subset.rfl) (buffer_anti _ (ht.antitone hu))
  have hs (n) : MeasurableSet (S n) := hU.measurableSet.diff (closed_buffer U _).measurableSet
  have hi : (⋂ n, S n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h := mem_iInter.mp hz
    obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp hU z (h 0).1
    obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds hd)).exists
    exact (h n).2 (buffer_of_ball ((ball_subset_ball hn.le).trans hsub))
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hs n).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  rw [hi, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const hη).exists
  refine ⟨t n, hp n, fun r hr => ?_⟩
  exact (measure_mono (sdiff_subset_sdiff Subset.rfl (buffer_anti _ hr))).trans hn

end Space

variable {X : Type*} [NormedAddCommGroup X] {U : Set X} {r : ℝ}

/-- All labels are buffered both from one another and from the edge. -/
def safe (U : Set X) (n : ℕ) (r : ℝ) : Set (Fin n → X) :=
  region (buffer U r) n r

variable {n : ℕ}

theorem safe_subset (hr : 0 < r) : safe U n r ⊆ Set.univ.pi (fun _ => U) :=
  fun _ hx i hi => buffer_subset hr (hx.2 i hi)

theorem safe_region (hr : 0 < r) : safe U n r ⊆ region U n r :=
  fun _ hx => ⟨hx.1, safe_subset hr hx⟩

theorem measurable_safe [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (U : Set X) (n : ℕ) (r : ℝ) : MeasurableSet (safe U n r) :=
  (measurable_separated r).inter (MeasurableSet.univ_pi fun _ => (closed_buffer U r).measurableSet)

end UniqueCFT.Probe
end
