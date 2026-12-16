module

public import UniqueCFT.Conformal.Probe.Interpolation.Patch
public import UniqueCFT.Conformal.Probe.Geometry

/-! The fixed-domain patch acts on all insertion positions. The
translated probes remain inside the admissible integration domain and
the joint Jacobian cost is explicit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Set Filter Observation.Collision

theorem Pullback.restrict {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} {J : ℝ} {S : Set X} {V : Set Y}
    (h : Pullback μ ν T J) (hv : MeasurableSet V)
    (hm : ∀ᵐ x ∂μ, x ∈ S → T x ∈ V) :
    Pullback (μ.restrict S) (ν.restrict V) T J := by
  refine ⟨h.nonneg, h.measurable, Measure.le_iff.mpr fun s hs => ?_⟩
  rw [Measure.map_apply h.measurable hs, Measure.restrict_apply (h.measurable hs),
    smul_apply, Measure.restrict_apply hs]
  have hu := h.map_le (s ∩ V)
  rw [Measure.map_apply h.measurable (hs.inter hv), smul_apply] at hu
  refine (measure_mono_ae ?_).trans hu
  exact hm.mono fun _ hx hz => ⟨hz.1, hx hz.2⟩

variable {X : Type*} [NormedAddCommGroup X] {U : Set X} {n : ℕ} {r : ℝ}

theorem safe_of_close {x y : Fin n → X} (hr : 0 < r)
    (hx : x ∈ safe U n r) (hy : dist y x ≤ r / 4) : y ∈ safe U n (r / 2) := by
  have hu := (dist_pi_le_iff (show 0 ≤ r / 4 by positivity)).mp hy
  constructor
  · intro i j hji
    have h := (hx.1 i j hji).trans (dist_triangle (x i) (y i) (x j))
    linarith [hu i, hu j, dist_triangle (y i) (y j) (x j), dist_comm (x i) (y i)]
  · intro i hi
    exact buffer_anti U (show r / 2 ≤ r - r / 4 by linarith) (shift_buffer (hx.2 i hi) (hu i))

variable [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ X] (μ : Measure X) [IsAddHaarMeasure μ]

namespace Patch

variable {D : Set X} {f g : X → X} {A B : X → X →L[ℝ] X}
  {H t : ℝ} (P : Patch D U f g A B H)
include P

theorem measurable : Measurable (fun p : X × ℝ => line f g p.1 p.2) :=
  (P.first.comp measurable_fst).add (measurable_snd.smul
    ((P.last.comp measurable_fst).sub (P.first.comp measurable_fst)))

theorem endpoint (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Pullback (locations (μ.restrict U) n) (locations (μ.restrict (f '' U)) n)
      (fun x => positions (line f g) x t) (((2 : ℝ) ^ Module.finrank ℝ X) ^ n) := by
  let S := univ.pi (fun _ : Fin n => U)
  let T := univ.pi (fun _ : Fin n => f '' U)
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun _ => P.isOpen.measurableSet
  have hv : MeasurableSet T := MeasurableSet.univ_pi fun _ => P.open_image.measurableSet
  have hM : Motion (locations μ n) S univ (positions (line f g)) 1
      (((2 : ℝ) ^ Module.finrank ℝ X) ^ n) :=
    Motion.coordinates hs (fun _ hx i => hx i (mem_univ _)) P.measurable
      (fun _ ht => P.inner.injective ht) (fun t _ _ hx => P.inner.derivative t hx)
      (by positivity) (fun _ ht => P.inner.jacobian μ ht) (fun _ _ _ _ _ _ => mem_univ _)
  have hp : Pullback ((locations μ n).restrict S) (locations μ n)
      (fun x => positions (line f g) x t) (((2 : ℝ) ^ Module.finrank ℝ X) ^ n) := by
    simpa only [Measure.restrict_univ, sub_zero] using hM.shift t ht 0 (by simp)
  have hh := hp.restrict (S := univ) hv
    ((ae_restrict_mem hs).mono fun _ hx _ i hi => P.mem_image ht (hx i hi))
  rw [Measure.restrict_univ] at hh
  unfold S T locations at hh
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi] at hh
  exact hh

theorem motion (hr : 0 < r) (n : ℕ) :
    Motion (locations μ n) (safe U n r) (region (f '' U) n (r / 8))
      (positions (line f g)) (r / 32) (((2 : ℝ) ^ Module.finrank ℝ X) ^ n) := by
  refine Motion.coordinates (U := U) (measurable_safe _ _ _)
    (fun _ hx i => safe_subset hr hx i (mem_univ _)) P.measurable
    (fun _ ht => P.inner.injective ht) (fun t _ _ hx => P.inner.derivative t hx)
    (by positivity) (fun _ ht => P.inner.jacobian μ ht) ?_
  intro t ht z hz x hx
  have hu := P.forward_safe ht hr hx
  have hxy : dist (positions (line f g) x t - z) (positions (line f g) x t) ≤ r / 4 / 4 := by
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    linarith
  have hsafe := safe_of_close (by positivity : 0 < r / 4) hu hxy
  rw [show r / 4 / 2 = r / 8 by ring] at hsafe
  exact safe_region (by positivity) hsafe

end Patch
end UniqueCFT.Probe
end
