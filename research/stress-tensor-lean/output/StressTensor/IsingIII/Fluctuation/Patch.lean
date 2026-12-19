module

public import StressTensor.IsingIII.Fluctuation.Locality
public import StressTensor.IsingIII.Fluctuation.Packing
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A nonzero component of the traceless part keeps a fixed sign on
the entire one-ring neighborhood of a positive density of block centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

/-- The component seen by a traceless symmetric lattice tensor. -/
def shearEntry (H : Point 2 → Tensor) (i j : Fin 3) (p : Point 2) : ℝ :=
  if i = j then H p i i - (H p).trace / 3 else H p i j

/-- All possible anchors for this block have the same sign and are
uniformly separated from zero. -/
def Stable (f : Point 2 → ℝ) (ε a : ℝ) (x : Site) : Prop :=
  (∀ y, close x y → ε ≤ f (latticePoint a y)) ∨
    (∀ y, close x y → f (latticePoint a y) ≤ -ε)

variable {H : Point 2 → Tensor}

private theorem entry_nonzero (hs : HasShear H) :
    ∃ (i j : Fin 3) (p : Point 2), shearEntry H i j p ≠ 0 := by
  obtain ⟨p, hp⟩ := hs
  by_contra! h
  apply hp
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [shearEntry, Matrix.one_apply, sub_eq_zero] using h i i p
  simpa [shearEntry, Matrix.one_apply, hij] using h i j p

private theorem entry_continuous (hH : IsTensorTest H) (i j : Fin 3) :
    Continuous (shearEntry H i j) := by
  unfold shearEntry
  by_cases hij : i = j
  · have ht : Continuous (fun p => (H p).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact continuous_finsetSum _ fun k _ => (hH.2.2 k k).continuous
    simp only [ite_eq_left hij]
    exact (hH.2.2 i i).continuous.sub (ht.div_const _)
  simp only [ite_eq_right hij]
  exact (hH.2.2 i j).continuous

private theorem step_le {a : ℝ} (ha : 0 < a) {x y : Site} (h : close x y) :
    ‖latticePoint a y - latticePoint a x‖ ≤ a := by
  apply (pi_norm_le_iff_of_nonneg ha.le).mpr
  intro k
  change |a * (y k : ℝ) - a * (x k : ℝ)| ≤ a
  rw [← mul_sub, abs_mul, abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le (by exact_mod_cast h k)

/-- Signed samples throughout each of the selected neighborhoods.
The lower density and the component are both independent of the mesh. -/
theorem shear_patch (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ (i j : Fin 3) (ε D : ℝ), 0 < ε ∧ 0 < D ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ s : Finset Site,
        D / a ^ 3 ≤ (s.card : ℝ) ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → apart x y) ∧
        ∀ x ∈ s, Stable (shearEntry H i j) ε a x := by
  obtain ⟨i, j, p, hp⟩ := entry_nonzero hs
  let f := shearEntry H i j
  have hfp : f p ≠ 0 := hp
  have hε : 0 < |f p| / 2 := half_pos (abs_pos.mpr hfp)
  obtain ⟨r, hr, hfr⟩ := Metric.continuous_iff.mp
    (show Continuous f from entry_continuous hH i j) p _ hε
  obtain ⟨D, hD, hpack⟩ := packing p (half_pos hr)
  refine ⟨i, j, |f p| / 2, D, hε, hD, ?_⟩
  filter_upwards [hpack, Ioo_mem_nhdsGT (half_pos hr)] with a hpack' ha
  obtain ⟨s, hcard, hsep, hball⟩ := hpack'
  refine ⟨s, hcard, hsep, ?_⟩
  intro x hx
  have hn (y : Site) (hy : close x y) :
      |f (latticePoint a y) - f p| < |f p| / 2 := by
    rw [← Real.dist_eq]
    apply hfr
    rw [dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (latticePoint a x) _).trans_lt ?_
    exact (add_lt_add ((step_le ha.1 hy).trans_lt ha.2) (hball x hx)).trans_eq
      (add_halves r)
  rcases lt_or_gt_of_ne hfp with hneg | hpos
  · right
    intro y hy
    have hh := (abs_lt.mp (hn y hy)).2
    change f (latticePoint a y) ≤ -(|f p| / 2)
    rw [abs_of_neg hneg] at hh ⊢
    linarith
  left
  intro y hy
  have hh := (abs_lt.mp (hn y hy)).1
  change |f p| / 2 ≤ f (latticePoint a y)
  rw [abs_of_pos hpos] at hh ⊢
  linarith

end StressTensor.IsingIII.Fluctuation
end
