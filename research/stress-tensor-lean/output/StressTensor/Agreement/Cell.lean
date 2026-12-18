module

public import StressTensor.Sampling
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Round

/-! Nearest-site cells in the joint configuration space. Half-open faces
select one permitted representative at ties. The cell volume supplies one
factor of a³ for the stress and one for each magnetic insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

abbrev Position (m : ℕ) := Point 2 × Config 2 m
abbrev Node (m : ℕ) := Site × (Fin m → Site)

variable {m : ℕ} {a : ℝ}

/-- Round every point independently. -/
def select (a : ℝ) (p : Position m) : Node m := (roundSite a p.1, sample p.2 a)

/-- Coordinates of the selected sites, in physical units. -/
def locate (a : ℝ) (r : Node m) : Position m :=
  (latticePoint a r.1, fun i => latticePoint a (r.2 i))

theorem locate_tendsto (p : Position m) :
    Tendsto (fun a => locate a (select a p)) (𝓝[>] 0) (𝓝 p) := by
  have h₁ := sample_tendsto (x := ![p.1]) (p := sample ![p.1]) (fun _ => nearest _) 0
  have h₂ := tendsto_pi_nhds.mpr (sample_tendsto (x := p.2) (p := sample p.2)
    (fun _ => nearest _))
  exact h₁.prodMk_nhds h₂

theorem locate_bound (ha : 0 < a) (p : Position m) :
    ‖locate a (select a p) - p‖ ≤ a / 2 := by
  have hn (x : Point 2) : ‖latticePoint a (roundSite a x) - x‖ ≤ a / 2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ a / 2)).mpr
    intro d
    exact nearest ![x] ha 0 d
  rw [Prod.norm_def]
  exact max_le (hn p.1) ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ a / 2)).mpr
    fun i => hn (p.2 i))

private def cell (a : ℝ) (z : Site) : Set (Point 2) :=
  Set.univ.pi fun i => Set.Ico (((z i : ℝ) - 1 / 2) * a) (((z i : ℝ) + 1 / 2) * a)

private theorem selected_iff (ha : 0 < a) (x : Point 2) (z : Site) :
    roundSite a x = z ↔ x ∈ cell a z := by
  simp only [roundSite, funext_iff, round_eq_iff, Set.mem_Ico, le_div_iff₀ ha,
    div_lt_iff₀ ha, cell, Set.mem_univ_pi]

private theorem cell_measurable (a : ℝ) (z : Site) : MeasurableSet (cell a z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem volume_cell (a : ℝ) (z : Site) :
    volume (cell a z) = ENNReal.ofReal a ^ 3 := by
  have he (t : ℝ) : (t + 1 / 2) * a - (t - 1 / 2) * a = a := by ring
  rw [cell, volume_pi_pi]
  simp only [Real.volume_Ico, he, Fin.prod_const]

private theorem fiber_eq (ha : 0 < a) (r : Node m) :
    {p : Position m | select a p = r} =
      cell a r.1 ×ˢ Set.univ.pi (fun i => cell a (r.2 i)) := by
  ext p
  simp only [Set.mem_ofPred_eq, select, Prod.ext_iff, sample,
    Set.mem_prod, Set.mem_univ_pi, ← selected_iff ha, funext_iff]

theorem fiber_measurable (ha : 0 < a) (r : Node m) :
    MeasurableSet {p : Position m | select a p = r} := by
  rw [fiber_eq ha]
  exact (cell_measurable a r.1).prod (MeasurableSet.univ_pi fun _ => cell_measurable _ _)

theorem volume_fiber (ha : 0 < a) (r : Node m) :
    volume {p : Position m | select a p = r} =
      ENNReal.ofReal a ^ 3 * (ENNReal.ofReal a ^ 3) ^ m := by
  rw [fiber_eq ha, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi]
  simp only [volume_cell, Fin.prod_const]

/-- Integration of a finitely supported table on the joint nearest-site
grid. Also returns its integrability, used for dominated convergence. -/
theorem integral_select (ha : 0 < a) (u : Node m → ℝ) (S : Finset (Node m))
    (hS : ∀ r ∉ S, u r = 0) :
    Integrable (fun p => u (select a p)) volume ∧
    (∫ p, u (select a p)) = ∑ r ∈ S, (a ^ 3 * (a ^ 3) ^ m) * u r := by
  classical
  let E (r : Node m) := {p : Position m | select a p = r}
  have hm (r) : MeasurableSet (E r) := fiber_measurable ha r
  have hv (r) : volume (E r) = ENNReal.ofReal a ^ 3 * (ENNReal.ofReal a ^ 3) ^ m :=
    volume_fiber ha r
  have hi (r) : Integrable ((E r).indicator (fun _ => u r)) volume :=
    (integrableOn_const (by rw [hv]; finiteness)).integrable_indicator (hm r)
  have he (p : Position m) : u (select a p) =
      ∑ r ∈ S, (E r).indicator (fun _ => u r) p := by
    rw [Finset.sum_eq_single (select a p)]
    · rw [Set.indicator_of_mem (show p ∈ E (select a p) from rfl)]
    · intro r _ h
      exact Set.indicator_of_notMem (show p ∉ E r from Ne.symm h) _
    · intro hp
      rw [hS _ hp]
      simp
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun r _ => hi r), ?_⟩
  rw [integral_finsetSum S (fun r _ => hi r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_indicator_const _ (hm r), Measure.real, hv, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le]

end StressTensor.Agreement
end
