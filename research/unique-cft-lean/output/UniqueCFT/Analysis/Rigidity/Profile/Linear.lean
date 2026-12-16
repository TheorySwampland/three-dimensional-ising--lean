module

public import UniqueCFT.Analysis.Rigidity.Profile.Line
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Subtract a candidate linear map at each physical corner. Uniform
control of the resulting lattice slopes gives differentiability of the
limit without requiring differentiable interpolants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Metric Asymptotics
open scoped Topology

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Data ι V} {f : Point ι → V} {b : ℕ} {x : Point ι}

def coordinate (i : ι) : V →L[ℝ] Point ι →L[ℝ] V :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Point ι) V (ContinuousLinearMap.proj i)

def gradient (d : ι → V) : Point ι →L[ℝ] V := ∑ i, coordinate i (d i)

def reduced (b : ℕ) (g : Data ι V) (A : Point ι →L[ℝ] V) : Data ι V :=
  fun n z => g n z - A (site b n z)

theorem site_tendsto (hb : 2 ≤ b) (x : Point ι) :
    Tendsto (fun n => site b n (cell b n x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => site_cell_dist hb n x) (mesh_zero hb)

variable [DecidableEq ι]

def axis (i : ι) : Point ι := fun j => if j = i then 1 else 0

theorem gradient_axis (d : ι → V) (i : ι) : gradient d (axis i) = d i := by
  rw [gradient,sum_apply]
  change (∑ j, axis i j • d j) = _
  simp [axis,ite_smul]

omit [Fintype ι] in
theorem site_move (hb : 2 ≤ b) (n : ℕ) (z : Grid ι) (i : ι) :
    (b:ℝ)^n • (site b n (z+step i) - site b n z) = axis i := by
  funext j
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,site,Pi.add_apply,Int.cast_add,←sub_div,
    add_sub_cancel_left,mul_div_cancel₀ _ (pow_ne_zero _ (base_pos hb).ne')]
  simp [step,axis,apply_ite]

omit [Fintype ι] in
theorem slope_reduced (hb : 2 ≤ b) (g : Data ι V) (A : Point ι →L[ℝ] V) (i : ι)
    (n : ℕ) (x : Point ι) :
    read b (slope b (reduced b g A) i) n x = read b (slope b g i) n x - A (axis i) := by
  unfold read slope reduced
  rw [sub_sub_sub_comm,smul_sub,←map_sub,←map_smul,site_move hb]

theorem derivative (hb : 2 ≤ b) {A : Point ι →L[ℝ] V}
    (hf : ∀ᶠ z in 𝓝 x, Tendsto (fun n => read b g n z) atTop (𝓝 (f z)))
    (hd : ∀ i, Tendsto (fun z : ℕ × Point ι => read b (slope b g i) z.1 z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (A (axis i)))) : HasFDerivAt f A x := by
  apply HasFDerivAt.of_isLittleO
  refine isLittleO_iff.mpr fun ε he => ?_
  let c := ε/(2*(Fintype.card ι:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  have hu : 2*(Fintype.card ι:ℝ)*c ≤ ε := by
    have hm : (2*(Fintype.card ι:ℝ)+1)*c = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [hm,hc]
  have hr : ∀ᶠ z in 𝓝 x, Tendsto (fun n => read b (reduced b g A) n z)
      atTop (𝓝 (f z - A z)) := hf.mono fun z hz =>
    hz.sub (A.continuous.continuousAt.tendsto.comp (site_tendsto hb z))
  have ha : ∀ᶠ z in atTop ×ˢ 𝓝 x, ∀ i, ‖read b (slope b (reduced b g A) i) z.1 z.2‖ ≤ c := by
    rw [eventually_all]
    intro i
    filter_upwards [Metric.tendsto_nhds.mp (hd i) c hc] with z hz
    rw [slope_reduced hb,←dist_eq_norm]
    exact hz.le
  filter_upwards [local_line hb hc.le hr ha] with y hy
  simp only [map_sub]
  rw [sub_sub_sub_comm,←dist_eq_norm y x]
  exact hy.trans (mul_le_mul_of_nonneg_right hu dist_nonneg)

end UniqueCFT.Rigidity.Profile
end
