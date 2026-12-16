module

public import UniqueCFT.Lattice.Report.Projection.Change
public import Mathlib.Analysis.Normed.Group.Tannery
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Uniform convergence of translated derivatives in growing boxes.
The majorant is imposed only on the summands actually retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology

theorem uniform_box_sum {α : Type*} {s : Set α} {f : ℕ → α → Site → ℝ} {g : α → Site → ℝ}
    {b : Site → ℝ} (hb : Summable b)
    (hf : ∀ n, ∀ z ∈ s, ∀ j ∈ box n, |f n z j| ≤ b j)
    (hg : ∀ j, TendstoUniformlyOn (fun n z => f n z j) (fun z => g z j) atTop s) :
    TendstoUniformlyOn (fun n z => ∑ j ∈ box n, f n z j) (fun z => ∑' j, g z j) atTop s := by
  have he (j : Site) : ∀ᶠ n : ℕ in atTop, j ∈ box n :=
    (eventually_ge_atTop (latticeRadius j)).mono fun _ hn => mem_box_iff_latticeRadius_le.mpr hn
  have hG (z : α) (hz : z ∈ s) (j) : |g z j| ≤ b j :=
    le_of_tendsto ((hg j).tendsto_at hz).abs ((he j).mono fun n hn => hf n z hz j hn)
  let F (n : ℕ) (z : α) (j : Site) := if j ∈ box n then f n z j else 0
  let E (p : ℕ × α) (j : Site) := g p.2 j - F p.1 p.2 j
  let l := (atTop : Filter ℕ) ×ˢ 𝓟 s
  have ht (j) : Tendsto (fun p => E p j) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    unfold l
    rw [eventually_prod_principal_iff]
    filter_upwards [he j,Metric.tendstoUniformlyOn_iff.mp (hg j) ε hε] with n hn hh z hz
    simpa only [E,F,ite_eq_left hn,Real.dist_eq,sub_zero] using hh z hz
  have hm : ∀ᶠ p in l, ∀ j, ‖E p j‖ ≤ b j + b j := by
    unfold l
    rw [eventually_prod_principal_iff]
    refine .of_forall fun n z hz j => ?_
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add (hG z hz j) ?_)
    by_cases hj : j ∈ box n
    · simpa only [F,ite_eq_left hj] using hf n z hz j hj
    simpa only [F,ite_eq_right hj,abs_zero] using (abs_nonneg _).trans (hG z hz j)
  have hh := tendsto_tsum_of_dominated_convergence (f := E) (g := fun _ => 0) (hb.add hb) ht hm
  rw [tsum_zero] at hh
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hu := Metric.tendsto_nhds.mp hh ε hε
  unfold l at hu
  rw [eventually_prod_principal_iff] at hu
  filter_upwards [hu] with n h z hz
  have hg' : Summable (g z) := Summable.of_norm_bounded hb fun j =>
    (Real.norm_eq_abs _).trans_le (hG z hz j)
  have hF (j) (hj : j ∉ box n) : F n z j = 0 := ite_eq_right hj
  have hf' : Summable (F n z) := summable_of_ne_finset_zero hF
  have hsum : ∑' j, E (n,z) j = (∑' j, g z j) - ∑ j ∈ box n, f n z j := by
    rw [show E (n,z) = (fun j => g z j - F n z j) from rfl,hg'.tsum_sub hf',tsum_eq_sum hF]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun j hj => ite_eq_left hj)
  have hr := h z hz
  rw [hsum,Real.dist_eq,sub_zero] at hr
  exact (Real.dist_eq _ _).trans_lt hr

end UniqueCFT.Report.Lift
end
