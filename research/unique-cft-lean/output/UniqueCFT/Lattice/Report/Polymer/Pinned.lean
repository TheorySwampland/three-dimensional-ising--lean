module

public import UniqueCFT.Lattice.Report.Polymer.Root
public import UniqueCFT.Lattice.Report.ReverseDecay
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity

/-! Freeze only the outer three layers of hidden variables. Their
cost is controlled by the unperturbed polymer bound and their effect
on the center vanishes by the physical screening estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Set MeasureTheory Filter
open IsingI.Harnack (radius_triangle)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {W : Allowed P D}

theorem center (j : ℕ) : (0:Site) ∈ around 0 j :=
  mem_around.mpr (by rw [sub_self,latticeRadius_eq_zero.mpr rfl]; exact Nat.zero_le _)

theorem surrounded (j : ℕ) : around 0 j ⊆ around 0 (j+3) :=
  fun _ hx => mem_around.mpr ((mem_around.mp hx).trans (Nat.le_add_right _ _))

theorem buffer (j : ℕ) : ∀ i ∈ around 0 j, around i 3 ⊆ around 0 (j+3) := by
  intro i hi u hu
  exact mem_around.mpr ((radius_triangle u i 0).trans
    ((Nat.add_le_add (mem_around.mp hu) (mem_around.mp hi)).trans_eq (Nat.add_comm 3 j)))

def ratioCost (P : Protocol ν p) := budget * (radius^8 * (1/(P.menu.floor/2)))

theorem ratioCost_pos (P : Protocol ν p) : 0 < ratioCost P :=
  mul_pos (zero_lt_one.trans budget_gt) (mul_pos (pow_pos (zero_lt_one.trans radius_gt) _)
    (one_div_pos.mpr (half_pos P.menu.pos)))

theorem compare_mean {A : Type} [Fintype A] (p q : Law A) {f : A → ℝ} {C D : ℝ}
    (hc : 0 ≤ C) (hf : ∀ z, |f z| ≤ C) (h : (∑ z, |p.mass z - q.mass z|) ≤ D) :
    |p.mean f - q.mean f| ≤ D*C := by
  rw [Law.mean,Law.mean,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hc)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)

variable (H : Hidden W) (u : HiddenState H.State) (a : P.menu.A)

def pinned (j : ℕ) (x : Site → P.menu.A) : ℝ :=
  (H.kernel x (H.pins (around 0 j) u) (surrounded j (center j))
    (H.pins_free (center j) u)).mean (H.reportRatio a (x 0))

include u a in
theorem regular_unperturbed (j : ℕ) :
    Density.Regular (H.density (around 0 (j+3))) (around 0 j) radius budget := by
  let G : Empty → Gate P.menu.A H.State := Empty.elim
  have hl : Gate.Light G ∅ := by
    intro i
    simp only [Gate.touched,Finset.filter_empty,Finset.sum_empty]
    exact div_nonneg gap_pos.le (by norm_num)
  have hv : Gate.Valid G ∅ := fun _ hx => (Finset.notMem_empty _ hx).elim
  have hu := H.density_regular a u (buffer j) hl hv
  have he : Gate.active G ∅ = 1 := by
    funext x y
    simp [Gate.active]
  rw [he,mul_one] at hu
  exact hu

theorem pinned_controlled (j : ℕ) :
    Controlled radius (fun x => (pinned H u a j x : ℂ)) (ratioCost P) := by
  have hh := Density.observation_bound (regular_unperturbed H u a j) (center j)
    (fun b v => (H.reportRatio a b v : ℂ)) (one_div_pos.mpr (half_pos P.menu.pos)).le
    (fun b v => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact ratio_le W a b v.1) u
  simpa only [pinned,ratioCost,H.pinned_ratio a _ u (surrounded j) (center j)] using hh

theorem pinned_limit (x : Site → P.menu.A) :
    Tendsto (fun j => pinned H u a j x) atTop
      (𝓝 ((W.conditional 0 x).mass a / (W.conditional 0 x).mass (x 0))) := by
  have hv := (W.limit 0 (ExteriorBox.cube 0) x a).div (W.limit 0 (ExteriorBox.cube 0) x (x 0))
    ((W.conditional 0 x).positive (x 0)).ne'
  apply hv.congr_dist
  have ht := (Reach.budget_limit 0).mul_const (1/(P.menu.floor/2))
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) ht
  have he : H.Common (around 0 j) x x (fun _ => none) (H.pins (around 0 j) u) :=
    fun _ hi => ⟨rfl,(H.pins_free hi u).symm⟩
  have hh := H.tail (center j) (surrounded j (center j)) rfl (H.pins_free (center j) u)
    (Finset.Subset.refl _) (surrounded j) he
  have hm := compare_mean _ _ (f := H.reportRatio a (x 0))
    (one_div_pos.mpr (half_pos P.menu.pos)).le (fun v => ratio_le W a (x 0) v.1) hh
  rw [H.free_ratio] at hm
  rw [Real.dist_eq]
  exact hm

theorem ratio_controlled (W : Allowed P D) (a : P.menu.A) :
    Controlled radius (fun x =>
      (((W.conditional 0 x).mass a / (W.conditional 0 x).mass (x 0) : ℝ) : ℂ)) (ratioCost P) := by
  obtain ⟨H⟩ := exists_hidden W
  let u : HiddenState H.State :=
    fun i => ⟨fun _ => false,Classical.choice (H.coins i (fun _ => false)).nonempty⟩
  exact Controlled.limit (fun j x => (pinned H u a j x : ℂ)) (fun _ => ratioCost P)
    (pinned_controlled H u a) (fun x => (Complex.continuous_ofReal.tendsto _).comp
      (pinned_limit H u a x)) tendsto_const_nhds

end UniqueCFT.Report.Polymer
end
