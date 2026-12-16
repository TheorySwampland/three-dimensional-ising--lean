module

public import UniqueCFT.Analysis.Rigidity.Ward.Regulated
public import UniqueCFT.Analysis.Rigidity.Ward.VectorField
public import UniqueCFT.Analysis.Rigidity.Profile.Normal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! With well separated centres, all moving cutoffs and all their
first derivatives vanish in a neighborhood of each collision.
Thus the products with the kernel are globally regular there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Filter
open Profile (Config place extend exterior Cutoff separation)
open scoped Topology

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ ζ : Position → ℝ} {r s ε S : ℝ} {x : Config ι} {z : Position}
    {K : Kernel (Option ι) E V}

def clear (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] (r ε : ℝ) : Set (Config ι) :=
  {x | (r+1)*ε < (separation ι).val x}

theorem clear_open (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] (r ε : ℝ) :
    IsOpen (clear ι r ε) := isOpen_lt continuous_const (separation ι).continuous

def RegularKernel (K : Kernel (Option ι) E V) : Prop :=
  ∀ u, ContDiffOn ℝ 1 (fun y => K y u) (separation (Option ι)).region

omit [DecidableEq ι] [Nontrivial ι] in
theorem exterior_joint (hχ : Cutoff χ r) (ε : ℝ) :
    ContDiff ℝ 1 (fun p : Config ι × Position => exterior χ p.1 ε p.2) := by
  unfold exterior
  refine contDiff_const.sub (.sum fun i _ => (hχ.smooth.of_le (by simp)).comp ?_)
  exact (contDiff_const (c := ε⁻¹)).smul (contDiff_snd.sub ((Profile.placeL ι i).contDiff.comp contDiff_fst))

theorem gap_of_normal (hχ : Cutoff χ r) (he : 0 < ε) (hx : x ∈ clear ι r ε)
    (i : ι) (hd : fderiv ℝ χ (ε⁻¹ • (z-place x i)) ≠ 0) :
    ε ≤ (separation (Option ι)).val (extend x z) ∧ ‖z‖ ≤ ‖x‖+r*ε := by
  have hi : ε < ‖z-place x i‖ := lt_of_not_ge fun h => hd (hχ.normal_inside_scaled he h)
  have hu : ‖z-place x i‖ ≤ r*ε := by
    refine le_of_not_gt fun h => hd (hχ.normal_outside ?_)
    rwa [norm_smul_of_nonneg (by positivity),lt_inv_mul_iff₀ he,mul_comm ε]
  change (r+1)*ε < (separation ι).val x at hx
  refine ⟨Profile.separation_extend_iff.mpr ⟨?_,?_⟩,?_⟩
  · have hr := hχ.radius
    nlinarith
  · intro j
    by_cases hj : j = i
    · rw [hj,dist_eq_norm]
      exact hi.le
    have ha := Profile.le_separation_iff.mp hx.le i j (Ne.symm hj)
    have hb := dist_triangle (place x i) z (place x j)
    rw [dist_comm (place x i) z,dist_eq_norm z (place x i)] at hb
    linarith
  linarith only [norm_le_norm_sub_add z (place x i),Profile.place_norm_le x i,hu]

theorem integrand_at (hK : RegularKernel K) (hχ : Cutoff χ r) (he : 0 < ε)
    (hx : x ∈ clear ι r ε) (w : E) (v : ι → E) (z : Position) :
    ContDiffAt ℝ 1 (fun p : Config ι × Position => integrand χ ε K w p.1 v p.2) (x,z) := by
  let δ := separation (Option ι)
  by_cases hz : ε ≤ δ.val (extend x z)
  · have hu : extend x z ∈ δ.region := he.trans_le hz
    have hc := (hK (extendSlots v w)).contDiffAt (δ.region_open.mem_nhds hu)
    exact (exterior_joint (ι := ι) hχ ε).contDiffAt.smul
      (hc.comp (x,z) (Profile.extendL ι).contDiff.contDiffAt)
  have hc : Continuous (fun p : Config ι × Position => δ.val (extend p.1 p.2)) :=
    δ.continuous.comp (Profile.extendL ι).continuous
  have hm : ∀ᶠ p : Config ι × Position in 𝓝 (x,z), p.1 ∈ clear ι r ε :=
    continuous_fst.continuousAt.eventually ((clear_open _ _ _).mem_nhds hx)
  refine (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq ?_
  filter_upwards [hm,hc.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hz))] with p hp hp'
  have hs : exterior χ p.1 ε p.2 = 0 := not_ne_iff.mp fun h =>
    (not_le_of_gt hp') (hχ.exterior_dist he (le_of_lt hp) h)
  rw [integrand,hs,zero_smul]

theorem integrand_smooth (hK : RegularKernel K) (hχ : Cutoff χ r) (he : 0 < ε)
    (hx : x ∈ clear ι r ε) (w : E) (v : ι → E) :
    ContDiff ℝ 1 (integrand χ ε K w x v) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  exact (integrand_at hK hχ he hx w v z).comp z
    (show ContDiffAt ℝ 1 (fun y => (x,y)) z by fun_prop)

theorem clipped_at (hK : RegularKernel K) (hχ : Cutoff χ r) (hζ : Cutoff ζ s)
    (he : 0 < ε) (hx : x ∈ clear ι r ε) (w : E) (v : ι → E) (S : ℝ) (z : Position) :
    ContDiffAt ℝ 1 (fun p : Config ι × Position => clipped χ ζ ε S K w p.1 v p.2) (x,z) :=
  (((hζ.smooth.of_le (by simp)).comp (show ContDiff ℝ 1
    (fun p : Config ι × Position => S⁻¹ • p.2) by fun_prop)).contDiffAt).smul
      (integrand_at hK hχ he hx w v z)

end UniqueCFT.Rigidity.Ward
end
