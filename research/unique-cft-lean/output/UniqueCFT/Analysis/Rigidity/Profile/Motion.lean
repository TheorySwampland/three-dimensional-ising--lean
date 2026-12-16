module

public import UniqueCFT.Analysis.Rigidity.Profile.Translation
import Mathlib.Tactic.Positivity

/-! A lattice motion can preserve a table only modulo a rapidly
decaying error. On each separated configuration this error vanishes
after the full operator normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped Topology

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {δ : Gap ι} {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid ι → V} {x : Point ι}

theorem normalized_gap_zero (C : V ≃L[ℝ] V) (hb : 2 ≤ b)
    (hf : ∃ Q, ∀ p, Control δ Q p f) (hx : x ∈ δ.region) :
    Tendsto (fun n => normalized C f n (cell b n x)) atTop (𝓝 0) := by
  obtain ⟨r,a,M,hr,ha,hM,hw⟩ := δ.window hb hx
  obtain ⟨Q,hQ⟩ := hf
  let T := C.symm.toContinuousLinearMap
  obtain ⟨p,hp⟩ := order_exists hb (by norm_num : (0:ℝ) < 1/2) ‖T‖ Q
  have he : Estimate b (normalized C f) x r (1/2) :=
    (hQ p).estimate hb ha hM hw zero_le_one (norm_nonneg T)
      (fun n z => by rw [one_mul]; exact norm_power T n (f z)) hp
  obtain ⟨K,_,hk⟩ := he
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul K
  rw [mul_zero] at hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [hk,(mesh_zero hb).eventually (gt_mem_nhds hr)] with n hn ht
  exact hn _ ((site_cell_dist hb n x).trans_lt ht)

variable [DecidableEq ι] [CompleteSpace V]

theorem Scheme.motion (h : Scheme b δ C f) (ρ : Grid ι → Grid ι)
    (R : Point ι → Point ι) (hs : ∀ n z, R (site b n z) = site b n (ρ z))
    (hR : Continuous R) (hx : x ∈ δ.region) (hy : R x ∈ δ.region)
    (hf : ∃ Q, ∀ p, Control δ Q p (fun z => f (ρ z) - f z)) :
    kernel b C f (R x) = kernel b C f x := by
  have hu : Tendsto (fun n => site b n (ρ (cell b n x))) atTop (𝓝 (R x)) :=
    ((hR.tendsto x).comp (site_tendsto h.base x)).congr fun n => hs _ _
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ((h.moving hy hu).sub (h.limit hx))
    ((normalized_gap_zero C h.base hf hx).congr fun n => ?_)
  simp only [normalized,map_sub]

variable {κ : Type*}

def moveAll {E : Type*} (R : (Fin 3 → E) → Fin 3 → E)
    (x : κ × Fin 3 → E) : κ × Fin 3 → E :=
  fun i => R (fun j => x (i.1,j)) i.2

theorem moveAll_place (R : Vector → Vector) (y : Config κ) (i : κ) :
    place (moveAll R y) i = R (place y i) := rfl

theorem moveAll_continuous {R : Vector → Vector} (hR : Continuous R) :
    Continuous (moveAll (κ := κ) R) :=
  continuous_pi fun i => (continuous_apply i.2).comp
    (hR.comp (continuous_place i.1))

theorem moveAll_site (ρ : Grid (Fin 3) → Grid (Fin 3)) (R : Vector → Vector)
    (hs : ∀ n z, R (site b n z) = site b n (ρ z)) (n : ℕ) (z : Grid (κ × Fin 3)) :
    moveAll R (site b n z) = site b n (moveAll ρ z) :=
  funext fun i => congrFun (hs n (fun j => z (i.1,j))) i.2

theorem moveAll_region [Fintype κ] [DecidableEq κ] [Nontrivial κ] {R : Vector → Vector}
    (hR : Function.Injective R) {y : Config κ} (hy : y ∈ (separation κ).region) :
    moveAll R y ∈ (separation κ).region := by
  obtain ⟨i,j,hij,h⟩ := least_eq (moveAll R y)
  change 0 < least _
  rw [h,moveAll_place,moveAll_place]
  exact dist_pos.mpr (hR.ne (dist_pos.mp (lt_of_lt_of_le hy
    (le_separation_iff.mp le_rfl i j hij))))

end UniqueCFT.Rigidity.Profile
end
