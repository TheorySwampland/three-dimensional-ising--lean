module

public import UniqueCFT.Analysis.Rigidity.Profile.Covariant
import Mathlib.Tactic.Positivity

/-! Any discrepancy decreasing faster than every power in the
separation disappears after the geometric change of coordinates.
Exact covariance of the limiting kernel only needs the corresponding
lattice relation modulo such an error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Set
open scoped Topology

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid ι → V}

theorem normalized_zero (C : V ≃L[ℝ] V) (hb : 2 ≤ b)
    (hf : ∃ Q, ∀ p, Control (radial ι) Q p f) {x : Point ι} (hx : x ≠ 0) :
    Tendsto (fun n => normalized C f n (cell b n x)) atTop (𝓝 0) := by
  obtain ⟨r,a,M,hr,ha,hM,hw⟩ := (radial ι).window hb (x := x) (norm_pos_iff.mpr hx)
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

theorem Scheme.covariant_mod (h : Scheme b (radial ι) C f)
    (ρ : Grid ι → Grid ι) (R : Point ι → Point ι) (S T : V →L[ℝ] V)
    (hρ : ∀ (m : ℕ) z, ρ (m • z) = m • ρ z)
    (hs : ∀ n z, R (site b n z) = site b n (ρ z))
    (hR : Continuous R) (h₀ : ∀ x, x ≠ 0 → R x ≠ 0)
    (hS : ∀ v, C (S v) = S (C v)) (hT : ∀ v, C (T v) = T (C v))
    (hf : ∃ Q, ∀ p, Control (radial ι) Q p (fun z => S (f (ρ z)) - T (f z)))
    {x : Point ι} (hx : x ≠ 0) :
    S (kernel b C f (R x)) = T (kernel b C f x) := by
  let e (z : Grid ι) := S (f (ρ z)) - T (f z)
  have he (n : ℕ) (z : Grid ι) : normalized C e n z =
      S (normalized C f n (ρ z)) - T (normalized C f n z) := by
    induction n with
    | zero => simp only [normalized,pow_zero,one_apply_eq_self,e]
    | succ n ih =>
      apply C.injective
      rw [normalized_next,map_sub,hS,hT,normalized_next,normalized_next,ih]
  have hn (y : Point ι) (hy : y ≠ 0) : y ∈ (radial ι).region := norm_pos_iff.mpr hy
  have hc (y : Point ι) (hy : y ≠ 0) : ContinuousAt (kernel b C f) y :=
    h.smooth.continuousOn.continuousAt ((radial ι).region_open.mem_nhds (hn y hy))
  have ht : Tendsto (fun n => site b n (cell b n x)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => site_cell_dist h.base n x) (mesh_zero h.base))
  apply tendsto_nhds_unique ((S.continuous.tendsto _).comp
    ((hc _ (h₀ x hx)).tendsto.comp ((hR.tendsto x).comp ht)))
  refine ((T.continuous.tendsto _).comp ((hc _ hx).tendsto.comp ht)).congr' ?_
  filter_upwards [ht.eventually (eventually_ne_nhds hx)] with n hy
  let z := cell b n x
  have hx' := h.limit (hn (site b n z) hy)
  have hy' := h.limit (hn _ (h₀ (site b n z) hy))
  have hz := normalized_zero C h.base hf (x := site b n z) hy
  rw [hs] at hy'
  have hl : Tendsto (fun m : ℕ => n + m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id
  change T (kernel b C f (site b n z)) = S (kernel b C f (R (site b n z)))
  rw [hs]
  symm
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((((S.continuous.tendsto _).comp hy').sub
    ((T.continuous.tendsto _).comp hx')).comp hl)
  refine (hz.comp hl).congr fun m => ?_
  change normalized C e (n+m) (cell b (n+m) (site b n z)) = _
  simp only [Function.comp_apply,he,cell_refine h.base,hρ]

end UniqueCFT.Rigidity.Profile
end
