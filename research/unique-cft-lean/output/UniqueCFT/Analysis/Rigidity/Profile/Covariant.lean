module

public import UniqueCFT.Analysis.Rigidity.Profile.Annulus

/-! Transfer an exact action on the lattice through a radial scheme.
First use all refinements of one grid point, where no rounding error
occurs. Continuity away from zero then extends the identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Set
open scoped Topology

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid ι → V}

theorem normalized_action (ρ : Grid ι → Grid ι) (S : V → V)
    (hC : ∀ v, C (S v) = S (C v)) (hf : ∀ z, f (ρ z) = S (f z)) (n : ℕ) (z : Grid ι) :
    normalized C f n (ρ z) = S (normalized C f n z) := by
  induction n with
  | zero => simpa only [normalized,pow_zero,one_apply_eq_self] using hf z
  | succ n ih =>
    apply C.injective
    rw [normalized_next,hC,normalized_next,ih]

variable [Fintype ι] [DecidableEq ι] [CompleteSpace V]

theorem Scheme.covariant (h : Scheme b (radial ι) C f)
    (ρ : Grid ι → Grid ι) (R : Point ι → Point ι) (S : V → V)
    (hρ : ∀ (m : ℕ) z, ρ (m • z) = m • ρ z)
    (hs : ∀ n z, R (site b n z) = site b n (ρ z))
    (hR : Continuous R) (h₀ : ∀ x, x ≠ 0 → R x ≠ 0) (hS : Continuous S)
    (hC : ∀ v, C (S v) = S (C v)) (hf : ∀ z, f (ρ z) = S (f z))
    {x : Point ι} (hx : x ≠ 0) :
    kernel b C f (R x) = S (kernel b C f x) := by
  have hn (y : Point ι) (hy : y ≠ 0) : y ∈ (radial ι).region := norm_pos_iff.mpr hy
  have hc (y : Point ι) (hy : y ≠ 0) : ContinuousAt (kernel b C f) y :=
    h.smooth.continuousOn.continuousAt ((radial ι).region_open.mem_nhds (hn y hy))
  have ht : Tendsto (fun n => site b n (cell b n x)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => site_cell_dist h.base n x) (mesh_zero h.base))
  apply tendsto_nhds_unique ((hc _ (h₀ x hx)).tendsto.comp ((hR.tendsto x).comp ht))
  refine ((hS.tendsto _).comp ((hc _ hx).tendsto.comp ht)).congr' ?_
  filter_upwards [ht.eventually (eventually_ne_nhds hx)] with n hy
  let z := cell b n x
  have hx' := h.limit (hn (site b n z) hy)
  have hy' := h.limit (hn _ (h₀ (site b n z) hy))
  rw [hs] at hy'
  have hl : Tendsto (fun m : ℕ => n + m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id
  change S (kernel b C f (site b n z)) = kernel b C f (R (site b n z))
  rw [hs]
  apply tendsto_nhds_unique ((hS.tendsto _).comp (hx'.comp hl))
  refine (hy'.comp hl).congr fun m => ?_
  simp only [Function.comp_apply,cell_refine h.base,← hρ,normalized_action ρ S hC hf]

end UniqueCFT.Rigidity.Profile
end
