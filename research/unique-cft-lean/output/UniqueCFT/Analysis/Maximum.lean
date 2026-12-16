module

public import UniqueCFT.Analysis.Newton
import Mathlib.Analysis.Calculus.DerivativeTest

/-! A weak maximum principle in three coordinates, valid on arbitrary
compact sets. No regularity of the boundary is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation Filter Set
open scoped Topology

variable {u : Point 2 → ℝ} {x : Point 2}

private theorem second_deriv_nonpos {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousAt f a) (hm : IsLocalMax f a) : deriv (deriv f) a ≤ 0 := by
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have hh : f =ᶠ[𝓝 a] fun _ => f a := by
    have h₁ : ∀ᶠ b in 𝓝 a, f b ≤ f a := hm
    have h₂ : ∀ᶠ b in 𝓝 a, f a ≤ f b := hn
    filter_upwards [h₁, h₂] with b hb hb'
    exact le_antisymm hb hb'
  rw [hh.deriv.deriv_eq] at h
  simp at h

private theorem line_hasDerivAt (e : Point 2) {t : ℝ}
    (hu : DifferentiableAt ℝ u (x + t • e)) :
    HasDerivAt (fun s : ℝ => u (x + s • e)) (fderiv ℝ u (x + t • e) e) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
  exact hu.hasFDerivAt.comp_hasDerivAt t hl

/-- Each pure second derivative at a local maximum is nonpositive. -/
theorem second_partial_nonpos_of_local_max (hu : ContDiffAt ℝ 2 u x)
    (hm : IsLocalMax u x) (e : Point 2) :
    fderiv ℝ (fun y => fderiv ℝ u y e) x e ≤ 0 := by
  let ℓ := fun s : ℝ => x + s • e
  have he : ℓ 0 = x := by simp [ℓ]
  have hl : ContinuousAt ℓ 0 := by unfold ℓ; fun_prop
  have ht : Tendsto ℓ (𝓝 0) (𝓝 x) := he ▸ hl.tendsto
  have hd : deriv (u ∘ ℓ) =ᶠ[𝓝 0] (fun t => fderiv ℝ u (ℓ t) e) := by
    filter_upwards [ht.eventually (hu.eventually (by simp))] with t h
    exact (line_hasDerivAt (x := x) (t := t) e (h.differentiableAt (by norm_num))).deriv
  have hf := second_deriv_nonpos (hu.continuousAt.comp_of_eq hl he)
    ((show IsLocalMax u (ℓ 0) by rwa [he]).comp_continuous hl)
  rw [hd.deriv_eq] at hf
  have hdiff : DifferentiableAt ℝ (fun y => fderiv ℝ u y e) (x + (0 : ℝ) • e) := by
    simpa using differentiableAt_direction hu e
  rw [(line_hasDerivAt (x := x) (t := 0) e hdiff).deriv] at hf
  simpa only [zero_smul, add_zero] using hf

theorem laplacian3_nonpos_of_local_max (hu : ContDiffAt ℝ 2 u x)
    (hm : IsLocalMax u x) : laplacian3 u x ≤ 0 :=
  Finset.sum_nonpos fun _ _ => second_partial_nonpos_of_local_max hu hm _

private def quadratic (p : Point 2) : ℝ := ∑ j : Fin 3, (p j - (0 : Point 2) j) ^ 2

private theorem quadratic_smooth (p : Point 2) : ContDiffAt ℝ 2 quadratic p := by
  unfold quadratic
  fun_prop

private theorem laplacian3_quadratic (p : Point 2) : laplacian3 quadratic p = 6 := by
  unfold laplacian3 quadratic
  simp_rw [partial_sq_dist]
  have h (i : Fin 3) :
      fderiv ℝ (fun z : Point 2 => 2 * (z i - (0 : Point 2) i)) p (Pi.single i 1) = 2 := by
    rw [(((hasFDerivAt_apply (𝕜 := ℝ) i p).sub_const ((0 : Point 2) i)).const_mul 2).fderiv]
    simp
  simp_rw [h]
  norm_num

/-- A function with nonnegative Laplacian on the interior and continuous up
to the boundary cannot exceed its boundary bound. -/
theorem maximum_principle3 {S : Set (Point 2)} (hs : IsCompact S)
    (hc : ContinuousOn u S)
    (hu : ∀ y ∈ interior S, ContDiffAt ℝ 2 u y ∧ 0 ≤ laplacian3 u y)
    {b : ℝ} (hb : ∀ y ∈ S, y ∉ interior S → u y ≤ b)
    (hx : x ∈ S) : u x ≤ b := by
  obtain ⟨B,hB⟩ := hs.bddAbove_image (f := quadratic)
    (fun p _ => (quadratic_smooth p).continuousAt.continuousWithinAt)
  have perturbed (ε : ℝ) (hε : 0 < ε) : u x + ε * quadratic x ≤ b + ε * B := by
    let v := fun p => u p + ε * quadratic p
    have hvc : ContinuousOn v S := hc.add (continuousOn_const.mul
      (fun p _ => (quadratic_smooth p).continuousAt.continuousWithinAt))
    obtain ⟨y, hy, hmax⟩ := hs.exists_isMaxOn ⟨x, hx⟩ hvc
    have hbd : y ∉ interior S := by
      intro hi
      obtain ⟨hd, hl⟩ := hu y hi
      have hqd := (contDiffAt_const (c := ε)).mul (quadratic_smooth y)
      have hle := laplacian3_nonpos_of_local_max (hd.add hqd)
        (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hi))
      rw [laplacian3_add hd hqd, laplacian3_const_mul ε (quadratic_smooth y),
        laplacian3_quadratic] at hle
      linarith
    exact (hmax hx).trans (add_le_add (hb y hy hbd)
      (mul_le_mul_of_nonneg_left (hB (mem_image_of_mem quadratic hy)) hε.le))
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_mul, add_zero] using le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := u x)).add (ht.mul_const (quadratic x)))
    ((tendsto_const_nhds (x := b)).add (ht.mul_const B))
    (eventually_mem_nhdsWithin.mono fun ε hε => perturbed ε hε)

end UniqueCFT
end
