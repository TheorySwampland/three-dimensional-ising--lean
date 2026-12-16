module

public import UniqueCFT.Analysis.Rigidity.Ward.FluxSupport
public import UniqueCFT.Analysis.Rigidity.Ward.DriveAt
import Mathlib.Tactic.Abel

/-! Simultaneous motion of the old and new points. Even if the new
point collides exactly with an old one the weighted Ward equation
holds, since all factors exposed by differentiation vanish locally. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Filter
open Profile (Config place extend exterior Cutoff separation)
open scoped Topology

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : Position → ℝ} {r ε : ℝ} {x : Config ι}
    {D : E →L[ℝ] E} {w : E} {K : Kernel (Option ι) E V}

theorem integrand_motion (Y : Velocity) (hk : WardLaw D K)
    (hl : ∀ y ∈ (separation (Option ι)).region, Slots K y)
    (hχ : Cutoff χ r) (he : 0 < ε) (hw : D w = 0) (hx : x ∈ clear ι r ε)
    (v : ι → E) (z : Position) :
    HasDerivAt (fun t : ℝ => integrand χ ε K w (x+t • Y.motion x) v (z+t • Y.field z))
      (driveAt Y D x (fun u => integrand χ ε K w x u z) v -
        (3*Y.scale z) • integrand χ ε K w x v z - ∑ i, fluxTerm Y χ ε K w x v i z) 0 := by
  let δ := separation (Option ι)
  by_cases hz : ε ≤ δ.val (extend x z)
  · have hu : extend x z ∈ δ.region := he.trans_le hz
    have hq := hk (extend x z) hu Y (extendSlots v w)
    have hm (t : ℝ) : extend x z + t • Y.motion (extend x z) =
        extend (x+t • Y.motion x) (z+t • Y.field z) := by
      rw [Y.extend_motion]
      funext j
      rcases j with ⟨_|i,k⟩ <;> rfl
    simp_rw [hm] at hq
    rw [drive_extend Y (hl _ hu) hw] at hq
    have h₁ := (hχ.exterior_deriv x (Y.motion x) z (Y.field z) ε).smul hq
    simp only [Velocity.place_motion,zero_smul,add_zero,smul_sub,neg_smul,Finset.sum_smul] at h₁
    unfold integrand fluxTerm
    rw [driveAt_smul,smul_comm (3*Y.scale z),sub_eq_add_neg]
    simpa only [smul_sub] using! h₁
  have h₀ : exterior χ x ε z = 0 := not_ne_iff.mp fun h =>
    hz (hχ.exterior_dist he (le_of_lt hx) h)
  have ht (i) : fluxTerm Y χ ε K w x v i z = 0 :=
    fluxTerm_zero Y hχ he hx K w v i z fun h => hz h.1
  simp only [integrand,driveAt,h₀,zero_smul,smul_zero,sub_zero,Finset.sum_const_zero,ht]
  refine (hasDerivAt_const (0:ℝ) (0:V)).congr_of_eventuallyEq ?_
  have hc : Continuous (fun t : ℝ => x+t • Y.motion x) := by fun_prop
  have hd : Continuous (fun t : ℝ => δ.val (extend (x+t • Y.motion x) (z+t • Y.field z))) :=
    δ.continuous.comp ((Profile.extendL ι).continuous.comp
      (hc.prodMk (show Continuous (fun t : ℝ => z+t • Y.field z) by fun_prop)))
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, x+t • Y.motion x ∈ clear ι r ε :=
    hc.continuousAt.eventually ((clear_open _ _ _).mem_nhds (by simpa using hx))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, δ.val (extend (x+t • Y.motion x) (z+t • Y.field z)) < ε :=
    hd.continuousAt.eventually (gt_mem_nhds (by simpa using lt_of_not_ge hz))
  filter_upwards [h₁,h₂] with t ha hb
  have hf : exterior χ (x+t • Y.motion x) ε (z+t • Y.field z) = 0 :=
    not_ne_iff.mp fun h => hb.not_ge (hχ.exterior_dist he (le_of_lt ha) h)
  rw [hf,zero_smul]

end UniqueCFT.Rigidity.Ward
end
