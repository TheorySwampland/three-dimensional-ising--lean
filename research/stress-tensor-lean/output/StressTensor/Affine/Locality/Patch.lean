module

public import StressTensor.Affine.Locality.Assemble
public import StressTensor.Affine.Collision.Main
public import StressTensor.Affine.Norm.Patch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform single-patch bounds. The patch size is fixed before the
velocity bound is chosen, so a smooth partition can be subordinated to
it. All three coordinate directions use the very same two reports. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Coupling (common lower experiment)

variable {ν : CriticalState} {D : Finset Site} {q q' : Setting D} {s : ℕ} {o : Site}
    {α d H l N C : ℝ} {u : Site → Point 2}

structure Small (o : Site) (s : ℕ) (l H : ℝ) (u : Site → Point 2) : Prop where
  value : ∀ i j, |u i j| ≤ H * s
  lip : ∀ i i' j, |u i j - u i' j| ≤ H * latticeRadius (i-i')
  zero : ∀ i, l * s / 2 ≤ latticeRadius (i-o) → u i = 0

structure Patch (ν : CriticalState) (s : ℕ) (α d l H N C : ℝ) : Prop where
  single : ∀ {D : Finset Site} (q : Setting D), Allowed ν s d q →
    ∀ (o : Site) (u : Site → Point 2), Small o s l H u →
    L2Bound (Local.reportLaw (prior ν D) (fun ω => select q.mask (signal D q.b ω) 0))
      (score ν D q.b u 0) C
  pair : ∀ {D : Finset Site} (q q' : Setting D), Allowed ν s d q → Allowed ν s d q' →
    ∀ (T : Finset Site) (p o : Site) (m : ℕ), 2*s ≤ m → Match q q' T → Band o p m T →
    Full ν s α D q.b p m → ∀ u : Site → Point 2, Small o s l H u →
    JointEstimate ν q q' u (Norm.patch D s l o) (C * ((m:ℝ)/s)^(-N))

theorem JointEstimate.mono {B : Finset ↥D} {C' : ℝ}
    (h : JointEstimate ν q q' u B C) (hC : C ≤ C') : JointEstimate ν q q' u B C' :=
  L2Bound.mono h hC

theorem joint_axes {B : Finset ↥D}
    (h : ∀ j, JointEstimate ν q q' (Norm.axis (fun i => u i j) j) B C) :
    JointEstimate ν q q' u B (3*C) := by
  let a := common q.b q'.b q.mask q'.mask
  let X (j : Fin 3) := Norm.axis (fun i => u i j) j
  have hX : ∑ j, X j = u := by
    funext i
    rw [Finset.sum_apply]
    exact Norm.axis_sum u i
  let F (v : Site → Point 2) (z : Coupling.Triple D) :=
    score ν D q'.b v 0 (select B z.2 (lower a q'.b q'.mask z.1)) -
    score ν D q.b v 0 (select B z.2 (lower a q.b q.mask z.1))
  have hb := L2Bound.sum Finset.univ (Γ := experiment ν a B) (X := fun j => F (X j))
    (e := fun _ => C) (fun j _ => h j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hb
  change L2Bound _ (F u) _
  refine hb.congr (.of_forall fun z => ?_)
  simp only [F, Finset.sum_sub_distrib, ← Norm.score_sum, hX]

/-- No assumptions on the regularity of amplitudes or masks away from
the shared band and the common small patch. -/
theorem patch (ν : CriticalState) (hα : 0 < α) (hd : 0 < d) (hN : 0 ≤ N) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ H : ℝ, 0 < H → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ s : ℕ in atTop, Patch ν s α d l H N C := by
  have ht := Collision.weighted_bound.{0} ν d hd
  obtain ⟨r, hr, hr', hm⟩ := Norm.local_of_patch hd ht
  obtain ⟨δ, hδ, hw⟩ := ht
  obtain ⟨w, K, hw₀, _, hK, hmom⟩ := Posterior.mask_order ν hd
    (show (1 : ℝ) ≤ 8 by norm_num) (show (1 : ℝ) ≤ 16 by norm_num)
  let l := min r (min δ w)
  have hl : 0 < l := lt_min hr (lt_min hδ hw₀)
  have hlr : l ≤ r := min_le_left _ _
  have hls : l ≤ 1 := hlr.trans hr'
  obtain ⟨A, hA, ha⟩ := screening ν hα hd hls hN
  have hμ := moment_of_order hmom hl (show l ≤ w from (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨l, hl, hls, ?_⟩
  intro H hH
  obtain ⟨L, hL, h₀⟩ := hm H hH
  obtain ⟨C, hC, h₁⟩ := hw l hl ((min_le_right _ _).trans (min_le_left _ _)) H hH
  refine ⟨max L (3 * (changeCost K C * A)), hL.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [h₀, h₁, ha, hμ, eventually_gt_atTop (0 : ℕ)] with s hS hW hA' hK' hs
  constructor
  · intro D q hq o u h
    exact (hS D q.b hq.1 o q.mask u h.value h.lip (fun i hi =>
      h.zero i ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlr
        (Nat.cast_nonneg _)) zero_le_two).trans hi))).mono (le_max_left _ _)
  intro D q q' hq hq' T p o m hm' hT hband hf u h
  refine JointEstimate.mono (joint_axes (C := changeCost K C * (A * ((m:ℝ)/s)^(-N))) ?_) ?_
  · intro j
    refine joint_estimate hs hls hm' hA hC.le hA' hK' hq hq' hT hband hf ?_ ?_
    · intro i hi
      have hfar : l*s < (latticeRadius (i.val-o):ℝ) := lt_of_not_ge fun he =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      simp [Norm.axis, h.zero i.val ((half_le_self (by positivity : 0 ≤ l*s)).trans hfar.le)]
    · intro ρ _ U hU v hv
      exact hW D q.b hq.1 o q.mask (fun i => u i j) j (fun i => h.value i j)
        (fun i k => h.lip i k j) (fun i hi => by simp [h.zero i hi]) ρ U hU v hv
  rw [← mul_assoc (changeCost K C), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end StressTensor.Affine.Locality
end
