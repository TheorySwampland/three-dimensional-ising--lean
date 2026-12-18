module

public import StressTensor.Affine.Locality.Boundary
public import StressTensor.Affine.Norm.Scalar.Single
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The scalar variation needs only a pointwise bound. A small-patch
coefficient estimate is used for both the original exterior posterior
and its normalized bounded reweighting. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter QFTModel.Ising3D UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

structure LocalGain (o : Site) (s : ℕ) (l H : ℝ) (γ : Site → ℝ) : Prop where
  size : ∀ i, |γ i| ≤ H
  zero : ∀ i, l*s/2 ≤ latticeRadius (i-o) → γ i = 0

structure GainPatch (ν : CriticalState) (s : ℕ) (α d l H N C : ℝ) : Prop where
  single : ∀ {D : Finset Site} (q : Setting D), Allowed ν s d q →
    ∀ (o : Site) (γ : Site → ℝ), LocalGain o s l H γ →
    L2Bound (Local.reportLaw (prior ν D) (fun ω => select q.mask (signal D q.b ω) 0))
      (score ν D q.b 0 γ) C
  pair : ∀ {D : Finset Site} (q q' : Setting D), Allowed ν s d q → Allowed ν s d q' →
    ∀ (T : Finset Site) (p o : Site) (m : ℕ), 2*s ≤ m → Match q q' T → Band o p m T →
    Full ν s α D q.b p m → ∀ γ : Site → ℝ, LocalGain o s l H γ →
    JointTangent ν q q' 0 γ (Norm.patch D s l o) (C * ((m:ℝ)/s)^(-N))

variable {α d l H N : ℝ}

theorem gain_patch (ν : CriticalState) (hα : 0 < α) (hd : 0 < d) (hN : 0 ≤ N) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ H : ℝ, 0 < H → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ s : ℕ in atTop, GainPatch ν s α d l H N C := by
  obtain ⟨r, L, hr, hL, hm⟩ := Norm.Scalar.single_bound ν hd
  obtain ⟨δ, hδ, hw⟩ := Norm.Scalar.bounded.{0} ν d hd
  obtain ⟨w, K, hw₀, hw₁, _, hmom⟩ := Posterior.mask_order ν hd
    (show (1 : ℝ) ≤ 8 by norm_num) (show (1 : ℝ) ≤ 16 by norm_num)
  let l := min r (min δ w)
  have hl : 0 < l := lt_min hr (lt_min hδ hw₀)
  have hlr : l ≤ r := min_le_left _ _
  have hlw : l ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  have hls := hlw.trans hw₁
  obtain ⟨A, hA, ha⟩ := screening ν hα hd hls hN
  have hμ := moment_of_order hmom hl hlw
  refine ⟨l, hl, hls, ?_⟩
  intro H hH
  obtain ⟨C, hC, h₁⟩ := hw l hl ((min_le_right _ _).trans (min_le_left _ _)) H hH
  refine ⟨max (H*L) (changeCost K C * A), (mul_pos hH hL).trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hm, h₁, ha, hμ, eventually_gt_atTop (0:ℕ)] with s hS hW hA' hK' hs
  constructor
  · intro D q hq o γ h
    have hγ (i : Site) : |(H⁻¹ • γ) i| ≤ 1 := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hH, inv_mul_le_iff₀ hH, mul_one]
      exact h.size i
    have hz (i : Site) (hi : r*s/2 ≤ latticeRadius (i-o)) : (H⁻¹ • γ) i = 0 := by
      rw [Pi.smul_apply, h.zero i ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlr (Nat.cast_nonneg _)) zero_le_two).trans hi), smul_zero]
    have hb := (hS D q.b hq.1 o q.mask _ hγ hz).const_mul H
    rw [abs_of_pos hH] at hb
    refine (hb.mono (le_max_left _ _)).congr (.of_forall fun y => ?_)
    simpa only [smul_zero, smul_inv_smul₀ hH.ne'] using!
      (score_smul ν D q.b 0 (H⁻¹ • γ) H y).symm
  intro D q q' hq hq' T p o m hm' hT hband hf γ h
  have hb := joint_tangent (u := 0) (γ := γ) hs hls hm' hA hC.le hA' hK' hq hq' hT hband hf
    (fun i hi => by
      have hfar : l*s < (latticeRadius (i.val-o):ℝ) := lt_of_not_ge fun he =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      exact ⟨rfl, h.zero i.val ((half_le_self (by positivity : 0 ≤ l*s)).trans hfar.le)⟩)
    (fun ρ _ U hU v hv => hW D q.b hq.1 o q.mask γ h.size h.zero ρ U hU v hv)
  exact L2Bound.mono hb ((mul_assoc _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end StressTensor.Affine.Locality
end
