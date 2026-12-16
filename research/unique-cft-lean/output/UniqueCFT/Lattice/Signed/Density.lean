module

public import UniqueCFT.Lattice.Signed.Pattern

/-!
# Extremal pattern mass and separated density bounds

The finite-box lattice inequality survives the free exhaustion for
arbitrary prescribed patterns, even for overlapping records. It implies
that the all-positive pattern has the largest marginal probability.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory Filter Entropy IsingI.BoxHit
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Transfer (tendsto_pair eventProb_pair blockPattern boxCoupling)
open scoped Classical

variable (ν : CriticalState) {U V : Finset Site}

theorem pattern_lattice (u u' : Pattern U) (v v' : Pattern V) :
    ν.val.toMeasure.real (cylinder u ∩ cylinder v) *
    ν.val.toMeasure.real (cylinder u' ∩ cylinder v') ≤
    ν.val.toMeasure.real (cylinder (u ⊓ u') ∩ cylinder (v ⊓ v')) *
    ν.val.toMeasure.real (cylinder (u ⊔ u') ∩ cylinder (v ⊔ v')) := by
  refine le_of_tendsto_of_tendsto ((tendsto_pair ν u v).mul (tendsto_pair ν u' v'))
    ((tendsto_pair ν (u ⊓ u') (v ⊓ v')).mul (tendsto_pair ν (u ⊔ u') (v ⊔ v'))) ?_
  filter_upwards [eventually_subset_box U,eventually_subset_box V] with n hn hm
  simp only [eventProb_pair hn hm,div_mul_div_comm]
  exact div_le_div_of_nonneg_right
    (blockWeight_lattice (boxCoupling n) (IsingI.Harnack.coupling_nonneg _) 0 _ _
      (blockPattern n u) (blockPattern n u') (blockPattern n v) (blockPattern n v'))
    (mul_self_nonneg _)

theorem pattern_mass_le_plus (u : Pattern U) :
    ν.val.toMeasure.real (cylinder u) ≤ ν.val.toMeasure.real (cylinder (plusPattern U)) := by
  have hi : u ⊓ reversePattern u = reversePattern (plusPattern U) := by
    funext i
    simp only [Pi.inf_apply,reversePattern,plusPattern]
    cases u i <;> rfl
  have hs : u ⊔ reversePattern u = plusPattern U := by
    funext i
    simp only [Pi.sup_apply,reversePattern,plusPattern]
    cases u i <;> rfl
  have h := pattern_lattice ν u (reversePattern u) u (reversePattern u)
  have hflip (w : Pattern U) : ν.val.toMeasure.real (cylinder (reversePattern w)) =
      ν.val.toMeasure.real (cylinder w) := pattern_mass_flip ν w
  simp only [Set.inter_self,hi,hs,hflip] at h
  exact le_of_sq_le_sq (by simpa only [sq] using h) measureReal_nonneg

/-- A common upper and lower bound with no cost depending on the number
of sites in either region. -/
theorem pattern_density :
     ∃ b : ℕ, 2 ≤ b ∧ ∀ (o : Site) (r R : ℕ), 0 < r → b*r ≤ R →
      ∀ U V : Finset Site, (∀ x ∈ U, latticeRadius (x-o) ≤ r) →
        (∀ x ∈ V, R ≤ latticeRadius (x-o)) →
      ∀ (u : Pattern U) (v : Pattern V),
        ν.val.toMeasure.real (cylinder u ∩ cylinder v) ∈
          Set.Icc ((1/2)*ν.val.toMeasure.real (cylinder u)*ν.val.toMeasure.real (cylinder v))
            (2*ν.val.toMeasure.real (cylinder u)*ν.val.toMeasure.real (cylinder v)) := by
  obtain ⟨a,C,ha,_,hc⟩ := exists_unrestricted_exterior ν
  obtain ⟨b,_,hb⟩ := exists_density_cost_le_half ν C
  refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
  intro o r R hr hR U V hu hv u v
  have h := hc o r R hr ((Nat.mul_le_mul_right r (le_max_left a b)).trans hR)
    U V hu hv _ _ (patternInd_local u) (patternInd_local v) 0 (.inl rfl)
  rw [Real.rpow_zero,mul_one] at h
  have hs := h.mono (hb r R hr ((Nat.mul_le_mul_right r (le_max_right a b)).trans hR))
  rw [spin_mixing_iff ν (patternInd_local u) (patternInd_local v),
    patternInd_joint,patternInd_mean,patternInd_mean,patternInd_abs,patternInd_abs,abs_le] at hs
  have hp := mul_nonneg (Report.pattern_positive ν u).le (Report.pattern_positive ν v).le
  constructor <;> linarith only [hs.1,hs.2,hp]

end UniqueCFT.Mixing
end
