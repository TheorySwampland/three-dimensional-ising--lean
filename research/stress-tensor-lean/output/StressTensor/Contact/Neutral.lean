module

public import StressTensor.Contact.Nearest
import UniqueCFT.Observation.CellCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A dimensionless estimate for one locally integrated odd score.
The second-nearest radius is doubled all the way to the support of
the magnetic tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Agreement (replace_product far_sum)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n t l s : ℕ} {R M a Z B d : ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ} {G : Fin m → Observable}
    {F : Observable} {o : Origin ν}

theorem Level.two_one (h : Level ν F 2 d) : Level ν F 1 d := by
  refine ⟨h.support,h.nonneg,?_⟩
  simpa only [pow_one,abs_of_nonneg (sq_nonneg (_:ℝ))] using
    UniqueCFT.Observation.integral_abs_le_of_sq (h.mem 2) (sq_nonneg d) h.power

theorem Level.normalize (h : Level ν F 1 (B * d)) (hB : 0 < B) :
    Level ν (fun σ => B⁻¹ * F σ) 1 d := by
  obtain ⟨S,hS⟩ := h.support
  refine ⟨⟨S,fun _ _ e => congrArg (B⁻¹ * ·) (hS _ _ e)⟩,
    nonneg_of_mul_nonneg_right h.nonneg hB,?_⟩
  simp only [pow_one,mul_pow,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h.square (sq_nonneg _)).trans_eq (by field_simp)

theorem neutral_scale (h : (∫ σ, F σ ∂ν.val.toMeasure) = 0 ∧ o.L F = 0) (d : ℝ) :
    (∫ σ, d * F σ ∂ν.val.toMeasure) = 0 ∧ o.L (fun σ => d * F σ) = 0 := by
  rw [integral_const_mul,h.1,mul_zero]
  change _ ∧ o.L (d • F) = _
  rw [map_smul,h.2,smul_zero]
  exact ⟨rfl,rfl⟩

def Control.nearestCost (c : Control ν ℓ m R M) :=
  (m:ℝ) * (c.crowdedCost + 2 * R * c.distantCost)

namespace Nearest

variable (p : Nearest o (o.attach c) a Z t F) (h : Sample (o.attach c) a Z n w A)
include p h

theorem distant (j : Fin m) (ht : 0 < t) (hl : o.b*t ≤ l) (hn : l < n)
    (hg : Between w n l (2*l) G) (I : Finset (Fin m)) :
    |∫ σ, F σ * (leg (w j) l n σ - leg (w j) (2*l) n σ) *
      (∏ x ∈ I, G x σ) ∂ν.val.toMeasure| ≤
      (o.attach c).distantCost * (o.attach c).step a t * (a*l) := by
  have hl' := (ht.trans_le ((o.attach c).widen t)).trans_le hl
  have hle : l ≤ 2*l := by omega
  have hd := h.diff_bound j hle (hl'.trans_le hle) (by decide : 0 < 1) (by decide)
  have hp := h.product_bound hg I (by decide : 0 < 1) (by decide)
  have hT := (diff_local (n := n) (w j) le_rfl hle).mul (hg.product_local I)
  have he := o.pair p.support p.neutral ht hl hT (band_far _ _)
  have hc := o.positive
  have hu := arm_pos ν t
  have hv := arm_pos ν l
  have hr := he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left p.mass (by positivity))
    (hd.abs_mul hp) (size_nonneg _ _)
      (mul_nonneg (by positivity) ((size_nonneg _ _).trans p.mass))).trans
        (h.distant_scale ht hl hn))
  simpa only [mul_assoc] using hr

theorem remote (ht : 0 < t) (I : Finset (Fin m)) :
    |afar ν F w I n (o.b*t)| ≤
      2 * R * (I.card * (o.attach c).distantCost * (o.attach c).step a t) := by
  have ha := h.packet.mesh
  have hR := zero_lt_one.trans_le c.radius
  have hc := (o.attach c).distant_nonneg
  have hd := (o.attach c).step_pos ha ht
  refine far_sum (afar ν F w I n) (Nat.mul_pos (o.attach c).b_pos ht) ha hR
    (by positivity) h.upper ?_ (fun _ hn => p.afar_zero w I hn)
  intro l hl hn
  refine (replace_product ν I (X := fun j => leg (w j) l n)
    (Y := fun j => leg (w j) (2*l) n) p.finite
    (fun _ _ => leg_finite _ _ _) (fun _ _ => leg_finite _ _ _)
    (fun j _ J hJ => p.distant h j ht hl hn (between_two (by omega) hJ)
      (I.erase j))).trans_eq ?_
  ring

theorem bound (ht : 0 < t) (hu : a*t ≤ 1)
    (hg : Between w n s t G) (I : Finset (Fin m)) :
    |paired ν F I G| ≤ (o.attach c).nearestCost * (o.attach c).step a t := by
  have hc := (o.attach c).crowded_nonneg
  have hd := (o.attach c).distant_nonneg
  have hr := zero_lt_one.trans_le c.radius
  have hp := (o.attach c).step_pos h.packet.mesh ht
  have hm : (I.card:ℝ) ≤ m := Nat.cast_le.mpr (by simpa using Finset.card_le_univ I)
  have htri : |paired ν F I G| ≤
      |paired ν F I G - afar ν F w I n (o.b*t)| + |afar ν F w I n (o.b*t)| := by
    simpa only [sub_zero] using abs_sub_le (paired ν F I G) (afar ν F w I n (o.b*t)) 0
  refine (htri.trans (add_le_add (p.widen h ht hu hg I) (p.remote h ht I))).trans ?_
  unfold Control.nearestCost
  calc
    _ = ((I.card:ℝ) * ((o.attach c).crowdedCost + 2 * R * (o.attach c).distantCost)) *
        (o.attach c).step a t := by ring
    _ ≤ _ := by gcongr

end Nearest

/-- The L²-only form, intended for a score with the noise already
integrated against a single nearby Wick leg. -/
theorem paired_bound (h : Sample (o.attach c) a Z n w A)
    (hF : SpinLocal (box t) F)
    (he : (∫ σ, F σ ∂ν.val.toMeasure) = 0 ∧ o.L F = 0) (hB : 0 < B)
    (hp : Level ν F 1 (B * localCost (o.attach c) a Z t)) (ht : 0 < t) (hu : a*t ≤ 1)
    (hg : Between w n s t G) (I : Finset (Fin m)) :
    |paired ν F I G| ≤ B * ((o.attach c).nearestCost * (o.attach c).step a t) := by
  have hn := hp.normalize hB
  have p : Nearest o (o.attach c) a Z t (fun σ => B⁻¹ * F σ) :=
    ⟨fun _ _ e => congrArg (B⁻¹ * ·) (hF _ _ e),neutral_scale he _,hn.mass,
      fun hH => hn.pair hH.two_one⟩
  have hh := p.bound h ht hu hg I
  rw [paired] at hh ⊢
  simp only [mul_assoc,integral_const_mul,abs_mul,abs_of_pos (inv_pos.mpr hB)] at hh
  exact (inv_mul_le_iff₀ hB).mp hh

/-- The first absolute moment and the L⁴-test version. This is useful
if the two factors of the integrated reading are controlled on a larger
probability space before the local noise is averaged out. -/
theorem paired_bound_weak (h : Sample (o.attach c) a Z n w A)
    (hF : SpinLocal (box t) F)
    (he : (∫ σ, F σ ∂ν.val.toMeasure) = 0 ∧ o.L F = 0) (hB : 0 < B)
    (h₁ : size ν F ≤ B * localCost (o.attach c) a Z t)
    (h₂ : ∀ {H : Observable} {d : ℝ}, Level ν H 2 d →
      |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤ B * localCost (o.attach c) a Z t * d)
    (ht : 0 < t) (hu : a*t ≤ 1)
    (hg : Between w n s t G) (I : Finset (Fin m)) :
    |paired ν F I G| ≤ B * ((o.attach c).nearestCost * (o.attach c).step a t) := by
  have p : Nearest o (o.attach c) a Z t (fun σ => B⁻¹ * F σ) := by
    refine ⟨fun _ _ e => congrArg (B⁻¹ * ·) (hF _ _ e),neutral_scale he _,?_,?_⟩
    · simp only [size,abs_mul,abs_of_pos (inv_pos.mpr hB),integral_const_mul]
      exact (inv_mul_le_iff₀ hB).mpr h₁
    intro H d hH
    simp only [mul_assoc,integral_const_mul,abs_mul,abs_of_pos (inv_pos.mpr hB)]
    exact (inv_mul_le_iff₀ hB).mpr (by simpa only [mul_assoc] using h₂ hH)
  have hh := p.bound h ht hu hg I
  rw [paired] at hh ⊢
  simp only [mul_assoc,integral_const_mul,abs_mul,abs_of_pos (inv_pos.mpr hB)] at hh
  exact (inv_mul_le_iff₀ hB).mp hh

end StressTensor.Contact
end
