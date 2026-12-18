module

public import StressTensor.Local.Augment
public import StressTensor.Affine.Signal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Resolve a stronger observation into the original report and an
independent extra channel. At a zero-strength site both channels may
be pure noise. The same rotation works for the signal and its tangent. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open QFTModel.Ising3D QFTInfra.Foundation StressTensor.Affine WithLp
open UniqueCFT.Observation.Mixture

/-- A sitewise precision increase supported on I. -/
structure Upgrade (D I : Finset Site) (b c : Site → ℝ) : Prop where
  nonneg : ∀ i ∈ D, 0 ≤ b i
  mono : ∀ i ∈ D, b i ≤ c i
  unchanged : ∀ i ∈ D, i ∉ I → b i = c i

abbrev Joint (D : Finset Site) := WithLp 2 (Space D × Space D)

def fullSplit (D : Finset Site) : Joint D ≃ₗᵢ[ℝ] Joint D := LinearIsometryEquiv.refl ℝ _

def liftPair {D : Finset Site} (X : State D → Space D) (i : State D) : Joint D :=
  toLp 2 (X i, 0)

namespace Upgrade

variable {D I : Finset Site} {b c : Site → ℝ} (h : Upgrade D I b c)

def ratio (b c : Site → ℝ) (i : Site) : ℝ := if c i = 0 then 1 else b i / c i

def gain (b c : Site → ℝ) (i : Site) : ℝ := Real.sqrt (1 - ratio b c i ^ 2)

def extra (b c : Site → ℝ) (i : Site) : ℝ := gain b c i * c i

include h
theorem ratio_mul (i : ↥D) : ratio b c i * c i = b i := by
  by_cases hc : c i = 0
  · have hb := (h.nonneg i i.property).antisymm'
      ((h.mono i i.property).trans_eq hc)
    rw [hc, mul_zero, hb]
  simp only [ratio, ite_eq_right hc, div_mul_cancel₀ _ hc]

theorem ratio_sq (i : ↥D) : ratio b c i ^ 2 + gain b c i ^ 2 = 1 := by
  have hh : 0 ≤ ratio b c i ∧ ratio b c i ≤ 1 := by
    by_cases hc : c i = 0
    · simp [ratio, hc]
    have hp := lt_of_le_of_ne ((h.nonneg i i.property).trans (h.mono i i.property)) (Ne.symm hc)
    simp only [ratio, ite_eq_right hc]
    exact ⟨div_nonneg (h.nonneg i i.property) hp.le, (div_le_one hp).mpr (h.mono i i.property)⟩
  rw [gain, Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hh.1 hh.2))]
  ring

theorem extra_zero (i : ↥D) (hi : (i : Site) ∉ I) : extra b c i = 0 := by
  unfold extra gain ratio
  rw [h.unchanged i i.property hi]
  by_cases hc : c i = 0 <;> simp [hc]

omit h in
def rotate (b c : Site → ℝ) (x : Joint D) : Joint D :=
  toLp 2 (toLp 2 (fun i : ↥D => ratio b c i * x.fst i + gain b c i * x.snd i),
    toLp 2 (fun i : ↥D => gain b c i * x.fst i - ratio b c i * x.snd i))

theorem involutive : Function.Involutive (rotate (D := D) b c) := by
  intro x
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> ext i <;> dsimp only [rotate, WithLp.fst, WithLp.snd]
  · linear_combination (x.ofLp.1 i) * h.ratio_sq i
  · linear_combination (x.ofLp.2 i) * h.ratio_sq i

theorem norm_rotate (x : Joint D) : ‖rotate b c x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, rotate,
    WithLp.fst, WithLp.snd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (x.ofLp.1 i ^ 2 + x.ofLp.2 i ^ 2) * h.ratio_sq i

/-- The second coordinate is supported on the strengthened portion of the box. -/
def split : Joint D ≃ₗᵢ[ℝ] Joint D where
  toFun := rotate b c
  invFun := rotate b c
  left_inv := h.involutive
  right_inv := h.involutive
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> ext i <;> simp [rotate] <;> ring
  map_smul' t x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> ext i <;> simp [rotate] <;> ring
  norm_map' := h.norm_rotate

theorem signal_old :
    exterior h.split (liftPair (signal D c)) = signal D b := by
  funext ω
  ext i
  change ratio b c i * (c i * _) + gain b c i * (0 : ℝ) = b i * _
  rw [mul_zero, add_zero, ← mul_assoc, h.ratio_mul]

theorem signal_extra :
    interiorSignal h.split (liftPair (signal D c)) = signal D (extra b c) := by
  funext ω
  ext i
  change gain b c i * (c i * _) - ratio b c i * (0 : ℝ) = extra b c i * _
  rw [mul_zero, sub_zero, ← mul_assoc]
  rfl

theorem direction_old (u : Site → Point 2) (γ : Site → ℝ) :
    exterior h.split (liftPair (direction D c u γ)) = direction D b u γ := by
  funext ω
  ext i
  change ratio b c i * (c i * _) + gain b c i * (0 : ℝ) = b i * _
  rw [mul_zero, add_zero, ← mul_assoc, h.ratio_mul]

end Upgrade
end StressTensor.Local
end
