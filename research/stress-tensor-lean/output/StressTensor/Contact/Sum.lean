module

public import StressTensor.Contact.Pair
import StressTensor.Agreement.Far
import UniqueCFT.Lattice.Mixing.Parity
import Mathlib.Tactic.Ring

/-! The second-nearest leg is isolated by replacing the remaining
cutoffs one label at a time. After the first radius change the exterior
cutoff doubles, so its linear gain sums uniformly. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory UniqueCFT.Mixing
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Agreement (FiniteSpin replace_product far_sum)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n t l r : ℕ} {R M a Z : ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ} {G : Fin m → Observable}

def tested (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor) (w : Fin m → Site → ℝ)
    (i : Fin m) (t : ℕ) (I : Finset (Fin m)) (G : Fin m → Observable) :=
  ∫ σ, source ℓ A σ * frozen (w i) (t/2) t σ * (∏ j ∈ I, G j σ) ∂ν.val.toMeasure

def remote (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor) (w : Fin m → Site → ℝ)
    (i : Fin m) (t : ℕ) (I : Finset (Fin m)) (n l : ℕ) :=
  tested ν ℓ A w i t I (fun j => leg (w j) l n)

theorem remote_empty (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor)
    (w : Fin m → Site → ℝ) (i : Fin m) (t : ℕ) (I : Finset (Fin m)) (hl : n ≤ l) :
    remote ν ℓ A w i t I n l = 0 := by
  rcases I.eq_empty_or_nonempty with hI|⟨j,hj⟩
  · simp only [remote,tested,hI,Finset.prod_empty,mul_one]
    have h := ((source_local ℓ A).product (frozen_local (w i) (t/2) t)).integral_reversal ν
    simp only [source,tensor_even,frozen_odd,mul_neg,integral_neg] at h
    exact eq_zero_of_neg_eq h
  have he (σ : SpinConfiguration) : (∏ p ∈ I, leg (w p) l n σ) = 0 :=
    Finset.prod_eq_zero hj (leg_empty hl σ)
  simp only [remote,tested,he,mul_zero,integral_zero]

theorem source_frozen (ℓ : ℝ × ℝ) (A : Tensor) (w : Site → ℝ) (t : ℕ) :
    FiniteSpin (fun σ => source ℓ A σ * frozen w (t/2) t σ) :=
  ⟨_,(source_local ℓ A).product (frozen_local w _ _)⟩

namespace Sample

variable (h : Sample c a Z n w A)
include h

theorem remote_bound (i : Fin m) (t : ℕ) (ht : 0 < t) (I : Finset (Fin m)) :
    |remote ν ℓ A w i t I n (c.b*t)| ≤
      2 * R * (I.card * c.distantCost * c.step a t) := by
  have ha := h.packet.mesh
  have hR := zero_lt_one.trans_le c.radius
  have hc := c.distant_nonneg
  have hd := c.step_pos ha ht
  refine far_sum (remote ν ℓ A w i t I n) (Nat.mul_pos c.b_pos ht) ha hR (by positivity) h.upper ?_
    (fun _ hn => remote_empty ν ℓ A w i t I hn)
  intro l hl hn
  refine (replace_product ν I (X := fun j => leg (w j) l n)
    (Y := fun j => leg (w j) (2*l) n) (source_frozen ℓ A (w i) t)
    (fun _ _ => leg_finite _ _ _) (fun _ _ => leg_finite _ _ _)
    (fun j _ J hJ => h.distant_pair i j ht hl hn (between_two (by omega) hJ)
      (I.erase j))).trans_eq ?_
  ring

theorem cutoff_change (i : Fin m) (ht : 0 < t) (hu : a*t ≤ 1)
    (hg : Between w n (t/2) t G) (I : Finset (Fin m)) :
    |tested ν ℓ A w i t I G - remote ν ℓ A w i t I n (c.b*t)| ≤
      I.card * (c.crowdedCost * c.step a t) := by
  refine replace_product ν I (X := G) (Y := fun j => leg (w j) (c.b*t) n)
    (source_frozen ℓ A (w i) t) (fun j _ => ⟨_,hg.locality j⟩)
    (fun _ _ => leg_finite _ _ _) ?_
  intro j _ J hJ
  obtain ⟨r,hr,hr',he⟩ := hg j
  rw [he]
  exact h.crowded_pair i j ht hu hr hr' (hg.extend (c.widen t) hJ) (I.erase j)

/-- The constant nearest leg is controlled uniformly in all choices of
the complementary cutoffs, without taking absolute values term by term
in the spin polynomial. -/
theorem frozen_bound_pair (i : Fin m) (ht : 0 < t) (hu : a*t ≤ 1)
    (hg : Between w n (t/2) t G) (I : Finset (Fin m)) :
    |tested ν ℓ A w i t I G| ≤
      ((m:ℝ) * (c.crowdedCost + 2 * R * c.distantCost)) * c.step a t := by
  have ha := h.packet.mesh
  have hc := c.crowded_nonneg
  have hd := c.distant_nonneg
  have hr := zero_lt_one.trans_le c.radius
  have hp := c.step_pos ha ht
  have hm : (I.card:ℝ) ≤ m := Nat.cast_le.mpr (by simpa using Finset.card_le_univ I)
  have htri : |tested ν ℓ A w i t I G| ≤
      |tested ν ℓ A w i t I G - remote ν ℓ A w i t I n (c.b*t)| +
      |remote ν ℓ A w i t I n (c.b*t)| := by
    simpa only [sub_zero] using abs_sub_le (tested ν ℓ A w i t I G)
      (remote ν ℓ A w i t I n (c.b*t)) 0
  have hb := htri.trans (add_le_add (h.cutoff_change i ht hu hg I) (h.remote_bound i t ht I))
  refine hb.trans ?_
  calc
    _ = ((I.card:ℝ) * (c.crowdedCost + 2 * R * c.distantCost)) * c.step a t := by ring
    _ ≤ _ := by gcongr

end Sample
end StressTensor.Contact
end
