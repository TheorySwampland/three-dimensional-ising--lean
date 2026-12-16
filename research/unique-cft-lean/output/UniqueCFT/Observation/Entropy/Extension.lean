module

public import UniqueCFT.Observation.Entropy.Parameter
import Mathlib.Tactic.Ring

/-! Finite-parameter interpolation on varying microscopic spaces.
This lets the observation table prescribe just the likelihoods actually
used, while its deformation interface remains valid on a whole ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

namespace Deformation

/-- With the first prescribed value extended constantly, a further
point increases the previous factor H to 1 + 2H. -/
def extensionFactor (n : ℕ) : ℝ := (2 : ℝ) ^ (n - 1) - 1

theorem extensionFactor_nonneg (n : ℕ) : 0 ≤ extensionFactor n :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

theorem extensionFactor_mono : Monotone extensionFactor := by
  intro n m h
  exact sub_le_sub_right (pow_le_pow_right₀
    (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le_sub_right h 1)) _

theorem extensionFactor_succ {n : ℕ} (hn : 0 < n) :
    extensionFactor (n + 1) = 1 + 2 * extensionFactor n := by
  have he : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  unfold extensionFactor
  rw [Nat.add_sub_cancel, he]
  ring

end Deformation

open Deformation

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {μ : ∀ i, Measure (Ω i)}
    {X : ∀ i, Point 2 → Ω i → ℝ} {C R α : ℝ}

/-- Per-pair estimates on a finite set of actual parameter labels. -/
def FiniteDeformation (l : Filter ι) (μ : ∀ i, Measure (Ω i))
    (X : ∀ i, Point 2 → Ω i → ℝ) (s : Finset (Point 2)) (C α : ℝ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, LimL2Bound l μ (fun i => X i a - X i b) (C * radius (a - b) ^ α)

private theorem constant_extension (l : Filter ι) (μ : ∀ i, Measure (Ω i))
    (X : ∀ i, Point 2 → Ω i → ℝ) (a : Point 2) {H : ℝ} (hH : 0 ≤ H) (α : ℝ) :
    ∀ x y : Point 2, LimL2Bound l μ (fun i => X i a - X i a) (H * radius (x - y) ^ α) := by
  intro x y
  simp only [sub_self]
  exact (LimL2Bound.zero l μ).mono (mul_nonneg hH (Real.rpow_nonneg (Real.sqrt_nonneg _) _))

/-- Extend the values at finitely many parameters to the whole parameter
space. The interpolation uses the same scalar weights on every sample
space, so no uniform-in-parameter microscopic cutoff is required. -/
theorem FiniteDeformation.extend {s : Finset (Point 2)} (h : FiniteDeformation l μ X s C α)
    (hC : 0 ≤ C) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ F : ∀ i, Point 2 → Ω i → ℝ, (∀ x ∈ s, ∀ i, F i x = X i x) ∧
      ∀ x y, LimL2Bound l μ (fun i => F i x - F i y)
        (extensionFactor s.card * C * radius (x - y) ^ α) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun i _ => X i 0, by simp, constant_extension l μ X 0
      (mul_nonneg (extensionFactor_nonneg _) hC) α⟩
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst s
      exact ⟨fun i _ => X i a, by simp, constant_extension l μ X a
        (mul_nonneg (extensionFactor_nonneg _) hC) α⟩
    obtain ⟨F, hf, hF⟩ := ih (fun x hx y hy =>
      h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image s (fun z => radius (a - z) ^ α) hs
    let r := radius (a - b) ^ α
    have hr : 0 < r := Real.rpow_pos_of_pos
      (radius_difference_pos (fun he : a = b => ha (he.symm ▸ hb))) _
    let H := extensionFactor s.card * C
    have hH : 0 ≤ H := mul_nonneg (extensionFactor_nonneg _) hC
    let Z := fun i x => X i a x - F i a x
    have hz : LimL2Bound l μ Z ((C + H) * r) := by
      have h₀ := h a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
      rw [add_mul]
      apply (h₀.sub (hF a b)).congr
      refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
      simp only [Pi.sub_apply, hf b hb, Z]
      ring
    let G := fun i t x => F i t x + weight α a r t * Z i x
    refine ⟨G, ?_, ?_⟩
    · intro x hx i
      funext z
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [G, Z, weight_self hα]
      · have hw : weight α a r x = 0 := weight_zero hr (hmin x hx)
        simp [G, hw, hf x hx]
    · intro x y
      have ht := (hF x y).add (hz.const_mul (weight α a r x - weight α a r y))
      apply (ht.mono ?_).congr
      · refine Eventually.of_forall fun i => Eventually.of_forall fun z => ?_
        simp only [G, Pi.sub_apply]
        ring
      · rw [Finset.card_insert_of_notMem ha, extensionFactor_succ (Finset.card_pos.mpr hs)]
        have hw := mul_le_mul_of_nonneg_left (weight_diff hα hα' hr a x y) (add_nonneg hC hH)
        unfold H at hw ⊢
        linarith only [hw]

/-- The ball-based interface used downstream follows with any larger
coefficient. -/
theorem FiniteDeformation.on_ball {s : Finset (Point 2)}
    (h : FiniteDeformation l μ X s C α) (hC : 0 ≤ C) (hα : 0 < α) (hα' : α ≤ 1)
    (R : ℝ) {B : ℝ} (hB : extensionFactor s.card * C ≤ B) :
    ∃ F : ∀ i, Point 2 → Ω i → ℝ, (∀ x ∈ s, ∀ i, F i x = X i x) ∧
      LimLogDeformation l μ F B R α := by
  obtain ⟨F, he, hf⟩ := h.extend hC hα hα'
  exact ⟨F, he, fun x y _ _ => (hf x y).mono
    (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (Real.sqrt_nonneg _) _))⟩

end UniqueCFT.Observation
end
