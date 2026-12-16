module

public import UniqueCFT.Observation.Entropy.Extension
public import UniqueCFT.Observation.MaskLog
import Mathlib.Tactic.Ring

/-! Finite deformation data for the masked observation. Three global
parameters and five chart parameters suffice. Repeated points are
identified before interpolation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling.MaskedLog

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Observation.Deformation

/-- Global parameter labels. -/
def fullParameters (b : Point 2) : Finset (Point 2) := by
  classical
  exact {0, b, -b}

/-- Two exact and two linearized chart parameters together with zero. -/
def chartParameters (N : ℕ) (p : Position) (b : Point 2) : Finset (Point 2) := by
  classical
  exact {0, gridParameter N p b, gridParameter N p (-b),
    signedParameter N p b, signedParameter N p (-b)}

private theorem insert_card {X : Type*} [DecidableEq X] {x : X} {s : Finset X}
    {m : ℕ} (h : s.card ≤ m) : (insert x s).card ≤ m + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h 1)

theorem fullParameters_card (b : Point 2) : (fullParameters b).card ≤ 3 := by
  classical
  unfold fullParameters
  exact insert_card (insert_card (Finset.card_singleton _).le)

theorem chartParameters_card (N : ℕ) (p : Position) (b : Point 2) :
    (chartParameters N p b).card ≤ 5 := by
  classical
  unfold chartParameters
  exact insert_card (insert_card (insert_card (insert_card (Finset.card_singleton _).le)))

variable {N M K : ℕ} {Y : Type*} {b : Point 2}

/-- Pointwise agreement, including at the masks used to define individual
increments. This is stronger than agreement under the joint law. -/
structure Agreement (P Q : MaskedLog N M K Y) (b : Point 2) : Prop where
  full : ∀ E, ∀ a ∈ fullParameters b, P.full E a = Q.full E a
  chart : ∀ p E, ∀ a ∈ chartParameters N p b, P.chart p E a = Q.chart p E a

variable {P Q : MaskedLog N M K Y}

theorem Agreement.contrast_eq (h : Agreement P Q b) : P.contrast b = Q.contrast b := by
  classical
  have h₁ E := h.full E b (by simp [fullParameters])
  have h₂ E := h.full E (-b) (by simp [fullParameters])
  have h₃ p E := h.chart p E (gridParameter N p b) (by simp [chartParameters])
  have h₄ p E := h.chart p E (gridParameter N p (-b)) (by simp [chartParameters])
  have h₅ p E := h.chart p E (signedParameter N p b) (by simp [chartParameters])
  have h₆ p E := h.chart p E (signedParameter N p (-b)) (by simp [chartParameters])
  simp only [contrast, exactContrast, signedContrast, h₁, h₂, h₃, h₄, h₅, h₆]

theorem Agreement.screeningError_eq (h : Agreement P Q b)
    {a : Point 2} (ha : a = b ∨ a = -b) (p : ↥(grid N K)) (E : Set Space) :
    P.screeningError a p E = Q.screeningError a p E := by
  classical
  have hf F := h.full F a (by rcases ha with rfl | rfl <;> simp [fullParameters])
  have hc F := h.chart p F (gridParameter N p a)
    (by rcases ha with rfl | rfl <;> simp [chartParameters])
  simp only [screeningError, MaskedContrast.change, hf, hc]

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {μ : ∀ i, Measure (Ω i)} {D : ∀ i, MaskedLog N M K (Ω i)}
  {s : Scale} {C c₀ : ℝ}

/-- Pairwise bounds on the finitely many parameters used by each mask. -/
structure FiniteEstimate (s : Scale) (l : Filter ι) (μ : ∀ i, Measure (Ω i))
    (D : ∀ i, MaskedLog N M K (Ω i)) (b : Point 2) (C : ℝ) : Prop where
  full : ∀ S, FiniteDeformation l μ (fun i => (D i).full ((gridMask N M K).region S))
    (fullParameters b) (C * s.N ^ 4 * s.L) (1 - s.δ)
  chart : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S,
    FiniteDeformation l μ (fun i => (D i).chart p ((gridMask N M K).region S))
      (chartParameters N p b) (C * s.M ^ 5) (1 - s.δ)

private theorem interpolate (l : Filter ι) (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Point 2 → Ω i → ℝ)
    (A : Finset (Point 2)) (ha : A.card ≤ 5) {α C : ℝ} (hC : 0 ≤ C)
    (hp : 0 < α) (hq : α ≤ 1) (R : ℝ) :
    ∃ F : ∀ i, Point 2 → Ω i → ℝ, (∀ x ∈ A, ∀ i, X i x = F i x) ∧
      (FiniteDeformation l μ X A C α → LimLogDeformation l μ F (15 * C) R α) := by
  classical
  by_cases h : FiniteDeformation l μ X A C α
  · have hf : extensionFactor A.card ≤ 15 :=
      (extensionFactor_mono ha).trans (by norm_num [extensionFactor])
    obtain ⟨F, he, hd⟩ := h.on_ball hC hp hq R (mul_le_mul_of_nonneg_right hf hC)
    exact ⟨F, fun x hx i => (he x hx i).symm, fun _ => hd⟩
  · exact ⟨X, fun _ _ _ => rfl, fun hf => (h hf).elim⟩

/-- Any finite parameter estimate gives a model on the entire parameter
ball with identical values at the observation labels. The factor 15 is
independent of the number of cells, masks and microscopic dimensions. -/
theorem FiniteEstimate.extend (h : FiniteEstimate s l μ D b C)
    (hC : 0 ≤ C) (hδ : s.δ < 1) (c₀ : ℝ) :
    ∃ D' : ∀ i, MaskedLog N M K (Ω i), (∀ i, Agreement (D i) (D' i) b) ∧
      Deformation s l μ D' (15 * C) c₀ := by
  have hp := sub_pos.mpr hδ
  have hq := sub_le_self (1 : ℝ) s.hδ
  have hl := s.L_pos
  have hm := s.M_pos
  choose F hf hF using fun E => interpolate l μ (fun i => (D i).full E)
    (fullParameters b) ((fullParameters_card b).trans (by decide))
    (show 0 ≤ C * s.N ^ 4 * s.L by positivity) hp hq (c₀ / s.L)
  choose H hh hH using fun p E => interpolate l μ (fun i => (D i).chart p E)
    (chartParameters N p b) (chartParameters_card N p b)
    (show 0 ≤ C * s.M ^ 5 by positivity) hp hq (c₀ / s.M)
  refine ⟨fun i => ⟨fun E => F E i, fun p E => H p E i⟩,
    fun i => ⟨fun E x hx => hf E x hx i, fun p E x hx => hh p E x hx i⟩, ?_, ?_⟩
  · intro S
    rw [show 15 * C * s.N ^ 4 * s.L = 15 * (C * s.N ^ 4 * s.L) by ring]
    exact hF _ (h.full S)
  · intro p hpf S
    rw [mul_assoc]
    exact hH _ _ (h.chart p hpf S)

end UniqueCFT.Observation.Tiling.MaskedLog
end
