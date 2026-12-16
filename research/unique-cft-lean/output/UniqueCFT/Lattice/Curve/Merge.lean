module

public import UniqueCFT.Lattice.Curve.Bridge

/-! The cost of joining two separated contacts. Four ordinary pair
readings account for the difference from the sum of the individual
charges. The local charges may join algebras with touching boundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {B U V A X Y : Set ℂ}
    {S : Finset Site → ℝ} {N : ℕ → ℝ}

theorem reading_merge (S : Finset Site → ℝ) (s : ℝ) (B U V A X Y : Set ℂ) :
    reading S s (B ∪ A) (U ∪ X) (V ∪ Y) +
      pairMean S s (B ∪ U) (A ∪ X) + pairMean S s (B ∪ V) (A ∪ Y) =
    reading S s B U V + reading S s A X Y +
      pairMean S s B A + pairMean S s (B ∪ U ∪ V) (A ∪ X ∪ Y) := by
  simp only [reading,pairMean,Geometry.conditional,Geometry.mutualInfo,magnify,
    image_union,union_assoc,union_left_comm,union_comm]
  ring

theorem Converges.cancel_right {f g : ℕ → ℝ} {a b : ℝ≥0∞}
    (h : Converges (fun n => f n + g n) (a+b)) (hg : Converges g b) : Converges f a := by
  have ha := (ENNReal.add_ne_top.mp h.1).1
  have ht := h.2.sub hg.2
  rw [ENNReal.toReal_add ha hg.1,add_sub_cancel_right] at ht
  exact ⟨ha,by simpa only [add_sub_cancel_right] using ht⟩

variable [TopologicalSpace.SeparableSpace H]

theorem charge_merge (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (h : Windows B U V) (k : Windows A X Y)
    (hd : Disjoint (B ∪ U ∪ V) (A ∪ X ∪ Y))
    (hf : FiniteInfo Ω (M (B ∪ U ∪ V)) (M (A ∪ X ∪ Y))) :
    charge Ω M (B ∪ A) (U ∪ X) (V ∪ Y) +
      ENNReal.ofReal (mutualInfo Ω (M (B ∪ U)) (M (A ∪ X))) +
      ENNReal.ofReal (mutualInfo Ω (M (B ∪ V)) (M (A ∪ Y))) =
    charge Ω M B U V + charge Ω M A X Y + ENNReal.ofReal (mutualInfo Ω (M B) (M A)) +
      ENNReal.ofReal (mutualInfo Ω (M (B ∪ U ∪ V)) (M (A ∪ X ∪ Y))) := by
  have hi : B ∪ V ⊆ B ∪ U ∪ V := union_subset_union subset_union_left Subset.rfl
  have hj : A ∪ Y ⊆ A ∪ X ∪ Y := union_subset_union subset_union_left Subset.rfl
  have h₁ := cross_pair hΩ hm hc h.base h.right k.base k.right
    h.base_bound h.right_bound k.base_bound k.right_bound h.base_right k.base_right
    (hd.mono hi hj) (hf.mono hΩ (hm.isotone hi) (hm.isotone hj))
  have h₂ := cross_pair hΩ hm hc (h.base.union h.left) h.right (k.base.union k.left) k.right
    (h.base_bound.union h.left_bound) h.right_bound (k.base_bound.union k.left_bound) k.right_bound
    (disjoint_union_left.mpr ⟨h.base_right,h.gap⟩)
    (disjoint_union_left.mpr ⟨k.base_right,k.gap⟩) hd hf
  rw [← h₁,← h₂,← add_assoc (charge _ _ (B ∪ A) _ _ + _),
    add_right_comm (charge _ _ (B ∪ A) _ _),charge_bridges hΩ hm hc h k hd]
  ac_rfl

theorem Transfers.merge (h₁ : Transfers S N Ω M B U V) (h₂ : Transfers S N Ω M A X Y)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (h : Windows B U V) (k : Windows A X Y)
    (hd : Disjoint (B ∪ U ∪ V) (A ∪ X ∪ Y))
    (hf : FiniteInfo Ω (M (B ∪ U ∪ V)) (M (A ∪ X ∪ Y)))
    (h₀ : Converges (fun n => pairMean S (N n) B A)
      (ENNReal.ofReal (mutualInfo Ω (M B) (M A))))
    (hL : Converges (fun n => pairMean S (N n) (B ∪ U) (A ∪ X))
      (ENNReal.ofReal (mutualInfo Ω (M (B ∪ U)) (M (A ∪ X)))))
    (hR : Converges (fun n => pairMean S (N n) (B ∪ V) (A ∪ Y))
      (ENNReal.ofReal (mutualInfo Ω (M (B ∪ V)) (M (A ∪ Y)))))
    (hT : Converges (fun n => pairMean S (N n) (B ∪ U ∪ V) (A ∪ X ∪ Y))
      (ENNReal.ofReal (mutualInfo Ω (M (B ∪ U ∪ V)) (M (A ∪ X ∪ Y))))) :
    Transfers S N Ω M (B ∪ A) (U ∪ X) (V ∪ Y) := by
  have ht := ((h₁.converges.add h₂.converges).add h₀).add hT
  apply Converges.cancel_right (g := fun n => pairMean S (N n) (B ∪ U) (A ∪ X)) _ hL
  apply Converges.cancel_right (g := fun n => pairMean S (N n) (B ∪ V) (A ∪ Y)) _ hR
  exact ht.congr (.of_forall fun n => (reading_merge S (N n) B U V A X Y).symm)
    (charge_merge hΩ hm hc h k hd hf).symm

end UniqueCFT.Entropy.Sweep.Curve
end
