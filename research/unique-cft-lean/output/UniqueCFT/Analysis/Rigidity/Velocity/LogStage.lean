module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogNormalize
public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedExtension
public import UniqueCFT.Analysis.Rigidity.Velocity.StageMono

/-! The same absolute logarithmic error can be retained through a
prescribed number of extensions. In particular an arbitrary new
pair can be tested after the older velocities have been selected. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Metric
open scoped RealInnerProductSpace

universe u

variable {E ι τ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C : ℝ} {p V : ι → E}

def FrequencyFit (F : E → ℝ) (C : ℝ) (p V : ι → E) : Prop :=
  (∀ i, ‖V i-frequency (p i) • p i‖ ≤ C*‖p i‖ ∧ 0 ≤ fderiv ℝ F (p i) (V i)) ∧
  ∀ i j, ‖(V j-V i)-frequency (p j-p i) • (p j-p i)‖ ≤ C*‖p j-p i‖

theorem FrequencyFit.restrict (h : FrequencyFit F C p V) (e : τ → ι) :
    FrequencyFit F C (p ∘ e) (V ∘ e) :=
  ⟨fun i => h.1 (e i),fun i j => h.2 (e i) (e j)⟩

theorem FrequencyFit.convex (F : E → ℝ) (C : ℝ) (p : ι → E) :
    Convex ℝ {V | FrequencyFit F C p V} := by
  intro V hV W hW a b ha hb hab
  have hh (x y z : E) (r : ℝ) (hx : ‖x-z‖ ≤ r) (hy : ‖y-z‖ ≤ r) :
      ‖(a • x+b • y)-z‖ ≤ r := by
    rw [← dist_eq_norm]
    exact mem_closedBall.mp
      (convex_closedBall z r (mem_closedBall.mpr (by rwa [dist_eq_norm] : dist x z ≤ r))
        (mem_closedBall.mpr (by rwa [dist_eq_norm] : dist y z ≤ r)) ha hb hab)
  refine ⟨fun i => ⟨hh _ _ _ _ (hV.1 i).1 (hW.1 i).1,?_⟩,fun i j => ?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hV.1 i).2) (mul_nonneg hb (hW.1 i).2)
  simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub]
  exact hh _ _ _ _ (hV.2 i j) (hW.2 i j)

variable [FiniteDimensional ℝ E]

theorem FrequencyFit.compact (F : E → ℝ) (C : ℝ) (p : ι → E) :
    IsCompact {V | FrequencyFit F C p V} := by
  refine (isCompact_univ_pi fun i =>
    isCompact_closedBall (frequency (p i) • p i) (C*‖p i‖)).of_isClosed_subset ?_ ?_
  · simp only [FrequencyFit,Set.ofPred_forall,Set.ofPred_and]
    exact IsClosed.inter (isClosed_iInter fun i => IsClosed.inter
      (isClosed_le ((continuous_apply i).sub continuous_const).norm continuous_const)
      (isClosed_le continuous_const ((fderiv ℝ F (p i)).continuous.comp (continuous_apply i))))
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (((continuous_apply j).sub (continuous_apply i)).sub continuous_const).norm continuous_const)
  intro V hV i _
  rw [mem_closedBall,dist_eq_norm]
  exact (hV.1 i).1

def frequencyRule (F : E → ℝ) (C : ℝ) : Rule.{u} E where
  configs p := {V | FrequencyFit F C p V}
  restrict := fun h e => FrequencyFit.restrict h e
  convex := FrequencyFit.convex F C
  compact := FrequencyFit.compact F C

theorem frequency_extension {I : Type u} [Fintype I] (κ : Type u) [Fintype κ]
    (h : ∀ (J : Type u) [Fintype J], ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ),
      ∀ p : J → E, (∀ i, p i ∈ closedBall 0 r) → ∃ V, FrequencyFit F C p V) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : I → E, (∀ i, p i ∈ closedBall 0 r) →
      (stage κ (closedBall 0 r) (frequencyRule F C) n p).Nonempty :=
  stage_extension κ (frequencyRule F) h n

end UniqueCFT.Rigidity.Velocity.LogBound
end
