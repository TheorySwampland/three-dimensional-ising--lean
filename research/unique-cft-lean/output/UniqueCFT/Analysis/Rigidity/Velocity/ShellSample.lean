module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellPath
public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedAngles
import Mathlib.Tactic.Linarith

/-! On a bounded-ratio shell, division by one common radial rate
normalizes every point of a finite sample. The resulting velocity
bound is independent of sample size, while the neighborhood may
still depend on the number of points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set Real Metric
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {p V : ι → E} {ε C t : ℝ}

private theorem rate_close (ht : ∀ i, p i ∈ zone t ∨ p i = 0)
    (ho : OrderedRates ε (exp 2)⁻¹ p V) {o : ι} (hz : p o = 0)
    (i j : ι) (hi : p i ≠ 0) (hj : p j ≠ 0) (h : ‖p i‖ ≤ ‖p j‖) :
    |rate (chord p (o,i)) (chord V (o,i)) - rate (chord p (o,j)) (chord V (o,j))| ≤ ε := by
  have hr : (exp 2)⁻¹ * ‖p j‖ ≤ ‖p i‖ :=
    (inv_mul_le_iff₀ (exp_pos _)).mpr (zone_ratio ((ht i).resolve_right hi)
      ((ht j).resolve_right hj) hi)
  have hq (k : ι) : ‖chord p (o,k)‖ = ‖p k‖ := by simp [chord,hz]
  have he := ho (o,i) (o,j)
  rw [hq i,hq j] at he
  obtain ⟨h₁,_,h₂⟩ := he (norm_pos_iff.mpr hi) h
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂ hr]⟩

private theorem common_velocity (ht : ∀ i, p i ∈ zone t ∨ p i = 0)
    (hl : Linked F C ε p V) (ho : OrderedRates ε (exp 2)⁻¹ p V)
    {o j : ι} (hz : p o = 0) (hj : p j ≠ 0) :
    ∃ U : ι → E, (∀ i, Near F (2*ε) (p i) (U i)) ∧
      (∀ i k, Good 0 (p i) (p k) (U i) (U k)) := by
  let a (i : ι) := rate (chord p (o,i)) (chord V (o,i))
  have h₁ := (hl.bounds (o,j)).1
  change 1 ≤ a j at h₁
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := inv_pos.mpr h₂
  have hv : V o = 0 := norm_le_zero_iff.mp (by simpa [hz] using (hl.vertex o).1)
  refine ⟨fun i => (a j)⁻¹ • V i,?_,?_⟩
  · intro i
    refine ⟨?_,?_⟩
    · by_cases hi : p i = 0
      · have hv' : V i = 0 := norm_le_zero_iff.mp (by simpa [hi] using (hl.vertex i).1)
        simp [hi,hv']
      have ha : |a i-a j| ≤ ε := by
        rcases le_total ‖p i‖ ‖p j‖ with h|h
        · exact rate_close ht ho hz i j hi hj h
        rw [abs_sub_comm]
        exact rate_close ht ho hz j i hj hi h
      have hq := hl.error (o,i)
      change ‖chord V (o,i)-a i • chord p (o,i)‖ ≤ ε*‖chord p (o,i)‖ at hq
      rw [show chord p (o,i) = p i by simp [chord,hz],
        show chord V (o,i) = V i by simp [chord,hv]] at hq
      have hd : ‖a i • p i-a j • p i‖ ≤ ε*‖p i‖ := by
        rw [← sub_smul,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      rw [show (a j)⁻¹ • V i - p i = (a j)⁻¹ • (V i-a j • p i) by
        rw [smul_sub,inv_smul_smul₀ h₂.ne'],norm_smul_of_nonneg h₃.le]
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h₁)).trans ?_
      linarith only [norm_sub_le_norm_sub_add_norm_sub (V i) (a i • p i) (a j • p i),hq,hd]
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg h₃.le (hl.vertex i).2.2
  intro i k
  unfold Good
  rw [← smul_sub,real_inner_smul_right,neg_zero,zero_mul]
  exact mul_nonneg h₃.le ((sq_nonneg _).trans (hl.pair i k).1)

theorem ordered_sample (ht : ∀ i, p i ∈ zone t ∨ p i = 0)
    (hl : Linked F C ε p V) (ho : OrderedRates ε (exp 2)⁻¹ p V)
    {o : ι} (hz : p o = 0) :
    ∃ U : ι → E, (∀ i, Near F (2*ε) (p i) (U i)) ∧
      (∀ i k, Good 0 (p i) (p k) (U i) (U k)) := by
  by_cases h : ∀ i, p i = 0
  · exact ⟨0,fun i => by simp [Near,h i],fun i k => by simp [Good,h i,h k]⟩
  obtain ⟨j,hj⟩ := not_forall.mp h
  exact common_velocity ht hl ho hz hj

variable [FiniteDimensional ℝ E]

theorem sample (ι : Type*) [Fintype ι]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (he : 0 < ε) :
    ∃ r > (0:ℝ), ∀ t : ℝ, ∀ p : ι → E,
      (∀ i, p i ∈ closedBall 0 r) → (∀ i, p i ∈ zone t ∨ p i = 0) →
      ∃ U : ι → E, (∀ i, Near F ε (p i) (U i)) ∧
        (∀ i k, Good 0 (p i) (p k) (U i) (U k)) := by
  classical
  obtain ⟨C,_,r,hr,hs⟩ := ordered_ball (ι := Option ι) hF hz hn (half_pos he)
    (inv_pos.mpr (exp_pos 2))
  refine ⟨r,hr,?_⟩
  intro t p hp ht
  let q : Option ι → E := fun i => i.elim 0 p
  obtain ⟨V,hl,ho⟩ := hs q (by
    rintro (_|i)
    · exact mem_closedBall_self hr.le
    · exact hp i)
  have ht' : ∀ i, q i ∈ zone t ∨ q i = 0 := by
    rintro (_|i)
    · exact Or.inr rfl
    · exact ht i
  obtain ⟨U,hu,hg⟩ := ordered_sample ht' hl ho (o := none) rfl
  rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at hu
  exact ⟨fun i => U (some i),fun i => hu (some i),fun i j => hg (some i) (some j)⟩

end UniqueCFT.Rigidity.Velocity.Shell
end
