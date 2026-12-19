module

public import StressTensor.IsingIII.Score.Sparse.Group
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A uniform conditional lower bound for the mark at one site controls
the probability that a product of sparse factors survives. The argument
conditions successively on sites and then on groups. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open MeasureTheory QFTModel.Ising3D
open StressTensor.IsingIII.Fluctuation

/-- The mark has conditional probability at least `p` against every
continuous nonnegative weight unaffected by flips in its one-ring cube. -/
def MarkBound (ν : CriticalState) (p : ℝ) : Prop :=
  ∀ (x : Site) (F : SpinConfiguration → ℝ), Continuous F → (∀ σ, 0 ≤ F σ) →
    (∀ y, close x y → ∀ σ, F (toggle {y} σ) = F σ) →
      p * (∫ σ, F σ ∂ν.val.toMeasure) ≤ ∫ σ, F σ * mark x σ ∂ν.val.toMeasure

variable {ν : CriticalState} {p : ℝ} {k n : ℕ} {x : Site} {S : ℕ → Finset Site}

private theorem mark_nonneg (x : Site) (σ : SpinConfiguration) : 0 ≤ mark x σ := by
  unfold mark
  split <;> simp

private theorem mark_le_one (x : Site) (σ : SpinConfiguration) : mark x σ ≤ 1 := by
  unfold mark
  split <;> simp

private theorem marks_fixed {s : Finset Site} {y : Site} (h : ∀ z ∈ s, ¬close z y)
    (σ : SpinConfiguration) :
    ∏ z ∈ s, mark z (toggle {y} σ) = ∏ z ∈ s, mark z σ := by
  refine Finset.prod_congr rfl fun z hz => ?_
  rw [mark, mark, bit_fixed (h z hz)]

private theorem marks_lower (hp : 0 ≤ p) (hb : MarkBound ν p) (s : Finset Site)
    (hs : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → spaced u v)
    (F : SpinConfiguration → ℝ) (hc : Continuous F) (hn : ∀ σ, 0 ≤ F σ)
    (hf : ∀ u ∈ s, ∀ y, close u y → ∀ σ, F (toggle {y} σ) = F σ) :
    p ^ s.card * (∫ σ, F σ ∂ν.val.toMeasure) ≤
      ∫ σ, F σ * ∏ u ∈ s, mark u σ ∂ν.val.toMeasure := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    let G (σ : SpinConfiguration) := F σ * ∏ v ∈ s, mark v σ
    have hG : Continuous G := hc.mul (continuous_finsetProd _ fun v _ => continuous_mark v)
    have hG₀ (σ : SpinConfiguration) : 0 ≤ G σ :=
      mul_nonneg (hn σ) (Finset.prod_nonneg fun _ _ => mark_nonneg _ _)
    have hGf (y : Site) (hy : close u y) (σ : SpinConfiguration) : G (toggle {y} σ) = G σ := by
      unfold G
      rw [hf u (Finset.mem_insert_self _ _) y hy σ]
      refine congrArg (F σ * ·) (marks_fixed ?_ σ)
      intro v hv
      exact (hs u (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hv)
        (fun he => hu (he ▸ hv))).disjoint hy
    have hi := ih (fun v hv w hw => hs v (Finset.mem_insert_of_mem hv) w
      (Finset.mem_insert_of_mem hw)) (fun v hv => hf v (Finset.mem_insert_of_mem hv))
    rw [Finset.card_insert_of_notMem hu, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left hi hp).trans ((hb u G hG hG₀ hGf).trans_eq ?_)
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [G, Finset.prod_insert hu, mul_assoc]
    rw [mul_comm (mark u σ)]

/-- The event that none of the first groups consists solely of marked sites. -/
private def avoid (S : ℕ → Finset Site) (n : ℕ) (σ : SpinConfiguration) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - ∏ u ∈ S j, mark u σ)

private theorem avoid_continuous (S : ℕ → Finset Site) (n : ℕ) : Continuous (avoid S n) :=
  continuous_finsetProd _ fun _ _ =>
    continuous_const.sub (continuous_finsetProd _ fun u _ => continuous_mark u)

private theorem avoid_nonneg (S : ℕ → Finset Site) (n : ℕ) (σ : SpinConfiguration) :
    0 ≤ avoid S n σ :=
  Finset.prod_nonneg fun _ _ => sub_nonneg.mpr
    (Finset.prod_le_one₀ (fun _ _ => mark_nonneg _ _) (fun _ _ => mark_le_one _ _))

private theorem avoid_fixed (h : Layout k x S) (u : Site) (hu : u ∈ S n)
    (y : Site) (hy : close u y) (σ : SpinConfiguration) :
    avoid S n (toggle {y} σ) = avoid S n σ := by
  refine Finset.prod_congr rfl fun j hj => congrArg (1 - ·) (marks_fixed ?_ σ)
  intro v hv
  exact (h.separate n j u hu v hv (.inl (Finset.mem_range.mp hj).ne')).disjoint hy

private theorem avoid_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : MarkBound ν p)
    (h : Layout k x S) (n : ℕ) :
    (∫ σ, avoid S n σ ∂ν.val.toMeasure) ≤ (1 - p ^ (6 * k)) ^ n := by
  induction n with
  | zero => simp [avoid]
  | succ n ih =>
    have hlow := marks_lower hp hb (S n)
      (fun u hu v hv hne => h.separate n n u hu v hv (.inr hne))
      (avoid S n) (avoid_continuous _ _) (avoid_nonneg _ _) (avoid_fixed h)
    rw [h.card n] at hlow
    have he (σ : SpinConfiguration) : avoid S (n + 1) σ =
        avoid S n σ - avoid S n σ * ∏ u ∈ S n, mark u σ := by
      rw [avoid, Finset.prod_range_succ, mul_sub, mul_one]
      rfl
    have hc := avoid_continuous S n
    have hc' : Continuous (fun σ => avoid S n σ * ∏ u ∈ S n, mark u σ) :=
      hc.mul (continuous_finsetProd (S n) fun u _ => continuous_mark u)
    simp only [he]
    rw [integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hc'.integrable_of_hasCompactSupport (.of_compactSpace _)), pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (pow_le_one₀ hp hp')))
    linarith only [hlow]

private theorem avoid_one (σ : SpinConfiguration) (h : weightOf S n σ ≠ 0) :
    avoid S n σ = 1 := by
  refine Finset.prod_eq_one fun j hj => ?_
  have hf : factor (S j) σ ≠ 0 := fun he => h (Finset.prod_eq_zero hj he)
  have he : ∃ u ∈ S j, bit u σ ≠ 1 := by
    by_contra! hh
    exact hf (sub_eq_zero.mpr (Finset.prod_eq_one hh).symm)
  obtain ⟨u, hu, hne⟩ := he
  have hz : mark u σ = 0 := ite_eq_right hne
  rw [Finset.prod_eq_zero hu hz, sub_zero]

/-- The weight can survive only when each group avoids an all-marked
configuration. The estimate also covers empty groups and zero groups. -/
theorem rare_of_mark (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : MarkBound ν p)
    (h : Layout k x S) (n : ℕ) :
    ν.val.toMeasure.real {σ | weightOf S n σ ≠ 0} ≤ (1 - p ^ (6 * k)) ^ n := by
  have hm : MeasurableSet {σ | weightOf S n σ ≠ 0} :=
    (isOpen_ne_fun (continuous_weightOf S n) continuous_const).measurableSet
  rw [← integral_indicator_one hm]
  refine (integral_mono ((integrable_const (1 : ℝ)).indicator hm)
    ((avoid_continuous S n).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_).trans
    (avoid_bound hp hp' hb h n)
  intro σ
  by_cases hσ : σ ∈ {τ | weightOf S n τ ≠ 0}
  · rw [Set.indicator_of_mem hσ, avoid_one σ hσ]
  rw [Set.indicator_of_notMem hσ]
  exact avoid_nonneg _ _ _

end StressTensor.IsingIII.Score.Sparse
end
