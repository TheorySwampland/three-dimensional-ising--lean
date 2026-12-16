module

public import UniqueCFT.Analysis.Rigidity.Velocity.PowerEstimate
public import UniqueCFT.Analysis.Rigidity.Velocity.LogExtension
import Mathlib.Tactic.Linarith

/-! Clipping ratios of positive rates still gives closed convex
constraints. Below the clipping threshold the upper constraint is
linear. At and above the threshold the lower constraint suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set

variable {E ι τ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C T ε z x y : ℝ} {p V W : ι → E}

def calibrated (T ε z x y : ℝ) : Prop :=
  z-ε ≤ T ∧ (z-ε)*y ≤ x ∧ (z+ε < T → x ≤ (z+ε)*y)

theorem calibrated_iff (hy : 0 < y) :
    calibrated T ε z x y ↔ |z - min T (x/y)| ≤ ε := by
  rw [abs_le]
  constructor
  · rintro ⟨ht,hl,hu⟩
    have ha := le_min ht ((le_div_iff₀ hy).mpr hl)
    have hb : min T (x/y) ≤ z+ε := by
      rcases le_or_gt T (z+ε) with h|h
      · exact (min_le_left _ _).trans h
      exact (min_le_right _ _).trans ((div_le_iff₀ hy).mpr (hu h))
    exact ⟨by linarith only [hb],by linarith only [ha]⟩
  rintro ⟨hl,hu⟩
  have ha : z-ε ≤ min T (x/y) := by linarith only [hu]
  have hb : min T (x/y) ≤ z+ε := by linarith only [hl]
  refine ⟨ha.trans (min_le_left _ _),(le_div_iff₀ hy).mp (ha.trans (min_le_right _ _)),?_⟩
  intro ht
  rcases min_le_iff.mp hb with h|h
  · exact False.elim (ht.not_ge h)
  exact (div_le_iff₀ hy).mp h

theorem calibrated.mix {w v a b : ℝ} (h : calibrated T ε z x y)
    (k : calibrated T ε z w v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    calibrated T ε z (a*x+b*w) (a*y+b*v) := by
  refine ⟨h.1,?_,fun ht => ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h.2.1 ha,mul_le_mul_of_nonneg_left k.2.1 hb]
  linarith only [mul_le_mul_of_nonneg_left (h.2.2 ht) ha,
    mul_le_mul_of_nonneg_left (k.2.2 ht) hb]

theorem calibrated.closed {A : Type*} [TopologicalSpace A] {f g : A → ℝ}
    (hf : Continuous f) (hg : Continuous g) (T ε z : ℝ) :
    IsClosed {u | calibrated T ε z (f u) (g u)} := by
  simp only [calibrated,Set.ofPred_forall,Set.ofPred_and]
  exact (isClosed_le continuous_const continuous_const).inter
    ((isClosed_le (continuous_const.mul hg) hf).inter
      (isClosed_iInter fun _ => isClosed_le hf (continuous_const.mul hg)))

def calibratedRates (T ε : ℝ) (p V : ι → E) : Prop :=
  ∀ a b : ι × ι, 0 < ‖chord p a‖ → 0 < ‖chord p b‖ →
    calibrated T ε (min T (Real.log ‖chord p a‖ / Real.log ‖chord p b‖))
      (rate (chord p a) (chord V a)) (rate (chord p b) (chord V b))

theorem calibratedRates_iff (h : Linked F C ε p V) :
    calibratedRates T ε p V ↔ Prescribed T ε p V := by
  unfold calibratedRates Prescribed
  exact forall_congr' fun _ => forall_congr' fun b => forall_congr' fun _ =>
    forall_congr' fun _ => calibrated_iff (zero_lt_one.trans_le (h.bounds b).1)

theorem calibratedRates.mix (h : calibratedRates T ε p V)
    (k : calibratedRates T ε p W) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    calibratedRates T ε p (a • V+b • W) := by
  intro s t hs ht
  rw [chord_mix,chord_mix,rate_mix hab,rate_mix hab]
  exact (h s t hs ht).mix (k s t hs ht) ha hb

theorem calibratedRates.closed (T ε : ℝ) (p : ι → E) :
    IsClosed {V | calibratedRates T ε p V} := by
  simp only [calibratedRates,Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      calibrated.closed ((rate_continuous _).comp (chord_continuous a))
        ((rate_continuous _).comp (chord_continuous b)) _ _ _

end UniqueCFT.Rigidity.Velocity.Power
end
