module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogExtension
public import UniqueCFT.Analysis.Rigidity.Velocity.PowerAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The order of the selected powers gives linear inequalities
in the velocities. Retain these inequalities through every batch
extension, including comparisons between chords from distinct batches. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set Metric

universe u

variable {E ι τ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε : ℝ} {p V W : ι → E} {m : ℕ}

theorem Ordered.restrict (h : Ordered m p V) (e : τ → ι) :
    Ordered m (p ∘ e) (V ∘ e) := by
  let f : Index τ m → Index ι m := fun a => ((e a.1.1,e a.1.2),a.2)
  exact fun a b => h (f a) (f b)

theorem scale_mix (p V W : ι → E) {a b : ℝ} (hab : a+b = 1) (s : Index ι m) :
    scale p (a • V+b • W) s = a*scale p V s + b*scale p W s := by
  unfold scale slope
  rw [chord_mix,rate_mix hab]
  ring

theorem Ordered.mix (h : Ordered m p V) (k : Ordered m p W) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Ordered m p (a • V+b • W) := by
  intro s t hs ht
  rw [scale_mix p V W hab,scale_mix p V W hab]
  linarith only [mul_le_mul_of_nonneg_left (h s t hs ht) ha,
    mul_le_mul_of_nonneg_left (k s t hs ht) hb,hab]

theorem scale_continuous (p : ι → E) (a : Index ι m) :
    Continuous (fun V => scale p V a) :=
  continuous_const.mul ((rate_continuous _).comp (chord_continuous a.1))

theorem Ordered.closed (m : ℕ) (p : ι → E) : IsClosed {V | Ordered m p V} := by
  simp only [Ordered,Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (scale_continuous p b) ((scale_continuous p a).add continuous_const)

variable [FiniteDimensional ℝ E]

def powerRule (F : E → ℝ) (C ε : ℝ) (m : ℕ) : Rule.{u} E where
  configs p := {V | Linked F C ε p V ∧ Ordered m p V}
  restrict := fun h e => ⟨h.1.restrict e,h.2.restrict e⟩
  convex := by
    intro ι p V hV W hW a b ha hb he
    exact ⟨hV.1.mix hW.1 ha hb he,hV.2.mix hW.2 ha hb he⟩
  compact := by
    intro ι p
    rw [Set.ofPred_and]
    exact (linked_compact F C ε p).inter_right (Ordered.closed m p)

theorem power_extension {I : Type u} [Fintype I] (κ : Type u) [Fintype κ] (m : ℕ)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : I → E, (∀ i, p i ∈ closedBall 0 r) →
      (stage κ (closedBall 0 r) (powerRule F C ε m) n p).Nonempty :=
  stage_extension κ (fun C => powerRule F C ε m)
    (fun J _ => ordered_ball (ι := J) m hF hz hn hε) n

end UniqueCFT.Rigidity.Velocity.Power
end
