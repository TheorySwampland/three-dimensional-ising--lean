module

public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedExtension
public import UniqueCFT.Analysis.Rigidity.Velocity.LogAngles
import Mathlib.Tactic.Linarith

/-! Sequential extension with one-sided logarithmic control on the
rates of all nonzero chords, including chords from different stages. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric

universe u

variable {E ι τ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε : ℝ} {p V W : ι → E}

theorem LogRates.restrict (h : LogRates ε p V) (e : τ → ι) :
    LogRates ε (p ∘ e) (V ∘ e) :=
  fun a b => h (e a.1,e a.2) (e b.1,e b.2)

theorem LogRates.mix (h : LogRates ε p V) (k : LogRates ε p W) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    LogRates ε p (a • V+b • W) := by
  intro s t hs ht
  rw [chord_mix,chord_mix,rate_mix hab,rate_mix hab]
  let D := ε * max (Real.log ‖chord p t‖ - Real.log ‖chord p s‖) 0
  have ha' := mul_le_mul_of_nonneg_left (h s t hs ht) ha
  have hb' := mul_le_mul_of_nonneg_left (k s t hs ht) hb
  have he := congrArg (fun x => x*ε) hab
  have hd := congrArg (fun x => x*D) hab
  unfold D at hd
  linarith only [ha',hb',he,hd]

theorem LogRates.closed (ε : ℝ) (p : ι → E) : IsClosed {V | LogRates ε p V} := by
  simp only [LogRates,Set.ofPred_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_le ((rate_continuous _).comp (chord_continuous a))
    ((((rate_continuous _).comp (chord_continuous b)).add continuous_const).add continuous_const)

theorem Linked.restrict (h : Linked F C ε p V) (q : τ → ι) :
    Linked F C ε (p ∘ q) (V ∘ q) := by
  let s : τ × τ → ι × ι := fun a => (q a.1,q a.2)
  exact ⟨fun i => h.vertex (q i),fun i j => h.pair (q i) (q j),
    fun a => h.bounds (s a),fun a => h.error (s a)⟩

variable [FiniteDimensional ℝ E]

def logRule (F : E → ℝ) (C ε : ℝ) : Rule.{u} E where
  configs p := {V | Linked F C ε p V ∧ LogRates ε p V}
  restrict := fun h e => ⟨h.1.restrict e,h.2.restrict e⟩
  convex := by
    intro ι p V hV W hW a b ha hb he
    exact ⟨hV.1.mix hW.1 ha hb he,hV.2.mix hW.2 ha hb he⟩
  compact := by
    intro ι p
    rw [Set.ofPred_and]
    exact (linked_compact F C ε p).inter_right (LogRates.closed ε p)

theorem log_extension {I : Type u} [Fintype I] (κ : Type u) [Fintype κ]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : I → E, (∀ i, p i ∈ closedBall 0 r) →
      (stage κ (closedBall 0 r) (logRule F C ε) n p).Nonempty :=
  stage_extension κ (fun C => logRule F C ε)
    (fun J _ => log_ball (ι := J) hF hz hn hε) n

end UniqueCFT.Rigidity.Velocity
end
