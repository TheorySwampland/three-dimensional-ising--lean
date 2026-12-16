module

public import UniqueCFT.Analysis.Rigidity.Velocity.PrescribedLinear
public import UniqueCFT.Analysis.Rigidity.Velocity.StageMono

/-! Prescribed logarithmic ratios remain valid under any fixed
number of successive enlargements of the point sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set Metric

universe u

variable {E ι τ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C T ε : ℝ} {p V : ι → E}

theorem Prescribed.restrict (h : Prescribed T ε p V) (e : τ → ι) :
    Prescribed T ε (p ∘ e) (V ∘ e) :=
  fun a b => h (e a.1,e a.2) (e b.1,e b.2)

theorem prescribed_convex (F : E → ℝ) (C T ε : ℝ) (p : ι → E) :
    Convex ℝ {V | Linked F C ε p V ∧ Prescribed T ε p V} := by
  rintro V ⟨hV,h⟩ W ⟨hW,k⟩ a b ha hb hab
  have h₁ := hV.mix hW ha hb hab
  exact ⟨h₁,(calibratedRates_iff h₁).mp
    (((calibratedRates_iff hV).mpr h).mix ((calibratedRates_iff hW).mpr k) ha hb hab)⟩

variable [FiniteDimensional ℝ E]

theorem prescribed_compact (F : E → ℝ) (C T ε : ℝ) (p : ι → E) :
    IsCompact {V | Linked F C ε p V ∧ Prescribed T ε p V} := by
  have he : {V | Linked F C ε p V ∧ Prescribed T ε p V} =
      {V | Linked F C ε p V} ∩ {V | calibratedRates T ε p V} := by
    ext V
    exact ⟨fun h => ⟨h.1,(calibratedRates_iff h.1).mpr h.2⟩,
      fun h => ⟨h.1,(calibratedRates_iff h.1).mp h.2⟩⟩
  rw [he]
  exact (linked_compact F C ε p).inter_right (calibratedRates.closed T ε p)

def prescribedRule (F : E → ℝ) (C T ε : ℝ) : Rule.{u} E where
  configs p := {V | Linked F C ε p V ∧ Prescribed T ε p V}
  restrict := fun h e => ⟨h.1.restrict e,h.2.restrict e⟩
  convex := prescribed_convex F C T ε
  compact := prescribed_compact F C T ε

theorem prescribed_extension {I : Type u} [Fintype I] (κ : Type u) [Fintype κ]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hT : 0 ≤ T) (hε : 0 < ε) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : I → E, (∀ i, p i ∈ closedBall 0 r) →
      (stage κ (closedBall 0 r) (prescribedRule F C T ε) n p).Nonempty :=
  stage_extension κ (fun C => prescribedRule F C T ε)
    (fun J _ => prescribed_ball (ι := J) hF hz hn hT hε) n

end UniqueCFT.Rigidity.Velocity.Power
end
