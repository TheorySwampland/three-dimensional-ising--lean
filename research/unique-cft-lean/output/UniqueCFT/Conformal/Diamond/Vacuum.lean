module

public import UniqueCFT.Conformal.Diamond.WindowLimit
public import UniqueCFT.Conformal.Diamond.Product

/-! Passage to a sharp field window in the graph of a fixed modular
generator. The closing argument only uses the strong derivative of its
unitary orbit, followed by the commutant and vacuum word calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Translation and energy estimates before taking the sharp limit.
The cutoff for application of the diamond identities may depend on h. -/
structure WindowControl (u : ℝ → Window E) (Δ : ℝ) (M : ModularAction E)
    (R c : ℝ) : Prop where
  fixed : 0 < R
  ratio : 0 < c
  energy : ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ‖(u h).r.P time‖ ≤ C * h ^ (-1 - Δ)
  modular : ∃ B : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ‖centered (u h).r.K (c*h) 0‖ ≤ B * h ^ (-Δ)
  transport : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ L, (u h).r.Pullback L ∧ L < 2*R ∧ L < 2*(c*h) ∧
    ∀ x, HasDerivAt (fun t => M.V t ((u h).U x (u h).v))
      ((u h).U x (centered (u h).r.K R (-x))) 0

variable [CompleteSpace E] {M : ModularAction E} {u : ℝ → Window E}
    {Δ R c : ℝ} {f : RealTest} {a d b : E}

/-- A single vacuum derivative from the two-scale estimate. -/
theorem WindowLimits.vacuum (hl : WindowLimits u Δ f a d b)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hΔ : Δ < 1)
    (hg : M.GroupLaw) (hc : WindowControl u Δ M R c) :
    HasDerivAt (fun t => M.V t a) ((R/2) • d - R⁻¹ • b) 0 := by
  obtain ⟨_, he⟩ := hc.energy
  obtain ⟨_, hm⟩ := hc.modular
  have ho := Reading.tendsto_origin (u := fun h => (u h).r) hΔ hc.ratio he hm
  have hy := (hl.time.const_smul (R/2)).sub ((hl.special hf ho).const_smul R⁻¹)
  refine hg.closed hl.test hy ?_
  filter_upwards [hc.transport, self_mem_nhdsWithin] with h hh (h₀ : 0 < h)
  obtain ⟨_, hp, hr, hs, hw⟩ := hh
  exact Window.vacuum_window hg ⟨f.smooth', hf⟩ hp hc.fixed hr (mul_pos hc.ratio h₀) hs hw

variable {n : ℕ} {W : NPointFamily 2} {fs gs : Fin n → RealTest}

/-- Local inputs for a fixed word. The two radii used in the final
cancellation can have different modular groups and energy domains. -/
def FieldWord.WindowData (w : FieldWord E W fs gs) (Δ : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ (M : ModularAction E) (H : E → E) (D : Set E),
    WordDomain w.word (radiusVariation w.T w.B R) M H D ∧ M.GroupLaw ∧
      ∀ i, ∃ (u : ℝ → Window E) (c : ℝ), WindowControl u Δ M R c ∧
        WindowLimits u Δ (fs i) (w.A i w.Ω) (w.T i w.Ω) (w.B i w.Ω)

theorem FieldWord.WindowData.vacuum {w : FieldWord E W fs gs} (h : w.WindowData Δ)
    (hΔ : Δ < 1) (hf : ∀ i, HasCompactSupport (fs i : Point 2 → ℝ)) :
    w.VacuumDerivative := by
  filter_upwards [h] with R hr
  obtain ⟨M, H, D, hD, hg, hl⟩ := hr
  refine ⟨M, H, D, hD, fun i => ?_⟩
  obtain ⟨_, _, hc, ht⟩ := hl i
  exact ht.vacuum (hf i) hΔ hg hc

/-- The distributional real-time identity for the prescribed vacuum
correlation family follows from local transported window estimates. -/
theorem realTimeWard_of_windows (hΔ : Δ < 1)
    (h : ∀ (n : ℕ) (f : Fin n → RealTest),
      (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
      ∀ g : Fin n → RealTest, (∀ i x, g i x = realTimeVariation Δ (f i) x) →
      ∃ w : FieldWord E W f g, w.WindowData Δ) : RealTimeWard Δ W := by
  apply realTimeWard_of_vacuum (E := E)
  intro n f hf g hg
  obtain ⟨w, hw⟩ := h n f hf g hg
  exact ⟨w, hw.vacuum hΔ hf⟩

end UniqueCFT.Diamond
end
