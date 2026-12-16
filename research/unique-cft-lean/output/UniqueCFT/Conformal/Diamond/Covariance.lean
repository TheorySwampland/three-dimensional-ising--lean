module

public import UniqueCFT.Conformal.Diamond.Motion
public import UniqueCFT.Conformal.Diamond.Vacuum

/-! Ordinary finite dilation and boost covariance imply the small-window
limits in the vacuum argument. This proof keeps derivatives on ordinary
translated compact tests and never differentiates a singular point field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A tested field F(f,z) is the field on the test f displaced by z,
applied to the vacuum. Only proper dilations and boosts enter here. -/
structure OrdinaryCovariance (u : ℝ → Window E) (w : Shape)
    (F : (Point 2 → ℝ) → Point 2 → E) (Δ : ℝ) : Prop where
  smooth : ∀ f, LocalTest f → ContDiff ℝ 1 (F f)
  scale : ∀ f, LocalTest f →
    MotionReading u w f (F f) Δ dilation (fun h => (u h).r.D)
  lorentz : ∀ f, LocalTest f → ∀ j : Fin 2,
    MotionReading u w f (F f) 0 (boost j) (fun h => (u h).r.B j)

variable {u : ℝ → Window E} {w : Shape} {F : (Point 2 → ℝ) → Point 2 → E}
    {Δ : ℝ} {f g : RealTest}

theorem localTest_of_variation (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hg : ∀ x, g x = realTimeVariation Δ f x) : LocalTest g := by
  refine ⟨g.smooth', hf.mono' ?_⟩
  intro x hx
  by_contra ht
  apply hx
  rw [hg, realTimeVariation, fderiv_of_notMem_tsupport ℝ ht,
    image_eq_zero_of_notMem_tsupport ht]
  simp

variable [CompleteSpace E]

/-- Dilation gives exactly one copy of the dimension and boosts
contribute no residual action at the origin. -/
theorem OrdinaryCovariance.windowLimits (h : OrdinaryCovariance u w F Δ)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : ∀ x, g x = realTimeVariation Δ f x) :
    WindowLimits u Δ f (F f 0) (F (shiftDerivative f time) 0) (F g 0) := by
  have ht : LocalTest f := ⟨f.smooth', hf⟩
  have hv := localTest_of_variation hf hg
  have he : (g : Point 2 → ℝ) = realTimeVariation Δ f := funext hg
  have htest (k : Point 2 → ℝ) (hk : LocalTest k) :=
    (h.scale k hk).field (h.smooth k hk).continuous
  refine ⟨htest _ ht, htest _ (ht.shiftDerivative time), ?_, ?_, ?_⟩
  · rw [← he]
    exact htest _ hv
  · have ha := ht.weight 0
    have hd := ((h.scale _ ha).generator ha (h.smooth _ ha)).sub
      ((htest _ ha).const_smul Δ)
    rwa [sub_self] at hd
  · intro j
    have ha := ht.weight j.succ
    simpa only [zero_smul] using (h.lorentz _ ha j).generator ha (h.smooth _ ha)

/-- A sharp vacuum derivative, obtained entirely from tested finite
motions, the translated generator, and the two window norm bounds. -/
theorem OrdinaryCovariance.vacuum (h : OrdinaryCovariance u w F Δ)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : ∀ x, g x = realTimeVariation Δ f x)
    (hΔ : Δ < 1) {M : ModularAction E} {R c : ℝ} (hM : M.GroupLaw)
    (hc : WindowControl u Δ M R c) :
    HasDerivAt (fun t => M.V t (F f 0))
      ((R/2) • F (shiftDerivative f time) 0 - R⁻¹ • F g 0) 0 :=
  (h.windowLimits hf hg).vacuum hf hΔ hM hc

end UniqueCFT.Diamond
end
