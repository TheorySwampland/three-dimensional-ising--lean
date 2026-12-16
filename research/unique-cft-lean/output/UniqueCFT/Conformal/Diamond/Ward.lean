module

public import UniqueCFT.Conformal.Diamond.Covariance

/-! From common-domain cap and height information to the real-time
Ward identity. Each field product uses one realization and one
shrinking family of ordinary, covariant field windows. The large
radius and the common domain may depend on the product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The skew readings on this vector come from the scalar cap data
on a dense common complex domain. -/
def CommonReading (v : Window E) (L : ℝ) : Prop :=
  ∃ (D : Submodule ℂ E) (ξ : D) (r : Reading (symmetricPart D)) (U : Set (Point 2)),
    Dense (D : Set E) ∧ ξ.val = v.v ∧ v.r = r.map (skewValue ξ) ∧ U ∈ 𝓝 time ∧
    AxisCaps U L r.K expectation ∧ (∀ x i, HeightReading U r.K r.D r.P x (expectation i)) ∧
    WeakWedgeLimit r.K r.B expectation

theorem CommonReading.pullback {v : Window E} {L : ℝ} (h : CommonReading v L) :
    v.r.Pullback L := by
  obtain ⟨_, ξ, _, _, hd, _, he, hu, hc, hh, hw⟩ := h
  rw [he]
  exact pullback_of_expectations hd hu hc hh hw ξ

/-- Inputs before the diamond translation formula. The final line is
ordinary covariance of the diamond under a translation of its center. -/
structure WindowInput (u : ℝ → Window E) (Δ : ℝ) (M : ModularAction E)
    (R c : ℝ) : Prop where
  fixed : 0 < R
  ratio : 0 < c
  energy : ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ‖(u h).r.P time‖ ≤ C * h ^ (-1 - Δ)
  modular : ∃ B : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ‖centered (u h).r.K (c*h) 0‖ ≤ B * h ^ (-Δ)
  transport : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ L, CommonReading (u h) L ∧ L < 2*R ∧ L < 2*(c*h) ∧
    ∀ x, HasDerivAt (fun t => M.V t ((u h).U x (u h).v))
      ((u h).U x (centered (u h).r.K R (-x))) 0

variable {u : ℝ → Window E} {Δ : ℝ} {M : ModularAction E} {R c : ℝ}

theorem WindowInput.control (h : WindowInput u Δ M R c) : WindowControl u Δ M R c := by
  refine ⟨h.fixed, h.ratio, h.energy, h.modular, ?_⟩
  filter_upwards [h.transport] with k hk
  obtain ⟨L, hr, hrest⟩ := hk
  exact ⟨L, hr.pullback, hrest⟩

variable {n : ℕ} {W : NPointFamily 2} {f g : Fin n → RealTest}

/-- One realization of the ordinary field, its translated compact tests
and the large-diamond domains for a fixed product. -/
def FieldWord.LocalRealization (w : FieldWord E W f g) (Δ : ℝ) : Prop :=
  ∃ (u : ℝ → Window E) (s : Shape) (F : (Point 2 → ℝ) → Point 2 → E),
    OrdinaryCovariance u s F Δ ∧
    (∀ i, w.A i w.Ω = F (f i) 0 ∧ w.T i w.Ω = F (shiftDerivative (f i) time) 0 ∧
      w.B i w.Ω = F (g i) 0) ∧
    ∀ᶠ R : ℝ in atTop, ∃ (M : ModularAction E) (H : E → E) (D : Set E) (c : ℝ),
      WordDomain w.word (radiusVariation w.T w.B R) M H D ∧ M.GroupLaw ∧ WindowInput u Δ M R c

/-- The real-time input on the given Wightman family. It involves no
special conformal transformations of the field or its test functions
beyond the explicit polynomial expression for g. -/
def HasDiamondData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Δ : ℝ) (W : NPointFamily 2) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest), (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
    ∀ g : Fin n → RealTest, (∀ i x, g i x = realTimeVariation Δ (f i) x) →
      ∃ w : FieldWord E W f g, w.LocalRealization Δ

variable [CompleteSpace E]

/-- The field words, domain approximation and ordinary window motions
imply the full polynomial differential identity at every arity. -/
theorem HasDiamondData.realTimeWard (h : HasDiamondData E Δ W) (hΔ : Δ < 1) :
    RealTimeWard Δ W := by
  apply realTimeWard_of_windows (E := E) hΔ
  intro n f hf g hg
  obtain ⟨w, u, s, F, ho, hv, hr⟩ := h n f hf g hg
  refine ⟨w, ?_⟩
  filter_upwards [hr] with R hR
  obtain ⟨M, H, D, c, hd, hm, hc⟩ := hR
  refine ⟨M, H, D, hd, hm, fun i => ⟨u, c, hc.control, ?_⟩⟩
  rw [(hv i).1, (hv i).2.1, (hv i).2.2]
  exact ho.windowLimits (hf i) (hg i)

end UniqueCFT.Diamond
end
