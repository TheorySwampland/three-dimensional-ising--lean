module

public import UniqueCFT.Entropy.Curve.Probe
import UniqueCFT.Entropy.SweepAnnulus

/-! Monotonicity of the full inclusion increment survives a common
rotation and translation average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set MeasureTheory

variable (S : Finset Site → Finset Site → ℝ)
    {P B Q C V X : Set ℂ} {N : ℝ}

def sitesAt (N : ℝ) (ω : Circle × ℂ) (B : Set ℂ) := sites ω (magnify N B)

theorem sitesAt_union (hN : 0 < N) (hb : Window B) (hv : Window V) (ω : Circle × ℂ) :
    sitesAt N ω (B ∪ V) = sitesAt N ω B ∪ sitesAt N ω V := by
  unfold sitesAt
  rw [show magnify N (B ∪ V) = magnify N B ∪ magnify N V from image_union _ _ _]
  exact sites_union (hb.magnify hN).bounded (hv.magnify hN).bounded ω

theorem sitesAt_disjoint (hN : 0 < N) (hb : Window B) (hv : Window V)
    (hd : Disjoint B V) (ω : Circle × ℂ) :
    Disjoint (sitesAt N ω B) (sitesAt N ω V) :=
  sites_disjoint (hb.magnify hN) (hv.magnify hN) (scaled_disjoint hN hd) ω

def sampleIncrement (N : ℝ) (P B Q C V : Set ℂ) (ω : Circle × ℂ) :=
  siteIncrement S (sitesAt N ω P) (sitesAt N ω B)
    (sitesAt N ω Q) (sitesAt N ω C) (sitesAt N ω V)

theorem sampleIncrement_eq (hN : 0 < N) (hp : Window P) (hb : Window B) (hq : Window Q)
    (hc : Window C) (hv : Window V) :
    Integrable (sampleIncrement S N P B Q C V) law ∧
      (∫ ω, sampleIncrement S N P B Q C V ω ∂law) = increment S N P B Q C V := by
  have he : sampleIncrement S N P B Q C V =
      (pinValue S N P (B ∪ V) - pinValue S N P B) -
      (pinValue S N Q (C ∪ V) - pinValue S N Q C) := by
    funext ω
    change siteIncrement S _ _ _ _ _ =
      (S (sitesAt N ω P) (sitesAt N ω (B ∪ V)) - S (sitesAt N ω P) (sitesAt N ω B)) -
      (S (sitesAt N ω Q) (sitesAt N ω (C ∪ V)) - S (sitesAt N ω Q) (sitesAt N ω C))
    rw [sitesAt_union hN hb hv,sitesAt_union hN hc hv]
    rfl
  have h₁ := pinValue_integrable S hN hp (hb.union hv)
  have h₂ := pinValue_integrable S hN hp hb
  have h₃ := pinValue_integrable S hN hq (hc.union hv)
  have h₄ := pinValue_integrable S hN hq hc
  rw [he,integral_sub' (h₁.sub h₂) (h₃.sub h₄),integral_sub' h₁ h₂,integral_sub' h₃ h₄]
  exact ⟨(h₁.sub h₂).sub (h₃.sub h₄),rfl⟩

def ProbeMonotone (P B Q C V : Set ℂ) : Prop :=
  ∀ ⦃N : ℝ⦄, 0 < N → ∀ ⦃X : Set ℂ⦄, Window X → X ⊆ V →
    increment S N P B Q C X ≤ increment S N P B Q C V

theorem ProbeMonotone.of_site (hp : Window P) (hb : Window B) (hq : Window Q)
    (hc : Window C) (hv : Window V)
    (h : ∀ ⦃N : ℝ⦄, 0 < N → ∀ (ω : Circle × ℂ) (A : Finset Site), A ⊆ sitesAt N ω V →
      siteIncrement S (sitesAt N ω P) (sitesAt N ω B)
        (sitesAt N ω Q) (sitesAt N ω C) A ≤ sampleIncrement S N P B Q C V ω) :
    ProbeMonotone S P B Q C V := by
  intro N hN X hx hi
  obtain ⟨h₁,e₁⟩ := sampleIncrement_eq S hN hp hb hq hc hx
  obtain ⟨h₂,e₂⟩ := sampleIncrement_eq S hN hp hb hq hc hv
  rw [← e₁,← e₂]
  exact integral_mono h₁ h₂ fun ω => h hN ω _ (sites_mono (hv.magnify hN).bounded (image_mono hi) ω)

theorem ProbeMonotone.nonneg {S : Finset Site → Finset Site → ℝ}
    (h : ProbeMonotone S P B Q C V) (hN : 0 < N) : 0 ≤ increment S N P B Q C V := by
  simpa only [increment,conditionalEntropy,union_empty,sub_self] using
    h hN window_empty (empty_subset _)

end UniqueCFT.Entropy.Sweep.Curve
end
