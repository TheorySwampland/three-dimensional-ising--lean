module

public import UniqueCFT.Entropy.Roll.Protect
public import UniqueCFT.Geometry.Roll.Band

/-! The actual tapered guards and the two sectors that pay for their
nonlocal portions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open Geometry.Collar.Band Geometry.Roll Metric Set MeasureTheory

variable {S : Finset Site → ℝ} {M s r t η δ : ℝ} {W : ℂ → Set ℂ}

theorem window_guard (s r t η : ℝ) (i : Bool) : Window (guard s r t η i) :=
  ⟨guard_measurable _ _ _ _ _, (window_annulus s r).bounded.subset (guard_subset i)⟩

theorem window_wing (s r t η : ℝ) (i : Bool) : Window (Geometry.Collar.Band.wing s r t η i) :=
  ⟨wing_measurable _ _ _ _ _, (window_annulus s r).bounded.subset (wing_subset i)⟩

theorem window_pay (s r δ : ℝ) (i : Bool) : Window (pay s r δ i) :=
  ⟨pay_measurable _ _ _ _, (window_annulus s r).bounded.subset fun _ hz => hz.1⟩

theorem window_focus (s r t η δ : ℝ) : Window (focus s r t η δ) :=
  ⟨focus_measurable _ _ _ _ _, (window_annulus s r).bounded.subset fun _ hz => hz.1⟩

theorem band_cover (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|) :
    Cover s r (guard s r t η true) (guard s r t η false) (pay s r δ true) (pay s r δ false)
      (Geometry.Collar.Band.wing s r t η true) (Geometry.Collar.Band.wing s r t η false)
      (focus s r t η δ) :=
  ⟨h.inner, window_guard _ _ _ _ _, window_guard _ _ _ _ _, window_pay _ _ _ _,
    window_pay _ _ _ _, window_wing _ _ _ _ _, window_wing _ _ _ _ _, window_focus _ _ _ _ _,
    guard_subset _, guard_subset _, fun _ hz => hz.1, fun _ hz => hz.1, wing_subset _,
    focus_wing h, guards, wings, pay_disjoint h hδ hd _, pay_disjoint h hδ hd _, focus_both,
    h.cover, pay_cover hδ.le⟩

def payment (S : Finset Site → ℝ) (s r t η δ : ℝ) (i : Bool) :=
  ∫ z in pay s r δ i, loss S (guard s r t η i) z

def middle (S : Finset Site → ℝ) (s r t η : ℝ) :=
  Geometry.conditional (Geometry.planeReading S) (base s r t η)
    (Geometry.Collar.Band.wing s r t η true) (Geometry.Collar.Band.wing s r t η false)

theorem band (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|)
    (hs : StripEntropy S M) (hw : Probe W)
    (he : ∀ z ∈ focus s r t η δ, W z ⊆ shell s r)
    (hz : ∀ z ∈ focus s r t η δ, Disjoint (W z) (Geometry.Collar.Band.wing s r t η true)) :
    (∫ z in focus s r t η δ, loss S (W z) z) ≤
      payment S s r t η δ true + payment S s r t η δ false + middle S s r t η := by
  unfold middle
  rw [← h.fill, union_assoc]
  apply (band_cover h hδ hd).average hs hw
  intro z hw' w hw''
  rcases h.cover (he z hw' hw'') with (h₁|h₂)|h₃
  · exact Or.inl h₁
  · exact (disjoint_left.mp (hz z hw') hw'' h₂).elim
  exact Or.inr h₃

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
