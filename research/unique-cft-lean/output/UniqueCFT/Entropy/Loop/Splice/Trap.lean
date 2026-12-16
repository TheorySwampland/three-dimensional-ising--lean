module

public import UniqueCFT.Entropy.Loop.Splice.Reserve

/-! Compare conditioning sets agreeing on the short plates and
trapped by the two large tangent disks outside the common window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set MeasureTheory Metric

structure Trap (g : Bend) (ρ r : ℝ) (K : Set ℂ) : Prop extends g.Common r K where
  inner : ball (pole ρ) ρ ⊆ K
  outer : g.flip (ball (pole ρ) ρ) ⊆ Kᶜ

def adjusted (g : Bend) (ρ r : ℝ) (K : Set ℂ) :=
  (K \ g.zone) ∪ ((g.zone ∩ g.front r) \ g.flip (g.filled ρ))

variable {g : Bend} {ρ r : ℝ} {K J : Set ℂ} {z : ℂ}
    {S : Finset Site → ℝ} {M : ℝ}

theorem Trap.pressure (h : g.Trap ρ r K) (hd : g.Reserve ρ) (hr : r ∈ g.interval)
    (hz : z ∈ g.active) (S : Finset Site → ℝ) :
    TwoSided.pressure S K z = TwoSided.pressure S (g.adjusted ρ r K) z := by
  apply TwoSided.pressure_congr
  filter_upwards [g.avoid hz r] with a ha i hi
  let w := z + rotation a (embed i)
  by_cases hw : w ∈ g.zone
  · have he : w ∈ g.front r → w ∉ g.flip (g.filled ρ) := fun hf hv =>
      (g.front_rev (ha i hi).1).mp hf (hd.front (g.opposite hr) hv)
    exact (h.agrees w hw (ha i hi)).trans ⟨fun hh => Or.inr ⟨⟨hw,hh⟩,he hh⟩,
      fun hh => (hh.resolve_left fun hv => hv.2 hw).1.2⟩
  exact ⟨fun hh => Or.inl ⟨hh,hw⟩,fun hh => (hh.resolve_right fun hv => hw hv.1.1).1⟩

theorem Trap.fits (h : g.Trap ρ r K) (hd : g.Reserve ρ) (hr : r ∈ g.interval)
    (he : g.clock z = r) :
    Fits g.active (g.filled ρ) (g.flip (g.filled ρ)) (g.adjusted ρ r K) g.clock z := by
  refine ⟨(h.measurable.diff g.measurable_zone).union
    ((g.measurable_zone.inter (g.measurable_front r)).diff (g.window_far ρ).measurable),
    ?_,?_,?_,?_⟩
  · intro w hw
    by_cases ha : w ∈ g.zone
    · exact Or.inr ⟨⟨ha,hd.front hr hw⟩,disjoint_left.mp hd.sides hw⟩
    exact Or.inl ⟨h.inner (hw.resolve_left fun hb => ha (Or.inl hb.1)),ha⟩
  · rintro w hw (hx|hx)
    · change g.rev w ∈ g.plate ∪ ball (pole ρ) ρ at hw
      have ha : g.rev w ∈ ball (pole ρ) ρ := hw.resolve_left fun hb => hx.2 (Or.inr hb.1)
      exact h.outer ha hx.1
    exact hx.2 hw
  · intro w hw hx
    rw [he] at hx
    exact Or.inr ⟨⟨Or.inl (g.active_box hw),g.front_early hr hw.1 hx⟩,
      disjoint_left.mp hd.far hw⟩
  rintro w hw hx (ha|ha)
  · exact ha.2 (Or.inl (g.active_box hw))
  rw [he] at hx
  exact g.front_late hr hw.1 hx ha.1.2

def cost (g : Bend) (ρ : ℝ) (S : Finset Site → ℝ) :=
  (byTime g.clock g.measurable_clock).loss S g.active (g.filled ρ) (g.flip (g.filled ρ))

theorem Reserve.nonneg (hd : g.Reserve ρ) (hs : Submodular S) (hm : SiteBound S M) :
    ∀ z, 0 ≤ g.cost ρ S z :=
  Order.loss_nonneg _ hs hm g.window_active (g.window_filled ρ) (g.window_far ρ)
    hd.near hd.far hd.sides

theorem Reserve.integral (hd : g.Reserve ρ) (hs : Submodular S)
    (ht : TranslationInvariant S) (hm : SiteBound S M) (he : ExteriorDecay S) :
    IntegrableOn (g.cost ρ S) g.active ∧ (∫ z in g.active, g.cost ρ S z) =
      exchange S g.active (g.filled ρ) (g.flip (g.filled ρ)) :=
  ⟨Order.integrable_loss _ hm g.window_active (g.window_filled ρ) (g.window_far ρ),
    Order.loss_integral _ hs ht hm he g.window_active (g.window_filled ρ) (g.window_far ρ)
      hd.near hd.far⟩

theorem Trap.compare (h : g.Trap ρ r K) (k : g.Trap ρ r J) (hd : g.Reserve ρ)
    (hs : Submodular S) (hm : SiteBound S M) (hr : r ∈ g.interval)
    (hz : z ∈ g.active) (he : g.clock z = r) :
    |TwoSided.pressure S K z - TwoSided.pressure S J z| ≤ g.cost ρ S z := by
  rw [h.pressure hd hr hz,k.pressure hd hr hz]
  exact (h.fits hd hr he).bound (k.fits hd hr he) hs hm g.window_active
    (g.window_filled ρ) (g.window_far ρ) g.measurable_clock (g.untied hz)

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
