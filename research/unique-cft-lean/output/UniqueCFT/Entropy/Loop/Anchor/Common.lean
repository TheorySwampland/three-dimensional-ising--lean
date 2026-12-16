module

public import UniqueCFT.Entropy.Loop.Anchor.Front
import Mathlib.Tactic.Linarith

/-! Exact comparison at one root in the swept layer. Changing either
boundary convention on the two circles or their bisector leaves the
rooted pressure unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set MeasureTheory Metric Filter Real

variable (g : Bend) {z : ℂ} {r : ℝ} {K J : Set ℂ}
    {S : Finset Site → ℝ} {M : ℝ}

def zone := g.box ∪ g.flip g.box

theorem measurable_zone : MeasurableSet g.zone := by
  have hb : MeasurableSet g.box :=
    (measurableSet_le measurable_const Complex.measurable_re).inter
      ((measurableSet_le Complex.measurable_re measurable_const).inter
        ((measurableSet_lt measurable_const Complex.measurable_im).inter
          (measurableSet_lt Complex.measurable_im measurable_const)))
  exact hb.union (hb.preimage g.measurable_rev)

def Regular (r : ℝ) (z : ℂ) :=
  g.pivot z ≠ r ∧ dist z (pole r) ≠ r ∧ dist (g.rev z) (pole (g.T-r)) ≠ g.T-r

structure Common (r : ℝ) (K : Set ℂ) : Prop where
  measurable : MeasurableSet K
  agrees : ∀ z ∈ g.zone, g.Regular r z → (z ∈ K ↔ z ∈ g.front r)

theorem avoid (hz : z ∈ g.active) (r : ℝ) :
    ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 → g.Regular r (z + rotation a (embed i)) := by
  have hp := ae_avoid_line z (cos g.α / sin g.α) (-1) r (Or.inr (by norm_num))
  have h₁ := ae_avoid_circle (z := z) (r := r) (c := pole r)
    (fun h => hz.1.1.1.ne' (congrArg Complex.re h))
  have h₂ := ae_avoid_circle (z := z) (r := g.T-r) (c := g.rev (pole (g.T-r))) (by
    intro h
    have he : z.re = g.X-0 := congrArg Complex.re h
    exact hz.1.1.2.ne (by simpa only [sub_zero] using he))
  have hx (w : ℂ) : dist (g.rev w) (pole (g.T-r)) =
      dist w (g.rev (pole (g.T-r))) := by
    have h : g.rev w - pole (g.T-r) = -(w - g.rev (pole (g.T-r))) := by
      apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.neg_re,
        Complex.neg_im,Layout.rev] <;> ring
    rw [dist_eq_norm,dist_eq_norm,h,norm_neg]
  filter_upwards [hp,h₁,h₂] with a hp h₁ h₂ i hi
  refine ⟨fun he => hp i hi ?_,h₁ i hi,by rw [hx]; exact h₂ i hi⟩
  rw [← he,pivot]
  ring

theorem untied (hz : z ∈ g.active) : Untied g.active g.clock z := by
  filter_upwards [g.avoid hz (g.clock z)] with a ha i hi hw
  let w := z + rotation a (embed i)
  have hh := ha i hi
  have hr : 0 < g.clock z := by linarith only [hz.2.1,g.total]
  have hu : 0 < g.T - g.clock z := by linarith only [hz.2.2,g.total]
  intro he
  rcases le_total (g.pivot w) (g.clock z) with h|h
  · exact hh.2.1 ((radiusAt_eq hw.1.2.2 hr).mp ((g.left hw.1 h).2.mp he))
  exact hh.2.2 ((radiusAt_eq (g.rev_core hw.1).2.2 hu).mp ((g.right hw.1 h).2.mp he))

def patch (r : ℝ) (K : Set ℂ) := (K \ g.zone) ∪ ((g.zone ∩ g.front r) \ g.flip g.plate)

theorem Common.pressure {g : Bend} (h : g.Common r K) (hr : r ∈ g.interval)
    (hz : z ∈ g.active) (S : Finset Site → ℝ) :
    TwoSided.pressure S K z = TwoSided.pressure S (g.patch r K) z := by
  apply TwoSided.pressure_congr
  filter_upwards [g.avoid hz r] with a ha i hi
  let w := z + rotation a (embed i)
  by_cases hw : w ∈ g.zone
  · have he : w ∈ g.front r → w ∉ g.flip g.plate := fun hf hv =>
      (g.front_rev (ha i hi).1).mp hf (g.plate_front (g.opposite hr) hv)
    exact (h.agrees w hw (ha i hi)).trans ⟨fun hh => Or.inr ⟨⟨hw,hh⟩,he hh⟩,
      fun hh => (hh.resolve_left fun hv => hv.2 hw).1.2⟩
  exact ⟨fun hh => Or.inl ⟨hh,hw⟩,fun hh => (hh.resolve_right fun hv => hw hv.1.1).1⟩

theorem Common.fits {g : Bend} (h : g.Common r K) (hr : r ∈ g.interval)
    (_hz : z ∈ g.active) (he : g.clock z = r) :
    Fits g.active g.plate (g.flip g.plate) (g.patch r K) g.clock z := by
  have hh : g.flip g.plate ⊆ g.zone := fun _ hw => Or.inr hw.1
  refine ⟨(h.measurable.diff g.measurable_zone).union
    ((g.measurable_zone.inter (g.measurable_front r)).diff g.window_upper.measurable),
    fun _ hw => Or.inr ⟨⟨Or.inl hw.1,g.plate_front hr hw⟩,
      disjoint_left.mp g.plate_disjoint hw⟩,?_,?_,?_⟩
  · rintro w hw (hx|hx)
    · exact hx.2 (hh hw)
    exact hx.2 hw
  · intro w hw hx
    rw [he] at hx
    exact Or.inr ⟨⟨Or.inl (g.active_box hw),g.front_early hr hw.1 hx⟩,
      disjoint_left.mp g.junction.ad hw⟩
  rintro w hw hx (ha|ha)
  · exact ha.2 (Or.inl (g.active_box hw))
  rw [he] at hx
  exact g.front_late hr hw.1 hx ha.1.2

def price (S : Finset Site → ℝ) :=
  (byTime g.clock g.measurable_clock).loss S g.active g.plate (g.flip g.plate)

theorem price_nonneg (hs : Submodular S) (hm : SiteBound S M) :
    ∀ z, 0 ≤ g.price S z :=
  Order.loss_nonneg _ hs hm g.window_active g.window_plate g.window_upper
    g.junction.ab g.junction.ad g.junction.bd

theorem price_integral (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (he : ExteriorDecay S) :
    IntegrableOn (g.price S) g.active ∧ (∫ z in g.active, g.price S z) =
      exchange S g.active g.plate (g.flip g.plate) :=
  ⟨Order.integrable_loss _ hm g.window_active g.window_plate g.window_upper,
    Order.loss_integral _ hs ht hm he g.window_active g.window_plate g.window_upper
      g.junction.ab g.junction.ad⟩

theorem Common.compare {g : Bend} (h : g.Common r K) (k : g.Common r J)
    (hs : Submodular S) (hm : SiteBound S M) (hr : r ∈ g.interval)
    (hz : z ∈ g.active) (he : g.clock z = r) :
    |TwoSided.pressure S K z - TwoSided.pressure S J z| ≤ g.price S z := by
  rw [h.pressure hr hz,k.pressure hr hz]
  exact (h.fits hr hz he).bound (k.fits hr hz he) hs hm g.window_active g.window_plate
    g.window_upper g.measurable_clock (g.untied hz)

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
