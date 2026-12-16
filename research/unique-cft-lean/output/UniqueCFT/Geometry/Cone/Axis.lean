module

public import UniqueCFT.Geometry.Cone.Exhaustion
public import UniqueCFT.Geometry.Cone.TwoEnds

/-! The two ends along an axis. Positive height data at each long length
give interval monotonicity and Borel measurability on the long domain. The
short lengths are never sampled and may be given the value zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Filter Set
open scoped Topology

/-- Scalar data used by the two-ended Abel comparison. The cutoff
argument may come from a height measure or directly from a valuation. -/
def HasCap (l : ℝ → ℝ) (t b : ℝ) : Prop :=
  0 < t → AverageAt l t b ∧ MonotoneOn l (Ici t) ∧
    ∀ a ∈ Ici t, ContinuousWithinAt l (Icc t a) a

/-- The positive-height criterion remains a sufficient input. -/
theorem HasCap.of_heights {l : ℝ → ℝ} {t b : ℝ}
    (h : ∃ (ν : Measure (ℝ × ℝ)) (H : ℝ → ℝ → ℝ) (C : ℝ → ℝ),
      AllHeights ν t H l ∧ Integrable C turn ∧
        (∀ᵐ θ ∂turn, Tendsto (fun ε => H ε θ) (𝓝[>] 0) (𝓝 (C θ))) ∧ mean C = b) :
    HasCap l t b := by
  obtain ⟨_,_,_,hH,hi,hc,rfl⟩ := h
  exact fun ht => ⟨hH.averageAt ht hi hc,hH.vertical_monotone ht,
    fun _ ha => hH.vertical_continuous ht ha⟩

/-- All data are local to the long intervals of one time axis. -/
structure AxisHeights (a p : ℝ) (q : ℝ → ℝ) (L : ℝ → ℝ → ℝ) : Prop where
  base : 0 ≤ a
  positive : ∀ T, 0 ≤ q T
  forward : ∀ T t : ℝ, a < t → HasCap (L T) t (p * t - q (T + t) / t)
  backward : ∀ T t : ℝ, a < t →
    HasCap (fun r => L (T - r) r) t (p * t - q (T - t) / t)

variable {a p t b : ℝ} {q : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

theorem HasCap.average {l : ℝ → ℝ} (h : HasCap l t b) (ht : 0 < t) : AverageAt l t b :=
  (h ht).1

theorem HasCap.monotone {l : ℝ → ℝ} (h : HasCap l t b) (ht : 0 < t) :
    MonotoneOn l (Ici t) :=
  (h ht).2.1

/-- A value strictly above a threshold stays above it on some shorter
interval with the same fixed endpoint. -/
theorem HasCap.shorten {l : ℝ → ℝ} {d c : ℝ} (h : HasCap l t b) (ht : 0 < t)
    (hd : t < d) (hc : c < l d) : ∃ r ∈ Ioo t d, c < l r := by
  have hl : Tendsto l (𝓝[<] d) (𝓝 (l d)) :=
    ((h ht).2.2 d hd.le).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT hd)))
  exact ((show ∀ᶠ r in 𝓝[<] d, r ∈ Ioo t d from Ioo_mem_nhdsLT hd).and
    (hl.eventually (lt_mem_nhds hc))).exists

/-- Enlarge the right endpoint, then the left endpoint of the interval. -/
theorem AxisHeights.inclusion (h : AxisHeights a p q L) {x y u v : ℝ}
    (hl : a < y - x) (hu : u ≤ x) (hv : y ≤ v) : L x (y - x) ≤ L u (v - u) := by
  have hm := (h.forward x _ hl).monotone (h.base.trans_lt hl)
  have hxy : y - x ≤ v - x := sub_le_sub hv le_rfl
  have h₁ := hm le_rfl hxy hxy
  have h₂ := hl.trans_le hxy
  have hn := (h.backward v _ h₂).monotone (h.base.trans_lt h₂)
  have h₃ : v - x ≤ v - u := sub_le_sub le_rfl hu
  exact h₁.trans (by simpa only [sub_sub_cancel] using hn le_rfl h₃ h₃)

/-- Every strict superlevel admits a smaller interval still in the same
superlevel, leaving room to perturb both endpoints. -/
private theorem AxisHeights.inner (h : AxisHeights a p q L) {x d c : ℝ}
    (hd : a < d) (hc : c < L x d) :
    ∃ u v, x < u ∧ v < x + d ∧ a < v - u ∧ c < L u (v - u) := by
  obtain ⟨t, ht, htd⟩ := exists_between hd
  have ht' := h.base.trans_lt ht
  obtain ⟨r, hr, hcr⟩ := (h.forward x t ht).shorten ht' htd hc
  have hcr' : c < L (x + r - r) r := by simpa only [add_sub_cancel_right]
  obtain ⟨s, hs, hcs⟩ := (h.backward (x + r) t ht).shorten ht' hr.1 hcr'
  refine ⟨x + r - s, x + r, by linarith [hs.2], by linarith [hr.2], ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact ht.trans hs.1
  · rw [sub_sub_cancel]
    exact hcs

/-- A harmless zero extension on all unused short intervals. -/
def longReading (a : ℝ) (L : ℝ → ℝ → ℝ) (T t : ℝ) := if a < t then L T t else 0

theorem AxisHeights.measurable_long (h : AxisHeights a p q L) :
    Measurable (fun w : ℝ × ℝ => longReading a L w.1 w.2) := by
  apply measurable_of_Ioi
  intro c
  let S := {w : ℝ × ℝ | a < w.2 ∧ c < L w.1 w.2}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    obtain ⟨u, v, hu, hv, hd, hc⟩ := h.inner hw.1 hw.2
    have ht : ∀ᶠ z : ℝ × ℝ in 𝓝 w, z.1 < u :=
      (continuous_fst.tendsto w).eventually (gt_mem_nhds hu)
    have hb : ∀ᶠ z : ℝ × ℝ in 𝓝 w, v < z.1 + z.2 :=
      ((continuous_fst.add continuous_snd).tendsto w).eventually (lt_mem_nhds hv)
    filter_upwards [ht, hb] with z hz hz'
    refine ⟨by linarith, ?_⟩
    simpa only [add_sub_cancel_left] using hc.trans_le (h.inclusion hd hz.le hz'.le)
  by_cases hc : c < 0
  · have he : (fun w : ℝ × ℝ => longReading a L w.1 w.2) ⁻¹' Ioi c =
        S ∪ {w | w.2 ≤ a} := by
      ext w
      by_cases hw : a < w.2
      · simp [longReading, hw, S, hw.not_ge]
      · simp [longReading, hw, S, hc, not_lt.mp hw]
    rw [he]
    exact ho.measurableSet.union (measurableSet_le measurable_snd measurable_const)
  · have he : (fun w : ℝ × ℝ => longReading a L w.1 w.2) ⁻¹' Ioi c = S := by
      ext w
      by_cases hw : a < w.2 <;> simp [longReading, hw, S, hc]
    exact he.symm ▸ ho.measurableSet

/-- All analytic and order hypotheses of the two-ended Abel argument
follow from the two families of cap data. -/
theorem AxisHeights.twoEnds (h : AxisHeights a p q L) : TwoEnds a p q (longReading a L) := by
  refine ⟨h.base, h.positive, h.measurable_long, ?_, ?_, ?_⟩
  · intro x y u v hl hu hv
    have he := hl.trans_le (sub_le_sub hv hu)
    simpa only [longReading, ite_eq_left hl, ite_eq_left he] using h.inclusion hl hu hv
  · intro T t ht
    have hp := h.base.trans_lt ht
    exact ((h.forward T t ht).average hp).congr hp
      (fun r hr => by simp only [longReading, ite_eq_left (ht.trans_le hr)]) rfl
  · intro T t ht
    have hp := h.base.trans_lt ht
    exact ((h.backward T t ht).average hp).congr hp
      (fun r hr => by simp only [longReading, ite_eq_left (ht.trans_le hr)]) rfl

end UniqueCFT.Geometry.Cone
end
