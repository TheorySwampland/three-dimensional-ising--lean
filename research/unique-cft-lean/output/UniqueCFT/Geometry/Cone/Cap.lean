module

public import UniqueCFT.Geometry.Cone.Height

/-! Removal of the tilt cutoff by monotone convergence on each side.
The finite measure used at one cutoff is never compared with that at
another. Finiteness of the final vertical average follows from the given
integrability of the cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Convergence of the integrals to a finite number controls the integral
of the limit for a pointwise increasing sequence, even with signed values. -/
private theorem integrable_of_monotone {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {b : ℝ}
    (hi : ∀ n, Integrable (g n) turn)
    (hm : ∀ᵐ θ ∂turn, Monotone (fun n => g n θ))
    (ht : ∀ᵐ θ ∂turn, Tendsto (fun n => g n θ) atTop (𝓝 (G θ)))
    (hb : Tendsto (fun n => ∫ θ, g n θ ∂turn) atTop (𝓝 b)) :
    Integrable G turn := by
  let u (n : ℕ) (θ : ℝ) := g n θ - g 0 θ
  have hu (n : ℕ) : Integrable (u n) turn := (hi n).sub (hi 0)
  have heq (n : ℕ) : (∫⁻ θ, ‖u n θ‖ₑ ∂turn) =
      ENNReal.ofReal ((∫ θ, g n θ ∂turn) - ∫ θ, g 0 θ ∂turn) := by
    rw [← integral_sub (hi n) (hi 0),
      ofReal_integral_eq_lintegral_ofReal (hu n) (by
        filter_upwards [hm] with θ hθ using sub_nonneg.mpr (hθ (Nat.zero_le n)))]
    apply lintegral_congr_ae
    filter_upwards [hm] with θ hθ
    rw [← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ u n θ from
      sub_nonneg.mpr (hθ (Nat.zero_le n)))]
  have hdiff : Integrable (fun θ => G θ - g 0 θ) turn := by
    apply integrable_of_tendsto (G := u) _ (fun n => (hu n).1)
    · simp_rw [heq]
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        (hb.sub_const (∫ θ, g 0 θ ∂turn))).liminf_eq.trans_ne ENNReal.ofReal_ne_top
    · filter_upwards [ht] with θ hθ using hθ.sub_const _
  have hs : Integrable (fun θ => G θ - g 0 θ + g 0 θ) turn := hdiff.add (hi 0)
  simpa only [sub_add_cancel] using hs

/-- The finite identity passes to increasing limits as soon as the cap
itself has integrable angular readings. -/
theorem EqualMean.mono_limit {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ}
    (h : ∀ n, EqualMean (f n) (g n)) (hF : Integrable F turn)
    (hf : ∀ᵐ θ ∂turn, Monotone (fun n => f n θ))
    (hg : ∀ᵐ θ ∂turn, Monotone (fun n => g n θ))
    (hp : ∀ᵐ θ ∂turn, Tendsto (fun n => f n θ) atTop (𝓝 (F θ)))
    (hq : ∀ᵐ θ ∂turn, Tendsto (fun n => g n θ) atTop (𝓝 (G θ))) :
    EqualMean F G := by
  have hi (n) := (h n).right
  have hlim := integral_tendsto_of_tendsto_of_monotone (fun n => (h n).left) hF hf hp
  have hlim' : Tendsto (fun n => ∫ θ, g n θ ∂turn) atTop (𝓝 (∫ θ, F θ ∂turn)) :=
    hlim.congr fun n => (div_left_inj₀ turn_pos.ne').mp (h n).eq
  have hG := integrable_of_monotone hi hg hq hlim'
  have heq := tendsto_nhds_unique hlim' (integral_tendsto_of_tendsto_of_monotone hi hG hg hq)
  exact ⟨hF, hG, congrArg (· / _) heq⟩

/-- Data on the common domain at one end of a diamond. Left continuity
of the vertical reading records convergence under exhaustion from within. -/
structure CapReading (ν : Measure (ℝ × ℝ)) (t : ℝ) (H : ℝ → ℝ → ℝ) (C L : ℝ → ℝ) : Prop where
  positive : 0 < t
  height : ∀ ε ∈ Ioc (0 : ℝ) 1, HeightReading ν ε t (H ε) L
  cap : Integrable C turn
  tiltMono : ∀ᵐ θ ∂turn, AntitoneOn (fun ε => H ε θ) (Ioc 0 1)
  tiltLimit : ∀ᵐ θ ∂turn, Tendsto (fun ε => H ε θ) (𝓝[>] 0) (𝓝 (C θ))
  verticalMono : MonotoneOn L (Ici t)
  verticalLimit : ∀ a ∈ Ici t, ContinuousWithinAt L (Icc t a) a

/-- The finite-angle equalities are sufficient to pass to the cone.
The same lemma applies to a measure representation or to a direct
comparison of opposite angular phases. -/
theorem EqualMean.tilt_limit {t : ℝ} {H : ℝ → ℝ → ℝ} {C L : ℝ → ℝ}
    (ht : 0 < t) (hh : ∀ ε ∈ Ioc (0 : ℝ) 1, EqualMean (H ε) (fun θ => L (t / cut ε θ)))
    (hi : Integrable C turn)
    (hm : ∀ᵐ θ ∂turn, AntitoneOn (fun ε => H ε θ) (Ioc 0 1))
    (hl : ∀ᵐ θ ∂turn, Tendsto (fun ε => H ε θ) (𝓝[>] 0) (𝓝 (C θ)))
    (hv : MonotoneOn L (Ici t)) (hc' : ∀ a ∈ Ici t, ContinuousWithinAt L (Icc t a) a) :
    EqualMean C (fun θ => L (t / z θ)) := by
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he (n) : e n ∈ Ioc (0 : ℝ) 1 := by
    unfold e
    exact ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  have hem : Antitone e := fun i j hij =>
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hel : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hep : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hel, Eventually.of_forall fun n => (he n).1⟩
  have hc (n θ) := cut_mem (he n).2 θ
  have hcp (n θ) := (he n).1.trans_le (hc n θ).1
  have ha (n θ) := (length_mem ht (he n).1 (he n).2 θ).1
  apply EqualMean.mono_limit (f := fun n => H (e n))
    (g := fun n θ => L (t / cut (e n) θ))
    (fun n => hh _ (he n)) hi
  · filter_upwards [hm] with θ hθ i j hij
    exact hθ (he j) (he i) (hem hij)
  · filter_upwards with θ i j hij
    exact hv (ha i θ) (ha j θ) (div_le_div_of_nonneg_left ht.le
      (hcp j θ) (cut_mono θ (hem hij)))
  · filter_upwards [hl] with θ hθ using hθ.comp hep
  · filter_upwards [z_pos_ae] with θ hθ
    have hz : t / z θ ∈ Ici t :=
      (le_div_iff₀ hθ).mpr (mul_le_of_le_one_right ht.le (z_mem θ).2)
    apply (hc' _ hz).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    have hcut : Tendsto (fun n => cut (e n) θ) atTop (𝓝 (z θ)) := by
      simpa only [zero_add, sub_zero, one_mul, cut] using
        hel.add ((hel.const_sub 1).mul_const (z θ))
    refine ⟨(tendsto_const_nhds (x := t)).div hcut hθ.ne', Eventually.of_forall fun n => ⟨ha n θ, ?_⟩⟩
    exact div_le_div_of_nonneg_left ht.le hθ (by
      simpa only [cut, zero_add, sub_zero, one_mul] using cut_mono θ (he n).1.le)

/-- Angular form of the cap identity at either endpoint. Reversing time
amounts to using the other vertical reading in the same theorem. -/
theorem CapReading.equalMean {ν : Measure (ℝ × ℝ)} {t : ℝ} {H : ℝ → ℝ → ℝ}
    {C L : ℝ → ℝ} (h : CapReading ν t H C L) :
    EqualMean C (fun θ => L (t / z θ)) :=
  EqualMean.tilt_limit h.positive
    (fun _ he => (h.height _ he).equalMean h.positive he.1 he.2)
    h.cap h.tiltMono h.tiltLimit h.verticalMono h.verticalLimit

end UniqueCFT.Geometry.Cone
end
