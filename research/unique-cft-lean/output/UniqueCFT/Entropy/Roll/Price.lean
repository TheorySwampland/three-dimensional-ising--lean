module

public import UniqueCFT.Entropy.Roll.Charge
public import UniqueCFT.Entropy.Roll.Polar

/-! Pricing one step by the actual loop at the final angle. Only the
current radius varies and the two excluded contact angles stay fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Metric Set MeasureTheory Filter Real

def price (S : Finset Site → ℝ) (d r ψ β c : ℝ) :=
  d*r * ∫ φ in Ioc (β/2) (π-β/2), sin φ * (c - angular S d r ψ φ)

variable {S : Finset Site → ℝ} {M d r κ a b s t β c ε δ : ℝ} {P E : Set ℂ}

theorem indicator_measurable (S : Finset Site → ℝ) (d r c : ℝ) (hw : Window E) :
    Measurable (E.indicator fun z => c - pressure S d r z) :=
  (measurable_const.sub (measurable_pressure S d r)).indicator hw.measurable

theorem indicator_bound (hm : SiteBound S M) (d r c : ℝ) (E : Set ℂ) (z : ℂ) :
    |E.indicator (fun z => c - pressure S d r z) z| ≤ |c| + M := by
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz]
    exact (abs_sub _ _).trans (add_le_add le_rfl (pressure_bound hm _ _ _))
  rw [indicator_of_notMem hz, abs_zero]
  exact add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hm 0 ∅))

theorem priced_layer (g : Gap d r) (h : Submodular S) (hm : SiteBound S M)
    (hs : s ∈ Icc 0 (π/2)) (hb : b ≤ π/2) (hst : s ≤ t) (ht : t ≤ b)
    (hc : rootMean S r ≤ c) (hβ : 0 ≤ β) (hw : Window E) (he : E ⊆ layer d r s t)
    (hi : ∀ θ ∈ Ico s t, ∀ φ ∈ Icc 0 π,
      tracePoint d r θ (capRadius d r φ) ∈ E → φ ∈ Ioo (β/2) (π-β/2)) :
    (∫ z in E, c - pressure S d r z) ≤ (t-s) * price S d r b β c := by
  let F := fun z => c - pressure S d r z
  let q := fun φ => sin φ * (c - angular S d r b φ)
  have hq : IntegrableOn q (Ioc 0 π) :=
    sin_score_integrable (f := F) (measurable_const.sub (measurable_pressure S d r))
      (fun z => (abs_sub _ _).trans (add_le_add le_rfl (pressure_bound hm _ _ z))) d r b
  have hψ : b ∈ Icc (0:ℝ) (π/2) := ⟨hs.1.trans (hst.trans ht), hb⟩
  have hsub : (∫ z in E, c - pressure S d r z) =
      ∫ z in layer d r s t, E.indicator F z := by
    rw [setIntegral_indicator hw.measurable, inter_eq_right.mpr he]
  rw [hsub]
  refine polar_le g hs ⟨hs.1.trans hst, ht.trans hb⟩ hst
    (indicator_measurable S d r c hw) (indicator_bound hm d r c E) hβ hq ?_
  intro θ hθ φ hφ
  have hu : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.1.le hφ.2
  have hw' : 0 ≤ q φ :=
    mul_nonneg hu (sub_nonneg.mpr ((g.angular_le h hm hψ (Ioc_subset_Icc_self hφ)).trans hc))
  by_cases hz : tracePoint d r θ (capRadius d r (π-φ)) ∈ E
  · have hφ' : π-φ ∈ Icc (0:ℝ) π := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have hcut := hi θ hθ (π-φ) hφ' hz
    have hp := angular_anti g h hm ⟨hs.1.trans hθ.1, hθ.2.le.trans (ht.trans hb)⟩ hψ
      (hθ.2.le.trans ht) φ
    have hn : φ ∈ Ioc (β/2) (π-β/2) := ⟨by linarith [hcut.2], by linarith [hcut.1]⟩
    rw [indicator_of_mem hz, indicator_of_mem hn]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp _) hu
  rw [indicator_of_notMem hz, mul_zero]
  by_cases hh : φ ∈ Ioc (β/2) (π-β/2)
  · rwa [indicator_of_mem hh]
  rw [indicator_of_notMem hh]

theorem charge_le_price (g : Gap d (radius d r κ b s)) (hk : 0 < κ)
    (hβ : 0 ≤ β) (hβ' : β ≤ κ) (ha : 0 ≤ a) (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) (hb : b ≤ π/2) (hu : Thin (radius d r κ b s) ε δ) (hne : d * (t-s) ≤ ε)
    (he : d * (t-s) ≤ radius d r κ b s - r)
    (h : Submodular S) (hv : TranslationInvariant S) (hm : SiteBound S M)
    (hw : Window P) (hp : P ⊆ region d r 0 a)
    (hi : P ∩ body d r κ a b s ⊆ ball (orbit d a) r) :
    charge S P d r κ a b t - charge S P d r κ a b s ≤
      (t-s) * price S d (radius d r κ b s) b β (rootMean S (radius d r κ b s-δ)) := by
  apply (charge_step g hk ha hs hst ht hb hu hne he h hv hm hw hp hi).trans
  exact priced_layer g h hm ⟨ha.trans hs, hst.trans (ht.trans hb)⟩ hb hst ht
    (rootMean_antitone h hm (sub_le_self _ (hu.nonneg.trans hu.le))) hβ
      ((body_window _ _ _ _ _ _).sdiff (body_window _ _ _ _ _ _))
      (layer_le g.large hk.le (ha.trans hs) hst (ht.trans hb) g he)
      (fun _ hθ _ hφ hz => trace_interior g hφ hk hβ' hθ he hz)

end UniqueCFT.Entropy.Sweep.Roll
end
