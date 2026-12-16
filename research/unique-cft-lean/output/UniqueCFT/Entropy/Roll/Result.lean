module

public import UniqueCFT.Entropy.Roll.Derivative
public import UniqueCFT.Entropy.Roll.Rate

/-! The entire rolling comparison on a fixed lattice. Only the small
initial charge and the integrated interior cap price are paid. The
physical history at the terminal time is the ordinary arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Metric Real Set MeasureTheory Filter
open scoped Topology Interval

variable {S : Finset Site → ℝ} {M d r κ a b u s β N R : ℝ} {P : Set ℂ}

theorem gap_le (g : Gap d (radius d r κ b u)) (hk : 0 ≤ κ) (hr : 0 < r)
    (hs : s ∈ Icc u b) : Gap d (radius d r κ b s) :=
  ⟨hr.trans_le (radius_ge g.large hk hs.2), (mul_le_mul_of_nonneg_left
    (radius_anti g.large hk hs.1) (by norm_num : (0:ℝ) ≤ 3)).trans g.margin⟩

theorem rolling (g : Gap d (radius d r κ b u)) (hr : 0 < r) (hk : 0 < κ)
    (hβ : 0 ≤ β) (hβ' : β ≤ κ) (ha : 0 ≤ a) (hu : a ≤ u) (ht : u ≤ b) (hb : b ≤ π/2)
    (h : Submodular S) (hv : TranslationInvariant S) (hm : SiteBound S M)
    (hw : Window P) (hp : P ⊆ region d r 0 a)
    (hi : ∀ s ∈ Ioo u b, P ∩ body d r κ a b s ⊆ ball (orbit d a) r) :
    charge S P d r κ a b b - charge S P d r κ a b u ≤
      ∫ s in u..b, rate S d (radius d r κ b s) b β := by
  have hc := regular (a := a) hm hw g.large hr hk.le ht
  rw [← hc.integral_deriv_eq_sub]
  apply intervalIntegral.integral_mono_ae_restrict ht hc.intervalIntegrable_deriv
    (rate_integrable h hm g.large hr hk.le ht β)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  have hd := hc.ae_differentiableAt
  rw [uIcc_of_le ht] at hd
  filter_upwards [hd] with s hs hmem
  have hst := Ioo_subset_Icc_self hmem
  exact deriv_le (gap_le g hk.le hr hst) hk hβ hβ' ha (hu.trans hst.1) hmem.2 hb
    h hv hm hw hp (hi s hmem) (hs hst)

theorem comparison (g : Gap d (radius d r κ b u)) (hr : 0 < r) (hk : 0 < κ)
    (hβ : 0 ≤ β) (hβ' : β ≤ κ) (ha : 0 ≤ a) (hu : a ≤ u) (ht : u ≤ b) (hb : b ≤ π/2)
    (h : StripEntropy S M) (hw : Window P) (hp : P ⊆ region d r 0 a)
    (hi : ∀ s ∈ Ioo u b, P ∩ body d r κ a b s ⊆ ball (orbit d a) r) :
    Geometry.conditional (Geometry.planeReading S) (ball (orbit d a) r) (region d r a b) P ≤
      Geometry.conditional (Geometry.planeReading S) (ball (orbit d a) r) (body d r κ a b u) P +
        ∫ s in u..b, rate S d (radius d r κ b s) b β := by
  have he := rolling g hr hk hβ hβ' ha hu ht hb h.submod h.translate h.site hw hp hi
  rw [charge_eq S hw (hu.trans ht), charge_eq S hw hu, finish (hu.trans ht)] at he
  exact sub_le_iff_le_add'.mp he

theorem rate_eq (h : StripEntropy S M) (g : Gap (N*R+N*r) (N*r))
    (b : ℝ) (hβ : β ≤ π) :
    rate S (N*R+N*r) (N*r) b β = (R+r) * ((measureLoop h g).cap b).interior β := by
  change (N*R+N*r)*(N*r) * (∫ φ in Ioc (β/2) (π-β/2),
    sin φ * (rootMean S (N*r) - angular S (N*R+N*r) (N*r) b φ)) =
    (R+r) * (∫ φ in (β/2)..(π-β/2), sin φ *
      (N^2*r*(rootMean S (N*r) - angular S (N*R+N*r) (N*r) b φ)))
  rw [intervalIntegral.integral_of_le (by linarith : β/2 ≤ π-β/2),
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with φ
  ring

end UniqueCFT.Entropy.Sweep.Roll
end
