module

public import UniqueCFT.Lattice.Strip.Window.PositiveLimit
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Limits observable in a prescribed sigma algebra. On the field
coupling the prescribed sigma algebra is the pullback of the plane
field. This excludes dependence on the auxiliary sampling variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {Ω : Type*} {m l : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ}

def Visible (μ : Measure Ω) (m : MeasurableSpace Ω) (f : ℕ → Ω → ℝ) : Prop :=
  ∃ k : Ω → ℝ, Measurable[m] k ∧ TendstoInMeasure μ f atTop k ∧ ∀ᵐ ω ∂μ, 0 < k ω

theorem Visible.positive (h : Visible μ m f) : PositiveLimit μ f := by
  obtain ⟨k, _, ht, hp⟩ := h
  exact ⟨k, ht, hp⟩

theorem Visible.congr (hf : Visible μ m f)
    (h : ∀ᶠ n in atTop, f n =ᵐ[μ] g n) : Visible μ m g := by
  obtain ⟨k, hk, ht, hp⟩ := hf
  exact ⟨k, hk, ht.congr' h EventuallyEq.rfl, hp⟩

theorem Visible.of_ae {v : Ω → ℝ} (hv : AEStronglyMeasurable[m] v μ)
    (ht : TendstoInMeasure μ f atTop v) (hp : ∀ᵐ ω ∂μ, 0 < v ω) :
    Visible μ m f := by
  refine ⟨hv.mk v, hv.stronglyMeasurable_mk.measurable, ht.congr_right hv.ae_eq_mk, ?_⟩
  filter_upwards [hv.ae_eq_mk, hp] with x he hx
  rwa [← he]

theorem Visible.mono (hf : Visible μ m f) (h : m ≤ l) :
    Visible μ l f := by
  obtain ⟨k, hk, ht, hp⟩ := hf
  exact ⟨k, hk.mono h le_rfl, ht, hp⟩

theorem Visible.factor {Ξ : Type*} {l : MeasurableSpace Ξ} {Z : Ω → Ξ}
    (h : Visible μ (l.comap Z) f) :
    ∃ k : Ξ → ℝ, Measurable[l] k ∧ TendstoInMeasure μ f atTop (k ∘ Z) ∧
      ∀ᵐ ω ∂μ, 0 < k (Z ω) := by
  let _ := l
  obtain ⟨k, hk, ht, hp⟩ := h
  obtain ⟨g, hg, rfl⟩ := hk.exists_eq_measurable_comp
  exact ⟨g, hg, ht, hp⟩

variable [IsFiniteMeasure μ]

theorem Visible.mul (hf : Visible μ m f) (hg : Visible μ m g)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => f n ω * g n ω) μ) :
    Visible μ m (fun n ω => f n ω * g n ω) := by
  obtain ⟨u, mu, hu, hu'⟩ := hf
  obtain ⟨v, mv, hv, hv'⟩ := hg
  exact ⟨_, mu.mul mv, binary_in_measure (· * ·) hu hv hm
    (.of_forall fun _ _ _ ha hb => ha.mul hb),
    (hu'.and hv').mono fun _ h => mul_pos h.1 h.2⟩

theorem Visible.div (hf : Visible μ m f) (hg : Visible μ m g)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => f n ω / g n ω) μ) :
    Visible μ m (fun n ω => f n ω / g n ω) := by
  obtain ⟨u, mu, hu, hu'⟩ := hf
  obtain ⟨v, mv, hv, hv'⟩ := hg
  exact ⟨_, mu.div mv, binary_in_measure (· / ·) hu hv hm
    (hv'.mono fun _ h _ _ ha hb => ha.div hb h.ne'),
    (hu'.and hv').mono fun _ h => div_pos h.1 h.2⟩

end Likelihood

end UniqueCFT.StripWindow
end
