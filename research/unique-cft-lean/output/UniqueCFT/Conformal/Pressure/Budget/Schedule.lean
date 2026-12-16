module

public import UniqueCFT.Conformal.Pressure.Budget.Swap

/-! The two charges in one step of a signed schedule. No absolute
information of a pair of unbounded wedges is evaluated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra
open UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {R a L ρ s C : ℝ}

theorem Rate.cost (d : Rate G a ρ s C) (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (ht : D.translation.op (a,0,a) G.vacuum = G.vacuum) (hC : 0 ≤ C)
    {i j b : Rails a L} (h : i ≤ j) (hb : j ≤ b) (hg : b.Guarded)
    (hr : ∀ x ∈ tsupport (j.g-i.g), Room b 128 ρ s x)
    (hl : ∀ x ∈ tsupport (i.k-j.k), Room b.swap 128 ρ s x) :
    (railCharge G.vacuum (G.net.alg (tails a L)) (G.net.alg i.upper) (G.net.alg j.upper)
      (G.net.alg i.lower) (G.net.alg j.lower)).toReal ≤
      C * ((∫ x, j.g x-i.g x) + (∫ x, i.k x-j.k x)) := by
  have hu : 0 ≤ C * ∫ x, j.g x-i.g x :=
    mul_nonneg hC (integral_nonneg (fun x => sub_nonneg.mpr (h.1 x)))
  have hv : 0 ≤ C * ∫ x, i.k x-j.k x :=
    mul_nonneg hC (integral_nonneg (fun x => sub_nonneg.mpr (h.2 x)))
  have hc := add_le_add (d.upper hΩ hC h hb hg (h.trans hb) hr) (d.lower D hΩ ht hC h hb hg hl)
  rw [← ENNReal.ofReal_add hu hv] at hc
  rw [mul_add]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hu hv))

variable [TopologicalSpace.SeparableSpace H]

theorem of_rate (D : CutData K.system) (r : Pulse.RailSchedule G.net G.vacuum R)
    (v : Vacuum G.vacuum)
    (ht : D.translation.op (2*R,0,2*R) G.vacuum = G.vacuum)
    {φ : ℝ → ℝ} (hn : ∀ ρ, 0 ≤ φ ρ)
    (ha : Summable (fun j : ℕ => φ (2^j * (2*R)) / 2^j))
    (hb : Summable (fun j : ℕ => φ ((2*R) / 2^j) / 2^j))
    (hd : ∀ ρ s : ℝ, 0 < ρ → 0 < s → (∃ n j : ℕ, ρ = (2*R)/2^n*2^j) →
      Rate G (2*R) ρ s (φ ρ / (s*ρ))) :
    Pulse.Short.Budget r v φ where
  nonneg := hn
  large := ha
  small := hb
  bound := by
    intro L ρ s hρ hs he i j b hij hjb hu hl
    exact Rate.cost (hd ρ s hρ hs he) D v.unit ht (div_nonneg (hn ρ) (mul_pos hs hρ).le)
      (i := i.val) (j := j.val) (b := b.val) hij hjb b.property hu hl

end UniqueCFT.Entropy.Pressure.Budget
end
