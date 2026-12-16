module

public import UniqueCFT.Conformal.Pressure.Budget.Strong
public import UniqueCFT.Conformal.Pressure.Budget.Capture
public import UniqueCFT.Entropy.Pulse.LocalUpper
import Mathlib.Tactic.Linarith

/-! Assembly of the moving upper rectangle along compact profile
truncations. A fixed measurable or geometric restriction on the
testing side may be retained throughout the exhaustion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Filter Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {G : Ground H} {K : Kinematics G}
    {h : Profile} {g : ℕ → Profile}

open PulseWord.Algebra

private theorem add_growth {f : Profile} {B : ℝ} (hs : Subquadratic h)
    (hb : ∀ x, |f x| ≤ B) : Subquadratic (h+f) := by
  intro ε hε
  obtain ⟨r,hr⟩ := hs (ε/2) (half_pos hε)
  obtain ⟨s,ht⟩ := Subquadratic.of_bounded hb (ε/2) (half_pos hε)
  refine ⟨max r s,fun x hx => ?_⟩
  exact (abs_add_le _ _).trans ((add_le_add (hr x ((le_max_left _ _).trans hx))
    (ht x ((le_max_right _ _).trans hx))).trans_eq (by rw [← add_mul, add_halves]))

theorem moving_of_limit (D : CutData K.system) {f : Profile} {B : ℝ}
    {S A : Set Point} {Y : VonNeumannAlgebra H}
    (hc : Continuous h) (hs : Subquadratic h)
    (hg : ∀ n, Continuous (g n)) (hu : ∀ n, Subquadratic (g n))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ ε*(1+x^2))
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (hi : S ⊆ region h ∩ A)
    (hr : ∀ n, Nonempty (UpperRectangle G.vacuum
      (oppositeCut G.net (g n)) (oppositeCut G.net (g n + f))
      (G.net.alg (region (g n) ∩ A))
      (oppositeCut G.net 0) (oppositeCut G.net f) Y)) :
    Nonempty (MovingUpper G.vacuum G.net S (oppositeCut G.net h) (oppositeCut G.net (h+f))
      (oppositeCut G.net 0) (oppositeCut G.net f) Y) := by
  obtain ⟨U,hU,hu'⟩ := conjugate_of_limit D hc hs hg hu he
  have he' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x, |(g n + f) x - (h+f) x| ≤ ε*(1+x^2) := by
    intro ε hε
    filter_upwards [he ε hε] with n hn
    intro x
    simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using hn x
  obtain ⟨V,hV,hv'⟩ := conjugate_of_limit D (hc.add hf) (add_growth hs hb)
    (fun n => (hg n).add hf) (fun n => add_growth (hu n) hb) he'
  refine ⟨U,V,(fun n => G.net.alg (region (g n) ∩ A)),hU,hV,?_,?_⟩
  · intro L hL hLS
    have hm := hLS.trans hi
    filter_upwards [compact_capture he hL (hm.trans inter_subset_left)] with n hn
    exact G.net.mono (subset_inter hn (hm.trans inter_subset_right))
  exact Eventually.of_forall fun n => by rw [hu' n,hv' n]; exact hr n

end UniqueCFT.Entropy.Pressure.Budget
end
