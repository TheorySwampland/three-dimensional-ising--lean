module

public import UniqueCFT.Geometry.Wedge.Approximation
public import UniqueCFT.Geometry.Wedge.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From generic plane notches to bounded null profiles

The physical input on a tilted plane is required only for finite maxima
of tents. The resulting duality holds for every continuous subquadratic
cut. Bounded continuous profiles act additively on all cuts.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {f g : Profile}

/-- Kinematic and planar hypotheses, prior to proving the translation
law on the null plane. -/
structure CutData (S : System H) where
  reflection : Reflection S
  strong : S.Strong
  translation : Translation H
  covariant : translation.Covariant S.net.alg
  locality : Local S.net.alg
  plane : ∀ f, Roof f → GenericPlane S.net f

namespace CutData

variable (D : CutData S)

include D

theorem exact_roofs (hf : Roof f) (hg : Roof g) : S.Exact (f-g) := by
  obtain ⟨P⟩ := (D.plane _ hf).approximation hf
  obtain ⟨Q⟩ := (D.plane _ hg).approximation hg
  exact System.exact_signed D.reflection D.covariant D.locality P Q

/-- Exact Haag duality for real-valued continuous profiles with
subquadratic growth, including profiles unbounded on either side. -/
theorem dual (hf : Continuous f) (hu : Subquadratic f) :
    (S.net.cut f).commutant = S.net.alg (opposite f) := by
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u v hu' hv he using fun n => hu.approx_signed hf (hd n)
  exact System.dual_of_envelopes D.reflection D.strong D.locality (u := fun n => u n-v n) ht
    (Eventually.of_forall fun n => ⟨hd n, D.exact_roofs (hu' n) (hv n), by
      rw [neg_sub]
      exact (D.exact_roofs (hv n) (hu' n)).allowed, he n⟩)

theorem exact_bounded {M : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ M) :
    S.Exact f := by
  have h₁ := Allowed.bounded (f := f) (fun x => abs_le.mp (hb x))
  have h₂ := Allowed.bounded (f := -f) (k := -M) (M := M) (fun x =>
    abs_le.mp (by simpa only [Pi.neg_apply, abs_neg] using hb x))
  exact System.exact_of_dual D.reflection h₁ h₂ (D.dual hf (Subquadratic.of_bounded hb))

/-- Additivity at all parameters and commutation at independent
parameters. The second profile need only admit a parabolic majorant
and a constant lower bound. -/
theorem product {M : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ M) (hg : Allowed g) :
    (∀ t, S.flow (f+g) t = S.flow f t * S.flow g t) ∧
    ∀ s t, Commute (S.flow f s) (S.flow g t) :=
  ⟨(D.exact_bounded hf hb).product hg, (D.exact_bounded hf hb).commute hg⟩

private theorem transport_pos {M t : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ M)
    (ht : 0 < t) (g : Profile) :
    conjugate (S.flow f t) (S.net.cut g) = S.net.cut (t • f + g) := by
  have ha := D.exact_bounded hf hb
  have he : S.flow (t • f) = (S.flow f).scale t :=
    (S.path (ha.allowed.scale ht)).unique (S.scale_path ht ha.allowed)
  have hk : ∀ x, |(t • f) x| ≤ t*M := by
    intro x
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hb x) ht.le
  have hm := (D.exact_bounded (hf.const_smul t) hk).move g
  simpa only [he, Flow.scale, mul_one] using hm

/-- The background may have arbitrary growth. The shift itself is
bounded and continuous. -/
theorem transport {M : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ M)
    (t : ℝ) (g : Profile) :
    conjugate (S.flow f t) (S.net.cut g) = S.net.cut (t • f + g) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hn : ∀ x, |(-f) x| ≤ M := fun x => by simpa only [Pi.neg_apply, abs_neg] using hb x
    have hi := System.inverse_of_dual D.reflection (D.exact_bounded hf hb).allowed
      (D.exact_bounded hf.neg hn).allowed (D.dual hf (Subquadratic.of_bounded hb)) (-t)
    have hm := D.transport_pos hf.neg hn (neg_pos.mpr ht) g
    rw [hi, Flow.neg, inv_inv, neg_smul, smul_neg, neg_neg] at hm
    exact hm
  · simp only [Flow.zero, conjugate_one, zero_smul, zero_add]
  · exact D.transport_pos hf hb ht g

end CutData
end UniqueCFT.Geometry.Wedge
end
