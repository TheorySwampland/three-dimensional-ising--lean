module

public import UniqueCFT.Entropy.Pressure.Packing
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

/-!
# Finite pressure density on the opposite wedge

Test intervals of length R against a continuous cutoff in an interval
of length R+2. Letting R grow removes the two end caps from the density
bound. All conclusions concern finite changes of the two wedges.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra Set MeasureTheory
open scoped ENNReal NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {X : VonNeumannAlgebra H} {a b A : ℝ} {f g : Profile}

theorem Invariant.density_le {p : Profile → ℝ≥0∞} (h : Invariant p) (hA : 0 ≤ A)
    (hb : ∀ {f : Profile}, Direction f → ∀ {L : ℝ}, 0 < L →
      (∀ x, f x ≠ 0 → x ∈ Ioo (-1) (-1+L)) → (∀ x, f x ≤ 1) → p f ≤ ENNReal.ofReal (A*L)) :
    (h.density : ℝ) ≤ A := by
  by_contra! ht
  obtain ⟨R,hR⟩ := exists_gt (2*A/((h.density : ℝ)-A))
  have hp := sub_pos.mpr ht
  have hR' : 0 < R := lt_of_le_of_lt (div_nonneg (mul_nonneg zero_le_two hA) hp.le) hR
  have hi : Icc (0 : ℝ) R ⊆ Ioo (-1) (-1+(R+2)) := by
    intro x hx
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  obtain ⟨F,hF,hc,hs,hn⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_Icc isOpen_Ioo hi
  have hd : Direction F := ⟨fun x => (hn x).1, F.continuous, ⟨1,fun x => (hn x).2⟩⟩
  have hu := hb hd (show 0 < R+2 by positivity)
    (fun _ hx => hs (subset_tsupport F hx)) (fun x => (hn x).2)
  rw [h.eq_integral hd hc, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (by positivity))] at hu
  have he : (∫ x : ℝ, (Icc 0 R).indicator (1 : ℝ → ℝ) x) ≤ ∫ x, F x := by
    refine integral_mono_of_nonneg (ae_of_all _ (indicator_nonneg (fun _ _ => zero_le_one)))
      (F.continuous.integrable_of_hasCompactSupport hc) ?_
    filter_upwards with x
    by_cases hx : x ∈ Icc (0 : ℝ) R
    · rw [indicator_of_mem hx, hF hx]
    · rw [indicator_of_notMem hx]; exact (hn x).1
  rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc, sub_zero,
    max_eq_left hR'.le] at he
  have hh := (mul_le_mul_of_nonneg_left he (show 0 ≤ (h.density : ℝ) from h.density.property)).trans hu
  linarith only [(div_lt_iff₀ hp).mp hR, hh]

namespace Rows

variable (d : Rows S (S.net.alg (gap a b)) A) (hΩ : ‖S.modular.vacuum‖ = 1)
    (v : Family S.modular.vacuum S.net.cut (S.net.alg (gap a b)))
    (ht : SequenceTransfer S.modular.vacuum)

include d hΩ v ht

theorem invariant : Invariant (total S.modular.vacuum S.net.cut (S.net.alg (gap a b)) 0) where
  finite {f} hf hs := by
    obtain ⟨l,hl⟩ := hs.bddBelow
    obtain ⟨r,hr⟩ := hs.bddAbove
    obtain ⟨C,hC⟩ := hf.bounded
    have he : ∀ x, f x ≠ 0 → x ∈ Ioo (l-1) (l-1+(|r-l|+2)) := by
      intro x hx
      have hm := subset_tsupport f (show x ∈ Function.support f from hx)
      exact ⟨by linarith only [hl hm], by linarith only [hr hm, le_abs_self (r-l)]⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (d.bound hΩ v ht hf (by positivity) he (le_max_right C 0)
        (fun x => (hC x).trans (le_max_left _ _)))
  add hf hh := v.add ht ⟨_,d.matrices⟩ Direction.zero hf hh
  scale hf ha := v.scale Direction.zero hf ha
  translate _ _ t := horizontal_total hΩ t a b _

theorem density (hA : 0 ≤ A) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ A ∧ ∀ f : Profile, Direction f → HasCompactSupport f →
      total S.modular.vacuum S.net.cut (S.net.alg (gap a b)) 0 f =
        ENNReal.ofReal (γ * ∫ x, f x) := by
  let h := d.invariant hΩ v ht
  refine ⟨h.density,h.density.property,h.density_le hA ?_,fun _ hf hs => h.eq_integral hf hs⟩
  intro f hf L hL he hb
  simpa only [one_mul] using d.bound hΩ v ht hf hL he zero_le_one hb

theorem charge_le (hA : 0 ≤ A) (hx : X ≤ S.net.alg (gap a b))
    (hg : Direction g) (hf : Direction f) (hs : HasCompactSupport f) :
    chargeAt S.modular.vacuum (S.net.cut (g+f)) (S.net.cut g) X ≤
      ENNReal.ofReal (A * ∫ x, f x) := by
  obtain ⟨γ,_,hγ,he⟩ := d.density hΩ v ht hA
  refine (chargeAt_mono _ _ _ hx).trans ((v.charge_bound hg hf).trans ?_)
  rw [he f hf hs]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hγ (integral_nonneg hf.nonneg))

end Rows
end UniqueCFT.Entropy.Pressure
end
