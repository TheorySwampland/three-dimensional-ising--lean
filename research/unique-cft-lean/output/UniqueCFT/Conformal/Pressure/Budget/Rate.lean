module

public import UniqueCFT.Conformal.Pressure.Budget.Cover

/-! One upper-side local estimate controls every increase below a
reference pair. The support of the change, rather than the full rail,
selects the compact set on which the estimates must be uniform. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra
open UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a L ρ s C : ℝ} {i j b : Rails a L}

def Rate (G : Ground H) (a ρ s C : ℝ) : Prop :=
  ∀ {L : ℝ} (b : Rails a L) (x : ℝ), b.Guarded → Room b 128 ρ s x →
    ∃ I : Set ℝ, IsOpen I ∧ x ∈ I ∧
      PatchDensity G (G.net.alg (b.lower ∪ tails a L)) b.g I C

theorem upper_apart (G : Ground H) (b : Rails a L) :
    Apart (oppositeCut G.net b.g) (G.net.alg (b.lower ∪ tails a L)) := by
  apply G.locality _ _ (b.open_lower.union (open_tails _ _)) b.open_upper
  rintro _ (hx | hx) _ hy
  · exact space_symm (Rails.apart hy hx)
  · exact space_symm (Rails.upper_tails hy hx)

theorem lower_le (N : Net H) (h : i ≤ b) :
    join (N.alg i.lower) (N.alg (tails a L)) ≤ N.alg (b.lower ∪ tails a L) :=
  join_le.mpr ⟨N.mono ((Rails.lower_mono h).trans subset_union_left),N.mono subset_union_right⟩

theorem upper_direction (h : i ≤ j) : Direction (j.g - i.g) := by
  obtain ⟨M,hm⟩ := j.bounded_g
  obtain ⟨K,hk⟩ := i.bounded_g
  refine ⟨sub_nonneg.mpr h.1,j.g_cont.sub i.g_cont,M+K,fun x => ?_⟩
  exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hm x) (hk x)))

theorem compact_upper (i j : Rails a L) : HasCompactSupport (j.g - i.g) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0:ℝ)) (b := L))
  intro x hx
  by_contra h
  have hn : x ∉ Ioo 0 L := fun hy => h (Ioo_subset_Icc_self hy)
  exact hx (by rw [Pi.sub_apply,j.g_out x hn,i.g_out x hn,sub_self])

theorem Rate.upper (d : Rate G a ρ s C) (hΩ : ‖G.vacuum‖ = 1) (hC : 0 ≤ C)
    (h : i ≤ j) (hb : j ≤ b) (hg : b.Guarded) {k : Rails a L} (hk : k ≤ b)
    (hr : ∀ x ∈ tsupport (j.g-i.g), Room b 128 ρ s x) :
    chargeAt G.vacuum (G.net.alg i.upper) (G.net.alg j.upper)
      (join (G.net.alg k.lower) (G.net.alg (tails a L))) ≤
        ENNReal.ofReal (C * ∫ x, j.g x-i.g x) := by
  have hc : IsCompact (tsupport (j.g-i.g)) := compact_upper i j
  have hp := PatchDensity.uniform hΩ (upper_apart G b) hc hC (fun x hx => d b x hg (hr x hx))
  have hi := (hp.lower (upper_direction hb)).test_mono (lower_le G.net hk)
  apply hi.between hc i.g_cont j.g_cont h.1
  intro x hx
  exact subset_tsupport _ (sub_ne_zero.mpr (Ne.symm hx))

end UniqueCFT.Entropy.Pressure.Budget
end
