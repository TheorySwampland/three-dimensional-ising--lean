module

public import UniqueCFT.Lattice.Strip.Window.OuterMargin
public import UniqueCFT.Lattice.Strip.Window.Trivial

/-! Outer test localization for arbitrary open windows, including an
empty component. A strict margin can be measured by any bounded
intermediate open pair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Set Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {a : ℕ → ℝ} {P : ℕ → Pair}
    {U V A B : Set ℂ}

theorem Germ.Within.eventually_empty {S : ℕ → Finset PlaneSite} (h : Germ.Within a S U)
    (hi : closure U ⊆ A) (ha : ¬ A.Nonempty) : ∀ᶠ n in atTop, S n = ∅ := by
  filter_upwards [h] with n hn
  exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi' =>
    ha ⟨_,hi (subset_closure (hn i hi'))⟩

theorem PatchLocalization.within_open (h : PatchLocalization a Ω M)
    (hΩ : ‖Ω‖ = 1) (hm : Monotone M)
    (ha : IsOpen A) (hb : IsOpen B) (hab : Disjoint A B)
    (hu : IsOpen U) (hv : IsOpen V)
    (hu' : Bornology.IsBounded U) (hv' : Bornology.IsBounded V)
    (hi : closure U ⊆ A) (hj : closure V ⊆ B)
    (hp : Germ.Within a (fun n => (P n).first) U)
    (hq : Germ.Within a (fun n => (P n).second) V) :
    Locates P Ω (M A) (M B) := by
  by_cases hea : A.Nonempty
  · by_cases heb : B.Nonempty
    · exact h.locates hm ha hb hea heb hab hu hv hu' hv' hi hj hp hq
    · exact Locates.of_empty hΩ ((hq.eventually_empty hj heb).mono fun _ hn => Or.inr hn)
  · exact Locates.of_empty hΩ ((hp.eventually_empty hi hea).mono fun _ hn => Or.inl hn)

end UniqueCFT.StripWindow
end
