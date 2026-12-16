module

public import UniqueCFT.Lattice.Strip.Window.Eventual

/-! A single version of a limiting field density may be reused on
every cofinal sequence of volumes. Interleaving two choices forces
their limits to agree almost surely on the same coupling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {ι Ω Ξ : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {m : MeasurableSpace Ξ} {μ : Measure Ω} {X : Ω → Ξ}
    {ν : ProbabilityMeasure (ι → Bool)} {σ : ℕ → Ω → (ι → Bool)}
    {S E F : ℕ → Finset ι}

theorem paired_unique {f g h : ℕ → Ω → ℝ} {u v w : Ω → ℝ}
    (hf : TendstoInMeasure μ f atTop u) (hg : TendstoInMeasure μ g atTop v)
    (hh : TendstoInMeasure μ h atTop w)
    (he : ∀ n, h (2 * n) = f (2 * n)) (ho : ∀ n, h (2 * n + 1) = g (2 * n + 1)) :
    u =ᵐ[μ] v := by
  have h₁ : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (show id ≤ (fun n : ℕ => 2 * n) from fun n => by change n ≤ 2 * n; omega) tendsto_id
  have h₂ : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (show (fun n : ℕ => 2 * n) ≤ (fun n : ℕ => 2 * n + 1)
      from fun _ => Nat.le_succ _) h₁
  have hu : u =ᵐ[μ] w := tendstoInMeasure_ae_unique (hf.comp h₁)
    ((hh.comp h₁).congr_left fun n => EventuallyEq.of_eq (he n))
  have hv : v =ᵐ[μ] w := tendstoInMeasure_ae_unique (hg.comp h₂)
    ((hh.comp h₂).congr_left fun n => EventuallyEq.of_eq (ho n))
  exact hu.trans hv.symm

namespace FieldRatio

variable (q : FieldRatio ν μ m X σ S E F)

def withValue {g : Ξ → ℝ} {D : ℝ} (hd : 1 ≤ D)
    (hg : Measurable[m] g) (hl : ∀ x, D⁻¹ ≤ g x) (hu : ∀ x, g x ≤ D)
    (he : q.value ∘ X =ᵐ[μ] g ∘ X) : FieldRatio ν μ m X σ S E F where
  C := max q.C D
  one := q.one.trans (le_max_left _ _)
  bound := by
    filter_upwards [q.bound] with n hn
    intro Z x
    have h := hn Z x
    have hp := pos_of_mul_pos_right (zero_lt_one.trans_le h.1) (zero_le_one.trans q.one)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le),
      h.2.trans (le_max_left _ _)⟩
  value := g
  measurable := hg
  lower x := by
    have h := one_div_le_one_div_of_le (zero_lt_one.trans_le hd) (le_max_right q.C D)
    rw [one_div, one_div] at h
    exact h.trans (hl x)
  upper x := (hu x).trans (le_max_right _ _)
  tendsto := q.tendsto.congr_right he

end FieldRatio
end Likelihood

end UniqueCFT.StripWindow
end
