module

public import UniqueCFT.Entropy.Kosaki.TrialLimit

/-! One-sided transfer for arbitrary finite product systems.

The lower comparison uses strong recovery alone. The upper comparison
uses bounded weak extraction and finiteness of the outer integral.
The latter may be established by recovery on a different pair of
slightly larger windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Mutual PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {C y : ℝ}

theorem inner_eventually (hΩ : ‖Ω‖ = 1) (hρ : ∀ n, (ρ n).PosSemidef)
    (hr : ∀ n, (ρ n).trace = 1) (hb : ∀ n, ProductBound (ρ n) C)
    (hi : InnerTrials ρ Ω A B) (hy : y < mutualInfo Ω A B) :
    ∀ᶠ n in atTop, y < info (ρ n) := by
  have h : mutualInfo Ω A B ≤ liminf (fun n => info (ρ n)) atTop :=
    (product_tests hρ hr).inner_bound (hi.integrable hΩ hρ hr hb)
      ((hi.comparison hρ).le_liminf hρ hr)
      (fun n => (info_eq_relativeEntropy (hρ n) (hr n)).ge)
      (isBoundedUnder_of_eventually_le (.of_forall fun n => (hb n).info_le (hρ n) (hr n)))
  exact eventually_lt_of_lt_liminf (hy.trans_le h)
    (isBoundedUnder_of_eventually_ge (.of_forall fun n => info_nonneg (hρ n) (hr n)))

theorem outer_eventually (hΩ : ‖Ω‖ = 1) (hρ : ∀ n, (ρ n).PosSemidef)
    (hr : ∀ n, (ρ n).trace = 1) (hb : ∀ n, ProductBound (ρ n) C)
    (ho : OuterTrials ρ Ω A B)
    (hf : IntegrableOn (integrand (resolvent Ω A B)) (Ioi 0))
    (hy : mutualInfo Ω A B < y) :
    ∀ᶠ n in atTop, info (ρ n) < y := by
  let L := fun t : ℝ => 1 / (1 + t)
  have hl : IntegrableOn (integrand L) (Ioi 0) := by
    have hz : integrand L = 0 := funext fun _ => sub_self _
    rw [hz]
    exact integrableOn_zero
  have ht := product_tests hρ hr
  have hl' (t : ℝ) (ht' : 0 < t) :
      L t ≤ liminf (fun n => value (ρ n) (product (ρ n)) t) atTop := by
    have hu := isBoundedUnder_of_eventually_le (f := atTop)
      (Eventually.of_forall fun n => ht.upper n t ht')
    exact le_liminf_of_le hu.isCoboundedUnder_ge (.of_forall fun n => ht.lower n t ht')
  have h : limsup (fun n => info (ρ n)) atTop ≤ mutualInfo Ω A B :=
    (entropy_sandwich ht (fun n => (info_eq_relativeEntropy (hρ n) (hr n)).ge)
      hl hf hl' ((ho.comparison hΩ).regularize hρ hr hb)).2.2
  exact eventually_lt_of_limsup_lt (h.trans_lt hy)
    (isBoundedUnder_of_eventually_le (.of_forall fun n => (hb n).info_le (hρ n) (hr n)))

end UniqueCFT.StripWindow
end
