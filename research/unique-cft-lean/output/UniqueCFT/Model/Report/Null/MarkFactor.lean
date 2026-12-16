module

public import UniqueCFT.Model.Report.Null.MarkPosterior
public import UniqueCFT.Conformal.Radial.MarkFamily
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Conditional factorization of all the separated marks. Each
induction step translates one mark to the origin and applies the
conditional covariance estimate with all the other marks as one
distant reading. The bound is uniform in the complete table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open Coupling MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Report Report.Lift Report.Projection
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ A B : ℝ} {n : ℕ} {hn : 0 < n}
    {K : Kernel P.menu.A}
    (hμ : IsSubsequentialScalingLimit ν p m μ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {ι : Type*} {u : ι → Space μ} {C : ι → ℝ} {z : ι → Site} {k : ℕ}
    {G : Ambient μ}

def observed (μ : FieldLaw) {A : Type} [Fintype A] (J : Kernel A)
    (u : ι → Space μ) (z : ι → Site) (x : Site → A) (j : ι) :=
  posterior μ J (u j).val (Projection.shift (z j) x)

theorem observed_recenter (u : ι → Space μ) (z : ι → Site) (x : Site → P.menu.A)
    (i j : ι) :
    observed μ K u (recenter z i) (Projection.shift (z i) x) j = observed μ K u z x j := by
  have he : Projection.shift (recenter z i j) (Projection.shift (z i) x) =
      Projection.shift (z j) x := by
    funext l
    exact congrArg x (show z i + ((z j-z i)+l) = z j+l by abel)
  rw [observed,observed,he]

include h hL

theorem observed_bound (hb : ∀ j, Essential (u j) (C j)) (z : ι → Site)
    (x : Site → P.menu.A) (j : ι) : |observed μ K u z x j| ≤ C j :=
  posterior_bound_of h hL bounded_unit (below_inside μ (u j).property) (hb j) _

theorem posterior_factor (hb : ∀ j, Essential (u j) (C j)) (hp : ∀ j, 0 < C j)
    (hk : 10 ≤ k) (hz : Spaced k z) (S : Finset ι) (hg : Joined hμ u z S G)
    (x : Site → P.menu.A) :
    |posterior μ K G x - ∏ j ∈ S, observed μ K u z x j| ≤
      (S.card : ℝ) * (∏ j ∈ S, C j) *
        (3*Reach.budget (k/2) (box (2*k)) (box (2*k))) := by
  induction S using Finset.induction_on generalizing z G x with
  | empty =>
    obtain ⟨V,hv,hG⟩ := hg.window
    have he : G =ᵐ[μ.toMeasure] fun _ => 1 := by simpa only [Joined,Finset.prod_empty] using hg
    simp [posterior_unit h hL hv hG he x]
  | @insert a S ha ih =>
    let w := recenter z a
    let y := Projection.shift (z a) x
    obtain ⟨H,hH⟩ := exists_joined hμ hb w (insert a S)
    obtain ⟨F,hF⟩ := exists_joined hμ hb w S
    obtain ⟨V,hv,hF'⟩ := hF.window
    obtain ⟨W,hw,hH'⟩ := hH.window
    have he : posterior μ K G x = posterior μ K H y := by
      rw [hg.shift_back hH,posterior_shift hμ hL (physical_uniform h) hw hH']
      rfl
    have h₁ := posterior_combine h hk (below_inside μ (u a).property)
      hv hF' hw hH' (hH.at_center ha hF) (hF.outside_of hz ha)
      (hp a) (Finset.prod_pos fun j _ => hp j) (hb a) (hF.bound hb) y
    have h₂ := ih (hz.recentered a) hF y
    have h₃ := mul_le_mul_of_nonneg_left h₂ (hp a).le
    rw [he,Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha,
      Nat.cast_add,Nat.cast_one]
    have hh : (∏ j ∈ S, observed μ K u z x j) = ∏ j ∈ S, observed μ K u w y j :=
      Finset.prod_congr rfl fun j _ => (observed_recenter u z x a j).symm
    rw [hh]
    apply (abs_sub_le _ (observed μ K u z x a * posterior μ K F y) _).trans
    rw [←mul_sub,abs_mul]
    apply (add_le_add h₁ ((mul_le_mul_of_nonneg_right (observed_bound h hL hb z x a)
      (abs_nonneg _)).trans h₃)).trans_eq
    ring

end UniqueCFT.Radial.Mark
end
