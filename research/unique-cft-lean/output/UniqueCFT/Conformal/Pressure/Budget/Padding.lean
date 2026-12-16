module

public import UniqueCFT.Conformal.Modular.Inclusion.Cut
public import UniqueCFT.Conformal.Modular.Limit.Sandwich
public import UniqueCFT.Geometry.Wedge.Unbounded
import Mathlib.Tactic.Linarith

/-! A parabolic padding of vanishing curvature bounds a varying
profile in both directions. The weighted supremum is needed only on
a tail, and does not impose bounds at the first few indices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Filter Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {G : Ground H} {K : Kinematics G}
    {h : Profile} {g : ℕ → Profile}

theorem exists_padding
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ ε*(1+x^2)) :
    ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ d n * (1+x^2) := by
  let p (n : ℕ) (x : ℝ) := |g n x - h x| / (1+x^2)
  let v n := ⨆ x, p n x
  have hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, p n x ≤ ε := by
    intro ε hε
    filter_upwards [he ε hε] with n hn
    exact fun x => (div_le_iff₀ (by positivity)).mpr (hn x)
  have hu : ∀ᶠ n in atTop, ∀ x, p n x ≤ v n := by
    filter_upwards [hm 1 one_pos] with n hn
    exact fun x => le_ciSup (f := p n) ⟨1,forall_mem_range.mpr hn⟩ x
  have hv : Tendsto v atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [hu] with n hn
      exact hb.trans_le ((show 0 ≤ p n 0 by unfold p; positivity).trans (hn 0))
    intro b hb
    filter_upwards [hm (b/2) (half_pos hb)] with n hn
    exact lt_of_le_of_lt (ciSup_le hn) (half_lt_self hb)
  refine ⟨fun n => |v n| + 1/(n+1:ℝ),fun _ => by positivity,?_,?_⟩
  · simpa only [abs_zero,add_zero] using hv.abs.add tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hu] with n hn
  intro x
  exact (div_le_iff₀ (by positivity : 0 < 1+x^2)).mp
    (((hn x).trans (le_abs_self _)).trans (le_add_of_nonneg_right (by positivity)))

theorem padding_le {f g : Profile} {d : ℝ} (S : System H) (hd : 0 < d)
    (he : ∀ x, g x - f x ≤ d*(1+x^2)) :
    conjugate (S.flow (parabola d 0 d) 1) (S.net.cut f) ≤ S.net.cut g := by
  refine (S.move_le (Allowed.parabolic hd 0 d) f).trans (S.net.cut_anti ?_)
  intro x
  simp only [Pi.add_apply,parabola,sub_zero]
  linarith only [he x]

end UniqueCFT.Entropy.Pressure.Budget
end
