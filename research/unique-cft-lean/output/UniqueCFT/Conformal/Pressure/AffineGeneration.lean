module

public import UniqueCFT.Conformal.Pressure.Budget.Strong
public import UniqueCFT.Entropy.Pulse.SeamCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Global generation for cuts with subquadratic profiles. The
approximating bounded cuts and their commutants are carried by the
same motions, so strong closure transfers their joint generation
without any irreducibility assumption. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge PulseWord.Algebra Set Filter
open UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {g : Profile}

private theorem approximants (hc : Continuous g) (hs : Subquadratic g) :
    ∃ k : ℕ → Profile, (∀ n, Continuous (k n)) ∧
      (∀ n, ∃ M, ∀ x, |k n x| ≤ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |k n x-g x| ≤ ε*(1+x^2) := by
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u v hu hv he using fun n => hs.approx_signed hc (hd n)
  refine ⟨fun n => u n - v n,fun n => (hu n).continuous.sub (hv n).continuous,?_,?_⟩
  · intro n
    obtain ⟨A,_,ha⟩ := (hu n).height
    obtain ⟨B,_,hb⟩ := (hv n).height
    refine ⟨A+B,fun x => (abs_sub _ _).trans ?_⟩
    rw [abs_of_nonneg ((hu n).nonneg _),abs_of_nonneg ((hv n).nonneg _)]
    exact add_le_add (ha _) (hb _)
  intro ε hε
  filter_upwards [ht.eventually_le_const hε] with n hn
  exact fun x => (he n x).trans (mul_le_mul_of_nonneg_right hn (by positivity))

theorem HorizontalRemoval.generation_subquadratic (hh : HorizontalRemoval G.net)
    (D : CutData K.system) (hc : Continuous g) (hs : Subquadratic g) :
    G.net.alg univ ≤ join (G.net.cut g) (G.net.cut g).commutant := by
  obtain ⟨k,hk,hb,he⟩ := approximants hc hs
  have hu (n : ℕ) : Subquadratic (k n) := Subquadratic.of_bounded (hb n).choose_spec
  obtain ⟨U,hU,hv⟩ := Pressure.Budget.conjugate_of_limit D hc hs hk hu he
  apply hU.inv.closed
  refine Eventually.of_forall fun n => ?_
  have h₁ : conjugate (U n) (G.net.cut g).commutant = (G.net.cut (k n)).commutant := by
    erw [D.dual hc hs,D.dual (hk n) (hu n)]
    exact hv n
  have h₂ : conjugate (U n) (G.net.cut g) = G.net.cut (k n) := by
    have hm := congrArg VonNeumannAlgebra.commutant h₁
    rwa [conjugate_commutant,VonNeumannAlgebra.commutant_commutant,
      VonNeumannAlgebra.commutant_commutant] at hm
  rw [conjugate_le,inv_inv,conjugate_join,h₁,h₂]
  exact hh.generation D (hk n) (hb n).choose_spec

theorem HorizontalRemoval.generate_pair (hh : HorizontalRemoval G.net)
    (D : CutData K.system) (hc : Continuous g) (hs : Subquadratic g) :
    G.net.alg univ ≤ join (G.net.alg (region g)) (G.net.alg (opposite g)) := by
  have h := hh.generation_subquadratic D hc hs
  erw [D.dual hc hs] at h
  exact h

end UniqueCFT.Entropy.Pulse
end
