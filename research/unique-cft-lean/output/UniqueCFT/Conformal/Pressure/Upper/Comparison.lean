module

public import UniqueCFT.Conformal.Pressure.Upper.Fatou
import Mathlib.Tactic.FieldSimp

/-! A two-sided bound for the entropy loss under one translation.
It is enough to approximate each finite-energy vector by ones having
finite readings on the two inner algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular Geometry.Wedge Diamond.Domain Filter
open scoped Topology ENNReal Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω ψ ξ : H} {s : ℝ} {A : TubeAxis H} {U : Flow (Motion H)}

namespace HST

theorem cut (h : HST M Ω U A) (s : ℝ) : HST (conjugate (U s) M) Ω U A where
  unit := h.unit
  cyclic := cyclic_conjugate h.cyclic (h.fix s) rfl
  dual := cyclic_conjugate h.dual (h.fix s) (conjugate_commutant (U s) M).symm
  fix := h.fix
  positive := h.positive
  half t ht := by
    rw [← conjugate_mul, (U.commute t s).eq, conjugate_mul]
    exact conjugate_mono _ (h.half t ht)

theorem split_energy (h : HST M Ω U A) (hψ : ‖ψ‖ = 1) (hp : cost A ψ ≠ ⊤)
    (hi : FiniteD M.commutant Ω ψ) (hs : 0 < s)
    (hj : FiniteD (conjugate (U s) M) Ω ψ) :
    FiniteD M Ω ψ ∧ FiniteD (conjugate (U s) M).commutant Ω ψ ∧
      ENNReal.ofReal ((D M Ω ψ - D (conjugate (U s) M) Ω ψ) / s) +
      ENNReal.ofReal ((D (conjugate (U s) M).commutant Ω ψ - D M.commutant Ω ψ) / s) =
        ENNReal.ofReal (2 * π) * cost A ψ := by
  obtain ⟨hf,hg,he⟩ := h.sum_rule_of_outer hψ hp hi hs hj
  have hm := FiniteD.le hf hj (h.half s hs.le)
  have hn := FiniteD.le hg hi (PulseWord.Algebra.anti (h.half s hs.le))
  refine ⟨hf,hg,?_⟩
  rw [← ENNReal.ofReal_add (div_nonneg (sub_nonneg.mpr hm) hs.le)
    (div_nonneg (sub_nonneg.mpr hn) hs.le), ← add_div, he, mul_right_comm _ s,
    mul_div_cancel_right₀ _ hs.ne', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hp]

/-- Approximation at a fixed positive step, without any constraint on
the other two relative entropies of the approximating states. -/
def InnerApproximation (M : VonNeumannAlgebra H) (Ω : H) (U : Flow (Motion H))
    (A : TubeAxis H) (s : ℝ) : Prop :=
  ∀ {ξ : H}, ‖ξ‖ = 1 → cost A ξ ≠ ⊤ → ∃ v : ℕ → H,
    Tendsto v atTop (𝓝 ξ) ∧ Tendsto (fun n => cost A (v n)) atTop (𝓝 (cost A ξ)) ∧
    ∀ n, ‖v n‖ = 1 ∧ cost A (v n) ≠ ⊤ ∧ FiniteD M.commutant Ω (v n) ∧
      FiniteD (conjugate (U s) M) Ω (v n)

theorem bounds_of_approximation (h : HST M Ω U A) (hx : ‖ξ‖ = 1) (hs : 0 < s)
    (ha : InnerApproximation M Ω U A s) :
    (FiniteD M Ω ξ → ENNReal.ofReal ((D M Ω ξ - D (conjugate (U s) M) Ω ξ) / s) ≤
      ENNReal.ofReal (2 * π) * cost A ξ) ∧
    (FiniteD (conjugate (U s) M).commutant Ω ξ →
      ENNReal.ofReal ((D (conjugate (U s) M).commutant Ω ξ - D M.commutant Ω ξ) / s) ≤
        ENNReal.ofReal (2 * π) * cost A ξ) := by
  by_cases hp : cost A ξ = ⊤
  · rw [hp, ENNReal.mul_top (by positivity)]
    exact ⟨fun _ => le_top, fun _ => le_top⟩
  obtain ⟨v,hv,hc,hb⟩ := ha hx hp
  have hl := h.half s hs.le
  have hr := PulseWord.Algebra.anti hl
  constructor
  · intro hf
    apply Upper.drop_fatou hl hf (FiniteD.mono hf h.unit hx hl) hs hv hc
    intro i
    obtain ⟨hu,he,hi,hj⟩ := hb i
    obtain ⟨hm,_,hh⟩ := h.split_energy hu he hi hs hj
    exact ⟨hm,hj,(le_add_of_nonneg_right zero_le).trans_eq hh⟩
  · intro hf
    apply Upper.drop_fatou hr hf (FiniteD.mono hf h.unit hx hr) hs hv hc
    intro i
    obtain ⟨hu,he,hi,hj⟩ := hb i
    obtain ⟨_,hn,hh⟩ := h.split_energy hu he hi hs hj
    exact ⟨hn,hi,(le_add_of_nonneg_left zero_le).trans_eq hh⟩

/-- The complementary drop controls the missing term in a lower
bound for the forward drop. -/
theorem lower_of_split (h : HST M Ω U A) (hψ : ‖ψ‖ = 1) (hp : cost A ψ ≠ ⊤)
    (hi : FiniteD M.commutant Ω ψ) (hs : 0 < s)
    (hj : FiniteD (conjugate (U s) M) Ω ψ)
    (ha : InnerApproximation M Ω U A s)
    (hm : minimum (conjugate (U s) M) ψ A +
      minimum (conjugate (U s) M).commutant ψ A ≤ ENNReal.ofReal (2 * π) * cost A ψ) :
    minimum (conjugate (U s) M) ψ A ≤
      ENNReal.ofReal ((D M Ω ψ - D (conjugate (U s) M) Ω ψ) / s) := by
  let N := conjugate (U s) M
  obtain ⟨_,hn,he⟩ := h.split_energy hψ hp hi hs hj
  have hr : M.commutant ≤ N.commutant := PulseWord.Algebra.anti (h.half s hs.le)
  have hu : ENNReal.ofReal ((D N.commutant Ω ψ - D M.commutant Ω ψ)/s) ≤
      minimum N.commutant ψ A := by
    refine le_iInf fun ξ => le_iInf fun hx => ?_
    have hb := (h.bounds_of_approximation hx.1 hs ha).2 (finiteD_of_copies hx hn)
    rw [D_of_copies hx, D_of_copies (copies_anti _ hr hx)] at hb
    exact hb
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
    ((add_le_add le_rfl hu).trans (hm.trans_eq he.symm))

end HST
end UniqueCFT.Entropy.Pressure
end
