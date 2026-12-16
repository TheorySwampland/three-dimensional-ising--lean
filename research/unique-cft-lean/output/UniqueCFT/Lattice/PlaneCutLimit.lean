module

public import UniqueCFT.Lattice.PlaneCut
public import UniqueCFT.Entropy.PlaneCutLimit
import Mathlib.Tactic.Linarith

/-!
# A common record on the actual critical plane

No choice of a continuum net is needed for this reduction. At each fixed
positive cut width the four unconditioned readings are explicit inputs.
Their convergence implies convergence of the original conditioned reading
as the mesh tends to zero, with the same limiting value as the cut widths
tend to zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open Filter Entropy Narrow
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {Γ : Set ℂ} {D η C β : ℝ}

theorem BandGain.abs_conditioned_drop (h : BandGain Γ D η C β) (ν : CriticalState)
    (e : Endpoint) {W A B L R E : Finset PlaneSite} {a δ : ℝ} {ω : Circle × ℂ}
    (hc : RecordCut Γ D δ a ω W A B L R E) (ha : 0 < a) (hδ : 0 ≤ δ) (hs : δ + a ≤ η) :
    |e.conditioned (planeLaw ν) W A B - e.conditioned (planeLaw ν) (L ∪ R) A B| ≤
      C * (δ + a) ^ β := by
  cases e
  · exact h.abs_info_drop ν hc ha hδ hs
  · exact h.abs_gain_drop ν hc ha hδ hs

variable {I J : Type*} {l : Filter I} {m : Filter J} [l.NeBot] [m.NeBot]
    {a : I → ℝ} {δ q : J → ℝ} {ω : I → Circle × ℂ}
    {W A B : I → Finset PlaneSite} {L R E : J → I → Finset PlaneSite}

/-- The exponent is provided by strict sliding for the critical lattice.
The same proof treats quantum and measured second endpoints. -/
theorem tendsto_of_recordCut (ν : CriticalState) (e : Endpoint) (hΓ : CurveCover Γ)
    (hD : 0 < D) (ha : Tendsto a l (𝓝 0)) (ha₀ : ∀ᶠ i in l, 0 < a i)
    (hδ : Tendsto δ m (𝓝 0)) (hδ₀ : ∀ᶠ j in m, 0 ≤ δ j)
    (hcut : ∀ᶠ j in m, ∀ᶠ i in l, RecordCut Γ D (δ j) (a i) (ω i) (W i)
      (A i) (B i) (L j i) (R j i) (E j i))
    (hlim : ∀ᶠ j in m, e.FourLimits (planeLaw ν) l A (L j) B (R j) (q j)) :
    ∃ x : ℝ, Tendsto (fun i => e.conditioned (planeLaw ν) (W i) (A i) (B i)) l (𝓝 x) ∧
      Tendsto q m (𝓝 x) := by
  obtain ⟨p⟩ := exists_power ν
  obtain ⟨η, C, hη, _, h⟩ := exists_band_gain ν p hΓ hD
  let b := (2 * p.α - 1) / 8
  have hb : 0 < b := p.quarter_pos
  apply tendsto_of_uniform_cut_error (g := fun j i =>
    e.conditioned (planeLaw ν) (L j i ∪ R j i) (A i) (B i))
    (hlim.mono (fun _ hj => hj.tendsto))
  intro ε hε
  have hlim₀ := (hδ.rpow_const (p := b) (Or.inr hb.le)).const_mul C
  rw [Real.zero_rpow hb.ne', mul_zero] at hlim₀
  filter_upwards [hcut, hδ₀, hδ.eventually_lt_const hη,
    hlim₀.eventually_lt_const hε] with j hj hj₀ hjη hjε
  have ht : Tendsto (fun i => δ j + a i) l (𝓝 (δ j)) := by simpa using ha.const_add (δ j)
  have ht' := (ht.rpow_const (p := b) (Or.inr hb.le)).const_mul C
  filter_upwards [hj, ha₀, ht.eventually_le_const hjη, ht'.eventually_lt_const hjε]
    with i hi hi₀ hiη hiε
  exact (h.abs_conditioned_drop ν e hi hi₀ hj₀ hiη).trans_lt hiε

end UniqueCFT.Record
end
