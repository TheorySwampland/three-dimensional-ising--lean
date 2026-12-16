module

public import UniqueCFT.Lattice.Report.Speed.Closed
public import UniqueCFT.Lattice.Report.Speed.Absolute
import Mathlib.Tactic.Linarith

/-! The variation estimate for each site holds on the compact domain,
with the same constants as on the physical samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s r j : ℕ} {w : Weight} {a : P.menu.A}
    (D : Step P n w a) {u : Space P.menu.A}
    {h : Space P.menu.A} {B : ℝ}

theorem bound_uniform (v : Space P.menu.A) :
    ∃ B > (0:ℝ), 4*(w.cost * ‖v‖) ≤ B ∧
      ∀ u ∈ P.region w, ∀ x k z, |D.response x u v k z| ≤ B := by
  obtain ⟨C,hC,hc⟩ := D.logLetter_bound
  have hw := w.cost_pos
  refine ⟨1+(4*w.cost+C)*‖v‖,by positivity,?_,?_⟩
  · linarith only [mul_nonneg hC (norm_nonneg v)]
  intro z hz x k y
  exact (D.response_bound x z v hc hz k y).trans
    (by linarith only [mul_nonneg hw.le (norm_nonneg v)])

private theorem padded_continuous {E : Type} [TopologicalSpace E] {f g : E → ℝ}
    {p q : Prop} [Decidable p] [Decidable q] (C : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => C * |(if p then f z else 0) - (if q then g z else 0)|) := by
  have h₁ : Continuous (fun z => if p then f z else 0) := by
    by_cases hp : p
    · simpa only [ite_eq_left hp] using hf
    simp only [ite_eq_right hp]; exact continuous_const
  have h₂ : Continuous (fun z => if q then g z else 0) := by
    by_cases hq : q
    · simpa only [ite_eq_left hq] using hg
    simp only [ite_eq_right hq]; exact continuous_const
  exact continuous_const.mul (h₁.sub h₂).abs

theorem domain_micro_change (hu : u ∈ D.inputs) (hn : 32 ≤ n) (hr : 1 ≤ r) (hj : 8*r ≤ j)
    (hp : 0 < B) (hb : 4*(w.cost * ‖h‖) ≤ B)
    (x : Site → P.menu.A) (i : Site) :
    ((input n j).card:ℝ) *
      |(if i ∈ input n j then D.microGap j x u h i else 0) -
       (if i ∈ input n (8*r) then D.microGap (8*r) x u h i else 0)| ≤
        B * bill P w n r j :=
  D.domain_le hu (padded_continuous (p := i ∈ input n j) (q := i ∈ input n (8*r))
    ((input n j).card:ℝ) (D.micro_continuous j x h i) (D.micro_continuous (8*r) x h i))
    (fun hy => hy.micro_change hn hr hj hp hb x i)

theorem domain_coarse_change (hu : u ∈ D.inputs) (hr : 1 ≤ r) (hj : 8*r ≤ j)
    (hp : 0 < B) (hc : ∀ z ∈ P.region w, ∀ x k y, |D.response x z h k y| ≤ B)
    (x : Site → P.menu.A) (i : Site) :
    ((box j).card:ℝ) *
      |(if i ∈ box j then D.coarseGap j x u h i else 0) -
       (if i ∈ box (8*r) then D.coarseGap (8*r) x u h i else 0)| ≤
        B * bill P w n r j :=
  D.domain_le hu (padded_continuous (p := i ∈ box j) (q := i ∈ box (8*r))
    ((box j).card:ℝ) (D.coarse_continuous j x h i) (D.coarse_continuous (8*r) x h i))
    (fun {_ W _} hy => hy.coarse_change hr hj hp (hc _ (W.radial_mem w a)) x i)

end UniqueCFT.Report.Radial.Step
end
