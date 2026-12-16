module

public import UniqueCFT.Lattice.Report.Arc.Far.SampleExterior
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Chart
import Mathlib.Tactic.Linarith

/-! Turning a collision chart into a separated exterior sample. The
two approaching points are treated at one station, while every other
mark stays a fixed fraction of the large scale away. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Rigidity.Profile Filter Set
open Arc.Far (Sample)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {S : Set (Config ι)} {b : ℕ}

theorem near_sample (hS : IsCompact S) (hδ : S ⊆ (separation ι).region)
    (i : ι) (hb : 2 ≤ b) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
      ∀ z : Grid (Option ι × Fin 3), dist (drop (site b n z)) x ≤ r →
      ∃ t : Sample {j : ι // j ≠ i} 1 2, t.H = (b:ℝ)^n ∧ t.R = a*(b:ℝ)^n ∧
        t.u = placeGrid z (some i) ∧ ∀ j, t.v j = placeGrid z (some j.1) := by
  obtain ⟨r,A,hr,_,hw⟩ := Short.configuration_window hS hδ
  have ht := tendsto_pow_atTop_atTop_of_one_lt (base_one hb)
  refine ⟨r,r,hr,hr,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop A),ht.eventually (eventually_ge_atTop r),
    ht.eventually (eventually_ge_atTop (1/r))] with n hA hR h₁ x hx z hz
  obtain ⟨hs,hg⟩ := hw x hx _ hz
  have hp := pow_pos (base_pos hb) n
  have hy : ‖site b n (dropGrid z)‖ ≤ 1*((b:ℝ)^n)^1 := by
    rw [site_dropGrid,one_mul,pow_one]
    unfold size at hs
    linarith only [hs,hA]
  have hmark (j : ι) :
      (latticeRadius (placeGrid z (some j)) : ℝ) ≤ 1*((b:ℝ)^n)^2 :=
    Arc.Far.Sample.marked_size hb hy j
  have hdist (j : {j : ι // j ≠ i}) : r*(b:ℝ)^n ≤
      (latticeRadius (placeGrid z (some j.1) - placeGrid z (some i)) : ℝ) := by
    rw [Arc.Far.Sample.lattice_distance hb n,mul_comm]
    have hd := le_separation_iff.mp hg i j.1 j.2.symm
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hr.le one_le_two).trans hd) hp.le
  have hl : 1 ≤ r*(b:ℝ)^n := (div_le_iff₀' hr).mp h₁
  have hu : r*(b:ℝ)^n ≤ 1*((b:ℝ)^n)^2 := by
    rw [one_mul,sq]
    exact mul_le_mul_of_nonneg_right hR hp.le
  exact ⟨⟨(b:ℝ)^n,r*(b:ℝ)^n,placeGrid z (some i),fun j => placeGrid z (some j.1),
    one_le_pow₀ (base_one hb).le,hl,hu,hmark i,fun j => hmark j.1,hdist⟩,rfl,rfl,rfl,
    fun _ => rfl⟩

end UniqueCFT.Report.Profile
end
