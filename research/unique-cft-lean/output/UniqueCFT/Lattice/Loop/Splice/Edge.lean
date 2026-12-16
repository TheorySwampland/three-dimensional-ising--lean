module

public import UniqueCFT.Entropy.Splice.Compact
public import UniqueCFT.Lattice.Narrow.Separator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Finite curve covers of bounded parts of the boundary. These
covers are closed under finite intersections and unions, including
the half-planes defining the transverse cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow

def Edge (A : Set ℂ) := ∀ R : ℝ, CurveCover {z ∈ frontier A | ‖z‖ ≤ R}

variable {A B : Set ℂ} {f k : ℂ → ℝ}

theorem Edge.cover (ha : Edge A) (hb : Bornology.IsBounded A) : CurveCover (frontier A) := by
  obtain ⟨R,hR⟩ := hb.closure.exists_norm_le
  exact (ha R).mono fun z hz => ⟨hz,hR z hz.1⟩

theorem Edge.inter (ha : Edge A) (hb : Edge B) : Edge (A ∩ B) := by
  intro R
  refine ((ha R).union (hb R)).mono ?_
  rintro z ⟨hz,hh⟩
  exact (frontier_inter_subset _ _ hz).imp (fun hu => ⟨hu.1,hh⟩) (fun hv => ⟨hv.2,hh⟩)

theorem Edge.union (ha : Edge A) (hb : Edge B) : Edge (A ∪ B) := by
  intro R
  refine ((ha R).union (hb R)).mono ?_
  rintro z ⟨hz,hh⟩
  exact (frontier_union_subset _ _ hz).imp (fun hu => ⟨hu.1,hh⟩) (fun hv => ⟨hv.2,hh⟩)

theorem Edge.lt (hf : Continuous f) (hk : Continuous k)
    (he : ∀ R : ℝ, CurveCover {z | f z = k z ∧ ‖z‖ ≤ R}) : Edge {z | f z < k z} :=
  fun R => (he R).mono fun _ hz => ⟨frontier_lt_subset_eq hf hk hz.1,hz.2⟩

theorem Edge.reverse (hf : Continuous f) (hk : Continuous k)
    (he : ∀ R : ℝ, CurveCover {z | f z = k z ∧ ‖z‖ ≤ R}) : Edge {z | k z < f z} :=
  Edge.lt hk hf fun R => (he R).mono fun _ hz => ⟨hz.1.symm,hz.2⟩

theorem level_re (c R : ℝ) : CurveCover {z : ℂ | z.re = c ∧ ‖z‖ ≤ R} := by
  have hc : ContDiff ℝ 1 (fun x : ℝ => (c:ℂ)+(x:ℂ)*Complex.I) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  refine (CurveCover.smooth (neg_le_self (abs_nonneg R)) hc.contDiffOn).mono ?_
  rintro z ⟨rfl,hz⟩
  exact ⟨z.im,abs_le.mp ((Complex.abs_im_le_norm _).trans (hz.trans (le_abs_self _))),
    Complex.re_add_im _⟩

theorem level_im (c R : ℝ) : CurveCover {z : ℂ | z.im = c ∧ ‖z‖ ≤ R} := by
  have hc : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)+(c:ℂ)*Complex.I) :=
    Complex.ofRealCLM.contDiff.add contDiff_const
  refine (CurveCover.smooth (neg_le_self (abs_nonneg R)) hc.contDiffOn).mono ?_
  rintro z ⟨rfl,hz⟩
  exact ⟨z.re,abs_le.mp ((Complex.abs_re_le_norm _).trans (hz.trans (le_abs_self _))),
    Complex.re_add_im _⟩

theorem level_norm (c R : ℝ) : CurveCover {z : ℂ | ‖z‖ = c ∧ ‖z‖ ≤ R} :=
  (CurveCover.sphere 0 c).mono fun _ hz => by rw [mem_sphere,dist_zero_right]; exact hz.1

end UniqueCFT.Entropy.Sweep.Splice
end
