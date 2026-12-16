module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Horizontal extension of an open convex body. Every section by a
horizontal line is an interval; this gives exact union and intersection
identities for intervals of center displacements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

/-- Horizontal extension with centers ranging from a to b. -/
def extend (A : Set ℂ) (a b : ℝ) := {z : ℂ | ∃ t ∈ Icc a b, z - (t : ℂ) ∈ A}

variable {A B : Set ℂ} {a b c d s t : ℝ} {z : ℂ}

theorem extend_mono (ha : a ≤ b) (hc : c ≤ d) (A : Set ℂ) :
    extend A b c ⊆ extend A a d :=
  fun _ ⟨t,ht,hz⟩ => ⟨t, ⟨ha.trans ht.1, ht.2.trans hc⟩, hz⟩

theorem extend_subset (h : A ⊆ B) (a b : ℝ) : extend A a b ⊆ extend B a b :=
  fun _ ⟨t,ht,hz⟩ => ⟨t,ht,h hz⟩

theorem extend_zero (A : Set ℂ) : extend A 0 0 = A := by
  ext z
  simp [extend]

theorem subset_extend (ha : a ≤ 0) (hb : 0 ≤ b) (A : Set ℂ) : A ⊆ extend A a b :=
  fun _ hz => ⟨0,⟨ha,hb⟩,by simpa using hz⟩

theorem extend_open (h : IsOpen A) (a b : ℝ) : IsOpen (extend A a b) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨u,hu,hz⟩
  have he := (h.preimage (continuous_id.sub (continuous_const (y := (u:ℂ))))).mem_nhds hz
  exact Filter.mem_of_superset he fun _ hx => ⟨u,hu,hx⟩

theorem extend_bounded (h : Bornology.IsBounded A) (a b : ℝ) :
    Bornology.IsBounded (extend A a b) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp h
  refine isBounded_iff_forall_norm_le.mpr ⟨R + (|a| + |b|), ?_⟩
  rintro z ⟨u,hu,hz⟩
  have ht := norm_add_le (z - (u:ℂ)) (u:ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at ht
  refine ht.trans (add_le_add (hR _ hz) (abs_le.mpr ⟨?_,?_⟩))
  · linarith only [hu.1,neg_abs_le a,abs_nonneg b]
  · linarith only [hu.2,le_abs_self b,abs_nonneg a]

theorem extend_convex (h : Convex ℝ A) (a b : ℝ) : Convex ℝ (extend A a b) := by
  rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩ u v hu hv huv
  refine ⟨u*s+v*t, convex_Icc a b hs ht hu hv huv, ?_⟩
  have he : u • x + v • y - ((u*s+v*t : ℝ) : ℂ) =
      u • (x-(s:ℂ)) + v • (y-(t:ℂ)) := by
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [he]
  exact h hx hy hu hv huv

theorem section_convex (h : Convex ℝ A) (z : ℂ) :
    Convex ℝ {t : ℝ | z - (t:ℂ) ∈ A} := by
  intro s hs t ht u v hu hv huv
  change z - ((u*s+v*t : ℝ) : ℂ) ∈ A
  have he : z - ((u*s+v*t : ℝ) : ℂ) =
      u • (z-(s:ℂ)) + v • (z-(t:ℂ)) := by
    have hz := congrArg (fun a : ℝ => (a:ℂ) * z) huv
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_one, one_mul] at hz
    linear_combination -hz
  rw [he]
  exact h hs ht hu hv huv

theorem extend_union (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (A : Set ℂ) :
    extend A a c ∪ extend A b d = extend A a d := by
  refine Subset.antisymm (union_subset (extend_mono le_rfl hc _) (extend_mono ha le_rfl _)) ?_
  rintro z ⟨u,hu,hz⟩
  rcases le_total u c with h | h
  · exact Or.inl ⟨u, ⟨hu.1, h⟩, hz⟩
  · exact Or.inr ⟨u, ⟨hb.trans h, hu.2⟩, hz⟩

theorem extend_inter (h : Convex ℝ A) (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    extend A a c ∩ extend A b d = extend A b c := by
  refine Subset.antisymm ?_ (subset_inter (extend_mono ha le_rfl _) (extend_mono le_rfl hc _))
  rintro z ⟨⟨u,hu,hz⟩,⟨v,hv,hw⟩⟩
  rcases le_total b u with ht | ht
  · exact ⟨u,⟨ht,hu.2⟩,hz⟩
  · exact ⟨b,⟨le_rfl,hb⟩,(section_convex h z).ordConnected.out hz hw ⟨ht,hv.1⟩⟩

theorem extend_translate (A : Set ℂ) (a b : ℝ) (z : ℂ) :
    z ∈ extend A a b ↔ -(a:ℂ) + z ∈ extend A 0 (b-a) := by
  constructor
  · rintro ⟨t,ht,hz⟩
    exact ⟨t-a,⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩,by
      rw [Complex.ofReal_sub, show -(a:ℂ)+z-(t-a) = z-t by ring]; exact hz⟩
  · rintro ⟨t,ht,hz⟩
    exact ⟨t+a,⟨le_add_of_nonneg_left ht.1,add_le_of_le_sub_right ht.2⟩,by
      rw [Complex.ofReal_add, show z-((t:ℂ)+a) = -(a:ℂ)+z-t by ring]; exact hz⟩

end UniqueCFT.Geometry.Polygon
end
