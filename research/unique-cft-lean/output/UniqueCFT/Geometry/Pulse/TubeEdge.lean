module

public import UniqueCFT.Geometry.Pulse.TubeGraph
import Mathlib.Tactic.Linarith

/-! The outer edges and projected interior of a swept tube.
The formula uses the full travel parameter on each lateral edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

def tubeEdge (R L : ℝ) (right : Bool) (b c : ℝ → ℝ) : Set Point :=
  rim R (!right) '' Icc (-R) R ∪
    cap R right L (b L) (c L) '' Icc (-R) R ∪
    (fun z : ℝ × ℝ => cap R right z.2 (b z.2) (c z.2) z.1) ''
      (({-R,R} : Set ℝ) ×ˢ Icc 0 L)

def tubeMargin (R L : ℝ) (right : Bool) (b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  min (R - |p.2|) (min (orient right p.1 + width R p.2)
    (width R p.2 + L + b L * p.2 - orient right p.1))

def sweptTube (R L : ℝ) (right : Bool) (b c : ℝ → ℝ) : Set Point :=
  {p | 0 < tubeMargin R L right b p.2 ∧ ∀ z ∈ tubeEdge R L right b c, spacelike p z}

variable {R L : ℝ} {right : Bool} {b c : ℝ → ℝ} {f : Slice}

@[fun_prop]
theorem continuous_tubeMargin (R L : ℝ) (right : Bool) (b : ℝ → ℝ) :
    Continuous (tubeMargin R L right b) := by
  unfold tubeMargin
  fun_prop

theorem tubeMargin_pos {p : ℝ × ℝ} : 0 < tubeMargin R L right b p ↔
    |p.2| < R ∧ -width R p.2 < orient right p.1 ∧
      orient right p.1 < width R p.2 + L + b L * p.2 := by
  simp only [tubeMargin, lt_min_iff, sub_pos, neg_lt_iff_pos_add]

theorem compact_tubeEdge (R L : ℝ) (right : Bool) (hb : Continuous b) (hc : Continuous c) :
    IsCompact (tubeEdge R L right b c) := by
  refine ((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)).union
    (((isCompact_singleton.insert _).prod isCompact_Icc).image ?_)
  · unfold rim
    fun_prop
  · unfold cap
    fun_prop
  · unfold cap
    fun_prop

theorem open_sweptTube (R L : ℝ) (right : Bool) (hb : Continuous b) (hc : Continuous c) :
    IsOpen (sweptTube R L right b c) := by
  exact (isOpen_lt continuous_const ((continuous_tubeMargin R L right b).comp continuous_snd)).inter
    (isOpen_spacelike_family (compact_tubeEdge R L right hb hc) (f := id) continuous_id)

theorem side_abs {u : ℝ} (hR : 0 ≤ R) (hu : u ∈ ({-R,R} : Set ℝ)) : |u| = R := by
  rcases hu with hu | hu
  · rw [show u = -R from hu, abs_neg, abs_of_nonneg hR]
  · rw [show u = R from hu, abs_of_nonneg hR]

theorem TubeGraph.edge (hf : TubeGraph f R L right b c) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    tubeEdge R L right b c ⊆ f.graph := by
  rintro _ ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|⟨⟨u,a⟩,⟨hu,ha⟩,rfl⟩)
  · exact hf.circle _ _ hu
  · exact hf.sweep _ (right_mem_Icc.mpr hL) _ hu
  · exact hf.sweep _ ha _ (abs_le.mp (side_abs hR hu).le)

theorem tubeEdge_excluded (hR : 0 ≤ R) {p : Point} (hp : p ∈ tubeEdge R L right b c) :
    ¬0 < tubeMargin R L right b p.2 := by
  intro h
  obtain ⟨hu,hx,hy⟩ := tubeMargin_pos.mp h
  rcases hp with ((⟨u,_,rfl⟩|⟨u,_,rfl⟩)|⟨⟨u,a⟩,⟨hv,_⟩,rfl⟩)
  · cases right <;> simp [rim] at hx
  · simp [cap] at hy
  · exact (side_abs hR hv).not_lt hu

theorem tubeMargin_edge (hL : 0 ≤ L) (hR : 0 ≤ R) (hb : Continuous b) (hb₀ : b 0 = 0)
    (v : ℝ × ℝ) (hv : tubeMargin R L right b v = 0) :
    ∃ z ∈ tubeEdge R L right b c, z.2 = v := by
  rcases v with ⟨x,u⟩
  have hn := hv.ge
  simp only [tubeMargin, le_min_iff, sub_nonneg] at hn
  have hu : u ∈ Icc (-R) R := abs_le.mp hn.1
  rcases hn.2.1.eq_or_lt with hi | hi
  · refine ⟨rim R (!right) u, Or.inl (Or.inl (mem_image_of_mem _ hu)), ?_⟩
    cases right <;> simp [rim,orient] at hi ⊢ <;> linarith
  rcases hn.2.2.eq_or_lt with he | he
  · refine ⟨cap R right L (b L) (c L) u, Or.inl (Or.inr (mem_image_of_mem _ hu)), ?_⟩
    simp only [cap, ← he, orient_twice]
  have hs : |u| = R := hn.1.eq_or_lt.resolve_right fun h =>
    (lt_min (sub_pos.mpr h) (lt_min hi (sub_pos.mpr he))).ne hv.symm
  have hside : u ∈ ({-R, R} : Set ℝ) := by
    rcases (abs_eq hR).mp hs with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hw : width R u = 0 := by rw [width, ← hs, sq_abs, sub_self, Real.sqrt_zero]
  let G (a : ℝ) := width R u + a + b a * u
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc hL hc.continuousOn
    (show orient right x ∈ Icc (G 0) (G L) from ⟨by simp [G,hb₀,hw]; linarith,he.le⟩)
  refine ⟨_, Or.inr ⟨(u,a), ⟨hside,ha⟩,rfl⟩, ?_⟩
  change (orient right (G a), u) = (x,u)
  rw [ha',orient_twice]

end UniqueCFT.Geometry.Pulse
end
