module

public import UniqueCFT.Geometry.Pulse.Flat
import Mathlib.Tactic.Linarith

/-! Approximate a strictly spacelike graph on a compact set by a
finite lattice of affine functions. The interpolation keeps exactly
the original speed bound, so all resulting graphs stay strict. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Metric
open scoped NNReal

namespace Flat

variable {k : ℝ≥0} {f : ℂ → ℝ}

/-- A finite choice of planes contains the entire graph. None of
the choices needs to be unique on its boundary. -/
def Pieces (I : Finset Flat) (k : ℝ≥0) (f : ℂ → ℝ) : Prop :=
  (∀ a ∈ I, ‖a.linear‖ ≤ k) ∧ ∀ z, ∃ a ∈ I, f z = a.height z

private theorem max_lip {ι : Type*} {g : ι → ℂ → ℝ} (s : Finset ι) (hs : s.Nonempty)
    (hg : ∀ i, LipschitzWith k (g i)) :
    LipschitzWith k (fun z => s.sup' hs fun i => g i z) := by
  apply LipschitzWith.of_le_add_mul
  intro z w
  obtain ⟨i, hi, he⟩ := s.exists_mem_eq_sup' hs (fun i => g i z)
  rw [he]
  exact ((hg i).le_add_mul z w).trans (add_le_add_left (Finset.le_sup' (fun i => g i w) hi) _)

private theorem min_lip {ι : Type*} {g : ι → ℂ → ℝ} (s : Finset ι) (hs : s.Nonempty)
    (hg : ∀ i, LipschitzWith k (g i)) :
    LipschitzWith k (fun z => s.inf' hs fun i => g i z) := by
  apply LipschitzWith.of_le_add_mul
  intro z w
  obtain ⟨i, hi, he⟩ := s.exists_mem_eq_inf' hs (fun i => g i w)
  rw [he]
  exact (Finset.inf'_le (fun i => g i z) hi).trans ((hg i).le_add_mul z w)

theorem interpolation (hf : LipschitzWith k f) (s : Finset ℂ) (hs : s.Nonempty) :
    ∃ (I : Finset Flat) (g : ℂ → ℝ), Pieces I k g ∧ LipschitzWith k g ∧
      ∀ z ∈ s, g z = f z := by
  classical
  choose a ha h₁ h₂ using interpolate hf
  let F (i z : ℂ) := s.sup' hs fun j => (a i j).height z
  let g (z : ℂ) := s.inf' hs fun i => F i z
  let I := (s ×ˢ s).image fun p => a p.1 p.2
  refine ⟨I, g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro b hb
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
    exact ha _ _
  · intro z
    obtain ⟨i, hi, he⟩ := s.exists_mem_eq_inf' hs (fun i => F i z)
    obtain ⟨j, hj, he'⟩ := s.exists_mem_eq_sup' hs (fun j => (a i j).height z)
    exact ⟨a i j, Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, rfl⟩, he.trans he'⟩
  · exact min_lip (g := F) s hs fun i =>
      max_lip (g := fun j => (a i j).height) s hs fun j => lipschitz (ha i j)
  · intro z hz
    apply le_antisymm
    · exact (Finset.inf'_le (fun i => F i z) hz).trans
        (Finset.sup'_le hs _ fun j _ => (h₁ z j).le)
    · apply Finset.le_inf'
      intro i _
      exact (h₂ i z).ge.trans (Finset.le_sup' (fun j => (a i j).height z) hz)

end Flat

theorem Slice.exists_flat_approximation (f : Slice) {K : Set ℂ} (hk : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset Flat) (g : Slice), g.speed = f.speed ∧ Flat.Pieces I f.speed g.height ∧
      ∀ z ∈ K, dist (f.height z) (g.height z) < ε := by
  classical
  obtain ⟨S, _, hS, hs⟩ := finite_cover_balls_of_compact hk (show 0 < ε / 2 by positivity)
  obtain ⟨I, g, hp, hl, he⟩ :=
    Flat.interpolation f.lip (insert 0 hS.toFinset) (Finset.insert_nonempty _ _)
  refine ⟨I, ⟨g, f.speed, f.strict, hl⟩, rfl, hp, ?_⟩
  intro z hz
  obtain ⟨w, hw, hwz⟩ := mem_iUnion₂.mp (hs hz)
  have h : dist z w < ε / 2 := mem_ball.mp hwz
  have eq := he w (Finset.mem_insert_of_mem (hS.mem_toFinset.mpr hw))
  have hb : (f.speed : ℝ) * dist z w ≤ dist z w :=
    mul_le_of_le_one_left dist_nonneg (show (f.speed : ℝ) < 1 from f.strict).le
  refine (dist_triangle (f.height z) (f.height w) (g z)).trans_lt ?_
  have hd : dist (f.height w) (g z) ≤ (f.speed : ℝ) * dist z w := by
    rw [← eq, dist_comm]
    exact hl.dist_le_mul z w
  exact (add_le_add (f.lip.dist_le_mul z w) hd).trans_lt (by linarith)

end UniqueCFT.Geometry.Pulse
end
