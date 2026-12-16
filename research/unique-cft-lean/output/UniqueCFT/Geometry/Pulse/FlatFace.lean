module

public import UniqueCFT.Geometry.Pulse.FlatApproximation
public import UniqueCFT.Geometry.Pulse.RailCover

/-! Relative interiors of the planar faces of a finite graph. Two
different faces have spacelike separated developments, without any
condition that their supporting planes are parallel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Flat

open Wedge Set

/-- At a regular point of the graph the active plane is unique. -/
def region (g : Slice) (I : Finset Flat) (a : Flat) (V : Set Point) : Set Point :=
  {p ∈ V | ∀ b ∈ I, g.height (position p) = b.height (position p) → b = a}

/-- Coordinates on a face, in the frame where the face is horizontal. -/
def window (g : Slice) (I : Finset Flat) (a : Flat) (V : Set Point)
    (f : Point ≃ₜ Point) : Set ℂ :=
  (f ∘ plane) ⁻¹' region g I a V

def patch (g : Slice) (I : Finset Flat) (a : Flat) (V : Set Point)
    (f : Point ≃ₜ Point) : Set Point :=
  f '' develop (window g I a V f) ∩ V

variable {g : Slice} {I : Finset Flat} {a b : Flat} {V : Set Point}
    {f r : Point ≃ₜ Point}

theorem region_open (g : Slice) (I : Finset Flat) (a : Flat) (ho : IsOpen V) :
    IsOpen (region g I a V) := by
  have he : region g I a V = V ∩ ⋂ b ∈ I,
      {p | g.height (position p) = b.height (position p) → b = a} :=
    Set.ext fun _ => by simp only [region, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [he]
  apply ho.inter
  apply isOpen_biInter_finset
  intro b _
  by_cases hb : b = a
  · simp [hb]
  simpa only [hb, imp_false, Function.comp_apply, ne_eq] using isOpen_ne_fun
    (g.lip.continuous.comp continuous_position) (b.continuous_height.comp continuous_position)

theorem window_open (g : Slice) (I : Finset Flat) (a : Flat)
    (f : Point ≃ₜ Point) (ho : IsOpen V) : IsOpen (window g I a V f) :=
  (region_open g I a ho).preimage (f.continuous.comp continuous_plane)

theorem window_bounded (g : Slice) (I : Finset Flat) (a : Flat)
    (f : Point ≃ₜ Point) (hk : IsCompact (closure V)) :
    Bornology.IsBounded (window g I a V f) := by
  refine ((hk.image (continuous_position.comp f.symm.continuous)).isBounded).subset ?_
  intro z hz
  exact ⟨f (plane z), subset_closure hz.1, by simp⟩

theorem patch_open (g : Slice) (I : Finset Flat) (a : Flat)
    (f : Point ≃ₜ Point) (ho : IsOpen V) : IsOpen (patch g I a V f) :=
  (f.isOpenMap _ (isOpen_develop (window_open g I a f ho))).inter ho

theorem region_mem_patch (hf : f '' range plane = a.graph)
    {p : Point} (hp : p ∈ a.graph) (hv : p ∈ region g I a V) :
    p ∈ patch g I a V f := by
  rw [← hf] at hp
  obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hp
  refine ⟨⟨plane z, ?_, rfl⟩, hv.1⟩
  change z ∈ plane ⁻¹' develop _
  rw [plane_develop]
  exact hv

theorem window_graph (hg : Pieces I g.speed g.height) (hf : f '' range plane = a.graph)
    {z : ℂ} (hz : z ∈ window g I a V f) : f (plane z) ∈ g.graph := by
  have hp : f (plane z) ∈ a.graph := hf ▸ mem_image_of_mem _ (mem_range_self z)
  obtain ⟨b, hb, he⟩ := hg.2 (position (f (plane z)))
  rw [hz.2 b hb he] at he
  exact he.trans hp

theorem spacelike_in_frame {U : Set ℂ} {p q : Point}
    (hs : ∀ x y, spacelike (f x) (f y) ↔ spacelike x y)
    (hp : p ∈ f '' develop U) (h : ∀ z ∈ U, spacelike (f (plane z)) q) :
    spacelike p q := by
  obtain ⟨p, hp, rfl⟩ := hp
  rw [← f.apply_symm_apply q, hs]
  apply spacelike_of_shadow hp
  intro z hz
  rw [← hs, f.apply_symm_apply]
  exact h z hz

theorem patch_spacelike (hg : Pieces I g.speed g.height)
    (hb : b ∈ I) (hab : a ≠ b)
    (hf : f '' range plane = a.graph) (hr : r '' range plane = b.graph)
    (hs : ∀ x y, spacelike (f x) (f y) ↔ spacelike x y)
    (ht : ∀ x y, spacelike (r x) (r y) ↔ spacelike x y)
    {p q : Point} (hp : p ∈ patch g I a V f) (hq : q ∈ patch g I b V r) :
    spacelike p q := by
  refine spacelike_in_frame hs hp.1 fun z hz => space_symm (spacelike_in_frame ht hq.1 fun w hw => ?_)
  have hz' := window_graph hg hf hz
  have hw' := window_graph hg hr hw
  apply g.separate hw' hz'
  intro he
  have hm : f (plane z) ∈ b.graph := by
    rw [← he, ← hr]
    exact mem_image_of_mem _ (mem_range_self _)
  exact hab (hz.2 b hb (hz'.trans (Eq.symm hm))).symm

end UniqueCFT.Geometry.Pulse.Flat
end
