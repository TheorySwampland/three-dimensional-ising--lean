module

public import UniqueCFT.Entropy.Repair.BackPlace
public import UniqueCFT.Entropy.Splice.Bent.Image
public import UniqueCFT.Entropy.Loop.Anchor.Jacobian

/-! A physical sweep through the lower contact. The small additional
patch at the second anchor belongs to the upper condition and is
removed from the active sites before sampling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric MeasureTheory Sweep Sweep.Anchor Geometry.RepairArc
open BackPlace (anchor)

def active (g : Bend) := bend '' (g.active \ g.flip (BackPlace.patch g))

def first (g : Bend) := bend '' g.filled (1/1000)

def last (g : Bend) (ρ : ℝ) := bend '' g.flip (g.filled ρ ∪ BackPlace.patch g)

def free (g : Bend) (ρ : ℝ) := (active g ∪ first g ∪ last g ρ)ᶜ

def time (g : Bend) (N : ℝ) (z : ℂ) := g.clock (unbend (N⁻¹ • z))

theorem measurable_time (g : Bend) (N : ℝ) : Measurable (time g N) :=
  g.measurable_clock.comp (Splice.Bent.measurable_unbend.comp (show Measurable (fun z : ℂ => N⁻¹ • z) by fun_prop))

def payment (g : Bend) (S : Finset Site → ℝ) (ρ N : ℝ) : ℂ → ℝ :=
  (byTime (time g N) (measurable_time g N)).loss S
    (magnify N (active g)) (magnify N (first g)) (magnify N (last g ρ))

def bill (g : Bend) (S : Finset Site → ℝ) (ρ N : ℝ) : ℂ → ENNReal :=
  (magnify N (active g)).indicator (fun z => ENNReal.ofReal (payment g S ρ N z))

theorem anchor_sub (g : Bend) (z : ℂ) : anchor g - z = g.rev z := by
  apply Complex.ext <;> rfl

theorem active_back (g : Bend) :
    back (anchor g) '' active g = BackPlace.active g := by
  rw [active,Set.image_image,BackPlace.active]
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨g.rev z,⟨?_,hz.2⟩,?_⟩
    · exact (show g.rev z ∈ g.flip g.active by
        rw [Layout.flip,mem_preimage,Layout.rev_rev]
        exact hz.1) |> fun h => g.flip_active ▸ h
    rw [BackPlace.map,anchor_sub,Layout.rev_rev]
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨g.rev z,⟨?_,?_⟩,?_⟩
  · change z ∈ g.flip g.active
    rw [g.flip_active]
    exact hz.1
  · rw [Layout.flip,mem_preimage,Layout.rev_rev]
    exact hz.2
  rw [BackPlace.map,anchor_sub]

theorem last_back (g : Bend) (ρ : ℝ) :
    back (anchor g) '' last g ρ = BackPlace.plate g ρ := by
  rw [last,Set.image_image,BackPlace.plate]
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨g.rev z,hz,?_⟩
    rw [BackPlace.map,anchor_sub,Layout.rev_rev]
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨g.rev z,by rwa [Layout.flip,mem_preimage,Layout.rev_rev],?_⟩
  rw [BackPlace.map,anchor_sub]

end UniqueCFT.Entropy.Repair.Warp
end
